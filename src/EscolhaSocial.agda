-- EscolhaSocial.agda — núcleo matemático do ARA 370.
-- Linguagem principal: Agda.
--
-- Teoria da escolha social e votação, sem biblioteca padrão:
-- só os módulos Agda.Builtin que acompanham o compilador.
-- Candidatos são números naturais (0 = A, 1 = B, 2 = C, 3 = D);
-- uma cédula é a lista dos candidatos do mais ao menos preferido;
-- um perfil é uma lista de pares (quantidade de eleitores, cédula).
--
-- Além das contas, este módulo carrega provas de verdade, que o
-- verificador de tipos confere a cada compilação:
--   * pico único (3 candidatos, 3 eleitores): nenhum ciclo;
--   * teorema de May no caso finito (2 candidatos, 3 eleitores);
--   * Borda satisfaz Pareto e não tem ditador (216 perfis);
--   * reversão de Borda nos 216 perfis;
--   * soma da pluralidade = total de eleitores (indução, geral).

module EscolhaSocial where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Maybe
open import Agda.Builtin.String
open import Agda.Builtin.Equality

------------------------------------------------------------------------
-- Utilidades (sem stdlib, tudo à mão)
------------------------------------------------------------------------

infixr 4 _,_
record Par (A B : Set) : Set where
  constructor _,_
  field
    primeiro : A
    segundo  : B

open Par public

infixr 5 _++_
_++_ : String → String → String
_++_ = primStringAppend

mostraNat : Nat → String
mostraNat = primShowNat

nao : Bool → Bool
nao true  = false
nao false = true

infixr 6 _&&_
_&&_ : Bool → Bool → Bool
true  && b = b
false && _ = false

infixr 5 _||_
_||_ : Bool → Bool → Bool
true  || _ = true
false || b = b

se : ∀ {A : Set} → Bool → A → A → A
se true  x _ = x
se false _ y = y

-- a ≤ b e a > b escritos com o _<_ primitivo
infix 4 _≤ᵇ_ _>ᵇ_
_≤ᵇ_ : Nat → Nat → Bool
a ≤ᵇ b = nao (b < a)

_>ᵇ_ : Nat → Nat → Bool
a >ᵇ b = b < a

maxNat : Nat → Nat → Nat
maxNat a b = se (a < b) b a

minNat : Nat → Nat → Nat
minNat a b = se (a < b) a b

comprimento : ∀ {A : Set} → List A → Nat
comprimento []       = 0
comprimento (_ ∷ xs) = suc (comprimento xs)

mapa : ∀ {A B : Set} → (A → B) → List A → List B
mapa _ []       = []
mapa f (x ∷ xs) = f x ∷ mapa f xs

filtra : ∀ {A : Set} → (A → Bool) → List A → List A
filtra _ []       = []
filtra p (x ∷ xs) = se (p x) (x ∷ filtra p xs) (filtra p xs)

concatena : ∀ {A : Set} → List (List A) → List A
concatena []         = []
concatena (xs ∷ xss) = xs ++ˡ concatena xss
  where
  infixr 5 _++ˡ_
  _++ˡ_ : ∀ {A : Set} → List A → List A → List A
  []       ++ˡ ys = ys
  (x ∷ xs) ++ˡ ys = x ∷ (xs ++ˡ ys)

somaLista : List Nat → Nat
somaLista []       = 0
somaLista (x ∷ xs) = x + somaLista xs

todos : ∀ {A : Set} → (A → Bool) → List A → Bool
todos _ []       = true
todos p (x ∷ xs) = p x && todos p xs

algum : ∀ {A : Set} → (A → Bool) → List A → Bool
algum _ []       = false
algum p (x ∷ xs) = p x || algum p xs

conta : ∀ {A : Set} → (A → Bool) → List A → Nat
conta _ []       = 0
conta p (x ∷ xs) = se (p x) (suc (conta p xs)) (conta p xs)

contem : Nat → List Nat → Bool
contem _ []       = false
contem c (x ∷ xs) = (c == x) || contem c xs

reverteAux : ∀ {A : Set} → List A → List A → List A
reverteAux acc []       = acc
reverteAux acc (x ∷ xs) = reverteAux (x ∷ acc) xs

reverte : ∀ {A : Set} → List A → List A
reverte = reverteAux []

-- intervalo [0, n)
intervalo : Nat → List Nat
intervalo zero    = []
intervalo (suc n) = intervalo n ++ʳ n
  where
  _++ʳ_ : List Nat → Nat → List Nat
  []       ++ʳ y = y ∷ []
  (x ∷ xs) ++ʳ y = x ∷ (xs ++ʳ y)

elementoEm : ∀ {A : Set} → Nat → List A → Maybe A
elementoEm _       []       = nothing
elementoEm zero    (x ∷ _)  = just x
elementoEm (suc n) (_ ∷ xs) = elementoEm n xs

padrao : ∀ {A : Set} → A → Maybe A → A
padrao d nothing  = d
padrao _ (just x) = x

-- divisão e resto por subtrações repetidas, com combustível
divAux : Nat → Nat → Nat → Nat
divAux zero       _ _ = 0
divAux (suc fuel) a b = se (a < b) 0 (suc (divAux fuel (a - b) b))

divNat : Nat → Nat → Nat
divNat a b = se (b == 0) 0 (divAux a a b)

modNat : Nat → Nat → Nat
modNat a b = se (b == 0) a (a - divNat a b * b)

mdcAux : Nat → Nat → Nat → Nat
mdcAux zero       a _ = a
mdcAux (suc fuel) a b = se (b == 0) a (mdcAux fuel b (modNat a b))

mdc : Nat → Nat → Nat
mdc a b = mdcAux (a + b) a b

fatorial : Nat → Nat
fatorial zero    = 1
fatorial (suc n) = suc n * fatorial n

diferencaAbs : Nat → Nat → Nat
diferencaAbs a b = se (a < b) (b - a) (a - b)

-- fração reduzida como texto: "5/12", "1/4", "0", "1"
fracao : Nat → Nat → String
fracao zero _ = "0"
fracao _ zero = "—"
fracao n d =
  let g  = mdc n d
      n' = divNat n g
      d' = divNat d g
  in se (d' == 1) (mostraNat n')
       (mostraNat n' ++ "/" ++ mostraNat d')

-- percentual com uma casa decimal, vírgula: "41,7%"
percentual : Nat → Nat → String
percentual _ zero = "—"
percentual n d =
  let permil = divNat (n * 1000 + divNat d 2) d
  in mostraNat (divNat permil 10) ++ "," ++
     mostraNat (modNat permil 10) ++ "%"

juntar : String → List String → String
juntar _   []           = ""
juntar _   (x ∷ [])     = x
juntar sep (x ∷ y ∷ xs) = x ++ sep ++ juntar sep (y ∷ xs)

------------------------------------------------------------------------
-- Cédulas, perfis e métodos de votação (3 candidatos: A, B, C)
------------------------------------------------------------------------

Cedula : Set
Cedula = List Nat

-- perfil ponderado: (nº de eleitores, cédula)
Perfil : Set
Perfil = List (Par Nat Cedula)

candidatos : List Nat
candidatos = 0 ∷ 1 ∷ 2 ∷ []

nome : Nat → String
nome zero                = "A"
nome (suc zero)          = "B"
nome (suc (suc zero))    = "C"
nome (suc (suc (suc _))) = "D"

cedulaTexto : Cedula → String
cedulaTexto ced = juntar " > " (mapa nome ced)

-- posição do candidato na cédula (0 = primeiro); ausente = comprimento
posicao : Cedula → Nat → Nat
posicao []       _ = 0
posicao (x ∷ xs) c = se (x == c) 0 (suc (posicao xs c))

primeiroDaCedula : Cedula → Nat
primeiroDaCedula []      = 99
primeiroDaCedula (x ∷ _) = x

totalEleitores : Perfil → Nat
totalEleitores perfil = somaLista (mapa primeiro perfil)

-- soma ponderada sobre o perfil
somaPerfil : (Cedula → Nat) → Perfil → Nat
somaPerfil _ []                = 0
somaPerfil f ((n , ced) ∷ resto) = n * f ced + somaPerfil f resto

-- pluralidade: votos de primeiro lugar
pluralidade : Perfil → Nat → Nat
pluralidade []                _ = 0
pluralidade ((n , ced) ∷ resto) c =
  se (primeiroDaCedula ced == c) n 0 + pluralidade resto c

-- pontos de Borda numa cédula: quantos candidatos ficam abaixo
pontosBorda : Cedula → Nat → Nat
pontosBorda ced c = (comprimento ced - 1) - posicao ced c

borda : Perfil → Nat → Nat
borda perfil c = somaPerfil (λ ced → pontosBorda ced c) perfil

-- aprovação: aprova os k primeiros da cédula
aprovacao : Nat → Perfil → Nat → Nat
aprovacao k perfil c =
  somaPerfil (λ ced → se (posicao ced c < k) 1 0) perfil

-- quantos eleitores preferem a a b
preferem : Perfil → Nat → Nat → Nat
preferem perfil a b =
  somaPerfil (λ ced → se (posicao ced a < posicao ced b) 1 0) perfil

placar : (Nat → Nat) → List Nat
placar f = mapa f candidatos

-- vencedor por maior placar; empate fica com a menor letra
vencedorPlacar : (Nat → Nat) → Nat
vencedorPlacar f = dobra 0 (1 ∷ 2 ∷ [])
  where
  dobra : Nat → List Nat → Nat
  dobra atual []       = atual
  dobra atual (c ∷ cs) =
    dobra (se (f atual < f c) c atual) cs

-- vencedor de Condorcet: vence todos os confrontos diretos
venceTodos : Perfil → Nat → Bool
venceTodos perfil c =
  todos (λ d → (c == d) ||
               (preferem perfil d c < preferem perfil c d))
        candidatos

condorcet : Perfil → Maybe Nat
condorcet perfil = busca candidatos
  where
  busca : List Nat → Maybe Nat
  busca []       = nothing
  busca (c ∷ cs) = se (venceTodos perfil c) (just c) (busca cs)

-- ciclo de Condorcet A>B>C>A ou o sentido contrário
ciclo : Perfil → Bool
ciclo perfil =
  (preferem perfil 1 0 < preferem perfil 0 1) &&
  (preferem perfil 2 1 < preferem perfil 1 2) &&
  (preferem perfil 0 2 < preferem perfil 2 0) ||
  (preferem perfil 0 1 < preferem perfil 1 0) &&
  (preferem perfil 1 2 < preferem perfil 2 1) &&
  (preferem perfil 2 0 < preferem perfil 0 2)

------------------------------------------------------------------------
-- Voto instantâneo (IRV): elimina o menos votado e transfere
------------------------------------------------------------------------

primeiroVivo : Cedula → List Nat → Nat
primeiroVivo []       _     = 99
primeiroVivo (x ∷ xs) vivos =
  se (contem x vivos) x (primeiroVivo xs vivos)

contagemIRV : Perfil → List Nat → Nat → Nat
contagemIRV perfil vivos c =
  somaPerfil (λ ced → se (primeiroVivo ced vivos == c) 1 0) perfil

-- eliminado da rodada: menor contagem; empate elimina a maior letra
eliminadoIRV : Perfil → List Nat → Nat
eliminadoIRV perfil vivos = dobra 99 vivos
  where
  pior : Nat → Nat → Bool
  pior atual c =
    (contagemIRV perfil vivos c < contagemIRV perfil vivos atual) ||
    ((contagemIRV perfil vivos c == contagemIRV perfil vivos atual) &&
     (atual < c))
  dobra : Nat → List Nat → Nat
  dobra atual []       = atual
  dobra atual (c ∷ cs) =
    dobra (se (atual == 99) c (se (pior atual c) c atual)) cs

-- uma rodada: (vivos, contagens na ordem dos vivos, eliminado)
Rodada : Set
Rodada = Par (List Nat) (Par (List Nat) (Maybe Nat))

rodadasIRV : Perfil → List Rodada
rodadasIRV perfil = vai 3 candidatos
  where
  vai : Nat → List Nat → List Rodada
  vai zero       _     = []
  vai (suc fuel) vivos =
    let contagens = mapa (contagemIRV perfil vivos) vivos
        maioria   = algum (λ n → totalEleitores perfil < 2 * n)
                          contagens
    in se (maioria || (comprimento vivos ≤ᵇ 1))
         ((vivos , contagens , nothing) ∷ [])
         (let fora = eliminadoIRV perfil vivos
          in (vivos , contagens , just fora) ∷
             vai fuel (filtra (λ c → nao (c == fora)) vivos))

vencedorIRV : Perfil → Nat
vencedorIRV perfil =
  vencedorPlacar (contagemIRV perfil vivosFinais)
  where
  ultima : List Rodada → List Nat
  ultima []             = candidatos
  ultima ((v , _) ∷ []) = v
  ultima (_ ∷ resto)    = ultima resto
  vivosFinais : List Nat
  vivosFinais = ultima (rodadasIRV perfil)

------------------------------------------------------------------------
-- Perfis clássicos do ARA 370
------------------------------------------------------------------------

-- paradoxo de Condorcet: A>B>C, B>C>A, C>A>B (1 eleitor cada)
paradoxo : Perfil
paradoxo =
  (1 , 0 ∷ 1 ∷ 2 ∷ []) ∷
  (1 , 1 ∷ 2 ∷ 0 ∷ []) ∷
  (1 , 2 ∷ 0 ∷ 1 ∷ []) ∷ []

-- perfil clássico (9 eleitores): a pluralidade elege A,
-- mas B é o vencedor de Condorcet e vence Borda/IRV/aprovação
classico : Perfil
classico =
  (4 , 0 ∷ 1 ∷ 2 ∷ []) ∷
  (3 , 1 ∷ 2 ∷ 0 ∷ []) ∷
  (2 , 2 ∷ 1 ∷ 0 ∷ []) ∷ []

-- centro espremido (8 eleitores): C é o vencedor de Condorcet,
-- mas o IRV elimina C já na primeira rodada
centro : Perfil
centro =
  (3 , 0 ∷ 2 ∷ 1 ∷ []) ∷
  (3 , 1 ∷ 2 ∷ 0 ∷ []) ∷
  (2 , 2 ∷ 0 ∷ 1 ∷ []) ∷ []

-- par de perfis para a independência das alternativas irrelevantes
-- (IIA): as preferências individuais entre A e B são as mesmas nos
-- dois perfis, mas Borda troca a ordem social de A e B
iia1 : Perfil
iia1 =
  (2 , 0 ∷ 1 ∷ 2 ∷ []) ∷
  (1 , 1 ∷ 0 ∷ 2 ∷ []) ∷
  (1 , 1 ∷ 2 ∷ 0 ∷ []) ∷ []

iia2 : Perfil
iia2 =
  (1 , 0 ∷ 1 ∷ 2 ∷ []) ∷
  (1 , 0 ∷ 2 ∷ 1 ∷ []) ∷
  (2 , 1 ∷ 0 ∷ 2 ∷ []) ∷ []

------------------------------------------------------------------------
-- Eleitor mediano: posições numa linha, preferência pela distância
------------------------------------------------------------------------

posicoesEleitores : List Nat
posicoesEleitores = 1 ∷ 2 ∷ 4 ∷ 7 ∷ 9 ∷ []

preferemPosicao : List Nat → Nat → Nat → Nat
preferemPosicao eleitores x y =
  conta (λ p → diferencaAbs p x < diferencaAbs p y) eleitores

-- posição do eleitor do meio (lista já ordenada)
mediana : List Nat → Nat
mediana xs = padrao 0 (elementoEm (divNat (comprimento xs) 2) xs)

medianaVenceTodas : Bool
medianaVenceTodas =
  let m = mediana posicoesEleitores
  in todos (λ x → (x == m) ||
                  (preferemPosicao posicoesEleitores x m <
                   preferemPosicao posicoesEleitores m x))
           posicoesEleitores

------------------------------------------------------------------------
-- Enumeração finita: 3 candidatos, 3 eleitores, 216 perfis
------------------------------------------------------------------------

ordenacoes : List Cedula
ordenacoes =
  (0 ∷ 1 ∷ 2 ∷ []) ∷ (0 ∷ 2 ∷ 1 ∷ []) ∷
  (1 ∷ 0 ∷ 2 ∷ []) ∷ (1 ∷ 2 ∷ 0 ∷ []) ∷
  (2 ∷ 0 ∷ 1 ∷ []) ∷ (2 ∷ 1 ∷ 0 ∷ []) ∷ []

-- perfil simples (um eleitor por cédula) vira perfil ponderado
pondera : List Cedula → Perfil
pondera = mapa (λ ced → 1 , ced)

perfis216 : List (List Cedula)
perfis216 =
  concatena (mapa (λ a →
    concatena (mapa (λ b →
      mapa (λ c → a ∷ b ∷ c ∷ []) ordenacoes) ordenacoes)) ordenacoes)

-- ordenação social de Borda (maior placar primeiro, empate: menor letra)
vemAntesBorda : Perfil → Nat → Nat → Bool
vemAntesBorda perfil a b =
  (borda perfil b < borda perfil a) ||
  ((borda perfil a == borda perfil b) && (a < b))

insere : (Nat → Nat → Bool) → Nat → List Nat → List Nat
insere _     x []       = x ∷ []
insere antes x (y ∷ ys) =
  se (antes x y) (x ∷ y ∷ ys) (y ∷ insere antes x ys)

ordena : (Nat → Nat → Bool) → List Nat → List Nat
ordena _     []       = []
ordena antes (x ∷ xs) = insere antes x (ordena antes xs)

socialBorda : List Cedula → Cedula
socialBorda perfil = ordena (vemAntesBorda (pondera perfil)) candidatos

mesmaCedula : Cedula → Cedula → Bool
mesmaCedula []       []       = true
mesmaCedula (x ∷ xs) (y ∷ ys) = (x == y) && mesmaCedula xs ys
mesmaCedula _        _        = false

-- Pareto/unanimidade de Borda nos 216 perfis
paretoBorda : Bool
paretoBorda = todos confere perfis216
  where
  confere : List Cedula → Bool
  confere perfil =
    let social = socialBorda perfil
    in todos (λ a → todos (λ b →
         (a == b) ||
         nao (todos (λ ced → posicao ced a < posicao ced b) perfil) ||
         (posicao social a < posicao social b)) candidatos)
       candidatos

-- nenhum eleitor é ditador de Borda nos 216 perfis
semDitadorBorda : Bool
semDitadorBorda = todos confereEleitor (0 ∷ 1 ∷ 2 ∷ [])
  where
  confereEleitor : Nat → Bool
  confereEleitor i =
    algum (λ perfil →
      nao (mesmaCedula (socialBorda perfil)
                       (padrao [] (elementoEm i perfil))))
      perfis216

-- grupos de perfis que violam IIA em Borda: para cada par (a,b) e
-- cada padrão de preferências individuais a×b, os dois resultados
-- sociais aparecem? (contagem sobre 3 pares × 8 padrões)
padraoAB : List Cedula → Nat → Nat → Nat
padraoAB perfil a b = bits perfil 1
  where
  bits : List Cedula → Nat → Nat
  bits []         _ = 0
  bits (ced ∷ cs) peso =
    se (posicao ced a < posicao ced b) peso 0 + bits cs (2 * peso)

socialAntes : List Cedula → Nat → Nat → Bool
socialAntes perfil a b =
  posicao (socialBorda perfil) a < posicao (socialBorda perfil) b

iiaGrupoViola : Nat → Nat → Nat → Bool
iiaGrupoViola a b pad =
  algum (λ perfil → (padraoAB perfil a b == pad) &&
                    socialAntes perfil a b) perfis216 &&
  algum (λ perfil → (padraoAB perfil a b == pad) &&
                    nao (socialAntes perfil a b)) perfis216

iiaGruposBorda : Nat
iiaGruposBorda =
  conta (iiaGrupoViola 0 1) (intervalo 8) +
  conta (iiaGrupoViola 0 2) (intervalo 8) +
  conta (iiaGrupoViola 1 2) (intervalo 8)

-- ciclos de Condorcet entre os 216 perfis
ciclos216 : Nat
ciclos216 = conta (λ perfil → ciclo (pondera perfil)) perfis216

-- pico único: o candidato do meio (B) nunca é o último da cédula
picoUnicoCedula : Cedula → Bool
picoUnicoCedula ced = nao (posicao ced 1 == 2)

perfisPicoUnico : Nat
perfisPicoUnico =
  conta (λ perfil → todos picoUnicoCedula perfil) perfis216

ciclosPicoUnico : Nat
ciclosPicoUnico =
  conta (λ perfil → todos picoUnicoCedula perfil &&
                    ciclo (pondera perfil)) perfis216

-- reversão de Borda: inverter todas as cédulas inverte o placar
reversaoBorda : Bool
reversaoBorda = todos confere perfis216
  where
  confere : List Cedula → Bool
  confere perfil =
    let invertido = pondera (mapa reverte perfil)
        direto    = pondera perfil
    in todos (λ c → borda invertido c + borda direto c == 6)
             candidatos

------------------------------------------------------------------------
-- Teorema de May no caso finito: 2 candidatos, 3 eleitores
-- (voto true = candidato 1; a regra é a maioria simples)
------------------------------------------------------------------------

maioriaMay : List Bool → Bool
maioriaMay votos = 2 ≤ᵇ conta (λ v → v) votos

votosMay : List (List Bool)
votosMay =
  concatena (mapa (λ a →
    concatena (mapa (λ b →
      mapa (λ c → a ∷ b ∷ c ∷ [])
        (false ∷ true ∷ [])) (false ∷ true ∷ [])))
    (false ∷ true ∷ []))

-- anonimato: permutar os eleitores não muda o resultado
mayAnonimato : Bool
mayAnonimato = todos confere votosMay
  where
  permuta : List Nat → List Bool → List Bool
  permuta indices votos =
    mapa (λ i → padrao false (elementoEm i votos)) indices
  permutacoes : List (List Nat)
  permutacoes =
    (0 ∷ 1 ∷ 2 ∷ []) ∷ (0 ∷ 2 ∷ 1 ∷ []) ∷
    (1 ∷ 0 ∷ 2 ∷ []) ∷ (1 ∷ 2 ∷ 0 ∷ []) ∷
    (2 ∷ 0 ∷ 1 ∷ []) ∷ (2 ∷ 1 ∷ 0 ∷ []) ∷ []
  confere : List Bool → Bool
  confere votos =
    todos (λ p → maioriaMay (permuta p votos) ==ᵇ maioriaMay votos)
          permutacoes
    where
    _==ᵇ_ : Bool → Bool → Bool
    true  ==ᵇ true  = true
    false ==ᵇ false = true
    _     ==ᵇ _     = false

-- neutralidade: trocar os candidatos troca o resultado
mayNeutralidade : Bool
mayNeutralidade =
  todos (λ votos → maioriaMay (mapa nao votos) ==ᵇ nao (maioriaMay votos))
        votosMay
  where
  _==ᵇ_ : Bool → Bool → Bool
  true  ==ᵇ true  = true
  false ==ᵇ false = true
  _     ==ᵇ _     = false

-- resposta positiva: um voto a mais para o vencedor não o derruba
mayRespostaPositiva : Bool
mayRespostaPositiva =
  todos (λ p → todos (λ q →
    nao (todos (λ par → nao (primeiro par) || segundo par)
               (zipBool p q)) ||
    nao (maioriaMay p) || maioriaMay q) votosMay) votosMay
  where
  zipBool : List Bool → List Bool → List (Par Bool Bool)
  zipBool []         _          = []
  zipBool _          []         = []
  zipBool (x ∷ xs)   (y ∷ ys)   = (x , y) ∷ zipBool xs ys

mayCompleto : Bool
mayCompleto = mayAnonimato && mayNeutralidade && mayRespostaPositiva

------------------------------------------------------------------------
-- Poder de voto: Banzhaf e Shapley–Shubik em jogos ponderados
-- jogo = [quota; pesos], ex.: [51; 40, 30, 20, 10]
------------------------------------------------------------------------

subconjuntos : List Nat → List (List Nat)
subconjuntos []       = [] ∷ []
subconjuntos (x ∷ xs) =
  let resto = subconjuntos xs
  in resto ++ˡ mapa (λ s → x ∷ s) resto
  where
  infixr 5 _++ˡ_
  _++ˡ_ : List (List Nat) → List (List Nat) → List (List Nat)
  []       ++ˡ ys = ys
  (s ∷ ss) ++ˡ ys = s ∷ (ss ++ˡ ys)

pesoDe : List Nat → Nat → Nat
pesoDe pesos i = padrao 0 (elementoEm i pesos)

pesoSoma : List Nat → List Nat → Nat
pesoSoma pesos indices = somaLista (mapa (pesoDe pesos) indices)

-- coalizões em que o jogador i é decisivo (swing)
decisivas : Nat → List Nat → Nat → List (List Nat)
decisivas quota pesos i =
  filtra decisiva (subconjuntos outros)
  where
  outros : List Nat
  outros = filtra (λ j → nao (j == i)) (intervalo (comprimento pesos))
  decisiva : List Nat → Bool
  decisiva s =
    let soma = pesoSoma pesos s
    in (soma < quota) && (quota ≤ᵇ soma + pesoDe pesos i)

balancos : Nat → List Nat → Nat → Nat
balancos quota pesos i = comprimento (decisivas quota pesos i)

totalBalancos : Nat → List Nat → Nat
totalBalancos quota pesos =
  somaLista (mapa (balancos quota pesos)
                  (intervalo (comprimento pesos)))

-- numerador de Shapley–Shubik sobre n! :
-- soma, nas coalizões decisivas S, de |S|! · (n − |S| − 1)!
shapleyNumerador : Nat → List Nat → Nat → Nat
shapleyNumerador quota pesos i =
  somaLista (mapa termo (decisivas quota pesos i))
  where
  n : Nat
  n = comprimento pesos
  termo : List Nat → Nat
  termo s = fatorial (comprimento s) *
            fatorial (n - comprimento s - 1)

shapleyDenominador : List Nat → Nat
shapleyDenominador pesos = fatorial (comprimento pesos)

-- jogos de exemplo
jogoClassico : Par Nat (List Nat)
jogoClassico = 51 , 40 ∷ 30 ∷ 20 ∷ 10 ∷ []

jogoDiferente : Par Nat (List Nat)
jogoDiferente = 3 , 2 ∷ 1 ∷ 1 ∷ []

jogoFantoche : Par Nat (List Nat)
jogoFantoche = 10 , 6 ∷ 4 ∷ 1 ∷ []

------------------------------------------------------------------------
-- Provas (conferidas pelo verificador de tipos a cada compilação)
------------------------------------------------------------------------

-- o paradoxo tem ciclo e não tem vencedor de Condorcet
teorema-ciclo-condorcet : ciclo paradoxo ≡ true
teorema-ciclo-condorcet = refl

teorema-sem-condorcet : condorcet paradoxo ≡ nothing
teorema-sem-condorcet = refl

-- B é o vencedor de Condorcet do perfil clássico;
-- C é o do centro espremido (e mesmo assim o IRV o elimina)
teorema-condorcet-classico : condorcet classico ≡ just 1
teorema-condorcet-classico = refl

teorema-condorcet-centro : condorcet centro ≡ just 2
teorema-condorcet-centro = refl

teorema-irv-elimina-condorcet : vencedorIRV centro ≡ 0
teorema-irv-elimina-condorcet = refl

-- pico único: 64 perfis, nenhum com ciclo (transitividade)
teorema-pico-unico-perfis : perfisPicoUnico ≡ 64
teorema-pico-unico-perfis = refl

teorema-pico-unico-sem-ciclo : ciclosPicoUnico ≡ 0
teorema-pico-unico-sem-ciclo = refl

-- 12 dos 216 perfis têm ciclo de Condorcet
teorema-ciclos-216 : ciclos216 ≡ 12
teorema-ciclos-216 = refl

-- May no caso finito: anonimato, neutralidade e resposta positiva
teorema-may : mayCompleto ≡ true
teorema-may = refl

-- Arrow, lado positivo e negativo, para Borda nos 216 perfis:
-- Pareto vale, ditador não existe, mas IIA falha em 9 grupos
teorema-pareto-borda : paretoBorda ≡ true
teorema-pareto-borda = refl

teorema-sem-ditador : semDitadorBorda ≡ true
teorema-sem-ditador = refl

teorema-iia-borda : iiaGruposBorda ≡ 9
teorema-iia-borda = refl

-- reversão de Borda nos 216 perfis
teorema-reversao-borda : reversaoBorda ≡ true
teorema-reversao-borda = refl

-- o eleitor mediano (posição 4) vence qualquer outra posição
teorema-mediana : medianaVenceTodas ≡ true
teorema-mediana = refl

-- soma da pluralidade = total de eleitores (prova por indução,
-- para qualquer perfil cujas cédulas comecem com A, B ou C)
cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong _ refl = refl

transEq : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
transEq refl refl = refl

mais-zero : ∀ n → n + 0 ≡ n
mais-zero zero    = refl
mais-zero (suc n) = cong suc (mais-zero n)

mais-suc : ∀ m n → m + suc n ≡ suc (m + n)
mais-suc zero    _ = refl
mais-suc (suc m) n = cong suc (mais-suc m n)

symEq : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
symEq refl = refl

mais-com : ∀ m n → m + n ≡ n + m
mais-com zero    n = symEq (mais-zero n)
mais-com (suc m) n =
  transEq (cong suc (mais-com m n)) (symEq (mais-suc n m))

vezes-um : ∀ n → n * 1 ≡ n
vezes-um zero    = refl
vezes-um (suc n) = cong suc (vezes-um n)

vezes-zero : ∀ n → n * 0 ≡ 0
vezes-zero zero    = refl
vezes-zero (suc n) = vezes-zero n

mais-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
mais-assoc zero    _ _ = refl
mais-assoc (suc a) b c = cong suc (mais-assoc a b c)

primeiroValido : Perfil → Bool
primeiroValido []                  = true
primeiroValido ((_ , ced) ∷ resto) =
  (primeiroDaCedula ced < 3) && primeiroValido resto

-- lema aritmético: somar n a um dos três placares soma n ao total
somaTres : ∀ n a b c → (n + a) + b + c ≡ n + (a + b + c)
somaTres n a b c =
  transEq (cong (λ x → x + c) (mais-assoc n a b))
    (mais-assoc n (a + b) c)

somaTresMeio : ∀ n a b c → a + (n + b) + c ≡ n + (a + b + c)
somaTresMeio n a b c =
  transEq (cong (λ x → x + c)
             (transEq (symEq (mais-assoc a n b))
               (cong (λ x → x + b) (mais-com a n))))
    (transEq (mais-assoc (n + a) b c)
      (transEq (mais-assoc n a (b + c))
        (cong (λ x → n + x) (symEq (mais-assoc a b c)))))

somaTresFim : ∀ n a b c → a + b + (n + c) ≡ n + (a + b + c)
somaTresFim n a b c =
  transEq (mais-assoc a b (n + c))
    (transEq (cong (λ x → a + x)
               (transEq (symEq (mais-assoc b n c))
                 (cong (λ x → x + c) (mais-com b n))))
      (transEq (symEq (mais-assoc a (n + b) c))
        (transEq (cong (λ x → x + c)
                   (transEq (symEq (mais-assoc a n b))
                     (cong (λ x → x + b) (mais-com a n))))
          (transEq (mais-assoc (n + a) b c)
            (transEq (mais-assoc n a (b + c))
              (cong (λ x → n + x) (symEq (mais-assoc a b c))))))))

teorema-total-pluralidade :
  ∀ (perfil : Perfil) → primeiroValido perfil ≡ true →
  pluralidade perfil 0 + pluralidade perfil 1 +
  pluralidade perfil 2 ≡ totalEleitores perfil
teorema-total-pluralidade [] _ = refl
teorema-total-pluralidade ((n , []) ∷ _) ()
teorema-total-pluralidade ((n , zero ∷ _) ∷ resto) valido =
  transEq (somaTres n (pluralidade resto 0) (pluralidade resto 1) (pluralidade resto 2))
    (cong (λ x → n + x)
      (teorema-total-pluralidade resto (caudaValida {resto} valido)))
  where
  caudaValida : ∀ {r : Perfil} →
    ((0 < 3) && primeiroValido r) ≡ true → primeiroValido r ≡ true
  caudaValida h = h
teorema-total-pluralidade ((n , suc zero ∷ _) ∷ resto) valido =
  transEq (somaTresMeio n (pluralidade resto 0) (pluralidade resto 1) (pluralidade resto 2))
    (cong (λ x → n + x)
      (teorema-total-pluralidade resto (caudaValida {resto} valido)))
  where
  caudaValida : ∀ {r : Perfil} →
    ((1 < 3) && primeiroValido r) ≡ true → primeiroValido r ≡ true
  caudaValida h = h
teorema-total-pluralidade ((n , suc (suc zero) ∷ _) ∷ resto) valido =
  transEq (somaTresFim n (pluralidade resto 0) (pluralidade resto 1) (pluralidade resto 2))
    (cong (λ x → n + x)
      (teorema-total-pluralidade resto (caudaValida {resto} valido)))
  where
  caudaValida : ∀ {r : Perfil} →
    ((2 < 3) && primeiroValido r) ≡ true → primeiroValido r ≡ true
  caudaValida h = h
teorema-total-pluralidade ((n , suc (suc (suc _)) ∷ _) ∷ _) ()

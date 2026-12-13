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

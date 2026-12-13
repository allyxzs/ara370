-- Main.agda — CLI, demo, gráfico, página e API do ARA 370.
-- Linguagem principal: Agda.
--
-- Toda a matemática mora em EscolhaSocial.agda; aqui só formatamos
-- texto, SVG, HTML e JSON a partir dos valores calculados lá.
-- A saída é escrita em UTF-8 direto nos bytes, para a demo ser
-- idêntica mesmo com o ambiente vazio (env -i).

module Main where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Maybe
open import Agda.Builtin.String
open import Agda.Builtin.Unit
open import Agda.Builtin.IO

open import EscolhaSocial

------------------------------------------------------------------------
-- IO mínimo via backend GHC (sem stdlib)
------------------------------------------------------------------------

postulate
  escreve     : String → IO ⊤
  escreveErro : String → IO ⊤
  argumentos  : IO (List String)
  sairCom     : Nat → IO ⊤
  liga        : ∀ {A B : Set} → IO A → (A → IO B) → IO B

{-# FOREIGN GHC import qualified Data.Text as T #-}
{-# FOREIGN GHC import qualified Data.Text.Encoding as TE #-}
{-# FOREIGN GHC import qualified Data.ByteString as BS #-}
{-# FOREIGN GHC import qualified System.Environment as Env #-}
{-# FOREIGN GHC import qualified System.Exit as Exit #-}
{-# FOREIGN GHC import System.IO (stderr) #-}

{-# COMPILE GHC escreve = \t -> BS.putStr (TE.encodeUtf8 t) #-}
{-# COMPILE GHC escreveErro = \t -> BS.hPutStr stderr (TE.encodeUtf8 t) #-}
{-# COMPILE GHC argumentos = fmap (map T.pack) Env.getArgs #-}
{-# COMPILE GHC sairCom = \n -> Exit.exitWith
      (if n == 0 then Exit.ExitSuccess
                 else Exit.ExitFailure (fromInteger n)) #-}
{-# COMPILE GHC liga = \_ _ x f -> x >>= f #-}

infixl 1 _>>=_
_>>=_ : ∀ {A B : Set} → IO A → (A → IO B) → IO B
_>>=_ = liga

igualStr : String → String → Bool
igualStr = primStringEquality

------------------------------------------------------------------------
-- Formatação
------------------------------------------------------------------------

linhas : List String → String
linhas ls = juntar "\n" ls ++ "\n"

placarTexto : (Nat → Nat) → String
placarTexto f =
  juntar ", " (mapa (λ c → nome c ++ "=" ++ mostraNat (f c))
                    candidatos)

perfilTexto : Perfil → List String
perfilTexto perfil =
  mapa (λ par → "  " ++ mostraNat (primeiro par) ++ "× " ++
                cedulaTexto (segundo par)) perfil

confronto : Perfil → Nat → Nat → String
confronto perfil a b =
  nome a ++ " x " ++ nome b ++ ": " ++
  mostraNat (preferem perfil a b) ++ " a " ++
  mostraNat (preferem perfil b a)

vencedorTexto : Maybe Nat → String
vencedorTexto nothing  = "nenhum"
vencedorTexto (just c) = nome c

simNao : Bool → String
simNao true  = "sim"
simNao false = "não"

------------------------------------------------------------------------
-- Textos dos comandos
------------------------------------------------------------------------

textoCondorcet : String
textoCondorcet = linhas (
  "Paradoxo de Condorcet (3 eleitores)" ∷
  "" ∷
  perfilTexto paradoxo ++ˡ
  "" ∷
  "Confrontos diretos:" ∷
  ("  " ++ confronto paradoxo 0 1) ∷
  ("  " ++ confronto paradoxo 1 2) ∷
  ("  " ++ confronto paradoxo 2 0) ∷
  "" ∷
  "A vence B, B vence C e C vence A: a maioria gira em ciclo." ∷
  ("Vencedor de Condorcet: " ++ vencedorTexto (condorcet paradoxo)) ∷
  ("Pluralidade: " ++ placarTexto (pluralidade paradoxo) ++
   " (empate)") ∷
  ("Borda: " ++ placarTexto (borda paradoxo) ++ " (empate)") ∷
  ("Ciclos entre os 216 perfis de 3 eleitores: " ++
   mostraNat ciclos216 ++ " (" ++ percentual ciclos216 216 ++ ")") ∷
  [])
  where
  infixr 5 _++ˡ_
  _++ˡ_ : List String → List String → List String
  []       ++ˡ ys = ys
  (x ∷ xs) ++ˡ ys = x ∷ (xs ++ˡ ys)

metodosPerfil : String → Perfil → List String
metodosPerfil titulo perfil =
  titulo ∷
  perfilTexto perfil ++ˡ
  ("  pluralidade: " ++ placarTexto (pluralidade perfil) ++
   "  → vence " ++ nome (vencedorPlacar (pluralidade perfil))) ∷
  ("  Borda:       " ++ placarTexto (borda perfil) ++
   "  → vence " ++ nome (vencedorPlacar (borda perfil))) ∷
  ("  aprovação:   " ++ placarTexto (aprovacao 2 perfil) ++
   "  → vence " ++ nome (vencedorPlacar (aprovacao 2 perfil)) ++
   "  (aprova os 2 primeiros)") ∷
  ("  IRV:         → vence " ++ nome (vencedorIRV perfil)) ∷
  ("  Condorcet:   " ++ vencedorTexto (condorcet perfil)) ∷
  []
  where
  infixr 5 _++ˡ_
  _++ˡ_ : List String → List String → List String
  []       ++ˡ ys = ys
  (x ∷ xs) ++ˡ ys = x ∷ (xs ++ˡ ys)

textoMetodos : String
textoMetodos = linhas (
  "Quatro métodos, três respostas (perfil clássico, 9 eleitores)" ∷
  "" ∷
  metodosPerfil "Cédulas:" classico ++ˡ
  "" ∷
  ("Confrontos: " ++ confronto classico 1 0 ++ "; " ++
   confronto classico 1 2 ++ "; " ++ confronto classico 2 0 ++ ".") ∷
  "B vence todos os confrontos diretos, mas a pluralidade elege A:" ∷
  "quem só conta o primeiro lugar não enxerga o consenso em B." ∷
  [])
  where
  infixr 5 _++ˡ_
  _++ˡ_ : List String → List String → List String
  []       ++ˡ ys = ys
  (x ∷ xs) ++ˡ ys = x ∷ (xs ++ˡ ys)

zipTexto : List Nat → List Nat → List String
zipTexto []         _          = []
zipTexto _          []         = []
zipTexto (c ∷ cs)   (n ∷ ns)   =
  (nome c ++ "=" ++ mostraNat n) ∷ zipTexto cs ns

rodadaTexto : Nat → Rodada → String
rodadaTexto numero rodada =
  "  rodada " ++ mostraNat numero ++ ": " ++
  juntar ", " (zipTexto (primeiro rodada)
                        (primeiro (segundo rodada))) ++
  destino (segundo (segundo rodada))
  where
  destino : Maybe Nat → String
  destino nothing  = "  → maioria alcançada"
  destino (just c) = "  → " ++ nome c ++ " eliminado, votos transferidos"

rodadasTexto : Perfil → List String
rodadasTexto perfil = vai 1 (rodadasIRV perfil)
  where
  vai : Nat → List Rodada → List String
  vai _ []            = []
  vai n (r ∷ resto)   = rodadaTexto n r ∷ vai (suc n) resto

textoIRV : String
textoIRV = linhas (
  "Voto instantâneo (IRV) e o centro espremido (8 eleitores)" ∷
  "" ∷
  perfilTexto centro ++ˡ
  "" ∷
  rodadasTexto centro ++ˡ
  "" ∷
  ("Confrontos: " ++ confronto centro 2 0 ++ "; " ++
   confronto centro 2 1 ++ "; " ++ confronto centro 0 1 ++ ".") ∷
  "C vence A e C vence B: C é o vencedor de Condorcet." ∷
  "Mas C tem poucos primeiros lugares e sai na rodada 1." ∷
  ("Borda elegeria C (" ++ placarTexto (borda centro) ++
   "); o IRV elege " ++ nome (vencedorIRV centro) ++ ".") ∷
  [])
  where
  infixr 5 _++ˡ_
  _++ˡ_ : List String → List String → List String
  []       ++ˡ ys = ys
  (x ∷ xs) ++ˡ ys = x ∷ (xs ++ˡ ys)

textoMediana : String
textoMediana = linhas (
  "Eleitor mediano: posições 1, 2, 4, 7, 9 numa linha" ∷
  "" ∷
  ("Posição do eleitor do meio: " ++
   mostraNat (mediana posicoesEleitores)) ∷
  ("  4 x 1: " ++ mostraNat (preferemPosicao posicoesEleitores 4 1) ++
   " a " ++ mostraNat (preferemPosicao posicoesEleitores 1 4)) ∷
  ("  4 x 2: " ++ mostraNat (preferemPosicao posicoesEleitores 4 2) ++
   " a " ++ mostraNat (preferemPosicao posicoesEleitores 2 4)) ∷
  ("  4 x 7: " ++ mostraNat (preferemPosicao posicoesEleitores 4 7) ++
   " a " ++ mostraNat (preferemPosicao posicoesEleitores 7 4)) ∷
  ("  4 x 9: " ++ mostraNat (preferemPosicao posicoesEleitores 4 9) ++
   " a " ++ mostraNat (preferemPosicao posicoesEleitores 9 4)) ∷
  "" ∷
  "Com preferências de pico único, a mediana vence qualquer" ∷
  "outra posição no confronto direto — e não há ciclo." ∷
  ("Perfis de pico único (3 eleitores): " ++
   mostraNat perfisPicoUnico ++ " de 216, com " ++
   mostraNat ciclosPicoUnico ++ " ciclos.") ∷
  [])

textoMay : String
textoMay = linhas (
  "Teorema de May, caso finito: 2 candidatos, 3 eleitores" ∷
  "" ∷
  "A maioria simples é a única regra que junta as três condições:" ∷
  ("  anonimato (permutar eleitores não muda): " ++
   simNao mayAnonimato) ∷
  ("  neutralidade (trocar candidatos troca o resultado): " ++
   simNao mayNeutralidade) ∷
  ("  resposta positiva (voto a mais não derruba o vencedor): " ++
   simNao mayRespostaPositiva) ∷
  ("Verificado nos " ++ mostraNat (comprimento votosMay) ++
   " perfis possíveis — e provado em Agda (teorema-may).") ∷
  "Com 2 candidatos há regra perfeita; com 3, Arrow diz que não." ∷
  [])

textoArrow : String
textoArrow = linhas (
  "Arrow nos 216 perfis (3 candidatos, 3 eleitores), regra de Borda" ∷
  "" ∷
  ("  Pareto/unanimidade: " ++ simNao paretoBorda) ∷
  ("  sem ditador: " ++ simNao semDitadorBorda) ∷
  ("  independência das alternativas irrelevantes (IIA): falha em " ++
   mostraNat iiaGruposBorda ++ " grupos de perfis") ∷
  "" ∷
  "Exemplo da falha do IIA (4 eleitores):" ∷
  perfilTexto iia1 ++ˡ
  ("  Borda: " ++ placarTexto (borda iia1) ++ "  → B à frente de A") ∷
  perfilTexto iia2 ++ˡ
  ("  Borda: " ++ placarTexto (borda iia2) ++ "  → A à frente de B") ∷
  "Ninguém mudou de ideia sobre A contra B; só C se mexeu na" ∷
  "cédula — e a ordem social de A e B trocou. É o preço de Borda." ∷
  [])
  where
  infixr 5 _++ˡ_
  _++ˡ_ : List String → List String → List String
  []       ++ˡ ys = ys
  (x ∷ xs) ++ˡ ys = x ∷ (xs ++ˡ ys)

jogadorTexto : Nat → List Nat → Nat → String
jogadorTexto quota pesos i =
  "  P" ++ mostraNat (suc i) ++ " (peso " ++
  mostraNat (pesoDe pesos i) ++ "): decisivo " ++
  mostraNat (balancos quota pesos i) ++ "× · Banzhaf " ++
  fracao (balancos quota pesos i) (totalBalancos quota pesos) ++
  " (" ++ percentual (balancos quota pesos i)
                      (totalBalancos quota pesos) ++
  ") · Shapley-Shubik " ++
  fracao (shapleyNumerador quota pesos i) (shapleyDenominador pesos) ++
  " (" ++ percentual (shapleyNumerador quota pesos i)
                      (shapleyDenominador pesos) ++ ")"

jogoTexto : String → Par Nat (List Nat) → List String
jogoTexto rotulo jogo =
  ("[" ++ mostraNat (primeiro jogo) ++ "; " ++
   juntar ", " (mapa mostraNat (segundo jogo)) ++ "] " ++ rotulo) ∷
  mapa (jogadorTexto (primeiro jogo) (segundo jogo))
       (intervalo (comprimento (segundo jogo))) ++ˡ
  []
  where
  infixr 5 _++ˡ_
  _++ˡ_ : List String → List String → List String
  []       ++ˡ ys = ys

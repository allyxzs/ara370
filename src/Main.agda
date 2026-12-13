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
  (x ∷ xs) ++ˡ ys = x ∷ (xs ++ˡ ys)

textoPoder : String
textoPoder = linhas (
  "Poder de voto: quem é decisivo, não quem tem mais peso" ∷
  "" ∷
  jogoTexto "— peso dobrado não é poder dobrado" jogoClassico ++ˡ
  "" ∷
  jogoTexto "— Banzhaf e Shapley-Shubik discordam" jogoDiferente ++ˡ
  "" ∷
  jogoTexto "— P3 é um fantoche: peso 1, poder 0" jogoFantoche ++ˡ
  [])
  where
  infixr 5 _++ˡ_
  _++ˡ_ : List String → List String → List String
  []       ++ˡ ys = ys
  (x ∷ xs) ++ˡ ys = x ∷ (xs ++ˡ ys)

textoProvas : String
textoProvas = linhas (
  "Provas conferidas pelo verificador de tipos do Agda" ∷
  "" ∷
  "  teorema-ciclo-condorcet     o paradoxo gira em ciclo" ∷
  "  teorema-sem-condorcet       e não tem vencedor de Condorcet" ∷
  "  teorema-condorcet-classico  B vence todos no perfil clássico" ∷
  "  teorema-irv-elimina-condorcet  o IRV elimina C, o Condorcet" ∷
  "  teorema-pico-unico-sem-ciclo   pico único: 64 perfis, 0 ciclos" ∷
  "  teorema-ciclos-216          12 dos 216 perfis têm ciclo" ∷
  "  teorema-may                 May: anonimato, neutralidade," ∷
  "                              resposta positiva (8 perfis)" ∷
  "  teorema-pareto-borda        Borda respeita Pareto (216 perfis)" ∷
  "  teorema-sem-ditador         Borda não tem ditador" ∷
  "  teorema-iia-borda           mas viola IIA em 9 grupos" ∷
  "  teorema-reversao-borda      inverter as cédulas inverte Borda" ∷
  "  teorema-mediana             a mediana vence qualquer posição" ∷
  "  teorema-total-pluralidade   soma da pluralidade = eleitores" ∷
  "                              (indução, perfil qualquer)" ∷
  "" ∷
  "Se alguma prova quebrasse, o programa nem compilaria." ∷
  [])

textoDemo : String
textoDemo = linhas (
  "ARA 370 — Teoria da escolha social e votação em Agda" ∷
  "Nenhum sistema agrada a todos" ∷
  "" ∷
  "[1] Paradoxo de Condorcet:  A>B>C, B>C>A, C>A>B" ∷
  ("    " ++ confronto paradoxo 0 1 ++ " · " ++
   confronto paradoxo 1 2 ++ " · " ++ confronto paradoxo 2 0) ∷
  "    a maioria gira em ciclo; não há vencedor de Condorcet" ∷
  "" ∷
  "[2] Perfil clássico (9 eleitores): 4× A>B>C, 3× B>C>A, 2× C>B>A" ∷
  ("    pluralidade " ++ placarTexto (pluralidade classico) ++
   " → A · Borda " ++ placarTexto (borda classico) ++ " → B") ∷
  ("    aprovação " ++ placarTexto (aprovacao 2 classico) ++
   " → B · IRV → B · Condorcet: B") ∷
  "" ∷
  "[3] Centro espremido (8 eleitores): o IRV elimina C," ∷
  "    o vencedor de Condorcet, já na primeira rodada" ∷
  ("    rodada 1: " ++
   juntar ", " (zipTexto candidatos
                         (placar (contagemIRV centro candidatos))) ++
   " → C fora; rodada 2: A=5, B=3 → A") ∷
  "" ∷
  "[4] Eleitor mediano (posições 1, 2, 4, 7, 9): a posição 4" ∷
  "    vence 1, 2, 7 e 9 por 3 a 2 — pico único não tem ciclo" ∷
  ("    (" ++ mostraNat perfisPicoUnico ++ " perfis de pico único, " ++
   mostraNat ciclosPicoUnico ++ " ciclos; no geral, " ++
   mostraNat ciclos216 ++ " de 216 perfis ciclam)") ∷
  "" ∷
  "[5] May (2 candidatos): a maioria é anônima, neutra e" ∷
  "    responde positivamente — verificado nos 8 perfis" ∷
  "[6] Arrow (3 candidatos): Borda respeita Pareto e não tem" ∷
  ("    ditador, mas viola IIA em " ++ mostraNat iiaGruposBorda ++
   " grupos de perfis") ∷
  "" ∷
  "[7] Poder de voto [51; 40, 30, 20, 10]:" ∷
  ("    Banzhaf = Shapley-Shubik = " ++
   juntar ", " (mapa (λ i → fracao (balancos 51 (segundo jogoClassico) i)
                                   (totalBalancos 51
                                                  (segundo jogoClassico)))
                     (intervalo 4))) ∷
  "    peso 40 não vale o dobro do peso 20: vale 5/12 contra 1/4" ∷
  "" ∷
  "Tudo isso é calculado — e em parte provado — em Agda." ∷
  [])

textoAjuda : String
textoAjuda = linhas (
  "ARA 370 — Teoria da escolha social e votação em Agda" ∷
  "Uso: ara370 <comando>" ∷
  "" ∷
  "  demo        resumo de tudo (determinístico)" ∷
  "  condorcet   o paradoxo e o ciclo da maioria" ∷
  "  metodos     pluralidade, Borda, aprovação e IRV comparados" ∷
  "  irv         voto instantâneo e o centro espremido" ∷
  "  mediana     eleitor mediano e pico único" ∷
  "  may         teorema de May no caso finito" ∷
  "  arrow       Arrow verificado nos 216 perfis" ∷
  "  poder       Banzhaf e Shapley-Shubik" ∷
  "  provas      teoremas provados em Agda" ∷
  "  grafico     SVG da apuração (stdout)" ∷
  "  pagina      HTML da cédula (stdout)" ∷
  "  api <nome> [parâmetro]   JSON: resumo, condorcet," ∷
  "              metodos [classico|paradoxo|centro]," ∷
  "              poder [classico|diferente|fantoche], arrow, may" ∷
  "  --version   ARA 370 1.0.0" ∷
  [])

------------------------------------------------------------------------
-- Gráfico SVG: folha de apuração pautada, gerada pelo núcleo
------------------------------------------------------------------------

pauta : List String
pauta = mapa linhaPauta (intervalo 16)
  where
  linhaPauta : Nat → String
  linhaPauta i =
    "<line x1=\"0\" y1=\"" ++ mostraNat (28 + i * 28) ++
    "\" x2=\"820\" y2=\"" ++ mostraNat (28 + i * 28) ++
    "\" stroke=\"#ddd2b2\" stroke-width=\"1\"/>"

barra : Nat → Nat → String → Nat → String
barra y valor cor rotuloY =
  "<rect x=\"150\" y=\"" ++ mostraNat y ++ "\" width=\"" ++
  mostraNat (valor * 36) ++ "\" height=\"20\" fill=\"" ++ cor ++ "\"/>" ++
  "<text x=\"" ++ mostraNat (158 + valor * 36) ++ "\" y=\"" ++
  mostraNat rotuloY ++
  "\" font-family=\"Courier New, monospace\" font-size=\"16\" " ++
  "fill=\"#26324a\">" ++ mostraNat valor ++ "</text>"

linhaCandidato : Nat → String
linhaCandidato c =
  let y = 118 + c * 92
  in "<text x=\"96\" y=\"" ++ mostraNat (y + 34) ++
     "\" font-family=\"Georgia, serif\" font-size=\"34\" " ++
     "fill=\"#26324a\">" ++ nome c ++ "</text>" ++
     barra y (pluralidade classico c) "#2456a6" (y + 16) ++
     barra (y + 26) (borda classico c) "#b03a2e" (y + 42)

textoGrafico : String
textoGrafico = linhas (
  "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"820\" height=\"460\" viewBox=\"0 0 820 460\">" ∷
  "<rect x=\"0\" y=\"0\" width=\"820\" height=\"460\" fill=\"#f7f2df\"/>" ∷
  pauta ++ˡ
  "<line x1=\"64\" y1=\"0\" x2=\"64\" y2=\"460\" stroke=\"#c98a8a\" stroke-width=\"1\"/>" ∷
  "<text x=\"84\" y=\"52\" font-family=\"Georgia, serif\" font-size=\"25\" fill=\"#26324a\">Folha de apuração — perfil clássico (9 eleitores)</text>" ∷
  "<text x=\"84\" y=\"80\" font-family=\"Georgia, serif\" font-size=\"16\" fill=\"#5a6478\">pluralidade em tinta azul · Borda em lápis vermelho</text>" ∷
  "<line x1=\"150\" y1=\"104\" x2=\"150\" y2=\"392\" stroke=\"#26324a\" stroke-width=\"2\"/>" ∷
  mapa linhaCandidato candidatos ++ˡ
  "<text x=\"84\" y=\"428\" font-family=\"Georgia, serif\" font-size=\"15\" fill=\"#5a6478\">A vence na pluralidade (4); B, o vencedor de Condorcet, vence em Borda (12).</text>" ∷
  "<g transform=\"translate(618 348) rotate(-9)\">" ∷
  "<rect x=\"0\" y=\"0\" width=\"172\" height=\"58\" fill=\"none\" stroke=\"#2456a6\" stroke-width=\"4\"/>" ∷
  "<rect x=\"6\" y=\"6\" width=\"160\" height=\"46\" fill=\"none\" stroke=\"#2456a6\" stroke-width=\"1\"/>" ∷
  "<text x=\"86\" y=\"40\" text-anchor=\"middle\" font-family=\"Courier New, monospace\" font-size=\"30\" font-weight=\"bold\" letter-spacing=\"5\" fill=\"#2456a6\">VOTOU</text>" ∷
  "</g>" ∷
  "</svg>" ∷
  [])
  where
  infixr 5 _++ˡ_
  _++ˡ_ : List String → List String → List String
  []       ++ˡ ys = ys
  (x ∷ xs) ++ˡ ys = x ∷ (xs ++ˡ ys)

------------------------------------------------------------------------
-- Página HTML: a cédula de papel (gerada pelo núcleo)
------------------------------------------------------------------------

linhaTabela : String → (Nat → Nat) → String
linhaTabela rotulo f =
  "<tr><td>" ++ rotulo ++ "</td><td>" ++ mostraNat (f 0) ++
  "</td><td>" ++ mostraNat (f 1) ++ "</td><td>" ++ mostraNat (f 2) ++
  "</td><td><strong>" ++ nome (vencedorPlacar f) ++
  "</strong></td></tr>"

textoPagina : String
textoPagina = linhas (
  "<!DOCTYPE html>" ∷
  "<html lang=\"pt-BR\">" ∷
  "<head><meta charset=\"utf-8\">" ∷
  "<title>ARA 370 — cédula de votação</title>" ∷
  "<style>" ∷
  "body{background:#ddd6c2;font-family:Georgia,serif;color:#26324a;margin:0;padding:28px 12px}" ∷
  ".folha{background:#fbf8ee;max-width:760px;margin:0 auto;padding:34px 42px 40px;border:1px solid #a79c7d;position:relative}" ∷
  "h1{font-size:26px;letter-spacing:2px;margin:0 0 2px;text-transform:uppercase}" ∷
  ".sub{color:#5a6478;margin:0 0 18px}" ∷
  ".carimbo{position:absolute;top:26px;right:34px;border:4px double #2456a6;color:#2456a6;font-family:'Courier New',monospace;font-weight:bold;font-size:26px;letter-spacing:5px;padding:6px 14px;transform:rotate(-9deg)}" ∷
  "table{border-collapse:collapse;width:100%;margin:14px 0}" ∷
  "th,td{border:1px solid #b6ab8c;padding:7px 10px;text-align:left}" ∷
  "th{background:#efe8d2}" ∷
  ".cedula td{font-size:19px}" ∷
  ".caixa{display:inline-block;width:20px;height:20px;border:2px solid #26324a;margin-right:12px;vertical-align:-3px;text-align:center;line-height:20px;color:#2456a6;font-weight:bold}" ∷
  "code{font-family:'Courier New',monospace;background:#efe8d2;padding:1px 5px}" ∷
  "a{color:#2456a6}" ∷
  ".rodape{color:#5a6478;font-size:14px;border-top:1px solid #b6ab8c;padding-top:12px;margin-top:22px}" ∷
  "</style></head>" ∷
  "<body><div class=\"folha\">" ∷
  "<div class=\"carimbo\">VOTOU</div>" ∷
  "<h1>Cédula eleitoral</h1>" ∷
  "<p class=\"sub\">ARA 370 · teoria da escolha social e votação em Agda<br>" ∷
  "<em>Nenhum sistema agrada a todos.</em></p>" ∷
  "<p>Marque um <strong>X</strong> no candidato. (Depois a gente discute o método de apuração.)</p>" ∷
  "<table class=\"cedula\">" ∷
  "<tr><td><span class=\"caixa\"></span>A</td><td>4 eleitores a põem em primeiro</td></tr>" ∷
  "<tr><td><span class=\"caixa\">X</span>B</td><td>vence todos os confrontos diretos</td></tr>" ∷
  "<tr><td><span class=\"caixa\"></span>C</td><td>vence A no confronto, perde para B</td></tr>" ∷
  "</table>" ∷
  "<h2>Apuração do perfil clássico (9 eleitores)</h2>" ∷
  "<p>4× A &gt; B &gt; C · 3× B &gt; C &gt; A · 2× C &gt; B &gt; A</p>" ∷
  "<table><tr><th>método</th><th>A</th><th>B</th><th>C</th><th>vence</th></tr>" ∷
  linhaTabela "pluralidade" (pluralidade classico) ∷
  linhaTabela "Borda" (borda classico) ∷
  linhaTabela "aprovação (2 primeiros)" (aprovacao 2 classico) ∷
  "<tr><td>IRV (voto instantâneo)</td><td colspan=\"3\">C eliminado, votos vão para B</td><td><strong>B</strong></td></tr>" ∷
  "<tr><td>Condorcet</td><td colspan=\"3\">B vence A por 5 a 4 e C por 7 a 2</td><td><strong>B</strong></td></tr>" ∷
  "</table>" ∷
  "<p>Só a pluralidade elege A. Quem conta só o primeiro lugar não enxerga o consenso em B — e com outro perfil, o IRV eliminaria justamente o vencedor de Condorcet.</p>" ∷
  "<h2>Consultar a apuração (JSON)</h2>" ∷
  "<form method=\"get\" action=\"/api/metodos\">" ∷
  "<label>perfil <select name=\"perfil\">" ∷
  "<option value=\"classico\">clássico</option>" ∷
  "<option value=\"paradoxo\">paradoxo de Condorcet</option>" ∷
  "<option value=\"centro\">centro espremido</option>" ∷
  "</select></label> <button type=\"submit\">apurar</button></form>" ∷
  "<p><a href=\"/api/resumo\">/api/resumo</a> · <a href=\"/api/condorcet\">/api/condorcet</a> · <a href=\"/api/arrow\">/api/arrow</a> · <a href=\"/api/may\">/api/may</a> · <a href=\"/api/poder?jogo=classico\">/api/poder?jogo=classico</a></p>" ∷
  "<p class=\"rodape\">Núcleo em Agda, com provas conferidas pelo verificador de tipos. Projeto de allyxzs.</p>" ∷
  "</div></body></html>" ∷
  [])

------------------------------------------------------------------------
-- API JSON (gerada pelo núcleo; o servidor Python só despacha)
------------------------------------------------------------------------

jsonBool : Bool → String
jsonBool true  = "true"
jsonBool false = "false"

jsonLista : List Nat → String
jsonLista ns = "[" ++ juntar "," (mapa mostraNat ns) ++ "]"

jsonVencedor : Maybe Nat → String
jsonVencedor nothing  = "null"
jsonVencedor (just c) = "\"" ++ nome c ++ "\""

apiResumo : String
apiResumo =
  "{\"projeto\":\"ARA 370\",\"tema\":\"teoria da escolha social " ++
  "e votação\",\"linguagem\":\"Agda\",\"slogan\":\"Nenhum sistema " ++
  "agrada a todos\",\"porta\":3700,\"candidatos\":[\"A\",\"B\",\"C\"]}\n"

apiCondorcet : String
apiCondorcet =
  "{\"perfil\":\"paradoxo\",\"eleitores\":" ++
  mostraNat (totalEleitores paradoxo) ++
  ",\"confrontos\":{\"AxB\":" ++
  jsonLista (preferem paradoxo 0 1 ∷ preferem paradoxo 1 0 ∷ []) ++
  ",\"BxC\":" ++
  jsonLista (preferem paradoxo 1 2 ∷ preferem paradoxo 2 1 ∷ []) ++
  ",\"CxA\":" ++
  jsonLista (preferem paradoxo 2 0 ∷ preferem paradoxo 0 2 ∷ []) ++
  "},\"ciclo\":" ++ jsonBool (ciclo paradoxo) ++
  ",\"vencedorCondorcet\":" ++ jsonVencedor (condorcet paradoxo) ++
  ",\"pluralidade\":" ++ jsonLista (placar (pluralidade paradoxo)) ++
  ",\"borda\":" ++ jsonLista (placar (borda paradoxo)) ++ "}\n"

apiMetodos : String → Perfil → String
apiMetodos rotulo perfil =
  "{\"perfil\":\"" ++ rotulo ++ "\",\"eleitores\":" ++
  mostraNat (totalEleitores perfil) ++
  ",\"pluralidade\":{\"placar\":" ++
  jsonLista (placar (pluralidade perfil)) ++ ",\"vencedor\":\"" ++
  nome (vencedorPlacar (pluralidade perfil)) ++ "\"}" ++
  ",\"borda\":{\"placar\":" ++ jsonLista (placar (borda perfil)) ++
  ",\"vencedor\":\"" ++ nome (vencedorPlacar (borda perfil)) ++ "\"}" ++
  ",\"aprovacao\":{\"placar\":" ++
  jsonLista (placar (aprovacao 2 perfil)) ++ ",\"vencedor\":\"" ++
  nome (vencedorPlacar (aprovacao 2 perfil)) ++ "\"}" ++
  ",\"irv\":{\"vencedor\":\"" ++ nome (vencedorIRV perfil) ++ "\"}" ++
  ",\"condorcet\":" ++ jsonVencedor (condorcet perfil) ++
  ",\"ciclo\":" ++ jsonBool (ciclo perfil) ++ "}\n"

apiPoder : String → Par Nat (List Nat) → String
apiPoder rotulo jogo =
  let quota = primeiro jogo
      pesos = segundo jogo
      indices = intervalo (comprimento pesos)
  in "{\"jogo\":\"" ++ rotulo ++ "\",\"quota\":" ++ mostraNat quota ++
     ",\"pesos\":" ++ jsonLista pesos ++
     ",\"decisivos\":" ++
     jsonLista (mapa (balancos quota pesos) indices) ++
     ",\"banzhaf\":[" ++
     juntar "," (mapa (λ i → "\"" ++
       fracao (balancos quota pesos i) (totalBalancos quota pesos) ++
       "\"") indices) ++
     "],\"shapleyShubik\":[" ++
     juntar "," (mapa (λ i → "\"" ++
       fracao (shapleyNumerador quota pesos i)
              (shapleyDenominador pesos) ++ "\"") indices) ++
     "]}\n"

apiArrow : String
apiArrow =
  "{\"perfis\":216,\"ciclosCondorcet\":" ++ mostraNat ciclos216 ++
  ",\"picoUnico\":{\"perfis\":" ++ mostraNat perfisPicoUnico ++
  ",\"ciclos\":" ++ mostraNat ciclosPicoUnico ++ "}" ++
  ",\"borda\":{\"pareto\":" ++ jsonBool paretoBorda ++
  ",\"ditador\":" ++ jsonBool (nao semDitadorBorda) ++
  ",\"iiaGruposViolados\":" ++ mostraNat iiaGruposBorda ++ "}}\n"

apiMay : String
apiMay =
  "{\"candidatos\":2,\"eleitores\":3,\"perfis\":" ++
  mostraNat (comprimento votosMay) ++
  ",\"anonimato\":" ++ jsonBool mayAnonimato ++
  ",\"neutralidade\":" ++ jsonBool mayNeutralidade ++
  ",\"respostaPositiva\":" ++ jsonBool mayRespostaPositiva ++ "}\n"

erroJson : String → String
erroJson msg = "{\"erro\":\"" ++ msg ++ "\"}\n"

------------------------------------------------------------------------
-- Despacho de comandos
------------------------------------------------------------------------

argEm : Nat → List String → String
argEm n args = padrao "" (elementoEm n args)

despachaApi : List String → IO ⊤
despachaApi args = busca rotas
  where
  nomeApi : String
  nomeApi = argEm 1 args
  param : String
  param = argEm 2 args
  buscaParam : List (Par String String) → String → IO ⊤
  buscaParam [] msg =
    liga (escreve (erroJson msg)) (λ _ → sairCom 2)
  buscaParam ((nomeP , corpo) ∷ resto) msg =
    se (igualStr param nomeP) (escreve corpo) (buscaParam resto msg)
  metodos : IO ⊤
  metodos = buscaParam
    (("classico" , apiMetodos "classico" classico) ∷
     ("paradoxo" , apiMetodos "paradoxo" paradoxo) ∷
     ("centro" , apiMetodos "centro" centro) ∷ [])
    "perfil deve ser classico, paradoxo ou centro"
  poder : IO ⊤
  poder = buscaParam
    (("classico" , apiPoder "classico" jogoClassico) ∷
     ("diferente" , apiPoder "diferente" jogoDiferente) ∷
     ("fantoche" , apiPoder "fantoche" jogoFantoche) ∷ [])
    "jogo deve ser classico, diferente ou fantoche"
  rotas : List (Par String (IO ⊤))
  rotas =
    ("resumo" , escreve apiResumo) ∷
    ("condorcet" , escreve apiCondorcet) ∷
    ("arrow" , escreve apiArrow) ∷
    ("may" , escreve apiMay) ∷
    ("metodos" , metodos) ∷
    ("poder" , poder) ∷ []
  busca : List (Par String (IO ⊤)) → IO ⊤
  busca [] =
    liga (escreve (erroJson "rota de API desconhecida"))
         (λ _ → sairCom 3)
  busca ((nomeR , acao) ∷ resto) =
    se (igualStr nomeApi nomeR) acao (busca resto)

despacha : List String → IO ⊤
despacha args = busca comandos
  where
  cmd : String
  cmd = argEm 0 args
  comandos : List (Par String (IO ⊤))
  comandos =
    ("--version" , escreve "ARA 370 1.0.0\n") ∷
    ("demo" , escreve textoDemo) ∷
    ("condorcet" , escreve textoCondorcet) ∷
    ("metodos" , escreve textoMetodos) ∷
    ("irv" , escreve textoIRV) ∷
    ("mediana" , escreve textoMediana) ∷
    ("may" , escreve textoMay) ∷
    ("arrow" , escreve textoArrow) ∷
    ("poder" , escreve textoPoder) ∷
    ("provas" , escreve textoProvas) ∷
    ("grafico" , escreve textoGrafico) ∷
    ("pagina" , escreve textoPagina) ∷
    ("api" , despachaApi args) ∷
    ("ajuda" , escreve textoAjuda) ∷
    ("--help" , escreve textoAjuda) ∷
    ("" , escreve textoAjuda) ∷ []
  busca : List (Par String (IO ⊤)) → IO ⊤
  busca [] =
    liga (escreveErro ("comando desconhecido: " ++ cmd ++ "\n"))
         (λ _ → liga (escreveErro textoAjuda) (λ _ → sairCom 1))
  busca ((nomeC , acao) ∷ resto) =
    se (igualStr cmd nomeC) acao (busca resto)

main : IO ⊤
main = argumentos >>= despacha

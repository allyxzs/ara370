#!/bin/sh
# testes.sh — harness do ARA 370 (sh puro, sem framework).
# Cada verificação roda o binário Agda e confere um trecho exato da
# saída (âncoras numéricas conferidas antes em Python).
# Sai com 0 se tudo passar, 1 se algo falhar.
set -u
DIR=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$DIR" || exit 1
BIN=./bin/ara370
TOTAL=0
FALHAS=0

# confere <nome> <comando...> -- espera sucesso e trecho no stdout
confere() {
  nome=$1; trecho=$2; shift 2
  TOTAL=$((TOTAL + 1))
  saida=$("$@" 2>/dev/null)
  codigo=$?
  if [ "$codigo" -ne 0 ]; then
    echo "FALHOU: $nome (código $codigo)"
    FALHAS=$((FALHAS + 1))
    return
  fi
  case "$saida" in
    *"$trecho"*) ;;
    *)
      echo "FALHOU: $nome (não achei: $trecho)"
      FALHAS=$((FALHAS + 1))
      ;;
  esac
}

# confere_codigo <nome> <código esperado> <comando...>
confere_codigo() {
  nome=$1; esperado=$2; shift 2
  TOTAL=$((TOTAL + 1))
  "$@" >/dev/null 2>&1
  codigo=$?
  if [ "$codigo" -ne "$esperado" ]; then
    echo "FALHOU: $nome (código $codigo, esperado $esperado)"
    FALHAS=$((FALHAS + 1))
  fi
}

# versão e demo
confere "versão" "ARA 370 1.0.0" $BIN --version
TOTAL=$((TOTAL + 1))
if [ "$($BIN demo)" != "$($BIN demo)" ]; then
  echo "FALHOU: demo determinística"
  FALHAS=$((FALHAS + 1))
fi
confere "demo título" "Teoria da escolha social e votação em Agda" $BIN demo
confere "demo slogan" "Nenhum sistema agrada a todos" $BIN demo
confere "demo ciclo" "A x B: 2 a 1 · B x C: 2 a 1 · C x A: 2 a 1" $BIN demo
confere "demo pluralidade" "pluralidade A=4, B=3, C=2 → A" $BIN demo
confere "demo borda" "Borda A=8, B=12, C=7 → B" $BIN demo
confere "demo aprovação" "aprovação A=4, B=9, C=5 → B" $BIN demo
confere "demo irv" "rodada 1: A=3, B=3, C=2 → C fora" $BIN demo
confere "demo mediana" "a posição 4" $BIN demo
confere "demo pico único" "64 perfis de pico único, 0 ciclos" $BIN demo
confere "demo ciclos" "12 de 216 perfis ciclam" $BIN demo
confere "demo may" "verificado nos 8 perfis" $BIN demo
confere "demo arrow" "viola IIA em 9 grupos" $BIN demo
confere "demo poder" "Banzhaf = Shapley-Shubik = 5/12, 1/4, 1/4, 1/12" $BIN demo

# condorcet
confere "condorcet cédulas" "1× A > B > C" $BIN condorcet
confere "condorcet confronto AB" "A x B: 2 a 1" $BIN condorcet
confere "condorcet confronto BC" "B x C: 2 a 1" $BIN condorcet
confere "condorcet confronto CA" "C x A: 2 a 1" $BIN condorcet
confere "condorcet sem vencedor" "Vencedor de Condorcet: nenhum" $BIN condorcet
confere "condorcet borda empate" "Borda: A=3, B=3, C=3 (empate)" $BIN condorcet
confere "condorcet pluralidade empate" "Pluralidade: A=1, B=1, C=1 (empate)" $BIN condorcet
confere "condorcet contagem" "Ciclos entre os 216 perfis de 3 eleitores: 12 (5,6%)" $BIN condorcet

# métodos
confere "métodos pluralidade" "pluralidade: A=4, B=3, C=2  → vence A" $BIN metodos
confere "métodos borda" "Borda:       A=8, B=12, C=7  → vence B" $BIN metodos
confere "métodos aprovação" "aprovação:   A=4, B=9, C=5  → vence B" $BIN metodos
confere "métodos irv" "IRV:         → vence B" $BIN metodos
confere "métodos condorcet" "Condorcet:   B" $BIN metodos
confere "métodos confrontos" "B x A: 5 a 4; B x C: 7 a 2; C x A: 5 a 4" $BIN metodos

# irv / centro espremido
confere "irv rodada 1" "rodada 1: A=3, B=3, C=2  → C eliminado" $BIN irv
confere "irv rodada 2" "rodada 2: A=5, B=3  → maioria alcançada" $BIN irv
confere "irv confrontos" "C x A: 5 a 3; C x B: 5 a 3; A x B: 5 a 3" $BIN irv
confere "irv borda elegeria C" "Borda elegeria C (A=8, B=6, C=10); o IRV elege A" $BIN irv

# mediana
confere "mediana posição" "Posição do eleitor do meio: 4" $BIN mediana
confere "mediana 4x1" "4 x 1: 3 a 2" $BIN mediana
confere "mediana 4x2" "4 x 2: 3 a 2" $BIN mediana
confere "mediana 4x7" "4 x 7: 3 a 2" $BIN mediana
confere "mediana 4x9" "4 x 9: 3 a 2" $BIN mediana
confere "mediana pico único" "Perfis de pico único (3 eleitores): 64 de 216, com 0 ciclos" $BIN mediana

# may
confere "may anonimato" "anonimato (permutar eleitores não muda): sim" $BIN may
confere "may neutralidade" "neutralidade (trocar candidatos troca o resultado): sim" $BIN may
confere "may resposta" "resposta positiva (voto a mais não derruba o vencedor): sim" $BIN may
confere "may perfis" "Verificado nos 8 perfis possíveis" $BIN may

# arrow
confere "arrow pareto" "Pareto/unanimidade: sim" $BIN arrow
confere "arrow ditador" "sem ditador: sim" $BIN arrow
confere "arrow iia" "falha em 9 grupos de perfis" $BIN arrow
confere "arrow exemplo 1" "Borda: A=5, B=6, C=1  → B à frente de A" $BIN arrow
confere "arrow exemplo 2" "Borda: A=6, B=5, C=1  → A à frente de B" $BIN arrow

# poder de voto
confere "poder clássico P1" "P1 (peso 40): decisivo 5× · Banzhaf 5/12 (41,7%)" $BIN poder
confere "poder clássico P2" "P2 (peso 30): decisivo 3× · Banzhaf 1/4 (25,0%)" $BIN poder
confere "poder clássico P3" "P3 (peso 20): decisivo 3× · Banzhaf 1/4 (25,0%)" $BIN poder
confere "poder clássico P4" "P4 (peso 10): decisivo 1× · Banzhaf 1/12 (8,3%)" $BIN poder
confere "poder diferente banzhaf" "Banzhaf 3/5 (60,0%) · Shapley-Shubik 2/3 (66,7%)" $BIN poder
confere "poder diferente P2" "Banzhaf 1/5 (20,0%) · Shapley-Shubik 1/6 (16,7%)" $BIN poder
confere "poder fantoche" "P3 (peso 1): decisivo 0× · Banzhaf 0 (0,0%)" $BIN poder
confere "poder fantoche P1" "P1 (peso 6): decisivo 2× · Banzhaf 1/2 (50,0%)" $BIN poder

# provas
confere "provas pico único" "teorema-pico-unico-sem-ciclo" $BIN provas
confere "provas may" "teorema-may" $BIN provas
confere "provas iia" "teorema-iia-borda" $BIN provas
confere "provas pluralidade" "teorema-total-pluralidade" $BIN provas
confere "provas reversão" "teorema-reversao-borda" $BIN provas

# gráfico e página
TOTAL=$((TOTAL + 1))
if [ "$($BIN grafico)" != "$(cat assets/grafico.svg)" ]; then
  echo "FALHOU: grafico byte a byte com assets/grafico.svg"
  FALHAS=$((FALHAS + 1))
fi
confere "grafico svg" "<svg xmlns=" $BIN grafico
confere "grafico carimbo" "VOTOU" $BIN grafico
confere "grafico título" "Folha de apuração — perfil clássico (9 eleitores)" $BIN grafico
confere "página cédula" "Cédula eleitoral" $BIN pagina
confere "página carimbo" "VOTOU" $BIN pagina
confere "página tabela borda" "<td>Borda</td><td>8</td><td>12</td><td>7</td>" $BIN pagina
confere "página formulário" "action=\"/api/metodos\"" $BIN pagina

# API JSON
confere "api resumo" "\"projeto\":\"ARA 370\"" $BIN api resumo
confere "api resumo porta" "\"porta\":3700" $BIN api resumo
confere "api condorcet ciclo" "\"ciclo\":true" $BIN api condorcet
confere "api condorcet vencedor" "\"vencedorCondorcet\":null" $BIN api condorcet
confere "api condorcet confrontos" "\"AxB\":[2,1],\"BxC\":[2,1],\"CxA\":[2,1]" $BIN api condorcet
confere "api métodos clássico" "\"borda\":{\"placar\":[8,12,7],\"vencedor\":\"B\"}" $BIN api metodos classico
confere "api métodos paradoxo" "\"condorcet\":null,\"ciclo\":true" $BIN api metodos paradoxo
confere "api métodos centro" "\"irv\":{\"vencedor\":\"A\"},\"condorcet\":\"C\"" $BIN api metodos centro
confere "api poder clássico" "\"decisivos\":[5,3,3,1]" $BIN api poder classico
confere "api poder banzhaf" "\"banzhaf\":[\"5/12\",\"1/4\",\"1/4\",\"1/12\"]" $BIN api poder classico
confere "api poder diferente" "\"shapleyShubik\":[\"2/3\",\"1/6\",\"1/6\"]" $BIN api poder diferente
confere "api poder fantoche" "\"banzhaf\":[\"1/2\",\"1/2\",\"0\"]" $BIN api poder fantoche
confere "api arrow" "\"ciclosCondorcet\":12" $BIN api arrow
confere "api arrow iia" "\"iiaGruposViolados\":9" $BIN api arrow
confere "api may" "\"anonimato\":true,\"neutralidade\":true,\"respostaPositiva\":true" $BIN api may
confere_codigo "api perfil inválido sai 2" 2 $BIN api metodos errado
confere_codigo "api jogo inválido sai 2" 2 $BIN api poder errado
confere_codigo "api rota desconhecida sai 3" 3 $BIN api nada
confere_codigo "comando desconhecido sai 1" 1 $BIN voar
confere "ajuda" "Uso: ara370 <comando>" $BIN ajuda

echo "$((TOTAL - FALHAS))/$TOTAL testes passaram"
[ "$FALHAS" -eq 0 ]

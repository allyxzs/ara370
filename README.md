# ARA 370 — Teoria da escolha social e votação em Agda

![logo](assets/logo.svg)

**Nenhum sistema agrada a todos**

![demo](assets/demo.gif)

Um agente de teoria da escolha social escrito em **Agda** (sem biblioteca
padrão, só os módulos `Agda.Builtin` que acompanham o compilador;
executável gerado pelo backend GHC). Ele apura eleições pelos métodos
clássicos, mostra onde cada um tropeça e — como Agda é também um
assistente de provas — **prova** os resultados finitos: o verificador
de tipos confere cada teorema a cada compilação. Se uma prova
quebrasse, o programa nem compilaria.

A identidade visual é a da cabine de votação: cédula de papel pautado,
caixinhas para marcar o X, tinta de caneta azul, lápis vermelho na
apuração e o carimbo **VOTOU** torto no canto da folha.

![print](assets/print.png)

## O que ele calcula

| Pergunta | Resposta do ARA 370 |
|---|---|
| A maioria pode girar em ciclo? | Sim: A vence B, B vence C e C vence A, todos por 2 a 1 (paradoxo de Condorcet). Não há vencedor de Condorcet. |
| Quantos perfis ciclam? | 12 dos 216 perfis de 3 eleitores e 3 candidatos (5,6%). |
| Pluralidade, Borda, aprovação e IRV concordam? | No perfil clássico (9 eleitores), só a pluralidade elege A (4 votos); Borda (8, 12, 7), aprovação (4, 9, 5) e IRV elegem B — que é o vencedor de Condorcet. |
| O IRV pode eliminar o melhor? | Pode: no centro espremido (8 eleitores), C vence A e B nos confrontos (5 a 3), mas sai na rodada 1 do IRV com 2 primeiros lugares; A vence a final por 5 a 3. |
| E o eleitor mediano? | Posições 1, 2, 4, 7, 9: a posição 4 vence qualquer outra por 3 a 2. Com pico único são 64 perfis e 0 ciclos. |
| Com 2 candidatos existe regra perfeita? | Sim (May): a maioria simples é anônima, neutra e responde positivamente — verificado nos 8 perfis. |
| E com 3 candidatos (Arrow)? | Borda respeita Pareto e não tem ditador nos 216 perfis, mas viola a independência das alternativas irrelevantes (IIA) em 9 grupos de perfis. |
| Peso é poder? | Em [51; 40, 30, 20, 10], Banzhaf = Shapley–Shubik = 5/12, 1/4, 1/4, 1/12. Em [3; 2, 1, 1] os índices discordam (3/5 contra 2/3). Em [10; 6, 4, 1], o jogador de peso 1 é um fantoche: poder 0. |

![gráfico](assets/grafico.svg)

## Como rodar

Pré-requisitos: Agda 2.6.3 e GHC (no Ubuntu 24.04: `sudo apt install
agda ghc`). O lançador também aceita uma extração local dos pacotes em
`~/agda-ara370` (sem instalar nada no sistema) ou o caminho em `$AGDA`.

```sh
chmod +x bin/ara370
./bin/ara370 demo        # compila na primeira execução (~15 s)
make test                # 89 verificações
make serve               # página-cédula em http://127.0.0.1:3700/
```

## Comandos

```text
$ ./bin/ara370 --version
ARA 370 1.0.0
```

```text
$ ./bin/ara370 demo
ARA 370 — Teoria da escolha social e votação em Agda
Nenhum sistema agrada a todos

[1] Paradoxo de Condorcet:  A>B>C, B>C>A, C>A>B
    A x B: 2 a 1 · B x C: 2 a 1 · C x A: 2 a 1
    a maioria gira em ciclo; não há vencedor de Condorcet

[2] Perfil clássico (9 eleitores): 4× A>B>C, 3× B>C>A, 2× C>B>A
    pluralidade A=4, B=3, C=2 → A · Borda A=8, B=12, C=7 → B
    aprovação A=4, B=9, C=5 → B · IRV → B · Condorcet: B

[3] Centro espremido (8 eleitores): o IRV elimina C,
    o vencedor de Condorcet, já na primeira rodada
    rodada 1: A=3, B=3, C=2 → C fora; rodada 2: A=5, B=3 → A

[4] Eleitor mediano (posições 1, 2, 4, 7, 9): a posição 4
    vence 1, 2, 7 e 9 por 3 a 2 — pico único não tem ciclo
    (64 perfis de pico único, 0 ciclos; no geral, 12 de 216 perfis ciclam)

[5] May (2 candidatos): a maioria é anônima, neutra e
    responde positivamente — verificado nos 8 perfis
[6] Arrow (3 candidatos): Borda respeita Pareto e não tem
    ditador, mas viola IIA em 9 grupos de perfis

[7] Poder de voto [51; 40, 30, 20, 10]:
    Banzhaf = Shapley-Shubik = 5/12, 1/4, 1/4, 1/12
    peso 40 não vale o dobro do peso 20: vale 5/12 contra 1/4

Tudo isso é calculado — e em parte provado — em Agda.
```

Outros comandos: `condorcet`, `metodos`, `irv`, `mediana`, `may`,
`arrow`, `poder`, `provas`, `grafico` (SVG no stdout), `pagina` (HTML
no stdout), `api <nome> [parâmetro]` (JSON) e `ajuda`.

```text
$ ./bin/ara370 poder
Poder de voto: quem é decisivo, não quem tem mais peso

[51; 40, 30, 20, 10] — peso dobrado não é poder dobrado
  P1 (peso 40): decisivo 5× · Banzhaf 5/12 (41,7%) · Shapley-Shubik 5/12 (41,7%)
  P2 (peso 30): decisivo 3× · Banzhaf 1/4 (25,0%) · Shapley-Shubik 1/4 (25,0%)
  P3 (peso 20): decisivo 3× · Banzhaf 1/4 (25,0%) · Shapley-Shubik 1/4 (25,0%)
  P4 (peso 10): decisivo 1× · Banzhaf 1/12 (8,3%) · Shapley-Shubik 1/12 (8,3%)

[3; 2, 1, 1] — Banzhaf e Shapley-Shubik discordam
  P1 (peso 2): decisivo 3× · Banzhaf 3/5 (60,0%) · Shapley-Shubik 2/3 (66,7%)
  P2 (peso 1): decisivo 1× · Banzhaf 1/5 (20,0%) · Shapley-Shubik 1/6 (16,7%)
  P3 (peso 1): decisivo 1× · Banzhaf 1/5 (20,0%) · Shapley-Shubik 1/6 (16,7%)

[10; 6, 4, 1] — P3 é um fantoche: peso 1, poder 0
  P1 (peso 6): decisivo 2× · Banzhaf 1/2 (50,0%) · Shapley-Shubik 1/2 (50,0%)
  P2 (peso 4): decisivo 2× · Banzhaf 1/2 (50,0%) · Shapley-Shubik 1/2 (50,0%)
  P3 (peso 1): decisivo 0× · Banzhaf 0 (0,0%) · Shapley-Shubik 0 (0,0%)
```

```text
$ ./bin/ara370 arrow
Arrow nos 216 perfis (3 candidatos, 3 eleitores), regra de Borda

  Pareto/unanimidade: sim
  sem ditador: sim
  independência das alternativas irrelevantes (IIA): falha em 9 grupos de perfis

Exemplo da falha do IIA (4 eleitores):
  2× A > B > C
  1× B > A > C
  1× B > C > A
  Borda: A=5, B=6, C=1  → B à frente de A
  1× A > B > C
  1× A > C > B
  2× B > A > C
  Borda: A=6, B=5, C=1  → A à frente de B
Ninguém mudou de ideia sobre A contra B; só C se mexeu na
cédula — e a ordem social de A e B trocou. É o preço de Borda.
```

## As provas

`src/EscolhaSocial.agda` termina com teoremas de verdade, conferidos
pelo verificador de tipos a cada compilação:

- `teorema-ciclo-condorcet` e `teorema-sem-condorcet` — o paradoxo
  gira em ciclo e não tem vencedor de Condorcet;
- `teorema-condorcet-classico`, `teorema-condorcet-centro` e
  `teorema-irv-elimina-condorcet` — B e C são os vencedores de
  Condorcet dos seus perfis, e o IRV elimina C mesmo assim;
- `teorema-pico-unico-sem-ciclo` — nos 64 perfis de pico único
  (3 eleitores), nenhum tem ciclo: a maioria é transitiva;
- `teorema-ciclos-216` — 12 dos 216 perfis têm ciclo;
- `teorema-may` — anonimato, neutralidade e resposta positiva da
  maioria nos 8 perfis de 2 candidatos e 3 eleitores;
- `teorema-pareto-borda`, `teorema-sem-ditador` e `teorema-iia-borda`
  — Borda satisfaz Pareto, não tem ditador e viola IIA em 9 grupos;
- `teorema-reversao-borda` — inverter todas as cédulas inverte o
  placar de Borda (nos 216 perfis);
- `teorema-mediana` — a posição mediana vence qualquer outra;
- `teorema-total-pluralidade` — a soma dos votos de pluralidade é o
  total de eleitores, para qualquer perfil (prova por indução).

As verificações finitas são provas por decisão/reflexão sobre a
enumeração completa dos perfis — o enunciado é exatamente o caso
finito, sem fingir que é o teorema geral de Arrow ou de May.

## Web e API

`make serve` sobe um despachante mínimo em Python (só stdlib,
`src/servidor.py`) escutando **só em 127.0.0.1:3700**. Toda a conta, a
página HTML e o JSON são gerados pelo núcleo Agda; o Python só recebe
a requisição e chama `bin/ara370 pagina|api ...`.

| Rota | Resposta |
|---|---|
| `GET /` | página-cédula (HTML gerado pelo núcleo) |
| `GET /api/resumo` | projeto, tema, linguagem, slogan, porta |
| `GET /api/condorcet` | confrontos do paradoxo, ciclo, placares |
| `GET /api/metodos?perfil=classico\|paradoxo\|centro` | placares e vencedores dos 4 métodos |
| `GET /api/poder?jogo=classico\|diferente\|fantoche` | decisivos, Banzhaf e Shapley–Shubik |
| `GET /api/arrow` | 216 perfis, ciclos, pico único, condições de Borda |
| `GET /api/may` | anonimato, neutralidade, resposta positiva |

Parâmetro inválido → **400**; rota desconhecida → **404**; método
diferente de GET → **405**.

```text
$ curl -s 'http://127.0.0.1:3700/api/metodos?perfil=centro'
{"perfil":"centro","eleitores":8,"pluralidade":{"placar":[3,3,2],"vencedor":"A"},"borda":{"placar":[8,6,10],"vencedor":"C"},"aprovacao":{"placar":[5,3,8],"vencedor":"C"},"irv":{"vencedor":"A"},"condorcet":"C","ciclo":false}
```

## Testes

```sh
make test
# 89/89 testes passaram
```

São 89 verificações em `tests/testes.sh` sobre a saída real do
binário: âncoras numéricas de cada método, determinismo da demo,
`grafico.svg` byte a byte igual ao gerado pelo núcleo, JSON da API e
códigos de saída de erro. As âncoras foram conferidas em Python antes
de serem fixadas nos testes.

## Estrutura

```text
ara370/
├── bin/ara370              lançador (acha o Agda e compila na 1ª vez)
├── src/
│   ├── EscolhaSocial.agda  núcleo matemático + provas
│   ├── Main.agda           CLI, demo, gráfico, página e API
│   └── servidor.py         despachante HTTP mínimo (só 127.0.0.1)
├── tests/testes.sh         89 verificações
├── tools/make_gifs.py      demo.gif/print.png a partir da demo real
├── assets/                 logo.svg, grafico.svg, demo.gif, print.png
├── Makefile                build / test / demo / grafico / serve / clean
└── .github/workflows/ci.yml
```

## Ressalvas honestas

- **Desempate**: placar empatado fica com a menor letra (A antes de
  B); no IRV, o empate na eliminação elimina a maior letra. É uma
  convenção declarada, não um teorema — no centro espremido, a
  pluralidade empata A e B com 3 votos e a API reporta "A".
- **Casos finitos**: May e Arrow são verificados/provados nos casos
  finitos enunciados (2 candidatos/3 eleitores; 3 candidatos/3
  eleitores), não os teoremas gerais.
- **Aprovação** aqui aprova os 2 primeiros da cédula ordenada; voto
  de aprovação de verdade deixa cada eleitor aprovar quem quiser.
- **Compilação**: a primeira execução compila Agda → Haskell → binário
  (~15 s, binário de ~19 MB do GHC). Depois disso, tudo é instantâneo.
- **Sem stdlib**: listas, frações, JSON e SVG são escritos à mão sobre
  os `Agda.Builtin`; a saída é escrita em UTF-8 direto nos bytes, para
  a demo ser idêntica mesmo com `env -i`.
- O servidor é um despachante de demonstração para localhost, sem
  autenticação nem TLS — não exponha a porta.

## Licença

MIT. Projeto de [allyxzs](https://github.com/allyxzs), da família ARA
de agentes matemáticos.

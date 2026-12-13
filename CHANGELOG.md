# Changelog

## 1.0.0 — 2026-12-13

- Lançamento do ARA 370: teoria da escolha social e votação em Agda
  (sem biblioteca padrão, só `Agda.Builtin`; executável via backend GHC).
- Paradoxo de Condorcet, pluralidade, Borda, aprovação, IRV
  (centro espremido), eleitor mediano e pico único.
- Teorema de May no caso finito (2 candidatos, 3 eleitores) e
  condições de Arrow verificadas nos 216 perfis de 3 eleitores:
  Borda respeita Pareto, não tem ditador e viola IIA em 9 grupos.
- Poder de voto de Banzhaf e Shapley–Shubik em jogos ponderados.
- Provas em Agda conferidas pelo verificador de tipos: pico único
  sem ciclo, May, Pareto/sem ditador/IIA de Borda, reversão de
  Borda, mediana e soma da pluralidade (indução).
- CLI com comandos, demo determinística, página-cédula e API JSON
  geradas pelo núcleo; servidor despachante em Python só em
  127.0.0.1:3700.

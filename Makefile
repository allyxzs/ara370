# Makefile do ARA 370 — Teoria da escolha social e votação em Agda.
# Usa ~/agda-ara370 (extração local) se existir; senão, agda do PATH.

AGDA_LOCAL := $(HOME)/agda-ara370/usr/bin/agda
ifneq ($(wildcard $(AGDA_LOCAL)),)
AGDA := $(AGDA_LOCAL)
export Agda_datadir := $(HOME)/agda-ara370/usr/share/libghc-agda-dev
else
AGDA ?= agda
endif
export LC_ALL := C.UTF-8

.PHONY: build test demo grafico serve clean

build: build/Main

build/Main: src/Main.agda src/EscolhaSocial.agda
	mkdir -p build
	$(AGDA) --compile --ghc-flag=-Wno-error=star-is-type --compile-dir=build -i src src/Main.agda

test: build
	sh tests/testes.sh

demo: build
	./bin/ara370 demo

grafico: build
	./bin/ara370 grafico > assets/grafico.svg

serve: build
	python3 src/servidor.py 3700

clean:
	rm -rf build src/*.agdai

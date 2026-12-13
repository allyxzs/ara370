#!/usr/bin/env python3
"""Gera assets/demo.gif e assets/print.png (820x460) a partir da
saída REAL de `./bin/ara370 demo`, desenhada como folha de cédula
pautada com carimbo azul "VOTOU". Só PIL + fontes DejaVu do sistema.
"""
import os
import subprocess

from PIL import Image, ImageDraw, ImageFont

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LARGURA, ALTURA = 820, 460
PAPEL = (247, 242, 223)
PAUTA = (221, 210, 178)
MARGEM = (201, 138, 138)
TINTA = (38, 50, 74)
AZUL = (36, 86, 166)
CINZA = (90, 100, 120)

FONTE_MONO = "/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf"
FONTE_SERIF = "/usr/share/fonts/truetype/dejavu/DejaVuSerif-Bold.ttf"


def carimbo():
    """Carimbo azul VOTOU, inclinado, com transparência."""
    img = Image.new("RGBA", (230, 92), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    d.rectangle([4, 4, 225, 87], outline=AZUL + (255,), width=5)
    d.rectangle([12, 12, 217, 79], outline=AZUL + (255,), width=2)
    fonte = ImageFont.truetype(FONTE_MONO, 40)
    texto = "V O T O U"
    caixa = d.textbbox((0, 0), texto, font=fonte)
    d.text(((230 - (caixa[2] - caixa[0])) / 2 - caixa[0],
            (92 - (caixa[3] - caixa[1])) / 2 - caixa[1]),
           texto, font=fonte, fill=AZUL + (255,))
    return img.rotate(9, expand=True, resample=Image.BICUBIC)


CARIMBO = carimbo()


def folha():
    img = Image.new("RGB", (LARGURA, ALTURA), PAPEL)
    d = ImageDraw.Draw(img)
    for y in range(28, ALTURA, 28):
        d.line([(0, y), (LARGURA, y)], fill=PAUTA, width=1)
    d.line([(64, 0), (64, ALTURA)], fill=MARGEM, width=1)
    return img


def cabecalho(d):
    fonte = ImageFont.truetype(FONTE_SERIF, 21)
    d.text((84, 14), "CÉDULA ELEITORAL — apuração", font=fonte, fill=TINTA)
    fonte2 = ImageFont.truetype(FONTE_MONO, 13)
    d.text((84, 42), "$ ./bin/ara370 demo", font=fonte2, fill=CINZA)


def desenha_linhas(img, linhas, y0=72, passo=16, tamanho=14):
    d = ImageDraw.Draw(img)
    fonte = ImageFont.truetype(FONTE_MONO, tamanho)
    for i, linha in enumerate(linhas):
        d.text((84, y0 + i * passo), linha, font=fonte, fill=TINTA)


def main():
    demo = subprocess.run([os.path.join(RAIZ, "bin", "ara370"), "demo"],
                          capture_output=True, text=True,
                          encoding="utf-8", check=True).stdout
    linhas = demo.rstrip("\n").split("\n")

    # print.png: a demo inteira na folha, com carimbo
    img = folha()
    cabecalho(ImageDraw.Draw(img))
    desenha_linhas(img, linhas, y0=70, passo=13, tamanho=13)
    img.paste(CARIMBO, (LARGURA - 258, ALTURA - 118), CARIMBO)
    img.save(os.path.join(RAIZ, "assets", "print.png"))

    # demo.gif: as linhas vão sendo escritas na folha (janela rolante
    # de 22 linhas) e o carimbo entra no fim; ~15 s no total.
    visiveis = 22
    quadros = []
    reveladas = list(range(2, len(linhas) + 1, 2))
    if reveladas[-1] != len(linhas):
        reveladas.append(len(linhas))
    for n in reveladas:
        img = folha()
        cabecalho(ImageDraw.Draw(img))
        janela = linhas[max(0, n - visiveis):n]
        desenha_linhas(img, janela, y0=76, passo=16, tamanho=14)
        quadros.append(img)
    for _ in range(4):
        img = folha()
        cabecalho(ImageDraw.Draw(img))
        desenha_linhas(img, linhas[-visiveis:], y0=76, passo=16,
                       tamanho=14)
        img.paste(CARIMBO, (LARGURA - 258, ALTURA - 118), CARIMBO)
        quadros.append(img)
    duracao = round(15000 / len(quadros))
    quadros[0].save(os.path.join(RAIZ, "assets", "demo.gif"),
                    save_all=True, append_images=quadros[1:],
                    duration=duracao, loop=0)
    print("demo.gif: %d quadros de %d ms (%.1f s); print.png ok"
          % (len(quadros), duracao, len(quadros) * duracao / 1000))


if __name__ == "__main__":
    main()

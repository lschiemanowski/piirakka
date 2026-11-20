PANDOC ?= pandoc
LATEXMK ?= latexmk

.PHONY: all tex pdf
all: language-spec.tex language-spec.pdf
tex: language-spec.tex
pdf: language-spec.pdf

# Markdown is the source of truth; the generated TeX is also standalone.
language-spec.tex: language-spec.md latex.lua latex-header.tex Makefile
	$(PANDOC) $< --standalone --from=markdown --to=latex \
		--lua-filter=latex.lua --include-in-header=latex-header.tex \
		--pdf-engine=xelatex --syntax-highlighting=none \
		--table-of-contents --number-sections \
		-V documentclass=article -V papersize=a4 -V fontsize=11pt \
		-V geometry:margin=25mm -V colorlinks=true \
		-V mainfont='DejaVu Serif' -V sansfont='DejaVu Sans' \
		-V monofont='DejaVu Sans Mono' -o $@

language-spec.pdf: language-spec.tex
	mkdir -p .build
	$(LATEXMK) -xelatex -interaction=nonstopmode -halt-on-error \
		-outdir=.build $<
	cp .build/language-spec.pdf $@

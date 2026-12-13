TECTONIC ?= tectonic
PDF := collatz_explicit_density_e146.pdf

.PHONY: pdf
pdf:
	$(TECTONIC) -X compile main.tex
	mv main.pdf $(PDF)

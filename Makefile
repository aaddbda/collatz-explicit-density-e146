TECTONIC ?= tectonic
PYTHON ?= python3

.PHONY: all pdf paper scripts clean

all: paper

pdf: paper

paper:
	$(MAKE) -C paper pdf TECTONIC="$(TECTONIC)"

scripts:
	$(PYTHON) scripts/round36_e146_constants.py
	$(PYTHON) scripts/round35_e162_constants.py
	$(PYTHON) scripts/round35_bud_optimizer.py
	$(PYTHON) scripts/round35_level3_probe.py
	$(PYTHON) scripts/round35_joint_sweep.py

clean:
	rm -f paper/main.aux paper/main.bbl paper/main.blg paper/main.log paper/main.out

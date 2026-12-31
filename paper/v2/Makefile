.PHONY: all pdf check
all: check pdf

check:
	python3 check_examples.py

pdf:
	tectonic --keep-logs main.tex
	mv main.pdf NEXUS-Z-v2.pdf

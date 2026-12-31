.PHONY: all pdf check
all: check pdf

check:
	python3 check_kernel.py

pdf:
	tectonic --keep-logs main.tex
	mv main.pdf NEXUS-Z-Technical.pdf

#
# Makefile
#

.SUFFIXES:
.SUFFIXES: .dvi .pdf .ps .tex .eps .jpg .png .bbl .aux .ppm .pnm .png .gif .jpg .cfg .elf .out .dep .spdf

TARGET=	main.pdf
SOURCE=	macro.tex main.tex main.bib introduction.tex calculus.tex type.tex property.tex example.tex conclusion.tex 
BACKDIR= back

LATEX=   pdflatex
BIBTEX=  bibtex

all:	$(TARGET)	

backup:
	/bin/cp $(SOURCE) Makefile $(BACKDIR)

clean:
	/bin/rm -f *.dvi *.out *.nav *.snm *.vrb *.toc *.aux *.log *.snm *.blg

main.pdf:	$(SOURCE)
	$(LATEX) main 
	$(BIBTEX) main
	$(LATEX) main 
	$(LATEX) main 

#.tex.pdf:
#	$(LATEX) $< 


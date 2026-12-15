#!/usr/bin/env bash
# Build aec.pdf: generate the self-contained aec.tex (author text pieces, AI translations,
# syntax-highlighted Lean, blueprint PNGs in writeup-figures/) and compile it with pdfLaTeX + BibTeX.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build/aec

if [[ "${1:-}" != "--pdf-only" ]]; then
  echo "==> Generating aec.tex and writeup-figures/"
  python3 scripts/build_writeup.py
fi

test -s aec.tex || { echo "missing aec.tex" >&2; exit 1; }
test -s references.bib || { echo "missing references.bib" >&2; exit 1; }
echo "==> Compiling aec.pdf (pdfLaTeX + BibTeX via latexmk)"
latexmk -C aec.tex >/dev/null 2>&1 || true
rm -f aec.aux aec.out aec.toc aec.bbl aec.blg aec.lof
latexmk -pdf -bibtex -pdflatex="pdflatex -interaction=nonstopmode -halt-on-error" -interaction=nonstopmode -halt-on-error aec.tex > .build/aec/latexmk.log 2>&1 || {
  echo "latexmk failed; tail of aec.log:" >&2
  tail -n 60 aec.log >&2 || true
  exit 1
}
if grep -Eq 'Citation .* undefined|There were undefined references' aec.log; then
  echo "unresolved references or citations: see aec.log" >&2
  exit 1
fi
echo "wrote aec.pdf ($(du -h aec.pdf | cut -f1), $(pdfinfo aec.pdf 2>/dev/null | awk '/^Pages:/ {print $2}') pages)"

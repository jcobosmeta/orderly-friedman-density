# The paper

*Orderly Friedman numbers have density 1 in bases 5 to 10.*

**This is a reading draft, written with Claude (Anthropic) from the project's notes; it is not the
paper to submit.** The Journal of Integer Sequences does not accept text written by a language
model, so the submitted paper is the author's rewrite. The draft shows the structure, the
examples and which numbers go where.

| File | What |
|:--|:--|
| `a080035_density.tex` | the draft (LaTeX, `article` 12 pt, ASCII only) |
| `refs.bib` | references, each one listed in [literature.md](../notes/literature.md) (plus Matveev 2000) |
| `a080035_density.html` | the same draft as one web page, to read without TeX (formulas by MathJax, needs internet) |
| `fig_growth.pdf`, `.svg`, `.png` | Figure 1, made by `make_figures.py` |
| `tex2html.py` | turns the `.tex` into the `.html` (only the LaTeX the draft uses) |

## Building

With TeX Live or MiKTeX, from this folder:

```
latexmk -pdf a080035_density.tex
```

or `pdflatex`, `bibtex`, `pdflatex`, `pdflatex`. JIS wants `jis.bst` instead of `plain` in the
final version. After editing the `.tex`: `python make_figures.py` and `python tex2html.py`.

## Still to change

- Placeholders: search the `.tex` for `[Author:` and `[to` (who the referee was, the author's role
  in the AI section, which ideas were the author's, the Zenodo DOI, the git tag).
- Where the large base-10 tables live (Zenodo or this repository) is still open; the appendix says
  only that they are not in the repository.

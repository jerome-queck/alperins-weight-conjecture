# Generating tuples and marked elliptic curves in Lean

[Paper](generating-tuples.pdf) · [Source](generating-tuples.tex) · [Lean statement](../../lean/Counting.lean) · [Main paper](../../alperins-weight-conjecture.pdf)

Theorem 1.1 proves the divisibility assertion used in Theorem 5.1 of the main paper. It counts generating tuples themselves. There is no quotient by conjugation in this count.

## Build

Run `latexmk -pdf -interaction=nonstopmode -halt-on-error generating-tuples.tex` with TeX Live and the New PX fonts. The [proof guide](../../lean/README.md) explains how to check the Lean version.

## Citation

OpenAI models. *Generating tuples and marked elliptic curves in Lean*. Independent project maintained by jerome-queck, 13 December 2026. [Source repository](https://github.com/jerome-queck/alperins-weight-conjecture).

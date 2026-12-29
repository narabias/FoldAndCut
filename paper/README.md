# Weak fold-and-cut in arbitrary dimensions

[Read the manuscript](weak-fold-and-cut.pdf) · [LaTeX source](weak-fold-and-cut.tex) · [Lean proof guide](../ProofGuide.md)

This is a research manuscript accompanying the formalization. It has not undergone journal or conference peer review. OpenAI Codex was used to develop the mathematical arguments, write and revise the manuscript, and formalize and check the results.

## Rights

The manuscript, its LaTeX source, and its figures are excluded from the repository's Apache-2.0 software license. No reuse license is granted here for those materials. The figure-generation script `figure.py` is covered by Apache-2.0.

## Build

From this directory, run `latexmk -xelatex weak-fold-and-cut.tex` or `tectonic weak-fold-and-cut.tex`. The figure PDF is included. To regenerate it, run `python figure.py` with ReportLab installed.

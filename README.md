# Matrix-Level Failure of Zagier's Nahm-Duality Conjecture: Infinite Integer Counterexample Families, Galois Obstructions, and Gieseking-Volume Instanton Oscillations

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24988058.svg)](https://doi.org/10.5281/zenodo.24988058)

**Author:** Jouni Helminen (`jouni@helminen.co`)  
**Preprint PDF (23 pages):** [`main.pdf`](main.pdf)  
**Zenodo Archive (v2.0.0):** [10.5281/zenodo.24988058](https://zenodo.org/records/24988058) (Concept DOI: `10.5281/zenodo.24922695`)

## Summary

We disprove Zagier's 2007 Nahm-duality conjecture at the full **matrix level** across infinite families of positive-definite symmetric integer rank-3 matrices $M_m = \mathcal{D}_{8m,2m}((1/2))$ (odd $m \ge 1$, $\det M_m = (15m-1)/2$) and all-rank extensions $M_m \oplus I_{r-3}$ ($r \ge 3$): every inverse $M_m^{-1}$ is unconditionally modular at explicit quarter-period shifts, whereas $M_m$ admits no rational shift $b \in \mathbb{Q}^3$ yielding a modular function on any finite-index subgroup of $\mathrm{SL}_2(\mathbb{Z})$ with finite-order multiplier. The proof combines an all-$m$ quartic Galois-Pell elimination ($X^2 - 481 Z^2 = 25$), shifted theta subtraction annihilating all $4 \mid \ell$ modes, and a rigorous Meinardus-Cauchy contour evaluation revealing Gieseking-volume ($v_3 = \operatorname{Cl}_2(\pi/3)$) instanton oscillations. Also included is the standalone, zero-Mathlib Lean 4.36.0 formalization (`ZagierMatrixDuality/`, 261 proved theorems/lemmas, 59 headline theorems audited strictly against standard logical axioms).

## Reproducibility

To verify the standalone zero-Mathlib Lean 4.36.0 package:

```bash
cd ZagierMatrixDuality
lake build
lake env lean VerifyAxioms.lean
```
To rebuild `main.pdf` from LaTeX source:

```bash
pdflatex main && bibtex main && pdflatex main && pdflatex main
```

## AI-Assistance Disclosure

AI-assisted symbolic checking, numerical verification, and drafting tools were used during preparation; all mathematical proofs, formalizations, citations, and numerical outputs were independently audited and verified by the author.

## License

The manuscript (`main.tex`, `main.pdf`) is distributed under **CC-BY-4.0** (matching the Zenodo archive). Code and formalization scripts, where included, are released under the [MIT License](LICENSE).

# Polynomial Growth of Bohnenblust–Hille Constants on the Hamming Cube (`arXiv:2609.12427v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paata Ivanisvili, *"Polynomial growth of Bohnenblust--Hille constants on the Hamming cube"* (`arXiv:2609.12427v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

**Paper**: Paata Ivanisvili, *"Polynomial growth of Bohnenblust--Hille constants on the Hamming cube"*, `arXiv:2609.12427v1` (https://arxiv.org/abs/2609.12427).

None.

## Source & Attribution

- **Title**: Polynomial growth of Bohnenblust–Hille constants on the Hamming cube
- **Author**: Paata Ivanisvili (Department of Mathematics, University of California, Irvine)
- **Copyright**: Copyright © 2026 Paata Ivanisvili (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2609.12427 (`arXiv:2609.12427v1`, 2026-09-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed under CC BY 4.0 on an "as-is" and "as-available" basis without warranties of any kind; see Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2609.12427/` (exported via `Papers/arxiv-2609.12427.lean`) and the accompanying documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2609.12427v1`, translating the mathematical definitions, statements, and proofs into Lean 4. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

Every definition, theorem, corollary, and proof step in the compiled paper (`mainV15.tex`, Sections 1–3) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no external axioms or unproved conditional hypotheses:

1. **Polynomial Boolean Bohnenblust–Hille Inequality (Section 1, Theorem 1.1; Section 2)**:
   There exists an explicit absolute constant `Papers.arxiv_2609_12427.mainBhConst` ($K' = 1 + 8K > 0$) such that for every finite coordinate set (in particular every $1 \le m \le n$ on `Fin n → Bool`) and every complex Walsh polynomial $f : Q_n \to \mathbb{C}$ of degree at most $m$,
   $$\left(\sum_{|S| \le m} |\widehat{f}(S)|^{2m/(m+1)}\right)^{(m+1)/(2m)} \le K' m^{27} \|f\|_\infty,$$
   and equivalently the dimension-independent Boolean Bohnenblust–Hille constant `Papers.arxiv_2609_12427.bhConst` ($\mathsf{B}_m$) satisfies $\mathsf{B}_m \le K' m^{27}$ for all $m \ge 1$ (`Papers.arxiv_2609_12427.sum_fourierCoeffC_rpow_le_mainBhConst`, `Papers.arxiv_2609_12427.bhConst_le_mainBhConst_mul_pow`, `Papers.arxiv_2609_12427.exists_bohnenblust_hille_poly_bound`). Both the unrestricted-dimension characterization and the $m \le n$ restricted-dimension characterization of $\mathsf{B}_m$ are proved equivalent (`Papers.arxiv_2609_12427.bhConst_le_iff`, `Papers.arxiv_2609_12427.bhConst_le_iff_of_le`).

2. **Weighted Square-Function Estimate (Section 1, Theorem 1.2; Section 2)**:
   For $q_r = \frac{2r}{r+1}$ and $\mathcal{S}_r(f) = \bigl(\sum_{|S|=r} |\widehat{f}(S)|^{q_r}\bigr)^{1/q_r}$, every complex Walsh polynomial $f$ of degree at most $m \ge 1$ satisfies
   $$\left(\sum_{r=1}^m \frac{\mathcal{S}_r(f)^2}{r^{10}}\right)^{1/2} \le K_{\mathrm{wt}} m^{22} \|f\|_\infty$$
   with `Papers.arxiv_2609_12427.weightedBhConst` ($K_{\mathrm{wt}} = 4K > 0$) independent of dimension (`Papers.arxiv_2609_12427.weighted_levelCoeffNorm_sum_le`, `Papers.arxiv_2609_12427.exists_weighted_bohnenblust_hille_bound`). In Section 2, the qualitative finiteness of the homogeneous Boolean Bohnenblust–Hille constants $C_r$ ($1 \le r \le 11$) cited from Defant, Mastyło, and Pérez (2019) is proved constructively from first principles (`Papers.arxiv_2609_12427.homogBhConst` and `Papers.arxiv_2609_12427.levelCoeffNorm_le_homogBhConst` in `LowDegree.lean`), while the historical subexponential bound $\mathsf{B}_m \le C \exp(c\sqrt{m \log m})$ (Eq. (1.2)) mentioned in Section 1 for background context is superseded by the polynomial bound $\mathsf{B}_m \le K' m^{27}$.

3. **Aaronson–Ambainis Conjecture for Level-Constant Coefficient Magnitudes (Section 1, Corollary 1.3; Section 3)**:
   With `Papers.arxiv_2609_12427.aaronsonAmbainisConst` ($c = K_{\mathrm{wt}}^{-2} > 0$), every real-valued function $f : Q_n \to [-1, 1]$ of degree at most $m \ge 1$ whose Fourier coefficients have constant magnitude $|\widehat{f}(S)| = a_{|S|}$ within each level $|S| \le m$ satisfies
   $$\mathrm{Inf}_i(f) \ge \frac{c}{m^{54}} \mathrm{Var}(f)^2$$
   for every coordinate $i \in [n]$ (`Papers.arxiv_2609_12427.aaronsonAmbainisConst_div_mul_cubeVar_sq_le_coordInf`, `Papers.arxiv_2609_12427.exists_aaronson_ambainis_level_const`).

## Module Guide

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv-2609.12427/Defs.lean` | Bohnenblust–Hille exponents $q_r = \frac{2r}{r+1}$, homogeneous level norms $\mathcal{S}_r(f)$, full degree-$\le m$ coefficient norm, extremal constant $\mathsf{B}_m$, weighted square functions $S_m(f), H(f), T_m(f)$, initial reduction Eq. (2.1), head–tail split Eq. (2.2), and $m^{1/(2m)} \le 2$ (Sections 1–2). |
| `Papers/arxiv-2609.12427/Partition.lean` | Coordinate bipartitions $\omega = (I_\omega, J_\omega)$, Fubini expectation identities, subset decomposition $S = A \sqcup B$, Walsh character multiplicativity, row/column Walsh polynomials $R_A(y)$ and $L_B(x)$, and coordinate freezing stability (Section 2). |
| `Papers/arxiv-2609.12427/AnalyticBounds.lean` | Finite mixed-norm Minkowski inequality, Pellegrino–Teixeira two-block mixed-norm inequality Eq. (2.6), block-count prefactor $(r+1)^{1/(2r)} \le 13^{1/24}$, hypercontractive damping product bound Eq. (2.7), balanced binary-entropy bound $< 2/3$ Eq. (2.8), Hoeffding balance probability $p = 1 - 2e^{-8/3} > 0.86$, and tail contraction prefactor $c \le 3/4$ Eq. (2.12) (Section 2). |
| `Papers/arxiv-2609.12427/LowDegree.lean` | Multilinear cube Markov inequality $\|f^{=r}\|_\infty \le \frac{m^{2r}}{r!}\|f\|_\infty$, complex $L^2$–$L^1$ hypercontractivity, constructive dimension-free homogeneous Bohnenblust–Hille constants $C_r$, and low-degree head estimate $H(f) \le K m^{22}\|f\|_\infty$ Eq. (2.3) (Section 2). |
| `Papers/arxiv-2609.12427/HighDegree.lean` | Fixed-dimension extremal supremum $M$, coordinate-slice stability, random partition capture Eq. (2.4) and balanced two-block reduction Eq. (2.5), Bonami–Beckner hypercontractive row/column bounds Eqs. (2.9)–(2.11), and high-degree tail contraction $T_m(f) \le \frac{3}{4}M$ Eq. (2.12) (Section 2). |
| `Papers/arxiv-2609.12427/MainResults.lean` | Fixed-dimension bootstrap closure $M \le 4Km^{22}$, weighted square-function Theorem 1.2 (Eqs. (1.4) and (2.13)), polynomial Bohnenblust–Hille Theorem 1.1 (Eq. (1.3)), finiteness and least-constant characterizations of $\mathsf{B}_m$ (Eq. (1.1)), and $\mathsf{B}_m \le K' m^{27}$ (Sections 1–2). |
| `Papers/arxiv-2609.12427/AaronsonAmbainis.lean` | Binomial lower bound $\binom{n}{r} \ge (n/r)^r$, level-constant variance and coordinate-influence identities, Cauchy–Schwarz deduction of Corollary 1.3 (Section 3), and the multi-level high-degree witness family `Papers.arxiv_2609_12427.uniformLevelWalsh` ($12 \le m \le n$). |
| `Papers/arxiv-2609.12427.lean` | Top-level paper umbrella re-exporting all seven modules. |

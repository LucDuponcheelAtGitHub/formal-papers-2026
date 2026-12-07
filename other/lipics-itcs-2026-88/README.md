# Lower Bounds and Separations for Torus Polynomials

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2026.88`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Vaibhav Krishan** and **Sundar Vishwanathan**, *"Lower Bounds and Separations for Torus Polynomials"*, LIPIcs ITCS 2026 (doi:10.4230/LIPIcs.ITCS.2026.88).

## Source & Attribution

- **Title**: *Lower Bounds and Separations for Torus Polynomials*
- **Author(s)**: Vaibhav Krishan, Sundar Vishwanathan
- **Copyright**: Copyright © Vaibhav Krishan, Sundar Vishwanathan (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2026-88`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.88; LIPIcs ITCS 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Conjecture1` (Barrington's conjecture [2], `abbrev` of `PaperLib.TorusPolynomial.BarringtonConjecture`); `Conjecture5` (Bhrushundi–Hosseini–Lovett–Rao [4, Conjecture 5], passed explicitly as `(hConj : Conjecture5)` in `Papers.lipics_itcs_2026_88.error_reduction_separation_of_conjecture5`); `Conjecture32` (Krishan–Vishwanathan §5.1, formalized as a `Prop` in `Defs.lean`).

## Modules

- [`Papers/lipics_itcs_2026_88.lean`](Papers/lipics_itcs_2026_88/): Root umbrella module re-exporting the entire formalization.
- [`Defs.lean`](Papers/lipics_itcs_2026_88/Defs.lean): Paper-specific definitions built directly on canonical `PaperLib.Computability.Circuit.{TorusPolynomial, ACC0TorusDegree}` and `Cslib` carriers (`IsTorusApprox`, `IsSymTorusApprox`, `torusDegree`, `symTorusDegree`, `inclusionMatrix`, `binomialMatrix`, `ofWeightProfile`, `andBool`, `Cslib.majority`, `l1Norm`), adding `IsTorusApproxWith`, `deltaFunc`, weight profiles (`andSym`, `majSym`, `deltaSym`), `supNorm`, dual feasibility predicates (`IsGood`, `IsGoodSym`), Constructions 2–4 (`constr2Poly`, `constr2Vec`, `constr3Vec`, `tailAfter`, `constr4Matrix`), Lemma 25 basis matrix (`symBasisMatrix`, `symBasisMatrixInt`), and open conjectures (`Conjecture1`, `Conjecture5`, `Conjecture32`).
- [`Duality.lean`](Papers/lipics_itcs_2026_88/Duality.lean): Instantiations of `PaperLib.Computability.Circuit.{TorusPolynomial, ACC0TorusDegree}` for `theorem_3` ([4, Corollary 20]), linear programming duality (`theorem_8`, `theorem_19`), low-degree integer-part normalization (`lemma_9`), integer parity criteria (`lemma_14`, `lemma_20`), row-span invariance (`isGood_of_sub_mem_rowSpan`), and univariate representation of symmetric Boolean polynomials (`exists_univarPoly_of_symMvPoly`).
- [`MajorityPlan.lean`](Papers/lipics_itcs_2026_88/MajorityPlan.lean): Dual witnesses for the $\mathrm{MAJORITY}$ plan (`lemma_10`, `lemma_13`), literal counterexamples (`theorem_11_literal_counterexample_maj3`, `theorem_11_literal_counterexample_and`) and sharp repair for Theorem 11 (`theorem_11`, `theorem_11_abs_Z_le`, `theorem_11_maj`), and unique determination of $Z(a)$ for $|a| \ge (d+1)^2$ (`theorem_12`, `theorem_12_unique_Z`).
- [`SymmetricBasis.lean`](Papers/lipics_itcs_2026_88/SymmetricBasis.lean): Integral nullspace basis $\widehat{B}(n, d)$ (`lemma_25`), determinant upper bound (`lemma_26`) and $d = 0$ boundary witness (`lemma_26_d_zero_counterexample`), shift invariance (`lemma_27`), and literal counterexamples + sharp repairs for Vaaler's bound (`theorem_24`, `theorem_24_literal_counterexample`) and Euclidean Minkowski's bound (`lemma_29`, `lemma_29_literal_counterexample`).
- [`AndBounds.lean`](Papers/lipics_itcs_2026_88/AndBounds.lean): Construction 4 basis (`claim_15`), $\Omega(\log(1/\varepsilon))$ lower bound for $\mathrm{AND}_n$ (`theorem_6`, `theorem_6_exact`, `theorem_6_torusDeg`), $O(\log^2(n/\varepsilon))$ upper bound via `PaperLib.TorusPolynomial.torusDegree_andBool_le_logb_sq` (`lemma_17_logb`, `lemma_17`, `lemma_17_inv_20n`), and exact threshold at $\varepsilon = 2^{-(n+1)}$ (`theorem_18_and`, `theorem_18_maj_two_pow`, `theorem_18_maj_infinitely_many`, `theorem_18_upper`, `theorem_18_upper_sym`).
- [`SymmetricLowerBounds.lean`](Papers/lipics_itcs_2026_88/SymmetricLowerBounds.lean): Claim 21 (`claim_21`, `claim_21_explicit`), $\Omega(\sqrt{n/\log n})$ symmetric lower bounds for $\mathrm{AND}_n$ (`theorem_7`) and $\mathrm{MAJORITY}_n$ (`theorem_4`, [4, Corollary 23]), $\Delta_w$ lower bound (`lemma_30`), reduction from $\mathrm{MAJORITY}_n$ to $\Delta_w$ (`lemma_31`), and error-degree trade-off $\Omega(\sqrt{n \log^r n})$ (`theorem_28`).
- [`Separation.lean`](Papers/lipics_itcs_2026_88/Separation.lean): Symmetric-vs-asymmetric separation (`corollary_23`, `corollary_23_strict_lt`, `corollary_23_ratio_tendsto`), Section 4.1 conditional separation under `Conjecture5` (`error_reduction_separation_of_conjecture5`), and joint non-vacuity witnesses.

## Statement Coverage

All paper-specific definitions, constructions, lemmas, claims, theorems, and corollaries live inside `namespace Papers.lipics_itcs_2026_88`, reusing canonical shared carriers from `Mathlib`, `Cslib`, and `PaperLib` (`PaperLib.Computability.Circuit.{TorusPolynomial, ACC0TorusDegree}` and `PaperLib.NumberTheory.GeometryOfNumbers.{Vaaler, EuclideanMinkowski}`).

| Paper item (LIPIcs ITCS 2026) | Lean 4 declaration(s) | Status | Notes |
|---|---|---|---|
| Conjecture 1 | `Conjecture1` (`PaperLib.TorusPolynomial.BarringtonConjecture`) | Formalized (`Prop`) | Barrington's conjecture $\mathrm{MAJORITY} \notin \mathrm{ACC}^0$ ([2]) |
| Definition 2 | `PaperLib.TorusPolynomial.{IsTorusApprox, IsSymTorusApprox, torusDegree, symTorusDegree}`, `IsTorusApproxWith` | Formalized | Reuses canonical `PaperLib.TorusPolynomial` carriers |
| Theorem 3 | `theorem_3` | Proved (recall) | Instantiates `PaperLib.TorusPolynomial.exists_polylog_torusDegree_of_mem_ACC0` ([4]) |
| Theorem 4 | `theorem_4` | Proved | $\Omega(\sqrt{n/\log n})$ symmetric lower bound for $\mathrm{MAJORITY}_n$ at $\varepsilon = 1/(20n)$ ([4, Cor. 23]) |
| Conjecture 5 | `Conjecture5` | Formalized (`Prop`) | Open conjecture ([4, Conjecture 5]); passed explicitly in §4.1 |
| Theorem 6 | `theorem_6_exact`, `theorem_6_min_bound`, `theorem_6`, `theorem_6_torusDeg` | Proved | $\Omega(\log(1/\varepsilon))$ lower bound for $\mathrm{AND}_n$ |
| Theorem 7 | `theorem_7`, `theorem_7_symTorusDeg` | Proved | $\Omega(\sqrt{n/\log n})$ symmetric lower bound for $\mathrm{AND}_n$ at $\varepsilon = 1/(20n)$ |
| Construction 1 | `PaperLib.TorusPolynomial.inclusionMatrix`, `IsGood` | Formalized | Set-inclusion matrix $M(n, d)$ and good integer functions |
| Theorem 8 | `theorem_8` | Proved (recall) | LP duality via `PaperLib.TorusPolynomial.not_exists_isTorusApprox_iff` |
| Lemma 9 | `lemma_9` | Proved (recall) | Low-weight normalization via `PaperLib.TorusPolynomial.exists_isTorusApprox_zero_lowWeight` |
| Construction 2 | `constr2Poly`, `constr2Vec` | Formalized | Subcube dual witness polynomial and vector |
| Lemma 10 | `lemma_10` | Proved | `constr2Vec` lies in $\mathrm{nullspace}(M(n, d))$ |
| Theorem 11 | `theorem_11`, `theorem_11_isGood`, `theorem_11_abs_Z_le`, `theorem_11_maj`, `theorem_11_literal_counterexample_{maj3,and}` | Proved (repaired; counterexample to literal statement) | Literal bound misses $+f(a)/2$; see Formalization Notes |
| Theorem 12 | `theorem12R`, `theorem_12`, `theorem_12_unique_Z` | Proved | Unique determination of $Z(a)$ for $\|a\| \ge (d+1)^2$ |
| Construction 3 | `constr3Vec` | Formalized | Balanced Hamming-layer nullspace vector |
| Lemma 13 | `lemma_13` | Proved | `constr3Vec` lies in $\mathrm{nullspace}(M(n, d))$ |
| Lemma 14 | `lemma_14`, `isGood_of_lemma_14` | Proved (recall) | Odd integer inner product parity criterion via `dual_witness_of_odd_int` |
| Construction 4 | `tailAfter`, `constr4Matrix` | Formalized | Integral basis $B(n, d)$ of $\mathrm{nullspace}(M(n, d))$ |
| Claim 15 | `claim_15` | Proved | Columns of $B(n, d)$ form a basis of $\mathrm{nullspace}(M(n, d))$ |
| Remark 16 | *(informal motivation for Lemma 17)* | Noted | Explains combining Razborov [23] with [4, Lemma 14] to yield Lemma 17 |
| Lemma 17 | `lemma_17_logb`, `lemma_17`, `lemma_17_inv_20n` | Proved (recall) | $O(\log^2(n/\varepsilon))$ upper bound via `PaperLib.TorusPolynomial.torusDegree_andBool_le_logb_sq` |
| Theorem 18 & §4.1 | `theorem_18_and`, `theorem_18_maj_two_pow`, `theorem_18_maj_infinitely_many`, `theorem_18_upper`, `theorem_18_upper_sym`, `error_reduction_separation_of_conjecture5` | Proved | Full threshold at $2^{-(n+1)}$ and conditional Problem 6 answer |
| Construction 5 | `PaperLib.TorusPolynomial.binomialMatrix`, `IsGoodSym` | Formalized | Symmetric binomial matrix $\widehat{M}(n, d)$ |
| Theorem 19 | `theorem_19` | Proved (recall) | Symmetric LP duality via `PaperLib.TorusPolynomial.not_exists_isSymTorusApprox_iff` |
| Lemma 20 | `lemma_20`, `isGoodSym_of_lemma_20` | Proved (recall) | Symmetric integer parity criterion via `dual_witness_of_odd_int` |
| Claim 21 | `claim_21_explicit`, `claim_21` | Proved | Existence of $\ell^\infty$-norm-$1$ nullspace vector with $\bar{\psi}_n = 1$ |
| Remark 22 | *(informal tightness commentary)* | Noted | Notes Buhrman–Cleve–de Wolf–Zalka [6] $O(\sqrt{n \log(1/\varepsilon)})$ upper bound |
| Corollary 23 | `corollary_23`, `corollary_23_strict_lt`, `corollary_23_ratio_tendsto` | Proved | Symmetric vs. asymmetric degree separation for $\mathrm{AND}_n$ |
| Theorem 24 | `theorem_24`, `theorem_24_literal_counterexample` | Proved (repaired; counterexample to literal statement) | Vaaler's bound has exponent $1/(2m)$; see Formalization Notes |
| Lemma 25 | `symBasisMatrix`, `lemma_25` | Proved | Integral basis $\widehat{B}(n, d)$ of $\mathrm{nullspace}(\widehat{M}(n, d))$ |
| Lemma 26 | `lemma_26`, `lemma_26_d_zero_counterexample` | Proved (with $n \ge 2, 1 \le d \le n$; $d = 0$ counterexample) | Holds for $n \ge 2, 1 \le d \le n$; see Formalization Notes |
| Lemma 27 | `shiftVec`, `lemma_27` | Proved | Right-shift invariance of $\mathrm{nullspace}(\widehat{M}(n, d))$ |
| Theorem 28 | `theorem_28` | Proved | $\Omega(\sqrt{n \log^r n})$ symmetric lower bound for $\mathrm{MAJORITY}_n$ |
| Lemma 29 | `lemma_29`, `lemma_29_literal_counterexample` | Proved (repaired; counterexample to literal statement) | Euclidean Minkowski $\ell^1$ bound has exponent $1/(2m)$; see Formalization Notes |
| Lemma 30 | `lemma_30_explicit`, `lemma_30` | Proved | $\Omega(\sqrt{n \log^r n})$ symmetric lower bound for some $\Delta_w$ |
| Lemma 31 | `lemma_31_pointwise`, `lemma_31_half`, `lemma_31` | Proved | Reduction from $\mathrm{MAJORITY}_n$ to $\Delta_w$ |
| Conjecture 32 | `Conjecture32` | Formalized (`Prop`) | Open conjecture on shortest integral vector in $\mathrm{nullspace}(\widehat{M}(n, d))$ |

## Formalization Notes

Four minor local discrepancies in the published paper (LIPIcs ITCS 2026, doi:10.4230/LIPIcs.ITCS.2026.88) were identified, witnessed by counterexamples on the intended carriers, and repaired sharply so that all downstream results hold in full:

1. **Theorem 11**: The literal inequality $|Z(a)| \le \varepsilon 2^{d+1}\binom{|a|}{d+1}$ omits the $+f(a)/2$ term inside the absolute value (which appears in the proof's bound $|Z(S) + f(S)/2| \le \varepsilon \|\bar{\gamma}\|_1 / |\bar{\gamma}_S|$). For instance, with $n = 3$, $d = 1$, $\varepsilon = 1/6$, $f = \mathrm{MAJORITY}_3$, and $P(x) = -\frac{1}{6}(x_0 + x_1 + x_2)$, we have $|Z(1, 1, 0)| = 1 > \frac{2}{3} = \varepsilon 2^{d+1}\binom{2}{2}$ (`theorem_11_literal_counterexample_maj3`), and an infinite family of counterexamples exists for $\mathrm{AND}_n$ at $d = n - 1$, $\varepsilon = 2^{-(n+1)}$ (`theorem_11_literal_counterexample_and`). The sharp repair `theorem_11` proves $|Z(a) + f(a)/2| \le \varepsilon 2^{d+1}\binom{|a|}{d+1}$ (yielding $|Z(a)| \le \varepsilon 2^{d+1}\binom{|a|}{d+1} + 1/2$ in `theorem_11_abs_Z_le`).
2. **Theorem 24**: The restatement of Bombieri–Vaaler [5] writes exponent $\frac{1}{n-m}$ and divides by the minor GCD $D$ when bounding a lattice vector in $B\mathbb{Z}^m$ for $B \in \mathbb{Z}^{n \times m}$ ($n > m$). For $n = 3, m = 1$ and $B = (100, 1, 0)^\top$, $(\det(B^\top B))^{1/(2(n-m))} = 10001^{1/4} < 100$ while every nonzero $Bz$ has $\|Bz\|_\infty \ge 100$ (`theorem_24_literal_counterexample`). The sharp Bombieri–Vaaler/Vaaler cube-slicing bound `theorem_24` holds with exponent $\frac{1}{m}$ on $\sqrt{\det(B^\top B)}$ (i.e., $\det(B^\top B)^{1/(2m)}$, proved from `PaperLib.NumberTheory.GeometryOfNumbers.Vaaler`), which matches the exponent $\frac{1}{2(n-d)}$ used in the paper's proof of Claim 21.
3. **Lemma 29**: The restatement of Minkowski's theorem writes $\sqrt{mn}\det(B^\top B)^{1/(2n)}$ for $B \in \mathbb{Z}^{n \times m}$ ($n > m$). For $n = 3, m = 1$ and $B = (100, 1, 0)^\top$, $\sqrt{3}\cdot 10001^{1/6} < 10 < 101 \le \|Bz\|_1$ (`lemma_29_literal_counterexample`). The sharp Euclidean Minkowski + Cauchy–Schwarz bound `lemma_29` holds with exponent $\frac{1}{2m}$ (proved from `PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski`), which suffices for Lemma 30 and Theorem 28.
4. **Lemma 26**: The bound $\det(\widehat{B}(n, d)^\top \widehat{B}(n, d)) \le 2^{c d^2 \log n}$ requires $n \ge 2$ and $1 \le d \le n$; at $d = 0$, $\det(\widehat{B}(n, 0)^\top \widehat{B}(n, 0)) = n + 1 > 1 = 2^{c \cdot 0^2 \cdot \log n}$ (`lemma_26_d_zero_counterexample`). The sharp bound `lemma_26` is proved for all $n \ge 2$ and $1 \le d \le n$.

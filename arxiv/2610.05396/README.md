# Upper Triangular Symplectic Renner Monoids (`arXiv:2610.05396`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Enumeration of Upper Triangular Symplectic Renner Monoids* by Reginald Koo and Zhenheng Li (`arXiv:2610.05396`), covering Sections 1–4 of the compiled preprint (`Enumeration_of_Upper_Triangular_Symplectic_Monoids_-_Final.tex`, lines 1–1516) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All line numbers and labels below refer to the compiled text (`lines 1–1516`, ending at `\end{document}`) of Reginald Koo and Zhenheng Li, *Enumeration of Upper Triangular Symplectic Renner Monoids* (`arXiv:2610.05396`), `Enumeration_of_Upper_Triangular_Symplectic_Monoids_-_Final.tex`.

### Note

#### 1. `\label{basicFacts}` part c) at `m = 2` (line 189)

- **Compiled statement** (lines 181–193): For even $m$ and $i, j \in \mathbf{m} = \{1, 2, \dots, m\}$, part c) states: *"The set $\{i, \theta(i)\}$ is not admissible."*
- **Boundary counterexample**: By Definition `\label{admissibleDefinition}` (lines 159–161), the full set $\mathbf{m}$ is always admissible. When $m = 2$ (corresponding to $n = 1$), $\{i, \theta(i)\} = \{1, 2\} = \mathbf{2}$ is admissible, consistent with the paper's own listing of $\mathscr{A}_1 = \{\varnothing, \{1\}, \{2\}, \{1, 2\}\}$ at line 168.
- **Lean counterexample and repairs** (`Papers/arxiv_2610_05396/Admissible.lean`):
  - `exists_isAdmissible_pair_rev_even_two`: witnesses `Even 2` and `IsAdmissible ({0, Fin.rev 0} : Finset (Fin 2))`.
  - `not_isProperAdmissible_pair_rev`: `{i, Fin.rev i}` is never *proper* admissible for any even `m`.
  - `not_isAdmissible_pair_rev_of_four_le`: `{i, Fin.rev i}` is never admissible when `Even m` and `4 ≤ m`.

#### 2. `\label{lemma-Xnr1}` bijection domain (lines 703–709)

- **Compiled statement**: For $n \ge 1$ and $0 \le r \le n$, Lemma `\label{lemma-Xnr1}` states that there exists a bijection from $X_{n,r} = \{f \in \mathbb{B}_{n,r} \mid 1 \notin R(f) \text{ and } \bar{1} \notin D(f)\}$ onto $\mathbb{B}_{n-1, r}$.
- **Boundary counterexample**: At $n = 2$, $r = 2$, $X_{2,2} = \varnothing$ (matching the paper's own proof at line 735), whereas $\mathbb{B}_{1,2} = \{\id_2\}$ has cardinality $1$ (line 693, `card_upperTriangularSymplecticRank_two_mul 1`). Thus no bijection $X_{2,2} \simeq \mathbb{B}_{1,2}$ exists. In addition, at $n = 1$ the target $\mathbb{B}_{0,r}$ lies outside the $n \ge 1$ domain of Definition line 688.
- **Lean counterexample and repairs** (`Papers/arxiv_2610_05396/Partitions.lean`):
  - `xRank1_two_two_not_equiv`: disproves `Nonempty (xRank1 (n := 2) (by omega) 2 ≃ upperTriangularSymplecticRank 1 2)`.
  - `xRank1Equiv`: establishes the bijection `xRank1 hn r ≃ upperTriangularSymplecticRank (n - 1) r` on the exact valid range `1 ≤ n` and `r ≤ n - 1` (for `n ≥ 2` and `0 ≤ r ≤ n - 1`, matching line 739 of the proof; at `n = 1, r = 0`, both sets are singletons).
  - `card_xRank1`: proves the cardinality formula `(xRank1 hn r).card = sympRankCount (n - 1) r` for all `1 ≤ n` and `r ≤ n` under the paper's standing `b_{m,k} = 0` (`m < k`) convention (line 699).

### Proof and Editorial Notes

The following minor editorial and proof-level slips appear in the compiled text; the corresponding theorem statements hold unconditionally and are formalized without extra hypotheses:

1. **Line 137 (Section 1 overview)**: Mentions *"Finally, Section 5 presents a conjecture that may be useful for further study of the generating functions of $b_n$"*, whereas the compiled paper ends after Section 4 and the bibliography (no Section 5 appears in the compiled text).
2. **Line 402 (`\label{SymWeylGroup}` proof)**: Invokes `\label{basicFacts}` part c) for arbitrary $n \ge 1$; for $n = 1$ ($m = 2$), `W_1 = C_{S_2}(\theta) = S_2` holds directly because $S_2$ is abelian (`symplecticWeylSubgroup_eq_centralizer` holds for all `n : ℕ`).
3. **Line 875 (`\label{anti-diag-lemma}` proof)**: States $D(g) = R(f)$ and $R(g) = D(f)$ for the anti-transpose $g = [a_{\theta(j), \theta(i)}]$; the actual identities are $D(g) = \theta(R(f))$ and $R(g) = \theta(D(f))$ (`RookMonoid.dom_antiTranspose`, `RookMonoid.ran_antiTranspose`), which preserves proper admissibility because $\theta$ preserves admissibility.
4. **Lines 971 and 1091 (`\label{mainTheorem}` part 1 proof)**: Line 971 writes `If f ∈ Y^4_{n,r}` where `f ∈ Y_{n,r}` is intended before decomposing $Y_{n,r} = Y^1_{n,r} \sqcup Y^2_{n,r} \sqcup Y^3_{n,r} \sqcup Y^4_{n,r}$; line 1091 writes $E(f)$ where $F(g)$ is intended (`zFiber`).
5. **Line 1138 (`\label{mainTheorem}` part 3 proof)**: Writes `4(1 + \sum_{r=0}^{n-1} 4 b_{n-1, r})` with a spurious inner factor of $4$; the intended expansion of $4 b_{n-1}$ is $4(1 + \sum_{r=0}^{n-1} b_{n-1, r})$, matching line 1139.
6. **Line 1235 (`\label{generatingBn}` proof)**: Writes $\frac{\partial u^2}{\partial x^2}$ in place of $\frac{\partial^2 u}{\partial x^2}$.
7. **Line 1305 (`\label{formula:bn}` proof)**: Calls the ordinary generating function $\sum_{n=0}^\infty L_n(x) z^n = e^{-xz/(1-z)}/(1-z)$ of the Laguerre polynomials their "exponential generating function".
8. **Line 1365 (`\label{th:pureRecursion}` proof)**: Writes $\sum_{n=1}^\infty \frac{s_{n+1} t^n}{n!}$ starting at $n = 1$ rather than $n = 0$, omitting the constant term $s_1 t^0 / 0!$ on the left-hand side of $(4t^2 - 4t + 1)s'(t)$ before comparing coefficients of $t^0$ at line 1376.

## Source & Attribution

- **Title**: *Enumeration of Upper Triangular Symplectic Renner Monoids*
- **Author(s)**: Reginald Koo, Zhenheng Li
- **Copyright**: Copyright © 2026 Reginald Koo, Zhenheng Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.05396 (`arXiv:2610.05396v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical shared carriers**:
  - The rook monoid `R_m` (`RookMonoid m`) is realized on `(SymmetricInverseMonoid m)ᵐᵒᵖ` (`PaperLib.GroupTheory.SymmetricInverse.Monoid`), aligning `g * f` with composition `g ∘ f` and matrix multiplication (`toMatrixHom`), with matrix upper-triangularity and anti-transposition connected to `Matrix.IsUpperTriangular` (`Mathlib.LinearAlgebra.Matrix.Block`) and `Matrix.antitranspose` (`TauCeti.LinearAlgebra.Matrix.Antitranspose`).
  - Laguerre polynomials `L_k` use `Polynomial.laguerre` (`PaperLib.RingTheory.OrthogonalPolynomial.Laguerre`).
  - Formal exponential generating series use `PowerSeries.egf`, `PowerSeries.exp`, `PowerSeries.invOneSubPow`, and `PowerSeries.rescale` (`PaperLib.Combinatorics.Analytic.GeneratingSeries`, `Mathlib.RingTheory.PowerSeries.WellKnown`).
  - Analytic power series expansions on `{z : ℂ | ‖z‖ < 1 / 2}` and `{t : ℝ | |t| < 1 / 2}` use `TauCeti.taylorSeries` (`TauCeti.Analysis.Analytic.TaylorSeries`, `PaperLib.Analysis.Analytic.TaylorHadamard`) and `Complex.hasSum_taylorSeries_on_ball` (`Mathlib.Analysis.Complex.TaylorSeries`).
- **Formalization notes**: Two boundary-case statement discrepancies (`\label{basicFacts}` part c at `m = 2`, and `\label{lemma-Xnr1}` at `n = 2, r = 2` and `n = 1`) are documented with counterexamples and amended formulations in `## Formalization Notes`, along with minor proof-level editorial notes.

## Module Structure

| Module | Source Coverage | Key Declarations (`Papers.arxiv_2610_05396`) |
|:--- |:--- |:--- |
| [`Admissible.lean`](Papers/arxiv_2610_05396/Admissible.lean) | Sec. 2 (`l.139–218`) | `IsAdmissible`, `IsProperAdmissible`, `admissibleSubsets`, `properAdmissibleSubsets`, `IsAdmissible.inter`, `IsProperAdmissible.subset`, `not_isProperAdmissible_pair_rev`, `not_isAdmissible_pair_rev_of_four_le`, `two_mul_card_le_of_isProperAdmissible`, `tau_lemma_a`, `tau_lemma_b` |
| [`RookMonoid.lean`](Papers/arxiv_2610_05396/RookMonoid.lean) | Sec. 1 & 2 (`l.90–114`, `221–225`) | `RookMonoid`, `toMatrixHom`, `IsRookMatrix`, `rookMatrixSubmonoid`, `rookMulEquivMatrix`, `exampleM4`, `RookMonoid.IsFull`, `RookMonoid.IsProper` |
| [`RennerMonoid.lean`](Papers/arxiv_2610_05396/RennerMonoid.lean) | Sec. 2.1 (`l.228–474`) | `RookMonoid.IsSymplectic`, `symplecticRennerMonoid`, `symplecticWeylSubgroup`, `unitsSymplecticRennerMonoidMulEquiv`, `symplecticWeylSubgroup_eq_centralizer`, `card_symplecticRennerMonoid_one`, `card_symplecticWeylSubgroup_two`, `card_symplecticRennerMonoid_two` |
| [`UpperTriangular.lean`](Papers/arxiv_2610_05396/UpperTriangular.lean) | Sec. 1 & 2.2 (`l.113–114`, `476–683`) | `RookMonoid.IsUpperTriangular`, `isUpperTriangular_toMatrixHom_iff`, `upperTriangularRookSubmonoid`, `upperTriangularSymplecticMonoid`, `upperTriangularSymplecticMonoid_units_eq_bot`, `card_upperTriangularSymplecticMonoid_one`, `card_upperTriangularSymplecticMonoid_two` |
| [`Strata.lean`](Papers/arxiv_2610_05396/Strata.lean) | Sec. 3 (`l.684–876`) | `upperTriangularSymplecticRank`, `sympRankCount`, `sympRankCountInt`, `sympTotalCount`, `RookMonoid.antiTranspose`, `toMatrixHom_antiTranspose`, `mem_upperTriangularSymplecticRank_antiTranspose_iff`, `restrictInterior`, `embedInterior`, `RookMonoid.insertPair` |
| [`Partitions.lean`](Papers/arxiv_2610_05396/Partitions.lean) | Sec. 3 (`l.703–995`) | `xRank`, `xRank1`, `zRank`, `xRank3`, `yRank`, `yRank1`, `yRank2`, `yRank3`, `yRank4`, `xRank1Equiv`, `xRank1_two_two_not_equiv`, `card_xRank1`, `zRankEquiv`, `card_zRank`, `card_xRank_eq_rec` |
| [`Recurrence.lean`](Papers/arxiv_2610_05396/Recurrence.lean) | Sec. 3 (`l.882–1144`) | `yRank1Equiv`, `yRank2Equiv`, `yRank3Equiv`, `yRank4Equiv`, `mainTheorem_part1`, `mainTheorem_part2`, `mainTheorem_part3`, `card_upperTriangularSymplecticMonoid_eq_rec` |
| [`LaguerreSeries.lean`](Papers/arxiv_2610_05396/LaguerreSeries.lean) | Sec. 4 (`l.1186–1338`) | `recSCount`, `recBCount`, `recSTotal`, `recBTotal`, `eq_recBCount_of_recurrence`, `laguerreBlockPoly`, `laguerreBlockPoly_eq_laguerre_comp`, `recSCount_eq_sympSumCoeff`, `recBTotal_closed_formula_rat`, `recBTotal_eq_laguerre_real` |
| [`FormalSeries.lean`](Papers/arxiv_2610_05396/FormalSeries.lean) | Sec. 4 (`l.1300–1481`) | `laguerreWeightEGF`, `derivative_laguerreWeightEGF`, `egf_recSTotal`, `ode_egf_recSTotal`, `recBTotal_pure_recursion`, `colTargetEGF`, `egf_recSCount_eq`, `recBCount_closed_formula_rat`, `recBCount_closed_formula_real` |
| [`GeneratingFunctions.lean`](Papers/arxiv_2610_05396/GeneratingFunctions.lean) | Sec. 3 (`l.1145–1161`) & Sec. 4 (`l.1163–1482`) | `sympRankCount_eq_recBCount`, `sympTotalCount_eq_recBTotal`, `hasSum_sympTotalCount_real`, `sympTotalCount_closed_formula_real`, `sympTotalCount_eq_laguerre_real`, `sympTotalCount_pure_recursion`, `hasSum_sympRankCount_shift_real`, `sympRankCount_closed_formula_real`, `sympRankCount_one_row`–`sympRankCount_seven_row`, `sympTotalCount_one_eq`–`sympTotalCount_seven_eq` |
| [`../arxiv-2610.05396.lean`](Papers/arxiv_2610_05396/) | Public umbrella | Re-exports all leaf modules under `Papers.arxiv_2610_05396` |

# Polynomial Improvement of the Naslund--Sawin Bound Using Triangular Tensors (`arXiv:2606.30593`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Omran Ahmadi and Hassan Norouzi, *A Polynomial Improvement of Naslund--Sawin Bound for Sunflower-Free Families Using Triangular Tensors*, `arXiv:2606.30593` (submitted 2026-06-29). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

## Formalization Notes

All items below concern compiled claims in `main.tex` (`arXiv:2606.30593`, Omran Ahmadi and Hassan Norouzi, submitted 2026-06-29) that fail at a boundary parameter unless a missing hypothesis is restored. Each discrepancy is minor and repairable: every downstream theorem in the paper holds unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing `n ≥ 1` hypothesis in `Naslund-Sawin-Theorem` (`main.tex:109-116`)

- **Compiled claim (`main.tex:109-116`, `arXiv:2606.30593`)**:
  For any sunflower-free family $\mathcal{F} \subseteq 2^{[n]}$,
  $|\mathcal{F}| \le 3n \sum_{k \le n/3} \binom{n}{k}$.
- **Discrepancy at $n = 0$**:
  When $n = 0$, the universe $[0] = \emptyset$ admits the singleton family $\mathcal{F} = \{\emptyset\}$, which is $3$-sunflower-free with $|\mathcal{F}| = 1$, whereas $3 \cdot 0 \cdot \sum_{k \le 0} \binom{0}{k} = 0 < 1$.
- **Formalized counterexample**:
  `Papers.arxiv_2606_30593.naslund_sawin_formula_counterexample_zero` in `Papers/arxiv_2606_30593/NaslundSawin.lean` proves under standard Lean axioms that `({∅} : Finset (Finset (Fin 0))).IsThreeSunflowerFree` while `0 < ({∅} : Finset (Finset (Fin 0))).card`.
- **Formalization**:
  - For all $n \ge 1$, the bound $|\mathcal{F}| \le 3n \sum_{k \le n/3} \binom{n}{k}$ holds verbatim and is proved in `Papers.arxiv_2606_30593.naslund_sawin_explicit_of_pos`.
  - For all $n \ge 0$, the Section 3 layer summation (`main.tex:397-402`) naturally yields $|\mathcal{F}| \le 3(n+1) \sum_{k \le n/3} \binom{n}{k}$, proved in `Papers.arxiv_2606_30593.naslund_sawin_explicit_succ`.
  - No subsequent section relies on the $n = 0$ boundary of the $3n$ formula.

### 2. Missing `k ≥ 2` hypothesis in `diagonalTensor` (`main.tex:149-152`)

- **Compiled claim (`main.tex:149-152`, `arXiv:2606.30593`)**:
  Let $A$ be a finite set and $\mathbb{F}$ a field. If $T \colon A^k \to \mathbb{F}$ is a diagonal $k$-tensor with nonzero diagonal entries, then $\operatorname{sr}(T) = |A|$. (Notice that Lemma `TriangularTensor` at `main.tex:182` explicitly restores $k \ge 2$.)
- **Discrepancy at $k = 1$**:
  When $k = 1$ and $|A| \ge 2$, the diagonal implication ($T(a_1) \neq 0 \implies a_1 = a_1$) is vacuously satisfied by every $1$-tensor on $A$, including the constant-$1$ function $T(a) = 1$, which is already a single slice ($f(a) \cdot 1$) and therefore has slice rank $1 < |A|$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2606_30593.diagonalTensor_sliceRank_counterexample_one` in `Papers/arxiv_2606_30593/TriangularTensor.lean` (wrapping `Function.constOneWitness12` on `Fin 1 → Fin 2 → ℚ` from `PaperLib/Combinatorics/PartitionRank/TriangularRank.lean`), together with `Function.card_lt_two_triangular_sliceRank_lt_card_witness` (in `PaperLib/Combinatorics/PartitionRank/TriangularRank.lean`) and `Function.partitionRank_lt_card_of_card_lt_two` (in `PaperLib/Combinatorics/PartitionRank/DiagonalRank.lean`), prove the $k = 1$, $|A| = 2$ counterexample under standard Lean axioms.
- **Formalization**:
  Assuming $k \ge 2$ (`2 ≤ Fintype.card ι`) yields $\operatorname{sr}(T) = |A|$, formalized in `Papers.arxiv_2606_30593.diagonalTensor_sliceRank_eq_card` (via `Function.IsDiagonalTensor.sliceRank_eq_card`). All downstream applications in Sections 3–5 use $3$-tensors ($k = 3 \ge 2$).

## Source & Attribution

- **Title**: *A Polynomial Improvement of Naslund--Sawin Bound for Sunflower-Free Families Using Triangular Tensors*
- **Author(s)**: Omran Ahmadi, Hassan Norouzi
- **Copyright**: Copyright © 2026 Omran Ahmadi, Hassan Norouzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.30593 (`arXiv:2606.30593v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- Every compiled definition, construction, lemma, proposition, theorem, and corollary in Sections 1–5 of `main.tex` (`arXiv:2606.30593`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Uncompiled `\begin{comment}...\end{comment}` blocks in `main.tex` are excluded.
- The background Erdős–Rado and Erdős–Szemerédi sunflower conjectures mentioned in Section 1 correspond to the upstream definitions `Finset.ErdosRadoSunflowerConjecture` and `Finset.WeakSunflowerConjecture` in `PaperLib.Combinatorics.SetFamily.Sunflower`.
- Two minor boundary omissions in `main.tex` (`1 ≤ n` in `Naslund-Sawin-Theorem` at `main.tex:112`, and `2 ≤ k` in `diagonalTensor` at `main.tex:151`) are witnessed by explicit counterexamples and proved with sharp hypotheses; see `## Formalization Notes`.
- For `MainTheorem`, `Papers.arxiv_2606_30593.main_theorem` establishes the bound `C * n^(1/6) * (3 / 2^(2/3))^n` for sufficiently large `n`, `main_theorem_all_pos` extends it uniformly to all `n ≥ 1`, and `main_theorem_uniform_isBigO` packages it in `Asymptotics.IsBigO` notation over `Filter.atTop`.

## Module Map

### Paper Modules (`Papers/arxiv_2606_30593/`)

- [`Papers/arxiv_2606_30593.lean`](Papers/arxiv_2606_30593/): Umbrella module re-exporting all five sections of the paper.
- [`NaslundSawin.lean`](Papers/arxiv_2606_30593/NaslundSawin.lean) (Sections 1 & 3):
  - Naslund–Sawin $3$-tensor `sunflowerP`, vanishing/intersection characterizations (`sunflowerP_eq_zero_iff_inter`), and uniform-layer diagonality (`isDiagonalTensor_sunflowerP_slice`).
  - Slice-rank upper bound (`sunflowerP_sliceRank_le`), uniform-slice bound (`card_slice_le_three_mul_sum_choose`), global bounds `naslund_sawin_explicit_succ` (all `n`) and `naslund_sawin_explicit_of_pos` (`1 ≤ n`), `n = 0` counterexample (`naslund_sawin_formula_counterexample_zero`), and Stirling asymptotics (`choose_third_isTheta`, `naslund_sawin_asymptotic`).
- [`TriangularTensor.lean`](Papers/arxiv_2606_30593/TriangularTensor.lean) (Sections 2 & 4):
  - Bridges for Tao's diagonal tensor lemma (`diagonalTensor_sliceRank_eq_card` for `k ≥ 2`, plus `k = 1` counterexample `diagonalTensor_sliceRank_counterexample_one`), the Tao–Sawin cover lemma (`tao_cover_lemma`), and the `i`-triangular slice-rank theorem (`triangularTensor_sliceRank_eq_card`).
  - Size-respecting orders `sizeOrder` / `defaultSizeOrder`, equality filter `eqCardIndicator`, `1`-triangular sunflower tensor `sunflowerTriTensor`, `prop_triangularity`, `cor_triangular_lower`, and non-vacuity witness `sunflowerTriWitness_nonvacuity` on `Fin 2`.
- [`DimensionCounts.lean`](Papers/arxiv_2606_30593/DimensionCounts.lean) (Section 5.1):
  - Square-free monomial space `monomialSubspace` and `lemma_monomial_count`.
  - Layer-restricted monomials `layerMonomial`, layer slice spaces `layerSliceSubspace`, direct-sum decomposition `finrank_layerSubspace_eq_sum`, slice dimensions for `l < r` and `r ≤ l ≤ n` via Gottlieb's inclusion-matrix full-rank theorem, `lemma_layer_function_spaces`, and witness `layerSubspace_finrank_fin_four_rat`.
- [`ParameterizedBound.lean`](Papers/arxiv_2606_30593/ParameterizedBound.lean) (Section 5.2):
  - Equality-filter expansion `eqCardIndicator_eq_sum`, submodule slicing along Equation `\eqref{eq:three-slice}`, slice-rank bound `sunflowerTriTensor_sliceRank_le`, parameterized bound `thm_parameterized`, and concrete instantiation `thm_parameterized_fin_four`.
- [`Optimization.lean`](Papers/arxiv_2606_30593/Optimization.lean) (Section 5.3 & `\label{MainTheorem}`):
  - Binomial ratio estimates (`choose_sub_le_choose_div_two_pow`, `layerDim_third_sub_le`, `monomialCount_third_add_le`), optimal logarithmic shift `optShift`, explicit optimized bound `card_le_explicit_optimized`, intermediate `n^(2/3) * n.choose (n/3)` bound `main_bound_choose_rpow`, and main results `main_theorem`, `main_theorem_all_pos`, and `main_theorem_uniform_isBigO`.

### Reusable Mathematical Foundations (`PaperLib/`)

- `PaperLib/Combinatorics/PartitionRank/TriangularRank.lean`: `Function.IsTriangularAt`, `Function.maximalSupport`, Tao–Sawin cover lemma (`Function.sInf_cover_card_le_sliceRank`), `i`-triangular and dual-order slice-rank theorems (`Function.IsTriangularAt.sliceRank_eq_card`), and sharpness witnesses (`triWitness32`, `constOneWitness12`, `triSingleDiagWitness32`, `triConstOneWitness32`).
- `PaperLib/Combinatorics/SetFamily/InclusionMatrix.lean`: `Finset.inclusionMatrix`, `Finset.kneserMatrix`, complement symmetry, inclusion product identity, explicit Kneser inversion over `CharZero` fields, Gottlieb's full-rank theorem (`Finset.inclusionMatrix_rank`, `Finset.finrank_span_inclusionMatrix_rows`), and `ZMod 2` counterexample (`Finset.inclusionMatrix_rank_fin_three_zmod_two_lt`).

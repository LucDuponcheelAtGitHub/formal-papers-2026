# Formalization of `arXiv:2604.13238v1`: *A quadratic form generalization of rational dinv*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of
Yifeng Huang's paper *"A quadratic form generalization of rational dinv"* (with an appendix by
Kenny Lau; `quadratic-form-dinv.tex`).

## Formalization Notes

### 1. Missing Fourth-Quadrant Exclusion in Printed Upper Boundary (Equation (2))

1. **Source location**: `quadratic-form-dinv.tex`, Section 3.1,
   equation (2) (line 175), used in equation (3) (lines 188–199,
   proof of Lemma 3.1) and Section 4 (lines 353–368, Lemma 4.1).

2. **Counterexample and mathematical explanation**: The paper defines the upper boundary of a
   subdiagram $D \subseteq G \subseteq \mathbb{Z}_{\ge 1}^2$ by
   $$U_D = \{(x,y) : (x,y) \notin D \text{ and } (x,y-1) \in D \cup (\mathbb{Z}_{\ge 1} \times \mathbb{Z}_{\le 0})\}.$$
   Because this printed formula omits the constraint $(x,y) \notin \mathbb{Z}_{\ge 1} \times \mathbb{Z}_{\le 0}$
   (equivalently $y \ge 1$), every lattice point $(x,y) \in \mathbb{Z}_{\ge 1} \times \mathbb{Z}_{\le 0}$
   satisfies both $(x,y) \notin D$ and $(x,y-1) \in \mathbb{Z}_{\ge 1} \times \mathbb{Z}_{\le 0}$,
   so $U_D$ inadvertently contains the entire fourth quadrant $\mathbb{Z}_{\ge 1} \times \mathbb{Z}_{\le 0}$.
   Consequently:
   - The boundary indicator identity (3) fails pointwise at every
     $(x, 0)$ with $x \ge 1$: $\mathbf{1}_{j \in D} - \mathbf{1}_{j + (0,-1) \in D} = 0 - 0 = 0$,
     whereas $\mathbf{1}_{j \in B} - \mathbf{1}_{j \in U_D} = 0 - 1 = -1$.
   - For `(a, b) = (3, 5)` and the singleton diagram $D = \{(1, 1)\}$, the printed $U_D$ generates
     infinitely many arrows $k \mapsto ((1, 1), (2 + 5k, -3k))$ ($k \in \mathbb{N}$) in
     $N(D, U_D)$, because $g(2 + 5k, -3k) - g(1, 1) = 1 \in [0, 3)$ and
     $(2 + 5k, -3k) \in \mathbb{Z}_{\ge 1} \times \mathbb{Z}_{\le 0}$.
   - For `(a, b) = (3, 5)` and $D$ of row lengths `[1, 1]` ($D = \{(0, 0), (1, 0)\} \le G$),
     $Q(\mathbf{1}_D) = 1$, whereas $N(D, U_{\text{printed}})$ is infinite (so its finite
     cardinality / `Set.ncard` evaluates to `0`, giving $|D| - |N(D, U_{\text{printed}})| = 2 \neq 1$),
     falsifying literal Lemma 3.1 and Lemma 4.1.

3. **Compiling Lean disproofs (`Papers/arxiv_2604_13238/BoundaryDinv.lean`)**:
   - `Papers.arxiv_2604_13238.upperBoundaryPrinted` formalizes equation (2) literally.
   - `Papers.arxiv_2604_13238.erratum_eqU_pointwise_counterexample` disproves equation (3) at `j = (1, 0)`.
   - `Papers.arxiv_2604_13238.erratum_eqU_infinite_arrows_singleton` proves `(arrowSet 3 5 (cellInGrid D) (upperBoundaryPrinted D)).Infinite` on a singleton diagram.
   - `Papers.arxiv_2604_13238.erratum_eqU_deficit_disproof` constructs `D ≤ gapDiagram 3 5` satisfying all hypotheses of Lemma 3.1 and Lemma 4.1 while disproving the literal printed equality.

4. **Sharp repaired formalization (`Papers/arxiv_2604_13238/BoundaryDinv.lean`)**:
   - `Papers.arxiv_2604_13238.upperBoundary` adds $(x,y) \notin \mathbb{Z}_{\ge 1} \times \mathbb{Z}_{\le 0}$
     (equivalently `upperBoundary_eq_upperBoundaryPrinted_inter_pos`: $U_D = U_{\text{printed}} \cap \{p : 1 \le p.2\}$).
   - `Papers.arxiv_2604_13238.mem_upperBoundary_iff_exists_col` characterizes $U_D$ as $\{(\mathrm{col}+1, \mathrm{colLen}_D(\mathrm{col})+1) : \mathrm{col} \in \mathbb{N}\}$.
   - `Papers.arxiv_2604_13238.reduction_to_boundary`, `Papers.arxiv_2604_13238.gapRawBilin_indicator_eq` (Lemma 4.1), and `Papers.arxiv_2604_13238.gapQuadForm_indicator_eq` (Lemma 3.1) hold unconditionally under the amended definition.

*(Minor print note: Section 4 line 352 prints $B(\mathbf{n},\mathbf{n'}) = \frac{1}{2}(B(\mathbf{n},\mathbf{n'}) + B(\mathbf{n'},\mathbf{n}))$ with $B$ in place of $B'$ on the right-hand side; the correct symmetrization $B'$ is stated at line 346 and formalized in `Papers.arxiv_2604_13238.gapBilinForm_apply_eq_symmetrize`.)*

## Source & Attribution

- **Title**: *A quadratic form generalization of rational dinv*
- **Author(s)**: Yifeng Huang (with appendix by Kenny Lau)
- **Source**: [https://arxiv.org/abs/2604.13238](https://arxiv.org/abs/2604.13238) (pinned version: [`arXiv:2604.13238v1`](https://arxiv.org/abs/2604.13238v1), submitted 2026-04-14)
- **Copyright**: Copyright © 2026 Yifeng Huang and Kenny Lau (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2604_13238.lean` and `Papers/arxiv_2604_13238/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Upstream Dependencies

Built directly on `Mathlib`'s `YoungDiagram` (including
`rowLen`/`colLen`/`armLength`/`legLength`/`IsCorner`), `QuadraticForm`/`LinearMap.BilinForm`,
`Pi` sup-norm (`Norm`), `UpperSet`, `Finset.orderEmbOfFin`, and `sq_sum_le_card_mul_sum_sq`,
together with `TauCeti.NumberTheory.NumericalSemigroup.Basic`,
`PaperLib.NumberTheory.NumericalSemigroup.Apery`, and
`PaperLib.Combinatorics.Young.StepPoset`.

## Module Structure

- `Papers/arxiv_2604_13238.lean` — root umbrella exporting all four paper modules.
- `Papers/arxiv_2604_13238/GapPoset.lean` — grid gap values $g(x,y) = ab - ax - by$, Young diagram
  `gapDiagram a b`, poset order isomorphism `gapPosetOrderIso` onto `(YoungDiagram.StepPoset {a, b})ᵒᵈ`,
  bijection `subdiagramEquivUpperSet` between subdiagrams and upper sets, Sylvester genus count
  `card_gapDiagram`, arrow relation `gridArrow`, row projection `projRow` / antiprojection
  `antiprojRow`, kernel weight `kernelWeight`, quadratic/bilinear forms `gapQuadForm`,
  `gapRawBilin`, `gapBilinForm`, indicator `gapIndicator`, cone `decreasingCone`, and Figure 1
  witness `figure1_projections_four_five`.
- `Papers/arxiv_2604_13238/BoundaryDinv.lean` — first-quadrant grid embeddings `cellInGrid`,
  printed vs. repaired upper boundaries (`upperBoundaryPrinted` vs. `upperBoundary`), compiling
  disproofs of the Section 3.1 equation (2) typo (`erratum_eqU_*`), boundary reduction
  `reduction_to_boundary`, arrow sets `arrowSet`/`blueArrowSet`/`redArrowSet`, raw bilinear and
  quadratic deficit identities (`gapRawBilin_indicator_eq`, `gapQuadForm_indicator_eq`),
  zero-arm-guarded `WithTop ℚ` mixed cross hook slopes (`smallCrossHookSlope`,
  `largeCrossHookSlope`), `dinv`, symmetrized `crossDinv`, and blue/red partition identities.
- `Papers/arxiv_2604_13238/BilinearSum.lean` — bijections `blueCrossBijection` ($N_b(D, U_E) \simeq D_b$)
  and `redCrossBijection` ($N_r(D, U_E) \simeq D_r$, including self-loops), single-diagram
  specializations `blueSelfBijection` / `redSelfBijection` / `lem_main_bijection`, minimal-cell
  non-membership `min_cell_notMem_blueCrossCells_redCrossCells`, direct combinatorial proof of
  `thm_dinv_match` ($Q(\mathbf{1}_D) = \mathtt{dinv}(D) > 0$ for $D \neq \bot$),
  `gapBilinForm_indicator_eq_crossDinv` ($B(\mathbf{1}_D, \mathbf{1}_E) = \mathtt{dinv}(D, E)$),
  nested subdiagram bijection `nestedSubdiagramEquivNatCone` and high-rank `dinv` identity
  `gapQuadForm_sum_indicator`, Figure 2 witness `figure2_arrows_four_seven`, and Remark 1.4
  (`rmk_counterexample`, including $B'(\mathbf{1}_D, \mathbf{1}_E) = -1$).
- `Papers/arxiv_2604_13238/ConePositivity.lean` — level-set layer-cake decompositions
  `lem_decompose_strictAnti`, `lem_decompose_strictMono`, `lem_decompose`, positive
  semidefiniteness `gapBilinForm_nonneg_of_mem_decreasingCone`, $L_\infty$-norm identification
  `norm_eq_apply_gapMaxCell`, effective lower bound `gapQuadForm_ge_norm_sq_div_card`, strict
  positivity `gapQuadForm_pos_of_mem_decreasingCone_ne_zero`, combined `thm_pos_def`, $L_\infty$
  cutoff `norm_le_sqrt_mul_card_of_gapQuadForm_le`, lattice-point finiteness
  (`finite_int_decreasingCone_norm_le`, `finite_int_decreasingCone_gapQuadForm_le`,
  `finite_int_decreasingCone_gapQuadForm_eq`), Figure 3 witness `figure3_main_bijection_five_seven`,
  and non-indicator joint witness `joint_witness_four_five`.

## Main Source-to-Lean Correspondence

| Paper Reference | Main Lean Declaration(s) |
|:--- |:--- |
| Section 1 / Equation (1), poset iso | `gapDiagram`, `gapCellEquivGrid`, `gapCellEquivStepPoset`, `gapPosetOrderIso`, `subdiagramEquivUpperSet`, `card_gapDiagram` |
| Theorem 1.1 | `thm_dinv_match`, `gapQuadForm_indicator_eq_dinv`, `gapQuadForm_indicator_pos` |
| Theorem 1.2 | `gapBilinForm_indicator_eq_crossDinv` |
| Theorem 1.3 & positive definiteness | `thm_pos_def`, `gapBilinForm_nonneg_of_mem_decreasingCone`, `gapQuadForm_ge_norm_sq_div_card`, `gapQuadForm_pos_of_mem_decreasingCone_ne_zero` |
| Section 1 $q^N$ finiteness & high-rank `dinv` | `norm_le_sqrt_mul_card_of_gapQuadForm_le`, `finite_int_decreasingCone_norm_le`, `finite_int_decreasingCone_gapQuadForm_le`, `finite_int_decreasingCone_gapQuadForm_eq`, `nestedSubdiagramEquivNatCone`, `gapQuadForm_sum_indicator` |
| Remark 1.4 & Section 6 | `rmk_counterexample` |
| Section 2 & Figure 1 | `gridArrow_orientation`, `projRow`, `antiprojRow`, `projRow_mem_gridGapSet_of_le`, `figure1_projections_four_five` |
| Section 3.1 Equation (2), Equation (3), Lemma 3.1 | `upperBoundary`, `reduction_to_boundary`, `gapQuadForm_indicator_eq`, `erratum_eqU_*` |
| Section 3.2 Figure 2, Lemma 3.2, Figure 3 | `lem_main_bijection`, `blueSelfBijection`, `redSelfBijection`, `figure2_arrows_four_seven`, `figure3_main_bijection_five_seven` |
| Section 4 Lemma 4.1 & bijections | `gapRawBilin_indicator_eq`, `blueCrossBijection`, `redCrossBijection`, `card_blueCrossCells_add_redCrossCells_swap` |
| Section 5 Lemma 5.1 & joint witness | `lem_decompose_strictAnti`, `lem_decompose_strictMono`, `lem_decompose`, `norm_eq_apply_gapMaxCell`, `joint_witness_four_five` |

## Related formalizations

- **AxiomMath/quadratic-dinv (Lean 4 formalization by Yifeng Huang, Kenny Lau, and AxiomMath)** ([https://github.com/AxiomMath/quadratic-dinv](https://github.com/AxiomMath/quadratic-dinv)) — Authors' original Lean 4 / Mathlib formalization (produced with AxiomProver, documented in Kenny Lau's appendix) accompanying arXiv:2604.13238 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
- [https://github.com/Flaman55/NumericalSemigroups](https://github.com/Flaman55/NumericalSemigroups) — Independent Lean 4 formalization (NumericalSemigroups: Huang's quadratic form, its positivity, and its n-generator kernel windows) of arXiv:2604.13238.

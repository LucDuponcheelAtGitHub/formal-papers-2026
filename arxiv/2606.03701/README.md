# Polyhedral Norms and Smooth Hahn--Banach Extension (`arXiv:2606.03701`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Saikat Roy, *Polyhedral norms and smooth Hahn--Banach extension* (`arXiv:2606.03701`, `Manuscript.tex`).

## Formalization Notes

Two statement discrepancies were noted in `Manuscript.tex` (`arXiv:2606.03701`), each verified with a compiling Lean counterexample and formalized with its intended sharp statement, along with explicit nontriviality hypotheses made explicit in Lean.

### 1. Missing unit-norm condition in dual smoothness characterization (Lemma 2.3)

1. **Source location**: Lemma 2.3 (`Manuscript.tex`, lines 148–150).
2. **Note**: Lemma 2.3 states that for a finite-dimensional Banach space $Z$, $f \in \mathrm{sm}(B_{Z^*})$ if and only if $A_f = \{z_0\}$ for some unit vector $z_0 \in S_Z$. Since $A_f = \{z \in S_Z : f(z) = \|f\|\}$ is invariant under positive scalar multiplication, taking $Z = \mathbb{R}$ and $f = 2 \cdot \mathrm{id}$ yields $A_f = \{1\}$ (a singleton on $S_{\mathbb{R}}$), even though $\|f\| = 2 \neq 1$ and hence $f \notin \mathrm{sm}(B_{\mathbb{R}^*})$.
3. **Compiling Lean counterexample**: `Papers.arxiv_2606_03701.erratum_lemma_smooth_fails_without_unit_norm` in `Papers/arxiv_2606_03701/Preliminaries.lean`.
4. **Amended statements**: `Papers.arxiv_2606_03701.mem_smoothPoints_dual_iff_absNormAttainmentSet_singleton` (requiring `f ∈ Metric.sphere (0 : StrongDual ℝ Z) 1`) and `Papers.arxiv_2606_03701.mem_smoothPoints_dual_iff_norm_eq_one_and_singleton` (conjoining `‖f‖ = 1` on the right-hand side) in `Papers/arxiv_2606_03701/Preliminaries.lean`.

### 2. Coordinate-axis evaluation of the sign formula in Example 4.4

1. **Source location**: Example 4.4 (`Manuscript.tex`, lines 598–605).
2. **Note**: The closed-form formula in lines 599–600 using $\sigma = \mathrm{sgn}(yz)$ has $(2 - \sigma)(1 + \sigma) = 2$ and $(2 + \sigma)(1 - \sigma) = 2$ whenever $yz = 0$, so at $(x, y, z) = (0, 0, 1)$ it evaluates to $\frac{1}{2} \cdot 1 \cdot 2 + \frac{1}{2} \cdot 1 \cdot 2 = 2$ rather than $1$, differing from the intended piecewise Day--James norm $\mathbb{R} \oplus_\infty \ell_{2,\infty}$ stated in lines 602–605.
3. **Compiling Lean counterexample**: `Papers.arxiv_2606_03701.erratum_dayJames_sigma_formula_at_zero_zero_one` in `Papers/arxiv_2606_03701/NonpolyhedralExample.lean`.
4. **Amended definitions and theorem**: `Papers.arxiv_2606_03701.dayJamesTwoNorm`, `Papers.arxiv_2606_03701.DayJamesCyl`, and `Papers.arxiv_2606_03701.example_nonexample_nonpolyhedral` in `Papers/arxiv_2606_03701/NonpolyhedralExample.lean`, using the intended piecewise Day--James norm from lines 602–605.

### 3. Explicit nontriviality conventions (`Y ≠ ⊥` and `[Nontrivial X]`)

1. **Proposition 2.2 (`Papers.arxiv_2606_03701.isFacet_closedBall_iff_existsUnique_absNormAttainmentSet`)**: Adds `[Nontrivial X]` in `Papers/arxiv_2606_03701/Preliminaries.lean`, since in a zero-dimensional space $S_X = \emptyset$ and $B_X = \{0\}$ has no facets whereas $0 \in \mathrm{ext}(B_{X^*})$.
2. **Corollaries 1.3–1.4, Theorem 3.1, and Corollary 3.2**: `Papers.arxiv_2606_03701.forall_smooth_exists_extension_iff_extremePoints_subset`, `Papers.arxiv_2606_03701.smoothPoints_dual_eq_restrict_iff_extremePoints_subset`, `Papers.arxiv_2606_03701.restrict_mem_extremePoints_iff_absNormAttainmentSet_inter_smoothPoints`, and `Papers.arxiv_2606_03701.extremePoints_dual_eq_restrict_of_inter_smoothPoints_nonempty` in `Papers/arxiv_2606_03701/MainTheorems.lean` make explicit `(hY : Y ≠ ⊥)`, because at $Y = \perp$ the smooth-point sets $\mathrm{sm}(B_Y)$ and $\mathrm{sm}(B_{Y^*})$ are empty while $\mathrm{ext}(B_\perp) = \{0\}$ and $\mathrm{ext}(B_{\perp^*}) = \{0\}$.

## Source & Attribution

- **Title**: *Polyhedral norms and smooth Hahn-Banach extension*
- **Author(s)**: Saikat Roy
- **Copyright**: Copyright © 2026 Saikat Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.03701 (`arXiv:2606.03701v1`); DOI: https://doi.org/10.1090/proc/17812; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, theorem, proposition, lemma, corollary, example, and remark in `arXiv:2606.03701` (`Manuscript.tex`) is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external conditional hypotheses. All declarations are isolated inside `namespace Papers.arxiv_2606_03701` and stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Module Layout

- `Papers/arxiv_2606_03701.lean` — Top-level module re-exporting all formalized sections of `arXiv:2606.03701`.
- `Papers/arxiv_2606_03701/Preliminaries.lean` — Singer's extreme extension theorem (Theorem 1.1), Rockafellar's face relative-interior formula (Proposition 2.1), facet/dual-extreme bijection (Proposition 2.2), smooth points via facet relative interiors, dual smoothness (Lemma 2.3), unit-sphere supremum formula (Equation (2.1)), and the Lemma 2.3 unit-norm counterexample.
- `Papers/arxiv_2606_03701/MainTheorems.lean` — Main smooth Hahn--Banach extension theorem (Theorem 1.2 in both unit and unnormalized nonzero forms), Corollaries 1.3–1.4 (including Equation (1.1)), extreme restriction characterization (Theorem 3.1), and Corollary 3.2.
- `Papers/arxiv_2606_03701/HexagonalExamples.lean` — Hexagonal cylinder space `HexagonalCyl = (ℝ³, ‖·‖_k)`, Example 4.1, and Example 4.3.
- `Papers/arxiv_2606_03701/SequenceExamples.lean` — Example 4.2 Cases (A), (B), and (C) on `ℓ₁³` (`PiLp 1 (fun _ : Fin 3 ↦ ℝ)`) and `ℓ_∞³` (`Fin 3 → ℝ`).
- `Papers/arxiv_2606_03701/NonpolyhedralExample.lean` — Day--James cylinder space `DayJamesCyl = ℝ ⊕_∞ ℓ_{2,∞}`, Example 4.4, Remark 4.5, and the Example 4.4 sign-formula evaluation witness.

## Supporting Polyhedral Banach Infrastructure

Built directly on `PaperLib.Analysis.PolyhedralBanach.SmoothPoint` and `PaperLib.Analysis.PolyhedralBanach.SequenceBall`, reusing `StrongDual.exists_extremePoints_extension`, `Convex.IsPolytope.mem_intrinsicInterior_iff_exists_pos_combo`, `NormedSpace.mem_smoothPoints_strongDual_iff`, `NormedSpace.IsPolyhedral.submodule`, `NormedSpace.IsPolyhedral.mem_smoothPoints_iff_exists_isFacet_intrinsicInterior`, and extreme-point characterizations of finite `ℓ₁` and `ℓ_∞` unit balls.

# Generalized Norm Retrieval and Generalized Phase Retrieval in Hilbert Spaces (`arXiv:2606.12593`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gholamreza Rahimlou and Vahid Sadri, *"Generalized norm retrieval and generalized phase retrieval in Hilbert spaces"* (`g-retrieval-new.tex`, `arXiv:2606.12593`).

## Formalization Notes

The following mathematical discrepancies were identified in `g-retrieval-new.tex` (`arXiv:2606.12593`) during formalization:

1. **Section 2, Example 2.2 (lines 141–151) — Claimed g-phase retrieval fails**:
   - **Statement in source**: For `H = ℝ³` and `Λ₁ x = (x₁, 0, 0)`, `Λ₂ x = (0, x₂, 0)`, `Λ₃ x = (0, 0, x₃)`, `Λ₄ x = (0, 0, x₁ + x₂ + x₃)`, the source states that `{Λ₁, Λ₂, Λ₃, Λ₄}` performs both g-norm retrieval and g-phase retrieval with `λ = ±1`.
   - **Mathematical issue**: While `‖Λᵢ x‖ = ‖Λᵢ y‖` for `i = 1, 2, 3` forces `|xᵢ| = |yᵢ|` and hence `‖x‖ = ‖y‖` (so the family does perform g-norm retrieval), the fourth condition `|x₁ + x₂ + x₃| = |y₁ + y₂ + y₃|` does not rule out relative sign changes when `x₁ + x₂ = 0`. Specifically, `x = (1, -1, -2)` and `y = (1, -1, 2)` satisfy `‖Λᵢ x‖ = ‖Λᵢ y‖` for all `i ∈ {1, 2, 3, 4}` (`1, 1, 2, 2`), yet `x ≠ ±y`.
   - **Formalization**: `Papers.arxiv_2606_12593.example2_isGNormRetrieval` confirms g-norm retrieval, while `Papers.arxiv_2606_12593.example2_not_isGPhaseRetrieval` disproves g-phase retrieval in [`Examples.lean`](Papers/arxiv_2606_12593/Examples.lean).

2. **Section 2, Example 2.3 (lines 152–159) — Claimed failure of g-norm retrieval is false**:
   - **Statement in source**: For `H = ℝ³` and `Λ₁(x₁, x₂, x₃) = (x₃, x₁, x₂)`, `Λ₂(x₁, x₂, x₃) = (x₁, 0, x₂)`, the source asserts that `{Λ₁, Λ₂}` does not perform g-norm retrieval or g-phase retrieval.
   - **Mathematical issue**: `Λ₁` is a cyclic coordinate permutation on `ℝ³` and therefore an orthogonal isometry (`‖Λ₁ x‖² = x₃² + x₁² + x₂² = ‖x‖²` for every `x ∈ ℝ³`). Consequently, `‖Λ₁ x‖ = ‖Λ₁ y‖` immediately implies `‖x‖ = ‖y‖`, so `{Λ₁, Λ₂}` does perform g-norm retrieval (while still failing g-phase retrieval, e.g. at `x = (1, 0, 0)` and `y = (0, 1, 0)`).
   - **Formalization**: `Papers.arxiv_2606_12593.example3_isGNormRetrieval` proves g-norm retrieval and `Papers.arxiv_2606_12593.example3_not_isGPhaseRetrieval` confirms failure of g-phase retrieval in [`Examples.lean`](Papers/arxiv_2606_12593/Examples.lean).

3. **Section 2, Theorem 2.5 (lines 239–245) — Codomain `ℂ` vs. `ℝ` for `ℝ`-linear operators**:
   - **Statement in source**: Theorem 2.5 is stated for `Λ = {Λᵢ ∈ ℬ(ℝⁿ, ℂ)}_{i ∈ I}` (with `ℝⁿ` a real Hilbert space, so `Λᵢ` is `ℝ`-linear), assuming every `Λᵢ^*` is surjective and `span{Λᵢ^*(ℂ)}_{i ∈ I₁}ᗮ ⟂ span{Λᵢ^*(ℂ)}_{i ∈ I₂}ᗮ` for every partition `{I₁, I₂}` of `I`.
   - **Mathematical issue**: For `Λᵢ ∈ ℬ(ℝⁿ, ℂ)`, the Riesz representation in the proof (`Λᵢ x = ⟨x, zᵢ⟩` for a single vector `zᵢ ∈ ℝⁿ`) only holds when the codomain is `ℝ` (over `ℂ`, `Λᵢ x = ⟨x, uᵢ⟩ + i ⟨x, vᵢ⟩` has two real components). Over `ℬ(ℝ², ℂ)`, the single operator `Λ₀(x₁, x₂) = x₁ + 2 i x₂` has surjective adjoint `Λ₀^*(a + b i) = (a, 2 b)`, satisfies the partition-orthogonality hypothesis vacuously (since `ker Λ₀ = {0}`), yet `‖Λ₀(2, 0)‖ = 2 = ‖Λ₀(0, 1)‖` while `‖(2, 0)‖ = 2 ≠ 1 = ‖(0, 1)‖`.
   - **Formalization**: `Papers.arxiv_2606_12593.counterexample_th5_complex` in [`Examples.lean`](Papers/arxiv_2606_12593/Examples.lean) disproves the statement over `ℬ(ℝ², ℂ)`; `Papers.arxiv_2606_12593.isGNormRetrieval_of_orthogonal_span_adjoint_real` and `Papers.arxiv_2606_12593.isGNormRetrieval_of_orthogonal_span_adjoint_euclidean` in [`EuclideanStability.lean`](Papers/arxiv_2606_12593/EuclideanStability.lean) prove the amended theorem for real-codomain operators `Λᵢ ∈ ℬ(H, ℝ)`.

4. **Section 2, Theorem 2.6 (lines 249–272) — Condition `(3)` fails over `ℬ(ℝⁿ, ℂ)` and finite index set**:
   - **Statement in source**: Condition `(3)` of Theorem 2.6 asserts that for `Λ = {Λᵢ ∈ ℬ(ℝⁿ, ℂ)}_{i ∈ I}`, any `ε ≠ 0`, and any `0 ≠ h ∈ ℂ` (with `Λᵢ^*` surjective), `R_{h,ε}(x, y) ≥ C₀ ‖x‖² ‖y‖²` for some `C₀ > 0`.
   - **Mathematical issue**: Over `ℬ(ℝ², ℂ)`, the single operator `Λ₀(x₁, x₂) = x₁ + i x₂` is an isometric isomorphism (hence performs g-norm retrieval and has surjective adjoint), yet for `h = 1 ∈ ℂ \ {0}`, `Λ₀^*(1) = (1, 0)`. Choosing `x = (0, 1)` and `y = (√3 / 2, 1 / 2)` with `ε = 1 / 2` gives `⟨x, y⟩ - ε ‖x‖ ‖y‖ = 0` and `⟨Λ₀^*(1), x⟩ = 0`, so `R_{1, 1/2}(x, y) = 0` while `‖x‖² ‖y‖² = 1`.
   - **Formalization**: `Papers.arxiv_2606_12593.counterexample_th6_complex` in [`Examples.lean`](Papers/arxiv_2606_12593/Examples.lean) disproves `(3)` over `ℬ(ℝ², ℂ)`; `Papers.arxiv_2606_12593.isGNormRetrieval_tfae_real` in [`EuclideanStability.lean`](Papers/arxiv_2606_12593/EuclideanStability.lean) proves the repaired equivalence `(1) ↔ (2) ↔ (3)` for `Λᵢ ∈ ℬ(ℝⁿ, ℝ)` (dropping the superfluous surjective-adjoint condition). In addition, `isGNormRetrieval_tfae_real` assumes `[Fintype ι]` so that the sum in `retrievalResidual` is finite and continuous on the compact product of unit spheres `S × S` (the source paper only explicitly states finiteness `|I| < ∞` in Theorem 2.7).

5. **Section 2, Theorem 2.7 / final stability theorem (lines 274–332) — Quantifier order in `(3) → (1)`**:
   - **Statement in source**: The stability theorem states that if `Λ = {Λᵢ ∈ ℬ(ℝⁿ, ℂ)}_{i ∈ I}` (`|I| < ∞`) is g-norm retrievable, g-Bessel, and has surjective `Λᵢ^*`, then there exists `λ > 0` such that every `Θ` with `max_{i ∈ I} ‖Λᵢ - Θᵢ‖ < λ` is also g-norm retrievable.
   - **Mathematical issue**:
     1. Over `ℬ(ℝ², ℂ)`, the isometric operator `Λ₀(x₁, x₂) = x₁ + i x₂` satisfies all hypotheses, yet for every `λ > 0`, `Θ₀(x₁, x₂) = (1 + λ / 2) x₁ + i x₂` has `‖Λ₀ - Θ₀‖ = λ / 2 < λ` and maps `(1, 0)` and `(0, 1 + λ / 2)` to vectors of equal norm `1 + λ / 2` despite distinct norms.
     2. Even over `ℬ(ℝⁿ, ℝ)` for `n ≥ 2`, the proof fixes a *single* `(ε, h)` (`ε ≠ 0`, `h ≠ 0`) to obtain `R'_{h,ε}(x, y) > 0` for all `x, y ≠ 0`, whereas condition `(3)` of Theorem 2.6 requires `R'_{h,ε}(x, y) ≥ C₀' ‖x‖² ‖y‖²` for *every* `ε ≠ 0` and `h ≠ 0` (to cover `ε = ⟨x, y⟩ / (‖x‖ ‖y‖)` for arbitrary non-orthogonal `x, y`). Indeed, for the Parseval g-frame `Λ₁(x₁, x₂) = x₁`, `Λ₂(x₁, x₂) = x₂` on `ℝ²` and any `λ > 0`, the perturbation `Θ₁(x₁, x₂) = x₁`, `Θ₂(x₁, x₂) = (λ / 2) x₁ + x₂` satisfies `maxᵢ ‖Λᵢ - Θᵢ‖ = λ / 2 < λ`, yet `‖Θᵢ(1, 0)‖ = ‖Θᵢ(1, -λ)‖` for `i = 1, 2` while `‖(1, 0)‖ = 1 ≠ √(1 + λ²) = ‖(1, -λ)‖`.
   - **Formalization**: `Papers.arxiv_2606_12593.counterexample_stability_complex` and `Papers.arxiv_2606_12593.counterexample_stability_real` in [`Examples.lean`](Papers/arxiv_2606_12593/Examples.lean) verify both counterexamples; `Papers.arxiv_2606_12593.stability_retrievalResidual_real` in [`EuclideanStability.lean`](Papers/arxiv_2606_12593/EuclideanStability.lean) proves the valid quantitative coercivity preservation of `R'_{h,ε}` for any fixed `(ε, h)`, and `Papers.arxiv_2606_12593.stability_isGNormRetrieval_real_of_le_one` proves full g-norm retrieval stability in dimension `n ≤ 1`.

## Source & Attribution

- **Title**: *Generalized norm retrieval and generalized phase retrieval in Hilbert spaces*
- **Author(s)**: Gholamreza Rahimlou, Vahid Sadri
- **Copyright**: Copyright © 2026 Gholamreza Rahimlou, Vahid Sadri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.12593 (`arXiv:2606.12593v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, remark, example, and theorem in `g-retrieval-new.tex` is formalized in `namespace Papers.arxiv_2606_12593` on canonical `Mathlib` and `PaperLib` inner-product and g-frame carriers (`InnerProductSpace.IsGBesselWithBound`, `InnerProductSpace.IsGFrameWithBounds`, `InnerProductSpace.IsTightGFrameWithBound`, `EuclideanSpace ℝ (Fin n)`). All proofs are verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where statements in Section 2 of the preprint fail as written (specifically, g-phase retrieval in Example 2.2, g-norm retrieval in Example 2.3, codomain `ℂ` vs. `ℝ` in Theorems 2.5 and 2.6, and full g-norm retrieval stability in dimension `n ≥ 2` in Theorem 2.7), this formalization provides both compiling counterexamples on genuine Euclidean carriers and sharp amended theorems; see `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2606_12593.lean`](Papers/arxiv_2606_12593/): Umbrella module importing and re-exporting all submodules below.
- [`Defs.lean`](Papers/arxiv_2606_12593/Defs.lean): Definitions of generalized phase retrieval (`IsGPhaseRetrieval`) and generalized norm retrieval (`IsGNormRetrieval`), tight g-frame implication, and g-frame / g-Bessel perturbation bounds.
- [`GeneralHilbert.lean`](Papers/arxiv_2606_12593/GeneralHilbert.lean): General inner-product / Hilbert space characterizations: invertible right-composition invariance, partition-orthogonal complement necessity, Hilbert-space tight/commuting corollaries, and non-orthogonal adjoint witnesses.
- [`EuclideanStability.lean`](Papers/arxiv_2606_12593/EuclideanStability.lean): Finite-dimensional Euclidean results: Remark 2.1, sharp real-codomain sufficiency and equivalence characterizations (Theorems 2.5 and 2.6), quantitative coercivity stability of the retrieval residual, and low-dimensional (`n ≤ 1`) g-norm retrieval stability.
- [`Examples.lean`](Papers/arxiv_2606_12593/Examples.lean): Worked formalizations of Examples 2.1–2.4 on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`, together with explicit Euclidean counterexamples for all Section 2 formalization notes.

## Paper-to-Lean Correspondence

| Paper Location (`g-retrieval-new.tex`) | Lean Declaration (`Papers.arxiv_2606_12593.*`) | Module |
|---|---|---|
| Section 1, Def. 1.1 & Def. 1.2 | `InnerProductSpace.IsGFrameWithBounds`, `InnerProductSpace.IsTightGFrameWithBound` (imported from `PaperLib.Analysis.GeneralizedFrame.Defs`) | [`Defs.lean`](Papers/arxiv_2606_12593/Defs.lean) |
| Section 1, Lemma 1.1 (lines 102–109) | `gFrame_perturbation`, `gBessel_perturbation` | [`Defs.lean`](Papers/arxiv_2606_12593/Defs.lean) |
| Section 2, Def. 2.1–2.2 (lines 113–118) | `IsGPhaseRetrieval`, `IsGNormRetrieval` | [`Defs.lean`](Papers/arxiv_2606_12593/Defs.lean) |
| Section 2, Basic implications (lines 119–123) | `IsGPhaseRetrieval.isGNormRetrieval`, `IsTightGFrameWithBound.isGNormRetrieval`, `IsTightGFrame.isGNormRetrieval` | [`Defs.lean`](Papers/arxiv_2606_12593/Defs.lean) |
| Section 2, Example 2.1 (lines 124–140) | `example1Family`, `example1_isGFrameWithBounds`, `example1_isGPhaseRetrieval`, `example1_isGNormRetrieval` | [`Examples.lean`](Papers/arxiv_2606_12593/Examples.lean) |
| Section 2, Example 2.2 (lines 141–151) | `example2Family`, `example2_isGFrameWithBounds`, `example2_isGNormRetrieval`, `example2_not_isGPhaseRetrieval` (see `## Formalization Notes`) | [`Examples.lean`](Papers/arxiv_2606_12593/Examples.lean) |
| Section 2, Example 2.3 (lines 152–159) | `example3Family`, `example3_isGFrameWithBounds`, `example3_not_isGPhaseRetrieval`, `example3_isGNormRetrieval` (see `## Formalization Notes`) | [`Examples.lean`](Papers/arxiv_2606_12593/Examples.lean) |
| Section 2, Example 2.4 (lines 160–167) | `example4Family`, `example4_isTightGFrameWithBound`, `example4_isGNormRetrieval`, `example4_not_isGPhaseRetrieval` | [`Examples.lean`](Papers/arxiv_2606_12593/Examples.lean) |
| Section 2, Theorem 2.1 (lines 168–173) | `isGNormRetrieval_of_forall_comp_unit` | [`GeneralHilbert.lean`](Papers/arxiv_2606_12593/GeneralHilbert.lean) |
| Section 2, Lemma 2.1 (lines 174–191) | `exists_norm_eq_one_smul_of_forall_unit_norm_eq` | [`GeneralHilbert.lean`](Papers/arxiv_2606_12593/GeneralHilbert.lean) |
| Section 2, Theorem 2.2 (lines 192–206) | `isGPhaseRetrieval_tfae` | [`GeneralHilbert.lean`](Papers/arxiv_2606_12593/GeneralHilbert.lean) |
| Section 2, Theorem 2.3 (lines 207–215) | `mem_orthogonal_span_iUnion_range_adjoint_iff`, `isGNormRetrieval_orthogonal_span_adjoint`, `isGNormRetrieval_orthogonal_span_adjoint_euclidean` | [`GeneralHilbert.lean`](Papers/arxiv_2606_12593/GeneralHilbert.lean) |
| Section 2, Hilbert-space corollaries (lines 216–228) | `isTightGFrame_orthogonal_span_adjoint`, `isGFrame_comm_ringInverse_orthogonal_span_adjoint` | [`GeneralHilbert.lean`](Papers/arxiv_2606_12593/GeneralHilbert.lean) |
| Section 2, Theorem 2.4 (lines 229–237) | `exists_inner_adjoint_mul_ne_zero`, `exists_inner_adjoint_mul_ne_zero_euclidean` | [`GeneralHilbert.lean`](Papers/arxiv_2606_12593/GeneralHilbert.lean) |
| Section 2, Theorem 2.5 (lines 239–245) | `isGNormRetrieval_of_orthogonal_span_adjoint_real`, `isGNormRetrieval_of_orthogonal_span_adjoint_euclidean` (repaired over `ℬ(ℝ^n, ℝ)`; see `## Formalization Notes`) | [`EuclideanStability.lean`](Papers/arxiv_2606_12593/EuclideanStability.lean) |
| Section 2, Remark 2.1 (lines 246–248) | `injective_of_surjective_adjoint` | [`EuclideanStability.lean`](Papers/arxiv_2606_12593/EuclideanStability.lean) |
| Section 2, Theorem 2.6 (lines 249–272) | `retrievalResidual`, `isGNormRetrieval_tfae_real` (repaired over `ℬ(ℝ^n, ℝ)` with `[Fintype ι]`; see `## Formalization Notes`) | [`EuclideanStability.lean`](Papers/arxiv_2606_12593/EuclideanStability.lean) |
| Section 2, Theorem 2.7 (stability, lines 274–332) | `stability_retrievalResidual_real`, `stability_isGNormRetrieval_real_of_le_one` (see `## Formalization Notes`) | [`EuclideanStability.lean`](Papers/arxiv_2606_12593/EuclideanStability.lean) |

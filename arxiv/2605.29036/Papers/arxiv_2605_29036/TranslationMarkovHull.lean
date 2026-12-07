module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Pitcho, "On the existence of
   Markovian measures on continuous paths", arXiv:2605.29036v2 (v4),
   https://arxiv.org/abs/2605.29036. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2605_29036.DisintegrationContinuity
public import Papers.arxiv_2605_29036.StrongMarkovHull
public import Papers.arxiv_2605_29036.TranslationInvariant

import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Markov Hulls of Translation-Invariant Path Measures, Euclidean Lipschitz Paths, and Witnesses

Formalization of Corollary 1.5, Example 1.3 on `Y = ℝ^d`
(`EuclideanSpace ℝ (Fin d)`), an explicit non-Markovian translation-invariant witness in the
intended domain `(ℝ, volume, lipschitzPathSpace 1)` for Theorems 1.2 & 1.4 and Corollary 1.5, and
a counterexample demonstrating the necessity of the exhaustion condition `⋃ n, D_n = D` in subset
orderings of Jules Pitcho, *On the existence of Markovian measures on continuous paths*
(`arXiv:2605.29036v2`), proved under standard Lean axioms.

## Main declarations

- **Markov hulls of translation-invariant path measures**:
  `markovHull_nonempty_and_strongMarkov_of_isLeftInvariantMeasure`,
  `markovHull_nonempty_and_strongMarkov_of_isRightInvariantMeasure`,
  `markovHull_nonempty_and_strongMarkov_of_left_or_right_invariant`,
  `markovHull_nonempty_and_strongMarkov_of_isAddLeftInvariantMeasure`,
  `markovHull_nonempty_and_strongMarkov_of_isAddRightInvariantMeasure`.
- **Euclidean `L`-Lipschitz path spaces (`Y = ℝ^d`)**:
  `isAddLeftInvariant_euclideanLipschitzPathSpace`,
  `not_pretransitive_addLeftTranslatePath_euclideanLipschitzPathSpace`,
  `isMarkovRegular_euclideanLipschitzPathSpace`,
  `markovHull_nonempty_and_strongMarkov_euclideanLipschitzPathSpace`,
  `exists_isAddLeftInvariantMeasure_euclideanLipschitzPathSpace`.
- **Non-Markovian translation-invariant witness on `lipschitzPathSpace 1`**:
  `branchPosPath`, `branchNegPath`, `branchingDriftMeasure`,
  `isAddLeftInvariantMeasure_branchingDriftMeasure`, `isMarkovRegular_branchingDriftMeasure`,
  `not_isMarkovMeasure_branchingDriftMeasure`, `not_isStrongMarkovMeasure_branchingDriftMeasure`,
  `exists_strongMarkov_mem_markovHull_ne_branchingDriftMeasure`.
- **Counterexample to non-exhaustive subset sequences**:
  `markovOp_branchingDriftMeasure_of_nonneg`, `markovOpFinset_branchingDriftMeasure_of_nonneg`,
  `exists_nonexhaustive_subset_seq_not_strongMarkov`.

## Source correspondence

Source: `markov_measure_v4.tex` (`arXiv:2605.29036v2`),
Section 1.3.6 (line 364), Section 1.3.9 (`\label{cor_inv}`, lines 390–392, and Example 1.3,
lines 382–384), and Section 6.5 (`\label{def_markov_D-hull}`, lines 2126–2129).

## Formalization Notes

- In `markov_measure_v4.tex` (`arXiv:2605.29036v2`, Example 1.3, lines 382–384, and Section 7.1,
  lines 2306–2311), the additive translation action of `Y = ℝ^d` on `L`-Lipschitz paths (`L > 0`)
  is stated to be transitive. For every `d > 0` and `L > 0`, `euclideanLipschitzPathSpace d L` is
  setwise translation-invariant (`isAddLeftInvariant_euclideanLipschitzPathSpace`) while additive
  translation is not transitive
  (`not_pretransitive_addLeftTranslatePath_euclideanLipschitzPathSpace`); setwise invariance
  suffices for Markov regularity (`isMarkovRegular_euclideanLipschitzPathSpace`) and strong-Markov
  hull existence (`markovHull_nonempty_and_strongMarkov_euclideanLipschitzPathSpace`).
- In `markov_measure_v4.tex` (`arXiv:2605.29036v2`, Section 1.3.6, line 364, and Definition
  `\label{def_markov_D-hull}`, lines 2126–2129), sequences `(D_N)` in a countable dense subset
  `D ⊆ ℝ` are specified by cardinality and monotonicity without explicitly stating exhaustion
  `⋃ N, D_N = D` (used in Step 2 of `\label{lem_markov_all_times}`, lines 2186–2197). Without
  exhaustion, `D = Set.range (Rat.cast : ℚ → ℝ)` and `D_n = {1, …, n + 1} ⊆ D` leave the
  Markov-regular translation-invariant measure `branchingDriftMeasure` fixed under `M_{D_n}` for
  every `n`, while `branchingDriftMeasure` is neither Markov nor strong Markov
  (`exists_nonexhaustive_subset_seq_not_strongMarkov`).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_29036

open MeasureTheory ProbabilityTheory Filter Function Set TopologicalSpace Topology
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported Uniformity

/-! ### 1. Strong-Markov Hulls for Translation-Invariant Path Measures -/

section MultiplicativeTranslationHull

variable {Y : Type*} [TopologicalSpace Y] [Group Y] [IsTopologicalGroup Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Every left-translation-invariant `η ∈ ℳ_μ(Γ)` on a gluing-closed, left-invariant admissible
path space `Γ` with respect to a left Haar measure `μ` on `Y` has a nonempty Markov hull whose
elements all satisfy the strong Markov property. -/
theorem markovHull_nonempty_and_strongMarkov_of_isLeftInvariantMeasure
    (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (hΓ_inv : Γ.IsLeftInvariant)
    (μ : VagueRadon Y) [Measure.IsHaarMeasure μ.toMeasure] {η : MuInvariantMeasure Γ μ}
    (hη : IsLeftInvariantMeasure Γ hΓ_inv μ η) :
    (markovHull Γ hΓ μ η).Nonempty ∧
      ∀ ηBar ∈ markovHull Γ hΓ μ η, IsStrongMarkovMeasure Γ hΓ μ ηBar :=
  markovHull_nonempty_and_strongMarkov
    (isMarkovRegular_of_isLeftInvariantMeasure Γ hΓ hΓ_inv μ hη)

/-- Every right-translation-invariant `η ∈ ℳ_μ(Γ)` on a gluing-closed, right-invariant admissible
path space `Γ` with respect to a right Haar measure `μ` on `Y` has a nonempty Markov hull whose
elements all satisfy the strong Markov property. -/
theorem markovHull_nonempty_and_strongMarkov_of_isRightInvariantMeasure
    (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (hΓ_inv : Γ.IsRightInvariant)
    (μ : VagueRadon Y) [Measure.IsMulRightInvariant μ.toMeasure]
    [Measure.IsOpenPosMeasure μ.toMeasure] {η : MuInvariantMeasure Γ μ}
    (hη : IsRightInvariantMeasure Γ hΓ_inv μ η) :
    (markovHull Γ hΓ μ η).Nonempty ∧
      ∀ ηBar ∈ markovHull Γ hΓ μ η, IsStrongMarkovMeasure Γ hΓ μ ηBar :=
  markovHull_nonempty_and_strongMarkov
    (isMarkovRegular_of_isRightInvariantMeasure Γ hΓ hΓ_inv μ hη)

/-- If a `μ`-invariant Radon path measure `η` on a gluing-closed admissible path space `Γ` over a
locally compact second-countable Hausdorff topological group `Y` is either left-invariant with
respect to a left Haar measure `μ` or right-invariant with respect to a right Haar measure `μ`,
then `markovHull Γ hΓ μ η` is nonempty and every element satisfies `IsStrongMarkovMeasure`. -/
theorem markovHull_nonempty_and_strongMarkov_of_left_or_right_invariant
    (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y)
    {η : MuInvariantMeasure Γ μ}
    (h : (∃ (_ : Measure.IsHaarMeasure μ.toMeasure) (hΓ_L : Γ.IsLeftInvariant),
          IsLeftInvariantMeasure Γ hΓ_L μ η) ∨
        (∃ (_ : Measure.IsMulRightInvariant μ.toMeasure)
          (_ : Measure.IsOpenPosMeasure μ.toMeasure) (hΓ_R : Γ.IsRightInvariant),
          IsRightInvariantMeasure Γ hΓ_R μ η)) :
    (markovHull Γ hΓ μ η).Nonempty ∧
      ∀ ηBar ∈ markovHull Γ hΓ μ η, IsStrongMarkovMeasure Γ hΓ μ ηBar :=
  markovHull_nonempty_and_strongMarkov (isMarkovRegular_of_left_or_right_invariant Γ hΓ μ h)

end MultiplicativeTranslationHull

section AdditiveTranslationHull

variable {Y : Type*} [AddGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Every additively left-invariant `η ∈ ℳ_μ(Γ)` on a gluing-closed, additively left-invariant
admissible path space `Γ` with respect to an additive left Haar measure `μ` on `Y` has a nonempty
Markov hull whose elements all satisfy the strong Markov property. -/
theorem markovHull_nonempty_and_strongMarkov_of_isAddLeftInvariantMeasure
    (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (hΓ_inv : Γ.IsAddLeftInvariant)
    (μ : VagueRadon Y) [Measure.IsAddHaarMeasure μ.toMeasure] {η : MuInvariantMeasure Γ μ}
    (hη : IsAddLeftInvariantMeasure Γ hΓ_inv μ η) :
    (markovHull Γ hΓ μ η).Nonempty ∧
      ∀ ηBar ∈ markovHull Γ hΓ μ η, IsStrongMarkovMeasure Γ hΓ μ ηBar :=
  markovHull_nonempty_and_strongMarkov
    (isMarkovRegular_of_isAddLeftInvariantMeasure Γ hΓ hΓ_inv μ hη)

/-- Every additively right-invariant `η ∈ ℳ_μ(Γ)` on a gluing-closed, additively right-invariant
admissible path space `Γ` with respect to an additive right Haar measure `μ` on `Y` has a nonempty
Markov hull whose elements all satisfy the strong Markov property. -/
theorem markovHull_nonempty_and_strongMarkov_of_isAddRightInvariantMeasure
    (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (hΓ_inv : Γ.IsAddRightInvariant)
    (μ : VagueRadon Y) [Measure.IsAddRightInvariant μ.toMeasure]
    [Measure.IsOpenPosMeasure μ.toMeasure] {η : MuInvariantMeasure Γ μ}
    (hη : IsAddRightInvariantMeasure Γ hΓ_inv μ η) :
    (markovHull Γ hΓ μ η).Nonempty ∧
      ∀ ηBar ∈ markovHull Γ hΓ μ η, IsStrongMarkovMeasure Γ hΓ μ ηBar :=
  markovHull_nonempty_and_strongMarkov
    (isMarkovRegular_of_isAddRightInvariantMeasure Γ hΓ hΓ_inv μ hη)

end AdditiveTranslationHull

/-! ### 2. Euclidean `L`-Lipschitz Path Spaces on `ℝ^d` -/

section EuclideanLipschitzHull

/-- Setwise additive translation invariance of `euclideanLipschitzPathSpace d L` for all `d : ℕ`
and `L : ℝ≥0`. -/
theorem isAddLeftInvariant_euclideanLipschitzPathSpace (d : ℕ) (L : ℝ≥0) :
    (euclideanLipschitzPathSpace d L).IsAddLeftInvariant := by
  rw [AdmissiblePathSpace.isAddLeftInvariant_iff]
  intro y γ hγ
  rw [mem_euclideanLipschitzPathSpace_iff] at hγ ⊢
  intro s₁ s₂
  simpa [edist_dist, dist_add_left] using hγ s₁ s₂

/-- For `d > 0` and `L > 0`, additive translation by `EuclideanSpace ℝ (Fin d)` is not transitive
on `euclideanLipschitzPathSpace d L`. -/
theorem not_pretransitive_addLeftTranslatePath_euclideanLipschitzPathSpace {d : ℕ} (hd : 0 < d)
    {L : ℝ≥0} (hL : 0 < L) :
    ∃ γ₁ γ₂ : euclideanLipschitzPathSpace d L,
      ∀ y : EuclideanSpace ℝ (Fin d), addLeftTranslatePath y γ₁.1 ≠ γ₂.1 := by
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i₀
  let v : EuclideanSpace ℝ (Fin d) := (L : ℝ) • e₀
  have hv_norm : ‖v‖ = (L : ℝ) := by
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg L.coe_nonneg]
  let γ₁ : euclideanLipschitzPathSpace d L :=
    ⟨ContinuousMap.const ℝ 0,
      mem_euclideanLipschitzPathSpace_iff.mpr ((LipschitzWith.const 0).weaken zero_le)⟩
  let γ₂ : euclideanLipschitzPathSpace d L :=
    ⟨⟨fun s ↦ s • v, continuous_id.smul continuous_const⟩,
      mem_euclideanLipschitzPathSpace_iff.mpr <| LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
        simp only [ContinuousMap.coe_mk, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
          hv_norm]
        exact le_of_eq (mul_comm _ _)⟩
  refine ⟨γ₁, γ₂, fun y hy ↦ (NNReal.coe_pos.mpr hL).ne' ?_⟩
  have hy0 : y = 0 := by
    simpa [γ₁, γ₂] using congrArg (fun f : C(ℝ, EuclideanSpace ℝ (Fin d)) ↦ f 0) hy
  have hy1 := congrArg (fun f : C(ℝ, EuclideanSpace ℝ (Fin d)) ↦ (f 1).ofLp i₀) hy
  simpa [hy0, γ₁, γ₂, v, e₀] using hy1.symm

/-- Every additively translation-invariant `volume`-invariant Radon path measure on
`euclideanLipschitzPathSpace d L` is Markov regular. -/
theorem isMarkovRegular_euclideanLipschitzPathSpace (d : ℕ) (L : ℝ≥0)
    {η : MuInvariantMeasure (euclideanLipschitzPathSpace d L)
      (VagueRadon.ofRegular (volume : Measure (EuclideanSpace ℝ (Fin d))))}
    (hη : IsAddLeftInvariantMeasure (euclideanLipschitzPathSpace d L)
      (isAddLeftInvariant_euclideanLipschitzPathSpace d L)
      (VagueRadon.ofRegular (volume : Measure (EuclideanSpace ℝ (Fin d)))) η) :
    IsMarkovRegular (euclideanLipschitzPathSpace d L)
      (isGluingClosed_euclideanLipschitzPathSpace d L)
      (VagueRadon.ofRegular (volume : Measure (EuclideanSpace ℝ (Fin d)))) η := by
  have _ : Measure.IsAddHaarMeasure
      (VagueRadon.ofRegular (volume : Measure (EuclideanSpace ℝ (Fin d)))).toMeasure := by
    rw [VagueRadon.toMeasure_ofRegular]; infer_instance
  exact isMarkovRegular_of_isAddLeftInvariantMeasure (euclideanLipschitzPathSpace d L)
    (isGluingClosed_euclideanLipschitzPathSpace d L)
    (isAddLeftInvariant_euclideanLipschitzPathSpace d L) _ hη

/-- For every additively translation-invariant `volume`-invariant Radon path measure `η` on
`euclideanLipschitzPathSpace d L`, `markovHull` is nonempty and every element satisfies
`IsStrongMarkovMeasure`. -/
theorem markovHull_nonempty_and_strongMarkov_euclideanLipschitzPathSpace (d : ℕ) (L : ℝ≥0)
    {η : MuInvariantMeasure (euclideanLipschitzPathSpace d L)
      (VagueRadon.ofRegular (volume : Measure (EuclideanSpace ℝ (Fin d))))}
    (hη : IsAddLeftInvariantMeasure (euclideanLipschitzPathSpace d L)
      (isAddLeftInvariant_euclideanLipschitzPathSpace d L)
      (VagueRadon.ofRegular (volume : Measure (EuclideanSpace ℝ (Fin d)))) η) :
    (markovHull (euclideanLipschitzPathSpace d L)
      (isGluingClosed_euclideanLipschitzPathSpace d L)
      (VagueRadon.ofRegular (volume : Measure (EuclideanSpace ℝ (Fin d)))) η).Nonempty ∧
      ∀ ηBar ∈ markovHull (euclideanLipschitzPathSpace d L)
        (isGluingClosed_euclideanLipschitzPathSpace d L)
        (VagueRadon.ofRegular (volume : Measure (EuclideanSpace ℝ (Fin d)))) η,
        IsStrongMarkovMeasure (euclideanLipschitzPathSpace d L)
          (isGluingClosed_euclideanLipschitzPathSpace d L)
          (VagueRadon.ofRegular (volume : Measure (EuclideanSpace ℝ (Fin d)))) ηBar :=
  markovHull_nonempty_and_strongMarkov (isMarkovRegular_euclideanLipschitzPathSpace d L hη)

/-- Non-vacuity witness: pushing Lebesgue measure on `EuclideanSpace ℝ (Fin d)` forward along
constant paths yields an additively translation-invariant `volume`-invariant Radon measure on
`euclideanLipschitzPathSpace d L` for every `d : ℕ` and `L : ℝ≥0`. -/
theorem exists_isAddLeftInvariantMeasure_euclideanLipschitzPathSpace (d : ℕ) (L : ℝ≥0) :
    ∃ η : MuInvariantMeasure (euclideanLipschitzPathSpace d L)
        (VagueRadon.ofRegular (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      IsAddLeftInvariantMeasure (euclideanLipschitzPathSpace d L)
        (isAddLeftInvariant_euclideanLipschitzPathSpace d L)
        (VagueRadon.ofRegular (volume : Measure (EuclideanSpace ℝ (Fin d)))) η := by
  let Γ := euclideanLipschitzPathSpace d L
  let constPath : EuclideanSpace ℝ (Fin d) → Γ := fun x ↦
    ⟨ContinuousMap.const ℝ x,
      mem_euclideanLipschitzPathSpace_iff.mpr ((LipschitzWith.const x).weaken zero_le)⟩
  have hconst_cont : Continuous constPath :=
    Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst) _
  let ν : Measure Γ := (volume : Measure (EuclideanSpace ℝ (Fin d))).map constPath
  have _ : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    rw [Measure.map_apply hconst_cont.measurable hK.isClosed.measurableSet]
    have hsub : constPath ⁻¹' K ⊆ Γ.evalAt 0 '' K := fun x hx ↦ ⟨constPath x, hx, rfl⟩
    exact (measure_mono hsub).trans_lt (hK.image (Γ.continuous_evalAt 0)).measure_lt_top⟩
  let η : MuInvariantMeasure Γ
      (VagueRadon.ofRegular (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    ⟨VagueRadon.ofMeasure ν, fun t ↦ by
      simp only [VagueRadon.toMeasure_ofMeasure, VagueRadon.toMeasure_ofRegular, ν]
      rw [Measure.map_map (Γ.measurable_evalAt t) hconst_cont.measurable,
        show Γ.evalAt t ∘ constPath = id from rfl, Measure.map_id]⟩
  refine ⟨η, isAddLeftInvariantMeasure_iff.mpr fun y ↦ ?_⟩
  have htr_meas : Measurable
      (Γ.addLeftTranslate (isAddLeftInvariant_euclideanLipschitzPathSpace d L) y) :=
    (((ContinuousMap.continuous_postcomp ⟨fun z ↦ y + z, continuous_const_add y⟩).comp
      continuous_subtype_val).subtype_mk _).measurable
  simp only [η, MuInvariantMeasure.toMeasure_mk, VagueRadon.toMeasure_ofMeasure, ν]
  rw [Measure.map_map htr_meas hconst_cont.measurable,
    show Γ.addLeftTranslate (isAddLeftInvariant_euclideanLipschitzPathSpace d L) y ∘ constPath =
      constPath ∘ (y + ·) from by ext x s; rfl,
    ← Measure.map_map hconst_cont.measurable (continuous_const_add y).measurable,
    map_add_left_eq_self volume y]

end EuclideanLipschitzHull

/-! ### 3. Non-Markovian Translation-Invariant Witness on `lipschitzPathSpace 1` -/

section BranchingDriftWitness

private lemma abs_min_zero_sub_le (s₁ s₂ : ℝ) : |min s₁ 0 - min s₂ 0| ≤ |s₁ - s₂| := by
  rcases min_cases s₁ 0 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases min_cases s₂ 0 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rw [h1, h2] <;>
    exact abs_le.mpr ⟨by linarith [le_abs_self (s₁ - s₂), neg_abs_le (s₁ - s₂)],
      by linarith [le_abs_self (s₁ - s₂), neg_abs_le (s₁ - s₂)]⟩

/-- Positive-drift-before-zero unit-Lipschitz path `s ↦ x + min s 0` in `lipschitzPathSpace 1`,
moving with unit speed on `(-∞, 0]` and remaining stationary at `x` on `[0, +∞)`. -/
def branchPosPath (x : ℝ) : lipschitzPathSpace 1 :=
  ⟨⟨fun s ↦ x + min s 0, continuous_const.add (continuous_id.min continuous_const)⟩,
    mem_lipschitzPathSpace_iff.mpr <| LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
      simpa [Real.dist_eq] using abs_min_zero_sub_le s₁ s₂⟩

/-- Underlying continuous map of `branchPosPath x`. -/
theorem branchPosPath_def (x : ℝ) :
    (branchPosPath x : C(ℝ, ℝ)) =
      ⟨fun s ↦ x + min s 0, continuous_const.add (continuous_id.min continuous_const)⟩ := by
  rfl

/-- Pointwise evaluation of `branchPosPath x` at time `s`. -/
@[simp, grind =]
theorem branchPosPath_apply (x s : ℝ) : (branchPosPath x : C(ℝ, ℝ)) s = x + min s 0 := by rfl

/-- Negative-drift-before-zero unit-Lipschitz path `s ↦ x - min s 0` in `lipschitzPathSpace 1`,
moving with velocity `-1` on `(-∞, 0]` and remaining stationary at `x` on `[0, +∞)`. -/
def branchNegPath (x : ℝ) : lipschitzPathSpace 1 :=
  ⟨⟨fun s ↦ x - min s 0, continuous_const.sub (continuous_id.min continuous_const)⟩,
    mem_lipschitzPathSpace_iff.mpr <| LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
      simp only [ContinuousMap.coe_mk, NNReal.coe_one, one_mul, Real.dist_eq]
      rw [show x - min s₁ 0 - (x - min s₂ 0) = -(min s₁ 0 - min s₂ 0) by ring, abs_neg]
      exact abs_min_zero_sub_le s₁ s₂⟩

/-- Underlying continuous map of `branchNegPath x`. -/
theorem branchNegPath_def (x : ℝ) :
    (branchNegPath x : C(ℝ, ℝ)) =
      ⟨fun s ↦ x - min s 0, continuous_const.sub (continuous_id.min continuous_const)⟩ := by
  rfl

/-- Pointwise evaluation of `branchNegPath x` at time `s`. -/
@[simp, grind =]
theorem branchNegPath_apply (x s : ℝ) : (branchNegPath x : C(ℝ, ℝ)) s = x - min s 0 := by rfl

private lemma continuous_branchPosPath : Continuous branchPosPath :=
  Continuous.subtype_mk
    (ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_fst.add (continuous_snd.min continuous_const))) _

private lemma continuous_branchNegPath : Continuous branchNegPath :=
  Continuous.subtype_mk
    (ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_fst.sub (continuous_snd.min continuous_const))) _

private lemma map_evalAt_branchRaw (t : ℝ) :
    (((1 / 2 : ℝ≥0∞) • ((volume : Measure ℝ).map branchPosPath +
      (volume : Measure ℝ).map branchNegPath)).map ((lipschitzPathSpace 1).evalAt t)) = volume := by
  let ev := (lipschitzPathSpace 1).evalAt t
  have hev : Measurable ev := (lipschitzPathSpace 1).measurable_evalAt t
  have hm1 : ((volume : Measure ℝ).map branchPosPath).map ev = volume := by
    rw [Measure.map_map hev continuous_branchPosPath.measurable,
      show ev ∘ branchPosPath = fun x : ℝ ↦ x + min t 0 from by ext x; simp [ev]]
    exact map_add_right_eq_self volume (min t 0)
  have hm2 : ((volume : Measure ℝ).map branchNegPath).map ev = volume := by
    rw [Measure.map_map hev continuous_branchNegPath.measurable,
      show ev ∘ branchNegPath = fun x : ℝ ↦ x + -min t 0 from by
        ext x; simp [ev, sub_eq_add_neg]]
    exact map_add_right_eq_self volume (-min t 0)
  ext A hA
  rw [Measure.map_apply hev hA, smul_apply, add_apply,
    ← Measure.map_apply hev hA, ← Measure.map_apply hev hA, hm1, hm2, smul_eq_mul, mul_add,
    ← add_mul, ENNReal.add_halves, one_mul]

/-- Equal-weight mixture `(1 / 2) • ((volume.map branchPosPath) + (volume.map branchNegPath))` as
a `volume`-invariant Radon path measure on `lipschitzPathSpace 1`. -/
def branchingDriftMeasure :
    MuInvariantMeasure (lipschitzPathSpace 1) (VagueRadon.ofRegular (volume : Measure ℝ)) :=
  let raw : Measure (lipschitzPathSpace 1) :=
    (1 / 2 : ℝ≥0∞) •
      ((volume : Measure ℝ).map branchPosPath + (volume : Measure ℝ).map branchNegPath)
  have _ : IsFiniteMeasureOnCompacts raw := ⟨fun K hK ↦ by
    have hKc : IsCompact ((lipschitzPathSpace 1).evalAt 0 '' K) :=
      hK.image ((lipschitzPathSpace 1).continuous_evalAt 0)
    calc raw K
        ≤ raw ((lipschitzPathSpace 1).evalAt 0 ⁻¹' ((lipschitzPathSpace 1).evalAt 0 '' K)) :=
          measure_mono (subset_preimage_image _ _)
      _ = volume ((lipschitzPathSpace 1).evalAt 0 '' K) := by
          rw [← Measure.map_apply ((lipschitzPathSpace 1).measurable_evalAt 0)
            hKc.isClosed.measurableSet, map_evalAt_branchRaw 0]
      _ < ⊤ := hKc.measure_lt_top⟩
  ⟨VagueRadon.ofMeasure raw, fun t ↦ by
    rw [VagueRadon.toMeasure_ofMeasure, VagueRadon.toMeasure_ofRegular]
    exact map_evalAt_branchRaw t⟩

/-- Underlying measure formula for `branchingDriftMeasure`. -/
theorem branchingDriftMeasure_def :
    branchingDriftMeasure.toMeasure =
      (1 / 2 : ℝ≥0∞) •
        ((volume : Measure ℝ).map branchPosPath + (volume : Measure ℝ).map branchNegPath) := by
  dsimp only [branchingDriftMeasure]
  rw [MuInvariantMeasure.toMeasure_mk, VagueRadon.toMeasure_ofMeasure]

/-- Simp form of `branchingDriftMeasure.toMeasure`. -/
@[simp]
theorem toMeasure_branchingDriftMeasure :
    branchingDriftMeasure.toMeasure =
      (1 / 2 : ℝ≥0∞) •
        ((volume : Measure ℝ).map branchPosPath + (volume : Measure ℝ).map branchNegPath) :=
  branchingDriftMeasure_def

/-- Additive translation invariance of `branchingDriftMeasure` on `lipschitzPathSpace 1`. -/
theorem isAddLeftInvariantMeasure_branchingDriftMeasure :
    IsAddLeftInvariantMeasure (lipschitzPathSpace 1) (isAddLeftInvariant_lipschitzPathSpace 1)
      (VagueRadon.ofRegular (volume : Measure ℝ)) branchingDriftMeasure := by
  rw [isAddLeftInvariantMeasure_iff]; intro y
  let tr := (lipschitzPathSpace 1).addLeftTranslate (isAddLeftInvariant_lipschitzPathSpace 1) y
  have htr : Measurable tr :=
    (((ContinuousMap.continuous_postcomp ⟨fun z ↦ y + z, continuous_const_add y⟩).comp
      continuous_subtype_val).subtype_mk _).measurable
  have h1 : ((volume : Measure ℝ).map branchPosPath).map tr =
      (volume : Measure ℝ).map branchPosPath := by
    rw [Measure.map_map htr continuous_branchPosPath.measurable,
      show tr ∘ branchPosPath = branchPosPath ∘ (y + ·) from by
        ext x s; simp [tr, add_assoc],
      ← Measure.map_map continuous_branchPosPath.measurable (continuous_const_add y).measurable,
      map_add_left_eq_self volume y]
  have h2 : ((volume : Measure ℝ).map branchNegPath).map tr =
      (volume : Measure ℝ).map branchNegPath := by
    rw [Measure.map_map htr continuous_branchNegPath.measurable,
      show tr ∘ branchNegPath = branchNegPath ∘ (y + ·) from by
        ext x s; simp [tr, add_sub_assoc],
      ← Measure.map_map continuous_branchNegPath.measurable (continuous_const_add y).measurable,
      map_add_left_eq_self volume y]
  ext B hB
  rw [Measure.map_apply htr hB, toMeasure_branchingDriftMeasure, smul_apply,
    add_apply, ← Measure.map_apply htr hB, ← Measure.map_apply htr hB, h1, h2,
    smul_apply, add_apply]

/-- Markov regularity of `branchingDriftMeasure` on `lipschitzPathSpace 1`. -/
theorem isMarkovRegular_branchingDriftMeasure :
    IsMarkovRegular (lipschitzPathSpace 1) (isGluingClosed_lipschitzPathSpace 1)
      (VagueRadon.ofRegular (volume : Measure ℝ)) branchingDriftMeasure :=
  isMarkovRegular_lipschitzPathSpace 1 isAddLeftInvariantMeasure_branchingDriftMeasure

private lemma half_mul_two_ennreal : (1 / 2 : ℝ≥0∞) * (1 + 1) = 1 := by
  rw [mul_add, mul_one, ENNReal.add_halves]

private lemma half_mul_half_ennreal : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 / 4 := by
  rw [one_div, one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma isProbabilityMeasure_twoPoint {X : Type*} [MeasurableSpace X] (x₁ x₂ : X) :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • (Measure.dirac x₁ + Measure.dirac x₂)) :=
  ⟨by simp [smul_eq_mul, ENNReal.inv_two_add_inv_two]⟩

private def branchingFiberProb (t y : ℝ) : VagueProb (lipschitzPathSpace 1) :=
  have _ := isProbabilityMeasure_twoPoint (branchPosPath (y - min t 0))
    (branchNegPath (y + min t 0))
  VagueProb.ofMeasure
    ((1 / 2 : ℝ≥0∞) •
      (Measure.dirac (branchPosPath (y - min t 0)) + Measure.dirac (branchNegPath (y + min t 0))))

private lemma toMeasure_branchingFiberProb (t y : ℝ) :
    (branchingFiberProb t y).toMeasure =
      (1 / 2 : ℝ≥0∞) • (Measure.dirac (branchPosPath (y - min t 0)) +
        Measure.dirac (branchNegPath (y + min t 0))) := by
  have _ := isProbabilityMeasure_twoPoint (branchPosPath (y - min t 0))
    (branchNegPath (y + min t 0))
  exact VagueProb.toMeasure_ofMeasure _

private lemma continuous_branchingFiberProb (t : ℝ) : Continuous (branchingFiberProb t) := by
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ VagueProb.tendsto_iff.mpr fun Φ ↦ ?_
  have hint (y : ℝ) : ∫ γ, Φ γ ∂(branchingFiberProb t y).toMeasure =
      (1 / 2 : ℝ) * (Φ (branchPosPath (y - min t 0)) + Φ (branchNegPath (y + min t 0))) := by
    have hi : Integrable (fun γ ↦ Φ γ) (Measure.dirac (branchPosPath (y - min t 0))) :=
      Φ.integrable
    have hj : Integrable (fun γ ↦ Φ γ) (Measure.dirac (branchNegPath (y + min t 0))) :=
      Φ.integrable
    rw [toMeasure_branchingFiberProb, integral_smul_measure, integral_add_measure hi hj,
      integral_dirac, integral_dirac, smul_eq_mul]
    simp [ENNReal.toReal_inv]
  simp_rw [hint]
  have hc : Continuous (fun y : ℝ ↦
      (1 / 2 : ℝ) * (Φ (branchPosPath (y - min t 0)) + Φ (branchNegPath (y + min t 0)))) :=
    continuous_const.mul
      ((Φ.continuous.comp (continuous_branchPosPath.comp
          (continuous_id.sub continuous_const))).add
        (Φ.continuous.comp (continuous_branchNegPath.comp
          (continuous_id.add continuous_const))))
  exact hc.tendsto y₀

private def branchingDriftKernel (t : ℝ) : Kernel ℝ (lipschitzPathSpace 1) :=
  VagueProb.toKernel (branchingFiberProb t) (continuous_branchingFiberProb t).measurable

private lemma indicator_one_preimage {α β : Type*} (f : α → β) (S : Set β) (x : α) :
    (f ⁻¹' S).indicator (1 : α → ℝ≥0∞) x = S.indicator (1 : β → ℝ≥0∞) (f x) := by
  by_cases hx : f x ∈ S <;> simp [hx]

private lemma isRadonDisintegration_branchingDriftKernel (t : ℝ) :
    IsRadonDisintegration ((lipschitzPathSpace 1).evalAt t) branchingDriftMeasure.toMeasure
      (VagueRadon.ofRegular (volume : Measure ℝ)).toMeasure (branchingDriftKernel t) := by
  let Γ := lipschitzPathSpace 1
  rw [VagueRadon.toMeasure_ofRegular]
  refine isRadonDisintegration_iff.mpr ⟨by dsimp [branchingDriftKernel]; infer_instance,
    Filter.Eventually.of_forall fun y ↦ ?_, fun B hB ↦ ?_⟩
  · have hcompl : MeasurableSet (Γ.evalAt t ⁻¹' {y})ᶜ :=
      ((Γ.measurable_evalAt t) (measurableSet_singleton y)).compl
    rw [branchingDriftKernel, VagueProb.toKernel_apply, toMeasure_branchingFiberProb,
      smul_apply, add_apply, Measure.dirac_apply' _ hcompl,
      Measure.dirac_apply' _ hcompl]
    have hp : branchPosPath (y - min t 0) ∉ (Γ.evalAt t ⁻¹' {y})ᶜ :=
      notMem_compl_iff.mpr (by simp [Γ, AdmissiblePathSpace.evalAt_apply])
    have hn : branchNegPath (y + min t 0) ∉ (Γ.evalAt t ⁻¹' {y})ᶜ :=
      notMem_compl_iff.mpr (by simp [Γ, AdmissiblePathSpace.evalAt_apply])
    simp [hp, hn]
  · simp_rw [branchingDriftKernel, VagueProb.toKernel_apply, toMeasure_branchingFiberProb,
      smul_apply, add_apply, Measure.dirac_apply' _ hB, smul_eq_mul]
    have hm1 : Measurable (fun y : ℝ ↦ B.indicator (1 : Γ → ℝ≥0∞) (branchPosPath (y - min t 0))) :=
      (measurable_one.indicator hB).comp
        (continuous_branchPosPath.comp (continuous_id.sub continuous_const)).measurable
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left hm1]
    have hi1 : (∫⁻ y, B.indicator 1 (branchPosPath (y - min t 0)) ∂volume) =
        ((volume : Measure ℝ).map branchPosPath) B := by
      let f₁ : ℝ → Γ := branchPosPath ∘ fun y ↦ y + -min t 0
      have hf₁ : Measurable f₁ :=
        continuous_branchPosPath.measurable.comp (measurable_add_const _)
      have hcongr : (fun y : ℝ ↦ B.indicator (1 : Γ → ℝ≥0∞) (branchPosPath (y - min t 0))) =
          (f₁ ⁻¹' B).indicator 1 := by
        ext y; simp [f₁, indicator_one_preimage, sub_eq_add_neg]
      rw [hcongr, lintegral_indicator_one (hf₁ hB), ← Measure.map_apply hf₁ hB,
        ← Measure.map_map continuous_branchPosPath.measurable (measurable_add_const _),
        map_add_right_eq_self volume (-min t 0)]
    have hi2 : (∫⁻ y, B.indicator 1 (branchNegPath (y + min t 0)) ∂volume) =
        ((volume : Measure ℝ).map branchNegPath) B := by
      let f₂ : ℝ → Γ := branchNegPath ∘ fun y ↦ y + min t 0
      have hf₂ : Measurable f₂ :=
        continuous_branchNegPath.measurable.comp (measurable_add_const _)
      have hcongr : (fun y : ℝ ↦ B.indicator (1 : Γ → ℝ≥0∞) (branchNegPath (y + min t 0))) =
          (f₂ ⁻¹' B).indicator 1 := by
        ext y; simp [f₂, indicator_one_preimage]
      rw [hcongr, lintegral_indicator_one (hf₂ hB), ← Measure.map_apply hf₂ hB,
        ← Measure.map_map continuous_branchNegPath.measurable (measurable_add_const _),
        map_add_right_eq_self volume (min t 0)]
    rw [hi1, hi2, toMeasure_branchingDriftMeasure, smul_apply, add_apply, smul_eq_mul]

private lemma glue_self {Γ : AdmissiblePathSpace ℝ} (hΓ : Γ.IsGluingClosed) (t : ℝ) (γ : Γ) :
    Γ.glue hΓ t γ γ rfl = γ :=
  Subtype.ext <| ContinuousMap.ext fun s ↦ by
    by_cases hs : s ≤ t
    · exact gluePath_apply_of_le γ.1 γ.1 rfl hs
    · exact gluePath_apply_of_ge γ.1 γ.1 rfl (le_of_not_ge hs)

private lemma markovTensorAt_twoPoint {Γ : AdmissiblePathSpace ℝ} (hΓ : Γ.IsGluingClosed)
    (t y : ℝ) {γ₁ γ₂ : Γ} (h₁ : γ₁.1 t = y) (h₂ : γ₂.1 t = y) :
    let ν : Measure Γ := (1 / 2 : ℝ≥0∞) • (Measure.dirac γ₁ + Measure.dirac γ₂)
    markovTensorAt Γ t (ν.map (restrictTo Γ (Iic t))) (ν.map (restrictTo Γ (Ici t))) =
      (1 / 4 : ℝ≥0∞) • (Measure.dirac (Γ.glue hΓ t γ₁ γ₁ rfl) +
        Measure.dirac (Γ.glue hΓ t γ₁ γ₂ (h₁.trans h₂.symm)) +
        Measure.dirac (Γ.glue hΓ t γ₂ γ₁ (h₂.trans h₁.symm)) +
        Measure.dirac (Γ.glue hΓ t γ₂ γ₂ rfl)) := by
  intro ν
  have hν_null : ν (Γ.evalAt t ⁻¹' {y})ᶜ = 0 := by
    have hc : MeasurableSet (Γ.evalAt t ⁻¹' {y})ᶜ :=
      ((Γ.measurable_evalAt t) (measurableSet_singleton y)).compl
    rw [smul_apply, add_apply, Measure.dirac_apply' _ hc, Measure.dirac_apply' _ hc]
    have hm1 : γ₁ ∉ (Γ.evalAt t ⁻¹' {y})ᶜ := notMem_compl_iff.mpr h₁
    have hm2 : γ₂ ∉ (Γ.evalAt t ⁻¹' {y})ᶜ := notMem_compl_iff.mpr h₂
    simp [hm1, hm2]
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_twoPoint γ₁ γ₂
  have _ : IsProbabilityMeasure (ν.map (restrictTo Γ (Ici t))) :=
    ⟨by rw [Measure.map_apply (measurable_restrictTo Γ _) MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  have hsplit_glue (α β : Γ) (hαβ : α.1 t = β.1 t) :
      splitAt Γ t (Γ.glue hΓ t α β hαβ) =
        (restrictTo Γ (Iic t) α, restrictTo Γ (Ici t) β) := by
    ext ⟨s, hs⟩
    · exact gluePath_apply_of_le α.1 β.1 hαβ hs
    · exact gluePath_apply_of_ge α.1 β.1 hαβ hs
  let hf := measurableEmbedding_splitAt Γ t
  let rhs : Measure Γ :=
    (1 / 4 : ℝ≥0∞) • (Measure.dirac (Γ.glue hΓ t γ₁ γ₁ rfl) +
      Measure.dirac (Γ.glue hΓ t γ₁ γ₂ (h₁.trans h₂.symm)) +
      Measure.dirac (Γ.glue hΓ t γ₂ γ₁ (h₂.trans h₁.symm)) +
      Measure.dirac (Γ.glue hΓ t γ₂ γ₂ rfl))
  suffices hmap :
      (markovTensorAt Γ t (ν.map (restrictTo Γ (Iic t))) (ν.map (restrictTo Γ (Ici t)))).map
        (splitAt Γ t) = rhs.map (splitAt Γ t) by
    rw [← hf.comap_map (markovTensorAt Γ t _ _), hmap, hf.comap_map rhs]
  rw [map_markovTensorAt hΓ t _ _ (map_restrictTo_fiber_null le_rfl hν_null)
    (map_restrictTo_fiber_null le_rfl hν_null)]
  have hmap_ν {X : Type} [MeasurableSpace X] {r : Γ → X} (hr : Measurable r) :
      ν.map r = (1 / 2 : ℝ≥0∞) • (Measure.dirac (r γ₁) + Measure.dirac (r γ₂)) := by
    ext S hS
    rw [Measure.map_apply hr hS]
    simp only [ν, smul_apply, add_apply, Measure.dirac_apply' _ hS, Measure.dirac_apply' _ (hr hS),
      indicator_one_preimage]
  ext C hC
  rw [Measure.prod_apply hC, hmap_ν (measurable_restrictTo Γ (Iic t)),
    hmap_ν (measurable_restrictTo Γ (Ici t)), lintegral_smul_measure, lintegral_add_measure,
    lintegral_dirac' _ (measurable_measure_prodMk_left hC),
    lintegral_dirac' _ (measurable_measure_prodMk_left hC)]
  have hm_slice (a : PathRestriction Γ (Iic t)) : MeasurableSet (Prod.mk a ⁻¹' C) :=
    (measurable_const.prodMk measurable_id) hC
  rw [smul_apply, add_apply, Measure.dirac_apply' _ (hm_slice _),
    Measure.dirac_apply' _ (hm_slice _), smul_apply, add_apply,
    Measure.dirac_apply' _ (hm_slice _), Measure.dirac_apply' _ (hm_slice _),
    Measure.map_apply (measurable_splitAt Γ t) hC]
  simp only [rhs, smul_apply, add_apply,
    Measure.dirac_apply' _ (measurable_splitAt Γ t hC), smul_eq_mul, ← half_mul_half_ennreal,
    indicator_one_preimage, hsplit_glue]
  ring

/-- `branchingDriftMeasure` does not satisfy `IsMarkovMeasure` on `lipschitzPathSpace 1`:
single-time Markovianisation at `t = -1` creates positive mass on paths with `γ(-2) = γ(0)`,
whereas `branchingDriftMeasure` assigns zero mass to that event. -/
theorem not_isMarkovMeasure_branchingDriftMeasure :
    ¬ IsMarkovMeasure (lipschitzPathSpace 1) (isGluingClosed_lipschitzPathSpace 1)
      (VagueRadon.ofRegular (volume : Measure ℝ)) branchingDriftMeasure := by
  intro hM
  let Γ := lipschitzPathSpace 1
  let hΓ := isGluingClosed_lipschitzPathSpace 1
  have hfix : markovOp Γ hΓ (VagueRadon.ofRegular (volume : Measure ℝ)) (-1)
      branchingDriftMeasure = branchingDriftMeasure := isMarkovMeasure_iff.mp hM (-1)
  let E : Set Γ := {γ : Γ | γ.1 (-2) = γ.1 0}
  have hE_meas : MeasurableSet E :=
    (isClosed_eq (Γ.continuous_evalAt (-2)) (Γ.continuous_evalAt 0)).measurableSet
  have hE_zero : branchingDriftMeasure.toMeasure E = 0 := by
    have hp : branchPosPath ⁻¹' E = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
      have hx' : (branchPosPath x : C(ℝ, ℝ)) (-2) = (branchPosPath x : C(ℝ, ℝ)) 0 := hx
      rw [branchPosPath_apply, branchPosPath_apply, min_eq_left (by norm_num : (-2 : ℝ) ≤ 0),
        min_self] at hx'
      linarith
    have hn : branchNegPath ⁻¹' E = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
      have hx' : (branchNegPath x : C(ℝ, ℝ)) (-2) = (branchNegPath x : C(ℝ, ℝ)) 0 := hx
      rw [branchNegPath_apply, branchNegPath_apply, min_eq_left (by norm_num : (-2 : ℝ) ≤ 0),
        min_self] at hx'
      linarith
    rw [toMeasure_branchingDriftMeasure, smul_apply, add_apply,
      Measure.map_apply continuous_branchPosPath.measurable hE_meas,
      Measure.map_apply continuous_branchNegPath.measurable hE_meas, hp, hn]
    simp
  have hE_eval := congrArg (fun ξ : MuInvariantMeasure Γ _ ↦ ξ.toMeasure E) hfix
  rw [hE_zero, markovOp_apply_eq_lintegral hΓ (-1) branchingDriftMeasure
    (isRadonDisintegration_branchingDriftKernel (-1)) hE_meas,
    VagueRadon.toMeasure_ofRegular] at hE_eval
  have hfib_ge (y : ℝ) :
      (1 / 4 : ℝ≥0∞) ≤ markovTensorAt Γ (-1)
        ((branchingDriftKernel (-1) y).map (restrictTo Γ (Iic (-1))))
        ((branchingDriftKernel (-1) y).map (restrictTo Γ (Ici (-1)))) E := by
    have h1 : (branchPosPath (y - min (-1 : ℝ) 0)).1 (-1) = y := by simp
    have h2 : (branchNegPath (y + min (-1 : ℝ) 0)).1 (-1) = y := by simp
    rw [branchingDriftKernel, VagueProb.toKernel_apply, toMeasure_branchingFiberProb,
      markovTensorAt_twoPoint hΓ (-1) y h1 h2]
    let g21 : Γ := Γ.glue hΓ (-1) (branchNegPath (y + min (-1 : ℝ) 0))
      (branchPosPath (y - min (-1 : ℝ) 0)) (h2.trans h1.symm)
    have hg21_mem : g21 ∈ E := by
      change g21.1 (-2) = g21.1 0
      simp only [g21, AdmissiblePathSpace.glue_coe]
      rw [gluePath_apply_of_le _ _ _ (by norm_num : (-2 : ℝ) ≤ -1),
        gluePath_apply_of_ge _ _ _ (by norm_num : (-1 : ℝ) ≤ 0),
        branchNegPath_apply, branchPosPath_apply, min_eq_left (by norm_num : (-1 : ℝ) ≤ 0),
        min_eq_left (by norm_num : (-2 : ℝ) ≤ 0), min_self]
      ring
    have hdirac : Measure.dirac g21 E = 1 := by
      rw [Measure.dirac_apply' _ hE_meas, indicator_of_mem hg21_mem]; rfl
    simp only [smul_apply, add_apply, smul_eq_mul]
    calc (1 / 4 : ℝ≥0∞) = (1 / 4 : ℝ≥0∞) * Measure.dirac g21 E := by rw [hdirac, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_trans le_add_self (le_add_right le_rfl)) zero_le
  have hpos : (1 / 4 : ℝ≥0∞) ≤ ∫⁻ y, markovTensorAt Γ (-1)
      ((branchingDriftKernel (-1) y).map (restrictTo Γ (Iic (-1))))
      ((branchingDriftKernel (-1) y).map (restrictTo Γ (Ici (-1)))) E ∂volume := by
    calc (1 / 4 : ℝ≥0∞)
        = ∫⁻ _y in Icc (0 : ℝ) 1, (1 / 4 : ℝ≥0∞) ∂volume := by
          simp [Real.volume_Icc]
      _ ≤ ∫⁻ y in Icc (0 : ℝ) 1, markovTensorAt Γ (-1)
          ((branchingDriftKernel (-1) y).map (restrictTo Γ (Iic (-1))))
          ((branchingDriftKernel (-1) y).map (restrictTo Γ (Ici (-1)))) E ∂volume :=
          lintegral_mono hfib_ge
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [hE_eval] at hpos
  exact absurd hpos (by norm_num)

/-- `branchingDriftMeasure` does not satisfy `IsStrongMarkovMeasure` on `lipschitzPathSpace 1`. -/
theorem not_isStrongMarkovMeasure_branchingDriftMeasure :
    ¬ IsStrongMarkovMeasure (lipschitzPathSpace 1) (isGluingClosed_lipschitzPathSpace 1)
      (VagueRadon.ofRegular (volume : Measure ℝ)) branchingDriftMeasure :=
  fun h ↦ not_isMarkovMeasure_branchingDriftMeasure h.isMarkovMeasure

/-- Intended-domain non-vacuity: the Markov hull of `branchingDriftMeasure` contains a measure
`ηBar` satisfying `IsStrongMarkovMeasure` with `ηBar ≠ branchingDriftMeasure`. -/
theorem exists_strongMarkov_mem_markovHull_ne_branchingDriftMeasure :
    ∃ ηBar ∈ markovHull (lipschitzPathSpace 1) (isGluingClosed_lipschitzPathSpace 1)
        (VagueRadon.ofRegular (volume : Measure ℝ)) branchingDriftMeasure,
      IsStrongMarkovMeasure (lipschitzPathSpace 1) (isGluingClosed_lipschitzPathSpace 1)
        (VagueRadon.ofRegular (volume : Measure ℝ)) ηBar ∧
      ηBar ≠ branchingDriftMeasure := by
  obtain ⟨⟨ηBar, hmem⟩, hstrong⟩ :=
    markovHull_nonempty_and_strongMarkov isMarkovRegular_branchingDriftMeasure
  exact ⟨ηBar, hmem, hstrong ηBar hmem,
    fun heq ↦ not_isStrongMarkovMeasure_branchingDriftMeasure (heq ▸ hstrong ηBar hmem)⟩

end BranchingDriftWitness

/-! ### 4. Counterexample to Non-Exhaustive Subset Sequences -/

section NonExhaustiveSubsetSeq

/-- At every nonnegative time `s ≥ 0`, single-time Markovianisation fixes `branchingDriftMeasure`,
because both branches `branchPosPath y` and `branchNegPath y` are constant at `y` on `[s, +∞)`. -/
theorem markovOp_branchingDriftMeasure_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    markovOp (lipschitzPathSpace 1) (isGluingClosed_lipschitzPathSpace 1)
      (VagueRadon.ofRegular (volume : Measure ℝ)) s branchingDriftMeasure =
      branchingDriftMeasure := by
  let Γ := lipschitzPathSpace 1
  let hΓ := isGluingClosed_lipschitzPathSpace 1
  have hdis := isRadonDisintegration_branchingDriftKernel s
  refine MuInvariantMeasure.ext ?_; ext B hB
  rw [markovOp_apply_eq_lintegral hΓ s branchingDriftMeasure hdis hB, ← hdis.lintegral_apply_eq hB]
  refine lintegral_congr fun y ↦ ?_
  have hmin : min s 0 = 0 := min_eq_right hs
  have hker : branchingDriftKernel s y =
      (1 / 2 : ℝ≥0∞) • (Measure.dirac (branchPosPath y) + Measure.dirac (branchNegPath y)) := by
    rw [branchingDriftKernel, VagueProb.toKernel_apply, toMeasure_branchingFiberProb, hmin,
      sub_zero, add_zero]
  have h1 : (branchPosPath y).1 s = y := by simp [hmin]
  have h2 : (branchNegPath y).1 s = y := by simp [hmin]
  have hg12 : Γ.glue hΓ s (branchPosPath y) (branchNegPath y) (h1.trans h2.symm) =
      branchPosPath y :=
    Subtype.ext <| ContinuousMap.ext fun r ↦ by
      simp only [AdmissiblePathSpace.glue_coe]
      by_cases hr : r ≤ s
      · exact gluePath_apply_of_le _ _ _ hr
      · rw [gluePath_apply_of_ge _ _ _ (le_of_not_ge hr), branchNegPath_apply,
          branchPosPath_apply, min_eq_right (hs.trans (le_of_not_ge hr)), sub_zero, add_zero]
  have hg21 : Γ.glue hΓ s (branchNegPath y) (branchPosPath y) (h2.trans h1.symm) =
      branchNegPath y :=
    Subtype.ext <| ContinuousMap.ext fun r ↦ by
      simp only [AdmissiblePathSpace.glue_coe]
      by_cases hr : r ≤ s
      · exact gluePath_apply_of_le _ _ _ hr
      · rw [gluePath_apply_of_ge _ _ _ (le_of_not_ge hr), branchPosPath_apply,
          branchNegPath_apply, min_eq_right (hs.trans (le_of_not_ge hr)), add_zero, sub_zero]
  rw [hker, markovTensorAt_twoPoint hΓ s y h1 h2, glue_self hΓ s (branchPosPath y),
    glue_self hΓ s (branchNegPath y), hg12, hg21]
  simp only [smul_apply, add_apply, smul_eq_mul, ← half_mul_half_ennreal]
  calc ((1 / 2 : ℝ≥0∞) * (1 / 2)) *
        (Measure.dirac (branchPosPath y) B + Measure.dirac (branchPosPath y) B +
          Measure.dirac (branchNegPath y) B + Measure.dirac (branchNegPath y) B)
      = (1 / 2 : ℝ≥0∞) * ((1 / 2) * (1 + 1)) *
          (Measure.dirac (branchPosPath y) B + Measure.dirac (branchNegPath y) B) := by ring
    _ = (1 / 2 : ℝ≥0∞) *
          (Measure.dirac (branchPosPath y) B + Measure.dirac (branchNegPath y) B) := by
          rw [half_mul_two_ennreal, mul_one]

/-- Multi-time Markovianisation over any finite set `F ⊆ [0, +∞)` leaves `branchingDriftMeasure`
unchanged. -/
theorem markovOpFinset_branchingDriftMeasure_of_nonneg {F : Finset ℝ} (hF : ∀ s ∈ F, 0 ≤ s) :
    markovOpFinset (lipschitzPathSpace 1) (isGluingClosed_lipschitzPathSpace 1)
      (VagueRadon.ofRegular (volume : Measure ℝ)) F branchingDriftMeasure =
      branchingDriftMeasure := by
  classical
  induction F using Finset.induction_on with
  | empty => exact markovOpFinset_empty _ _ _ _
  | insert s G _ ih =>
    rw [markovOpFinset_insert, ih (fun r hr ↦ hF r (Finset.mem_insert_of_mem hr)),
      markovOp_branchingDriftMeasure_of_nonneg (hF s (Finset.mem_insert_self s G))]

/-- Without the exhaustion clause `⋃ n, D_n = D` of `IsSubsetOrdering`, there exist a countable
dense subset `D ⊆ ℝ`, a strictly increasing singleton-step sequence `Dseq : ℕ → Finset ℝ` of
subsets of `D`, and a Markov-regular translation-invariant measure `η` on `lipschitzPathSpace 1`
such that `markovOpFinset ... (Dseq n) η = η` for all `n` (so `η` is a cluster point of
`n ↦ M_{Dseq n}(η)`), while `η` satisfies neither `IsMarkovMeasure` nor `IsStrongMarkovMeasure`. -/
theorem exists_nonexhaustive_subset_seq_not_strongMarkov :
    ∃ (D : Set ℝ) (Dseq : ℕ → Finset ℝ)
      (η : MuInvariantMeasure (lipschitzPathSpace 1) (VagueRadon.ofRegular (volume : Measure ℝ))),
      (D.Countable ∧ Dense D) ∧
      (∀ n : ℕ, (Dseq n : Set ℝ) ⊆ D) ∧
      (Dseq 0).card = 1 ∧
      (∀ n : ℕ, Dseq n ⊆ Dseq (n + 1) ∧ (Dseq (n + 1) \ Dseq n).card = 1) ∧
      IsMarkovRegular (lipschitzPathSpace 1) (isGluingClosed_lipschitzPathSpace 1)
        (VagueRadon.ofRegular (volume : Measure ℝ)) η ∧
      (∀ n : ℕ, markovOpFinset (lipschitzPathSpace 1) (isGluingClosed_lipschitzPathSpace 1)
        (VagueRadon.ofRegular (volume : Measure ℝ)) (Dseq n) η = η) ∧
      MapClusterPt η atTop (fun n ↦ markovOpFinset (lipschitzPathSpace 1)
        (isGluingClosed_lipschitzPathSpace 1) (VagueRadon.ofRegular (volume : Measure ℝ))
        (Dseq n) η) ∧
      ¬ IsMarkovMeasure (lipschitzPathSpace 1) (isGluingClosed_lipschitzPathSpace 1)
        (VagueRadon.ofRegular (volume : Measure ℝ)) η ∧
      ¬ IsStrongMarkovMeasure (lipschitzPathSpace 1) (isGluingClosed_lipschitzPathSpace 1)
        (VagueRadon.ofRegular (volume : Measure ℝ)) η := by
  let D : Set ℝ := Set.range (Rat.cast : ℚ → ℝ)
  let stepFn : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)
  let Dseq : ℕ → Finset ℝ := fun n ↦ (Finset.range (n + 1)).image stepFn
  have hsub_D (n : ℕ) : (Dseq n : Set ℝ) ⊆ D := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact ⟨(k + 1 : ℚ), by push_cast; rfl⟩
  have hcard0 : (Dseq 0).card = 1 := by simp [Dseq]
  have hstep (n : ℕ) : Dseq n ⊆ Dseq (n + 1) ∧ (Dseq (n + 1) \ Dseq n).card = 1 := by
    have hsucc : Dseq (n + 1) = insert (stepFn (n + 1)) (Dseq n) := by
      simp [Dseq, Finset.range_add_one, Finset.image_insert]
    have hnot : stepFn (n + 1) ∉ Dseq n := by
      intro hmem; obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hmem
      have hkn : k = n + 1 := by exact_mod_cast add_right_cancel hkeq
      exact (Finset.mem_range.mp hk).ne hkn
    refine ⟨hsucc ▸ Finset.subset_insert _ _, ?_⟩
    have hsdiff : Dseq (n + 1) \ Dseq n = {stepFn (n + 1)} := by
      rw [hsucc]; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hn⟩ ↦ hx.resolve_right hn, fun hx ↦ ⟨Or.inl hx, hx ▸ hnot⟩⟩
    rw [hsdiff, Finset.card_singleton]
  have hfix (n : ℕ) :
      markovOpFinset (lipschitzPathSpace 1) (isGluingClosed_lipschitzPathSpace 1)
        (VagueRadon.ofRegular (volume : Measure ℝ)) (Dseq n) branchingDriftMeasure =
        branchingDriftMeasure :=
    markovOpFinset_branchingDriftMeasure_of_nonneg fun s hs ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hs; dsimp [stepFn]; positivity
  refine ⟨D, Dseq, branchingDriftMeasure, ⟨countable_range _, Rat.denseRange_cast⟩, hsub_D,
    hcard0, hstep, isMarkovRegular_branchingDriftMeasure, hfix,
    (tendsto_const_nhds.congr fun n ↦ (hfix n).symm).mapClusterPt,
    not_isMarkovMeasure_branchingDriftMeasure, not_isStrongMarkovMeasure_branchingDriftMeasure⟩

end NonExhaustiveSubsetSeq

end Papers.arxiv_2605_29036

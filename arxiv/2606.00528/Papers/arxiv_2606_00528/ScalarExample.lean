module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markjoe O. Uba, "Perturbation-resilient
   inertial Krasnosel'skii-type hybrid retractions for generalized nonexpansive mappings",
   arXiv:2606.00528, https://arxiv.org/abs/2606.00528. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00528.InertialHybridRetraction

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.PSeries

/-!
# Scalar Illustrative Example on the Real Line

This module formalizes Section 5.1 (`A nonzero vanishing-error family on the real line`) of
Markjoe O. Uba's *Perturbation-resilient inertial
Krasnosel'skii-type hybrid retractions for generalized nonexpansive mappings*
(`arXiv:2606.00528v3`) under standard Lean axioms.

## Main declarations

- **Real-line duality and Lyapunov functional**:
  - `dualityMap_real_apply`, `phi_real_eq`, `phiProj_singleton`.
- **Scalar shrinkage and perturbed family**:
  - `scalarShrink`, `scalarShrink_def`, `scalarPerturbed`, `scalarPerturbed_def`.
  - `continuous_scalarShrink`, `hasClosedGraph_scalarShrink`, `fixedPoints_scalarShrink`,
    `isGenNonexpansive_scalarShrink`.
  - `fixedPoints_scalarPerturbed`, `iInter_fixedPoints_scalarPerturbed`,
    `not_isGenNonexpansive_scalarPerturbed`, `satisfiesNSTCondition_scalarPerturbed`,
    `hasVanishingPhiFejerError_scalarPerturbed`.
- **Main proposition and non-summable instantiation**:
  - `scalarExample_main`, `scalarExample_retraction_props`.
  - `scalarExample_harmonic_nonSummable`, `tendsto_sum_Icc_harmonicError_atTop`,
    `scalarExample_harmonic_concrete_witness`.

## Source correspondence

- `Inertial_Bregman-Fejer__Arxiv_v2.tex` (`arXiv:2606.00528v3`),
  Section 5.1.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2606_00528

/-! ### Real-Line Geometry -/

section RealGeometry

/-- On `ℝ`, the normalized duality map `NormedSpace.dualityMap ℝ y` acts as multiplication
by `y`. -/
theorem dualityMap_real_apply (y x : ℝ) : NormedSpace.dualityMap ℝ y x = x * y := by
  rw [← NormedSpace.dualityMapP_two, InnerProductSpace.dualityMapP_two_eq_toDual,
    InnerProductSpace.toDual_apply_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]

/-- On `ℝ`, Alber's Lyapunov functional `phi x y` simplifies to `(x - y) ^ 2`. -/
theorem phi_real_eq (x y : ℝ) : phi x y = (x - y) ^ 2 := by
  rw [phi_eq_two_mul_bregmanDist_two, NormedSpace.bregmanDist_real_two]
  ring

/-- The `phi`-projection onto any singleton `{p}` in a smooth real seminormed space
is constantly `p`. -/
theorem phiProj_singleton {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace.IsSmoothNorm E] (p x : E) :
    phiProj ({p} : Set E) x = p := by
  have hex : ∃ z ∈ ({p} : Set E), IsMinOn (fun w ↦ phi x w) ({p} : Set E) z :=
    ⟨p, mem_singleton p, isMinOn_iff.mpr fun w hw ↦ by rw [mem_singleton_iff.mp hw]⟩
  exact mem_singleton_iff.mp (phiProj_mem_of_exists hex)

end RealGeometry

/-! ### Scalar Shrinkage and Perturbed Operators -/

section ScalarOperators

/-- Scalar shrinkage operator `S x = x / (1 + |x|)` on `ℝ`. -/
noncomputable def scalarShrink (x : ℝ) : ℝ :=
  x / (1 + |x|)

/-- Definitional unfolding of `scalarShrink`. -/
theorem scalarShrink_def (x : ℝ) : scalarShrink x = x / (1 + |x|) := by
  rfl

/-- `scalarShrink` fixes `0`. -/
@[simp]
theorem scalarShrink_zero : scalarShrink 0 = 0 := by
  simp [scalarShrink_def]

/-- Perturbed operator family `T_k x = (1 + η_k) * S x` on `ℝ`. -/
noncomputable def scalarPerturbed (η : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (1 + η k) * scalarShrink x

/-- Definitional unfolding of `scalarPerturbed`. -/
theorem scalarPerturbed_def (η : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    scalarPerturbed η k x = (1 + η k) * scalarShrink x := by
  rfl

/-- Every `scalarPerturbed η k` fixes `0`. -/
@[simp]
theorem scalarPerturbed_zero (η : ℕ → ℝ) (k : ℕ) : scalarPerturbed η k 0 = 0 := by
  simp [scalarPerturbed_def]

private lemma one_add_abs_pos (x : ℝ) : 0 < 1 + |x| := by
  positivity

/-- Absolute value formula `|scalarShrink x| = |x| / (1 + |x|)`. -/
theorem abs_scalarShrink (x : ℝ) : |scalarShrink x| = |x| / (1 + |x|) := by
  rw [scalarShrink_def, abs_div, abs_of_pos (one_add_abs_pos x)]

/-- Contraction bound `|scalarShrink x| ≤ |x|`. -/
theorem abs_scalarShrink_le_abs (x : ℝ) : |scalarShrink x| ≤ |x| := by
  rw [abs_scalarShrink]
  exact div_le_self (abs_nonneg x) (by linarith [abs_nonneg x])

/-- Uniform unit bound `|scalarShrink x| ≤ 1`. -/
theorem abs_scalarShrink_le_one (x : ℝ) : |scalarShrink x| ≤ 1 := by
  rw [abs_scalarShrink, div_le_one (one_add_abs_pos x)]
  linarith

/-- Quadratic contraction bound `(scalarShrink x) ^ 2 ≤ x ^ 2`. -/
theorem scalarShrink_sq_le_sq (x : ℝ) : scalarShrink x ^ 2 ≤ x ^ 2 := by
  rw [← sq_abs (scalarShrink x), ← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_scalarShrink_le_abs x) 2

/-- Uniform quadratic unit bound `(scalarShrink x) ^ 2 ≤ 1`. -/
theorem scalarShrink_sq_le_one (x : ℝ) : scalarShrink x ^ 2 ≤ 1 := by
  rw [← sq_abs (scalarShrink x)]
  simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_scalarShrink_le_one x) 2

end ScalarOperators

/-! ### Continuity, Closed Graph, Fixed Points, and Nonexpansiveness of `S` -/

section ShrinkProperties

/-- The scalar shrinkage operator `scalarShrink` is continuous on `ℝ`. -/
theorem continuous_scalarShrink : Continuous scalarShrink := by
  have hfun : scalarShrink = fun x : ℝ ↦ x / (1 + |x|) := funext scalarShrink_def
  rw [hfun]
  exact continuous_id.div (continuous_const.add continuous_abs) fun x ↦
    (one_add_abs_pos x).ne'

/-- The scalar shrinkage operator `scalarShrink` has closed graph in `ℝ × ℝ`. -/
theorem hasClosedGraph_scalarShrink : HasClosedGraph scalarShrink :=
  HasClosedGraph.of_continuous continuous_scalarShrink

/-- The unique fixed point of `scalarShrink` is `0`. -/
theorem fixedPoints_scalarShrink : Function.fixedPoints scalarShrink = {0} := by
  ext x
  rw [Function.mem_fixedPoints, Function.IsFixedPt, mem_singleton_iff, scalarShrink_def,
    div_eq_iff (one_add_abs_pos x).ne']
  constructor
  · intro hx
    have hmul : x * |x| = 0 := by linarith
    rcases mul_eq_zero.mp hmul with rfl | habs
    · rfl
    · exact abs_eq_zero.mp habs
  · rintro rfl
    simp

/-- The common fixed-point set of `{scalarShrink}` is `{0}`. -/
theorem commonFixedPoints_scalarShrink :
    commonFixedPoints ({scalarShrink} : Set (ℝ → ℝ)) = ({0} : Set ℝ) := by
  rw [commonFixedPoints_def, Set.biInter_singleton, fixedPoints_scalarShrink]

/-- `scalarShrink` is generalized nonexpansive on `ℝ`. -/
theorem isGenNonexpansive_scalarShrink : IsGenNonexpansive scalarShrink := by
  rw [isGenNonexpansive_iff, fixedPoints_scalarShrink]
  refine ⟨singleton_nonempty 0, fun x p hp ↦ ?_⟩
  rw [mem_singleton_iff.mp hp, phi_real_eq, phi_real_eq, sub_zero, sub_zero]
  exact scalarShrink_sq_le_sq x

end ShrinkProperties

/-! ### Fixed Points, NST-Condition, and Vanishing-Error Fejér Bound for `{T_k}` -/

section PerturbedProperties

/-- For `0 < η k`, the fixed-point set of `scalarPerturbed η k` is `{0, -η k, η k}`. -/
theorem fixedPoints_scalarPerturbed {η : ℕ → ℝ} {k : ℕ} (hη : 0 < η k) :
    Function.fixedPoints (scalarPerturbed η k) = {0, -η k, η k} := by
  ext x
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, mem_insert_iff, mem_singleton_iff,
    scalarPerturbed_def, scalarShrink_def]
  rw [mul_div_assoc', div_eq_iff (one_add_abs_pos x).ne']
  constructor
  · intro hx
    have hmul : x * (|x| - η k) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with rfl | hsub
    · exact Or.inl rfl
    · have habs : |x| = η k := sub_eq_zero.mp hsub
      rcases abs_eq hη.le |>.mp habs with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · ring
    · rw [abs_neg, abs_of_pos hη]; ring
    · rw [abs_of_pos hη]; ring

/-- When `η_k > 0` are pairwise distinct for `k ≥ 1`, the intersection of the fixed-point sets
`⋂ k ≥ 1, Fix(T_k)` collapses to `{0}`. -/
theorem iInter_fixedPoints_scalarPerturbed {η : ℕ → ℝ}
    (hη_pos : ∀ k : ℕ, 1 ≤ k → 0 < η k)
    (hη_inj : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k → η j ≠ η k) :
    (⋂ (k : ℕ) (_ : 1 ≤ k), Function.fixedPoints (scalarPerturbed η k)) = {0} := by
  ext x
  simp only [mem_iInter, mem_singleton_iff]
  constructor
  · intro hx
    have hx1 := hx 1 le_rfl
    have hx2 := hx 2 (by decide)
    simp only [fixedPoints_scalarPerturbed (hη_pos 1 le_rfl), mem_insert_iff,
      mem_singleton_iff] at hx1
    simp only [fixedPoints_scalarPerturbed (hη_pos 2 (by decide)), mem_insert_iff,
      mem_singleton_iff] at hx2
    have h1 : 0 < η 1 := hη_pos 1 le_rfl
    have h2 : 0 < η 2 := hη_pos 2 (by decide)
    have hne : η 1 ≠ η 2 := hη_inj 1 2 le_rfl (by decide) (by decide)
    rcases hx1 with rfl | hx1 | hx1
    · rfl
    · rcases hx2 with rfl | hx2 | hx2
      · rfl
      · exact absurd (by linarith : η 1 = η 2) hne
      · linarith
    · rcases hx2 with rfl | hx2 | hx2
      · rfl
      · linarith
      · exact absurd (by linarith : η 1 = η 2) hne
  · rintro rfl k hk
    rw [fixedPoints_scalarPerturbed (hη_pos k hk)]
    exact Or.inl rfl

/-- Pointwise perturbation bound `‖T_k x - S x‖ ≤ |η_k|`. -/
theorem norm_scalarPerturbed_sub_scalarShrink_le (η : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    ‖scalarPerturbed η k x - scalarShrink x‖ ≤ |η k| := by
  have hsub : scalarPerturbed η k x - scalarShrink x = η k * scalarShrink x := by
    rw [scalarPerturbed_def]; ring
  rw [hsub, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_scalarShrink_le_one x)

/-- Whenever `0 < η k`, the perturbed operator `scalarPerturbed η k` fails to be generalized
nonexpansive (specifically, at `x = η k / 2` we have `phi (T_k x) 0 > phi x 0`). -/
theorem not_isGenNonexpansive_scalarPerturbed {η : ℕ → ℝ} {k : ℕ} (hη : 0 < η k) :
    ¬ IsGenNonexpansive (scalarPerturbed η k) := by
  intro hgen
  have h0 : (0 : ℝ) ∈ Function.fixedPoints (scalarPerturbed η k) := by
    rw [fixedPoints_scalarPerturbed hη]
    exact Or.inl rfl
  let x : ℝ := η k / 2
  have hx_pos : 0 < x := half_pos hη
  have hx_lt : x < η k := half_lt_self hη
  have hle := (isGenNonexpansive_iff.mp hgen).2 x 0 h0
  rw [phi_real_eq, phi_real_eq, sub_zero, sub_zero] at hle
  have hT_gt : x < scalarPerturbed η k x := by
    rw [scalarPerturbed_def, scalarShrink_def, abs_of_pos hx_pos, mul_div_assoc',
      lt_div_iff₀ (by positivity : 0 < 1 + x)]
    nlinarith
  nlinarith

/-- Under positive pairwise distinct `η_k → 0`, `{scalarPerturbed η}` satisfies the NST-condition
with `{scalarShrink}`. -/
theorem satisfiesNSTCondition_scalarPerturbed {η : ℕ → ℝ}
    (hη_pos : ∀ k : ℕ, 1 ≤ k → 0 < η k)
    (hη_inj : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k → η j ≠ η k)
    (hη_tend : Tendsto η atTop (𝓝 0)) :
    SatisfiesNSTCondition (scalarPerturbed η) {scalarShrink} := by
  rw [satisfiesNSTCondition_iff, commonFixedPoints_scalarShrink]
  refine ⟨iInter_fixedPoints_scalarPerturbed hη_pos hη_inj, singleton_nonempty 0, ?_⟩
  intro x _ hres T₀ hT₀
  rw [mem_singleton_iff.mp hT₀]
  have hη_abs : Tendsto (fun k : ℕ ↦ |η k|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hη_tend.abs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hres.add hη_abs) (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
  calc ‖x k - scalarShrink (x k)‖
      ≤ ‖x k - scalarPerturbed η k (x k)‖ + ‖scalarPerturbed η k (x k) - scalarShrink (x k)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖x k - scalarPerturbed η k (x k)‖ + |η k| :=
        add_le_add le_rfl (norm_scalarPerturbed_sub_scalarShrink_le η k (x k))

/-- Under `0 ≤ η_k` (`k ≥ 1`) and `η_k → 0`, `{scalarPerturbed η}` satisfies the vanishing-error
`phi`-Fejér condition on `{0}` with `ε_k = 2 * η_k + η_k ^ 2`. -/
theorem hasVanishingPhiFejerError_scalarPerturbed {η : ℕ → ℝ}
    (hη_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ η k)
    (hη_tend : Tendsto η atTop (𝓝 0)) :
    HasVanishingPhiFejerError (scalarPerturbed η) {0} (fun k ↦ 2 * η k + η k ^ 2) := by
  rw [hasVanishingPhiFejerError_iff]
  refine ⟨singleton_nonempty 0, fun k hk ↦ ?_, ?_, fun k hk x p hp ↦ ?_⟩
  · have hk0 := hη_nonneg k hk
    positivity
  · have hsq : Tendsto (fun k : ℕ ↦ η k ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) := hη_tend.pow 2
    simpa only [mul_zero, zero_pow two_ne_zero, add_zero] using (hη_tend.const_mul 2).add hsq
  · rw [mem_singleton_iff.mp hp, phi_real_eq, phi_real_eq, sub_zero, sub_zero,
      scalarPerturbed_def]
    have hε : 0 ≤ 2 * η k + η k ^ 2 := by
      have hk0 := hη_nonneg k hk
      positivity
    calc ((1 + η k) * scalarShrink x) ^ 2
        = scalarShrink x ^ 2 + (2 * η k + η k ^ 2) * scalarShrink x ^ 2 := by ring
      _ ≤ x ^ 2 + (2 * η k + η k ^ 2) * 1 :=
          add_le_add (scalarShrink_sq_le_sq x)
            (mul_le_mul_of_nonneg_left (scalarShrink_sq_le_one x) hε)
      _ = x ^ 2 + (2 * η k + η k ^ 2) := by ring

end PerturbedProperties

/-! ### Main Proposition and Harmonic Instantiation -/

section MainAndHarmonic

/-- **Scalar illustrative example**: on `E = ℝ`, for any
positive pairwise distinct sequence `η_k → 0`, setting `Γ = {scalarShrink}` satisfies all
operator-family assumptions of `inertialHybridRetraction_main` with `F(Γ) = {0}` and
`ε_k = 2 * η_k + η_k ^ 2`, and for every parameter choice `0 ≤ α_k ≤ αBar < 1` and bounded
`{β_k}_{k ≥ 1}` the generated sequence `v_k` converges strongly to `0`. -/
theorem scalarExample_main {η : ℕ → ℝ}
    (hη_pos : ∀ k : ℕ, 1 ≤ k → 0 < η k)
    (hη_inj : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k → η j ≠ η k)
    (hη_tend : Tendsto η atTop (𝓝 0))
    {α : ℕ → ℝ} {αBar : ℝ} (hαBar : αBar < 1)
    (hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ αBar)
    {β : ℕ → ℝ} (hβ : Bornology.IsBounded (β '' Set.Ici 1))
    (v₀ : ℝ) :
    commonFixedPoints ({scalarShrink} : Set (ℝ → ℝ)) = ({0} : Set ℝ) ∧
      (∀ T₀ ∈ ({scalarShrink} : Set (ℝ → ℝ)), HasClosedGraph T₀) ∧
      (∀ T₀ ∈ ({scalarShrink} : Set (ℝ → ℝ)), IsGenNonexpansive T₀) ∧
      SatisfiesNSTCondition (scalarPerturbed η) ({scalarShrink} : Set (ℝ → ℝ)) ∧
      HasVanishingPhiFejerError (scalarPerturbed η)
        (commonFixedPoints ({scalarShrink} : Set (ℝ → ℝ)))
        (fun k ↦ 2 * η k + η k ^ 2) ∧
      Tendsto (inertialHybridV (scalarPerturbed η) (fun k ↦ 2 * η k + η k ^ 2) α β v₀)
        atTop (𝓝 (0 : ℝ)) := by
  have hF : commonFixedPoints ({scalarShrink} : Set (ℝ → ℝ)) = {0} :=
    commonFixedPoints_scalarShrink
  have hΓ_closed : ∀ T₀ ∈ ({scalarShrink} : Set (ℝ → ℝ)), HasClosedGraph T₀ := by
    intro T₀ hT₀
    rw [mem_singleton_iff.mp hT₀]
    exact hasClosedGraph_scalarShrink
  have hΓ_nonexp : ∀ T₀ ∈ ({scalarShrink} : Set (ℝ → ℝ)), IsGenNonexpansive T₀ := by
    intro T₀ hT₀
    rw [mem_singleton_iff.mp hT₀]
    exact isGenNonexpansive_scalarShrink
  have hNST : SatisfiesNSTCondition (scalarPerturbed η) {scalarShrink} :=
    satisfiesNSTCondition_scalarPerturbed hη_pos hη_inj hη_tend
  have hErr : HasVanishingPhiFejerError (scalarPerturbed η)
      (commonFixedPoints {scalarShrink}) (fun k ↦ 2 * η k + η k ^ 2) := by
    rw [hF]
    exact hasVanishingPhiFejerError_scalarPerturbed (fun k hk ↦ (hη_pos k hk).le) hη_tend
  have hmain := inertialHybridRetraction_main hΓ_closed hΓ_nonexp hNST hErr hαBar hα hβ v₀
  have hconv :
      Tendsto (inertialHybridV (scalarPerturbed η) (fun k ↦ 2 * η k + η k ^ 2) α β v₀)
        atTop (𝓝 (0 : ℝ)) := by
    have hproj := hmain.2.2.1
    rwa [hF, phiProj_singleton] at hproj
  exact ⟨hF, hΓ_closed, hΓ_nonexp, hNST, hErr, hconv⟩

/-- Shrinking-retract properties and uniqueness of `v_{k+1} = R_{C_{k+1}} v_0` in
`scalarExample_main`. -/
theorem scalarExample_retraction_props {η : ℕ → ℝ}
    (hη_pos : ∀ k : ℕ, 1 ≤ k → 0 < η k)
    (hη_inj : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k → η j ≠ η k)
    (hη_tend : Tendsto η atTop (𝓝 0))
    {α : ℕ → ℝ} {αBar : ℝ} (hαBar : αBar < 1)
    (hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ αBar)
    {β : ℕ → ℝ} (hβ : Bornology.IsBounded (β '' Set.Ici 1))
    (v₀ : ℝ) :
    (∀ k : ℕ, 1 ≤ k →
        (inertialHybridC (scalarPerturbed η) (fun k ↦ 2 * η k + η k ^ 2) α β v₀ k).Nonempty ∧
          IsClosed (inertialHybridC (scalarPerturbed η) (fun k ↦ 2 * η k + η k ^ 2) α β v₀ k) ∧
          IsSunnyGenNonexpRetract
            (inertialHybridC (scalarPerturbed η) (fun k ↦ 2 * η k + η k ^ 2) α β v₀ k)) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ R : ℝ → ℝ,
        IsSunnyGenNonexpRetractionOnto R
            (inertialHybridC (scalarPerturbed η) (fun k ↦ 2 * η k + η k ^ 2) α β v₀ (k + 1)) →
          inertialHybridV (scalarPerturbed η) (fun k ↦ 2 * η k + η k ^ 2) α β v₀ (k + 1) =
            R v₀) := by
  obtain ⟨-, hΓ_closed, hΓ_nonexp, hNST, hErr, -⟩ :=
    scalarExample_main hη_pos hη_inj hη_tend hαBar hα hβ v₀
  have hmain := inertialHybridRetraction_main hΓ_closed hΓ_nonexp hNST hErr hαBar hα hβ v₀
  exact ⟨hmain.1, hmain.2.1⟩

private lemma harmonicEta_pos (k : ℕ) (hk : 1 ≤ k) : 0 < (1 : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  positivity

private lemma harmonicEta_inj (j k : ℕ) (hne : j ≠ k) :
    (1 : ℝ) / (j : ℝ) ≠ (1 : ℝ) / (k : ℝ) := by
  intro heq
  simp only [one_div, inv_inj, Nat.cast_inj] at heq
  exact hne heq

private lemma harmonicError_eq (k : ℕ) :
    2 * ((1 : ℝ) / (k : ℝ)) + ((1 : ℝ) / (k : ℝ)) ^ 2 = 2 / (k : ℝ) + 1 / (k : ℝ) ^ 2 := by
  ring

/-- Divergence of the partial sums `∑ k ∈ Icc 1 N, (2 / k + 1 / k ^ 2) → +∞` for the harmonic
instantiation `η_k = 1 / k`. -/
theorem tendsto_sum_Icc_harmonicError_atTop :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (2 / (k : ℝ) + 1 / (k : ℝ) ^ 2)) atTop atTop := by
  refine tendsto_atTop_mono (fun N ↦ ?_) Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hIco : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := rfl
  rw [hIco, ← Finset.sum_Ico_add' (fun k : ℕ ↦ 2 / (k : ℝ) + 1 / (k : ℝ) ^ 2) 0 N 1]
  simp only [Nat.Ico_zero_eq_range]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  push_cast
  have h1 : (0 : ℝ) ≤ 1 / ((i : ℝ) + 1) := by positivity
  have h2 : (0 : ℝ) ≤ 1 / ((i : ℝ) + 1) ^ 2 := by positivity
  have hid : (2 : ℝ) / ((i : ℝ) + 1) =
      1 / ((i : ℝ) + 1) + 1 / ((i : ℝ) + 1) := by ring
  linarith

/-- **Non-summable harmonic instantiation (`η_k = 1 / k`)**: choosing `η_k = 1 / k` (`k ≥ 1`)
produces `ε_k = 2 / k + 1 / k ^ 2` satisfying `ε_k → 0`, `¬ Summable ε`, and strong convergence
`v_k → 0` for every admissible parameter choice `0 ≤ α_k ≤ αBar < 1` and bounded
`{β_k}_{k ≥ 1}`. -/
theorem scalarExample_harmonic_nonSummable
    {α : ℕ → ℝ} {αBar : ℝ} (hαBar : αBar < 1)
    (hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ αBar)
    {β : ℕ → ℝ} (hβ : Bornology.IsBounded (β '' Set.Ici 1))
    (v₀ : ℝ) :
    Tendsto (fun k : ℕ ↦ 2 / (k : ℝ) + 1 / (k : ℝ) ^ 2) atTop (𝓝 0) ∧
      ¬ Summable (fun k : ℕ ↦ 2 / (k : ℝ) + 1 / (k : ℝ) ^ 2) ∧
      Tendsto
        (inertialHybridV (scalarPerturbed (fun k : ℕ ↦ 1 / (k : ℝ)))
          (fun k ↦ 2 / (k : ℝ) + 1 / (k : ℝ) ^ 2) α β v₀)
        atTop (𝓝 (0 : ℝ)) := by
  have hη_tend : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hfun : (fun k : ℕ ↦ 2 * ((1 : ℝ) / (k : ℝ)) + ((1 : ℝ) / (k : ℝ)) ^ 2) =
      fun k : ℕ ↦ 2 / (k : ℝ) + 1 / (k : ℝ) ^ 2 := funext harmonicError_eq
  obtain ⟨-, -, -, -, hErr, hconv⟩ :=
    scalarExample_main harmonicEta_pos (fun j k _ _ hne ↦ harmonicEta_inj j k hne) hη_tend
      hαBar hα hβ v₀
  rw [hfun] at hErr hconv
  have hε_tend : Tendsto (fun k : ℕ ↦ 2 / (k : ℝ) + 1 / (k : ℝ) ^ 2) atTop (𝓝 0) :=
    (hasVanishingPhiFejerError_iff.mp hErr).2.2.1
  have hε_nsumm : ¬ Summable (fun k : ℕ ↦ 2 / (k : ℝ) + 1 / (k : ℝ) ^ 2) := by
    intro hsum
    apply Real.not_summable_one_div_natCast
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum
    have h1 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
    have hid : (2 : ℝ) / (k : ℝ) = 1 / (k : ℝ) + 1 / (k : ℝ) := by ring
    linarith
  exact ⟨hε_tend, hε_nsumm, hconv⟩

/-- Concrete parameter non-vacuity witness for `scalarExample_harmonic_nonSummable` with
`α_k = 1 / 2`, `β_k = 1 / 2`, and `v_0 = 1`. -/
theorem scalarExample_harmonic_concrete_witness :
    Tendsto
      (inertialHybridV (scalarPerturbed (fun k : ℕ ↦ 1 / (k : ℝ)))
        (fun k ↦ 2 / (k : ℝ) + 1 / (k : ℝ) ^ 2)
        (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) 1)
      atTop (𝓝 (0 : ℝ)) := by
  have hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) := fun _ _ ↦
    ⟨by norm_num, le_rfl⟩
  have hβ : Bornology.IsBounded ((fun _ : ℕ ↦ (1 / 2 : ℝ)) '' Set.Ici 1) :=
    (Bornology.isBounded_singleton (x := (1 / 2 : ℝ))).subset (by rintro _ ⟨_, _, rfl⟩; rfl)
  exact (scalarExample_harmonic_nonSummable (by norm_num : (1 / 2 : ℝ) < 1) hα hβ 1).2.2

end MainAndHarmonic

end Papers.arxiv_2606_00528

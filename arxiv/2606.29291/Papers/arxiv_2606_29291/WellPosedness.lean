module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Jalil Ahmad, Animikh Biswas,
   Kathleen Hoffman, "A Data-Assimilation-Augmented Optimization Framework for Parameter
   Estimation in Dynamical Systems", arXiv:2606.29291, https://arxiv.org/abs/2606.29291. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2606_29291.Defs
public import Papers.arxiv_2606_29291.Identifiability

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Full-State Well-Posedness, Degenerate Trajectories, and Input-Output Equation

Full-state data-to-parameter well-posedness and the third-order `x`-observation input-output
differential equation for the Lorenz-63 system from Ahmad, Biswas, and Hoffman
(`arXiv:2606.29291v1`, Section 4.2 and Section 5.1) under standard Lean axioms.

## Main declarations

- `lorenzFullRecoveryMap`, `lorenzField_eq_iff_eq_lorenzFullRecoveryMap`,
  `eq_lorenzFullRecoveryMap_of_hasDerivWithinAt`,
  `eq_lorenzFullRecoveryMap_of_isLorenzTrajectory`, `IsC1BoundedOn`, `c1BdNorm`,
  `IsC1BoundedOn.sub`, `isC1BoundedOn_Icc_of_isLorenzTrajectory`, `lorenzFullObsLipConst`,
  `norm_sub_le_lorenzFullObsLipConst_mul_c1BdNorm`: pointwise parameter recovery, guarded
  `C¹_bd(I; ℝ³)` norm, and quantitative Lipschitz inverse stability.
- `isCompleteLorenzTrajectory_zero`, `isStructurallyNonIdentifiable_zero_equil`,
  `isLorenzTrajectory_lorenzEquilPos_iff`, `isLorenzTrajectory_lorenzEquilNeg_iff`,
  `isStructurallyGloballyIdentifiableAt_lorenzEquilPos`,
  `isStructurallyNonIdentifiable_lorenzEquilPos`, `lorenzZAxisTrajectory`,
  `isLorenzTrajectory_lorenzZAxisTrajectory_iff`,
  `isStructurallyGloballyIdentifiableAt_lorenzZAxisTrajectory_two`,
  `isStructurallyNonIdentifiable_lorenzZAxisTrajectory`: degenerate equilibria and `z`-axis
  trajectories.
- `exists_notMem_lorenzDegeneracySet_of_not_equil_not_zAxis`,
  `exists_Icc_mem_lorenzNonDegeneracySet_of_not_equil_not_zAxis`,
  `exists_Icc_lorenzNonDegeneracySet_chaotic_vec3_one`: real-analytic dichotomy away from
  equilibria and the `z`-axis, instantiated on `lorenzChaoticParam` at `(1, 1, 1)`.
- `lorenzInputOutputResidual`, `contDiffOn_lorenzCoordZero`, `deriv_lorenzCoordZero_eq`,
  `deriv_iterate_two_lorenzCoordZero_eq`, `deriv_iterate_three_lorenzCoordZero_eq`,
  `lorenzInputOutputResidual_eq_zero_of_hasDerivAt`,
  `lorenzInputOutputResidual_lorenzZAxisTrajectory`,
  `not_isStructurallyLocallyIdentifiableAt_obsX_lorenzZAxisTrajectory`: third-order `x`-only
  input-output differential equation and complete unidentifiability along the `z`-axis.

## Source correspondence

- `arXiv:2606.29291v1`, `main.tex` Section 4.2 (`\label{thm:wellposedness}` (i)–(v)) and Section
  5.1 (`\label{LorenzInOut}` and `z`-axis unidentifiability remark).

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2606_29291

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Pointwise Parameter Recovery, Guarded `C¹_bd` Norm & Lipschitz Stability -/

/-- Pointwise full-state parameter recovery map
`Φ(x, y, z, ẋ, ẏ, ż) = (ẋ / (y - x), (ẏ + x z + y) / x, (x y - ż) / z)` for the Lorenz-63
system away from `lorenzDegeneracySet`. -/
noncomputable def lorenzFullRecoveryMap (u uDot : ℝ³) : ℝ³ :=
  vec3 (uDot 0 / (u 1 - u 0)) ((uDot 1 + u 0 * u 2 + u 1) / u 0) ((u 0 * u 1 - uDot 2) / u 2)
lemma lorenzFullRecoveryMap_def (u uDot : ℝ³) : lorenzFullRecoveryMap u uDot =
    vec3 (uDot 0 / (u 1 - u 0)) ((uDot 1 + u 0 * u 2 + u 1) / u 0) ((u 0 * u 1 - uDot 2) / u 2) :=
  rfl
@[simp, grind =] lemma lorenzFullRecoveryMap_apply_zero (u uDot : ℝ³) :
    lorenzFullRecoveryMap u uDot 0 = uDot 0 / (u 1 - u 0) := rfl
@[simp, grind =] lemma lorenzFullRecoveryMap_apply_one (u uDot : ℝ³) :
    lorenzFullRecoveryMap u uDot 1 = (uDot 1 + u 0 * u 2 + u 1) / u 0 := rfl
@[simp, grind =] lemma lorenzFullRecoveryMap_apply_two (u uDot : ℝ³) :
    lorenzFullRecoveryMap u uDot 2 = (u 0 * u 1 - uDot 2) / u 2 := rfl
/-- Complement characterization of `lorenzDegeneracySet`: `u ∉ 𝒮` iff `u 1 ≠ u 0`, `u 0 ≠ 0`,
and `u 2 ≠ 0`. -/
theorem notMem_lorenzDegeneracySet_iff {u : ℝ³} :
    u ∉ lorenzDegeneracySet ↔ u 1 ≠ u 0 ∧ u 0 ≠ 0 ∧ u 2 ≠ 0 := by
  simp [mem_lorenzDegeneracySet_iff, not_or]

/-- Algebraic core of full-state parameter recovery: at any state `u` with `u 1 ≠ u 0`,
`u 0 ≠ 0`, and `u 2 ≠ 0`, the linear parameter equation `lorenzField θ' u = uDot` holds if and
only if `θ' = lorenzFullRecoveryMap u uDot`. -/
theorem lorenzField_eq_iff_eq_lorenzFullRecoveryMap {u uDot θ' : ℝ³} (hyx : u 1 ≠ u 0)
    (hx : u 0 ≠ 0) (hz : u 2 ≠ 0) :
    lorenzField θ' u = uDot ↔ θ' = lorenzFullRecoveryMap u uDot := by
  have hsub : u 1 - u 0 ≠ 0 := sub_ne_zero.mpr hyx
  refine ⟨fun h ↦ ext_coords ?_ ?_ ?_, fun h ↦ ?_⟩
  · have h0 : θ' 0 * (u 1 - u 0) = uDot 0 := by simpa using congr_arg (· 0) h
    rwa [lorenzFullRecoveryMap_apply_zero, eq_div_iff hsub]
  · have h1 : u 0 * (θ' 1 - u 2) - u 1 = uDot 1 := by simpa using congr_arg (· 1) h
    rw [lorenzFullRecoveryMap_apply_one, eq_div_iff hx]; linarith
  · have h2 : u 0 * u 1 - θ' 2 * u 2 = uDot 2 := by simpa using congr_arg (· 2) h
    rw [lorenzFullRecoveryMap_apply_two, eq_div_iff hz]; linarith
  · subst h; refine ext_coords ?_ ?_ ?_ <;> simp <;> field_simp [hsub, hx, hz] <;> ring

/-- Pointwise parameter recovery at `t₀` from `(X t₀, uDot)` when `X` solves the Lorenz-63 system
at `t₀` within `I` and `X t₀ ∉ lorenzDegeneracySet`. -/
theorem eq_lorenzFullRecoveryMap_of_hasDerivWithinAt {θ : ℝ³} {I : Set ℝ} {X : ℝ → ℝ³} {t₀ : ℝ}
    {uDot : ℝ³} (hX : HasDerivWithinAt X uDot I t₀)
    (hLor : HasDerivWithinAt X (lorenzField θ (X t₀)) I t₀) (hu : UniqueDiffWithinAt ℝ I t₀)
    (hnd : X t₀ ∉ lorenzDegeneracySet) :
    θ = lorenzFullRecoveryMap (X t₀) uDot ∧
      ∀ θ' : ℝ³, lorenzField θ' (X t₀) = uDot ↔ θ' = lorenzFullRecoveryMap (X t₀) uDot := by
  obtain ⟨hyx, hx, hz⟩ := notMem_lorenzDegeneracySet_iff.mp hnd
  have heq : lorenzField θ (X t₀) = uDot := (hLor.derivWithin hu).symm.trans (hX.derivWithin hu)
  have hiff : ∀ θ' : ℝ³, lorenzField θ' (X t₀) = uDot ↔ θ' = lorenzFullRecoveryMap (X t₀) uDot :=
    fun _ ↦ lorenzField_eq_iff_eq_lorenzFullRecoveryMap hyx hx hz
  exact ⟨(hiff θ).mp heq, hiff⟩

/-- Trajectory parameter recovery and uniqueness on `I` from a single non-degenerate time
`t₀ ∈ I` with `UniqueDiffWithinAt ℝ I t₀` and `X t₀ ∉ lorenzDegeneracySet`. -/
theorem eq_lorenzFullRecoveryMap_of_isLorenzTrajectory {θ : ℝ³} {I : Set ℝ} {X : ℝ → ℝ³} {t₀ : ℝ}
    (hX : IsLorenzTrajectory θ I X) (ht₀ : t₀ ∈ I) (hu : UniqueDiffWithinAt ℝ I t₀)
    (hnd : X t₀ ∉ lorenzDegeneracySet) :
    θ = lorenzFullRecoveryMap (X t₀) (derivWithin X I t₀) ∧
      ∀ θ' : ℝ³, IsLorenzTrajectory θ' I X → θ' = θ := by
  have hd : HasDerivWithinAt X (derivWithin X I t₀) I t₀ :=
    (hX t₀ ht₀).differentiableWithinAt.hasDerivWithinAt
  obtain ⟨hθ, hiff⟩ := eq_lorenzFullRecoveryMap_of_hasDerivWithinAt hd (hX t₀ ht₀) hu hnd
  exact ⟨hθ, fun θ' hX' ↦ ((hiff θ').mp ((hX' t₀ ht₀).derivWithin hu).symm).trans hθ.symm⟩

/-- Guarded membership predicate for `C¹_bd(I; ℝ³)`: `I` is nonempty with unique derivatives on
`I`, `X` is differentiable on `I`, and both `t ↦ ‖X t‖` and `t ↦ ‖derivWithin X I t‖` are bounded
above on `I`. -/
def IsC1BoundedOn (I : Set ℝ) (X : ℝ → ℝ³) : Prop :=
  I.Nonempty ∧ UniqueDiffOn ℝ I ∧ DifferentiableOn ℝ X I ∧
    BddAbove ((fun t ↦ ‖X t‖) '' I) ∧ BddAbove ((fun t ↦ ‖derivWithin X I t‖) '' I)
lemma isC1BoundedOn_def (I : Set ℝ) (X : ℝ → ℝ³) :
    IsC1BoundedOn I X = (I.Nonempty ∧ UniqueDiffOn ℝ I ∧ DifferentiableOn ℝ X I ∧
      BddAbove ((fun t ↦ ‖X t‖) '' I) ∧ BddAbove ((fun t ↦ ‖derivWithin X I t‖) '' I)) := rfl
@[simp, grind =] lemma isC1BoundedOn_iff {I : Set ℝ} {X : ℝ → ℝ³} :
    IsC1BoundedOn I X ↔ I.Nonempty ∧ UniqueDiffOn ℝ I ∧ DifferentiableOn ℝ X I ∧
      BddAbove ((fun t ↦ ‖X t‖) '' I) ∧ BddAbove ((fun t ↦ ‖derivWithin X I t‖) '' I) := Iff.rfl

/-- Guarded `C¹_bd(I; ℝ³)` norm `sup_{t ∈ I} ‖X t‖ + sup_{t ∈ I} ‖derivWithin X I t‖`. -/
noncomputable def c1BdNorm (I : Set ℝ) (X : ℝ → ℝ³) : ℝ :=
  sSup ((fun t ↦ ‖X t‖) '' I) + sSup ((fun t ↦ ‖derivWithin X I t‖) '' I)
lemma c1BdNorm_def (I : Set ℝ) (X : ℝ → ℝ³) :
    c1BdNorm I X = sSup ((fun t ↦ ‖X t‖) '' I) + sSup ((fun t ↦ ‖derivWithin X I t‖) '' I) := rfl
/-- Pointwise bound `‖X t‖ + ‖derivWithin X I t‖ ≤ c1BdNorm I X` for `X` satisfying
`IsC1BoundedOn I X` and `t ∈ I`. -/
theorem norm_add_norm_derivWithin_le_c1BdNorm {I : Set ℝ} {X : ℝ → ℝ³} (h : IsC1BoundedOn I X)
    {t : ℝ} (ht : t ∈ I) : ‖X t‖ + ‖derivWithin X I t‖ ≤ c1BdNorm I X :=
  add_le_add (le_csSup h.2.2.2.1 ⟨t, ht, rfl⟩) (le_csSup h.2.2.2.2 ⟨t, ht, rfl⟩)
lemma norm_le_c1BdNorm {I : Set ℝ} {X : ℝ → ℝ³} (h : IsC1BoundedOn I X) {t : ℝ} (ht : t ∈ I) :
    ‖X t‖ ≤ c1BdNorm I X :=
  by linarith [norm_add_norm_derivWithin_le_c1BdNorm h ht, norm_nonneg (derivWithin X I t)]
lemma norm_derivWithin_le_c1BdNorm {I : Set ℝ} {X : ℝ → ℝ³} (h : IsC1BoundedOn I X) {t : ℝ}
    (ht : t ∈ I) : ‖derivWithin X I t‖ ≤ c1BdNorm I X :=
  by linarith [norm_add_norm_derivWithin_le_c1BdNorm h ht, norm_nonneg (X t)]
/-- Nonnegativity of `c1BdNorm I X` under `IsC1BoundedOn I X`. -/
theorem c1BdNorm_nonneg {I : Set ℝ} {X : ℝ → ℝ³} (h : IsC1BoundedOn I X) : 0 ≤ c1BdNorm I X := by
  obtain ⟨t₀, ht₀⟩ := h.1
  linarith [norm_add_norm_derivWithin_le_c1BdNorm h ht₀, norm_nonneg (X t₀),
    norm_nonneg (derivWithin X I t₀)]

/-- Closure of `IsC1BoundedOn I` under subtraction of trajectories. -/
theorem IsC1BoundedOn.sub {I : Set ℝ} {X₁ X₂ : ℝ → ℝ³} (h₁ : IsC1BoundedOn I X₁)
    (h₂ : IsC1BoundedOn I X₂) : IsC1BoundedOn I (X₁ - X₂) := by
  refine ⟨h₁.1, h₁.2.1, h₁.2.2.1.sub h₂.2.2.1, ⟨c1BdNorm I X₁ + c1BdNorm I X₂, ?_⟩,
    ⟨c1BdNorm I X₁ + c1BdNorm I X₂, ?_⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (norm_sub_le (X₁ t) (X₂ t)).trans (add_le_add (norm_le_c1BdNorm h₁ ht)
      (norm_le_c1BdNorm h₂ ht))
  · rintro _ ⟨t, ht, rfl⟩
    have hd : derivWithin (X₁ - X₂) I t = derivWithin X₁ I t - derivWithin X₂ I t :=
      ((h₁.2.2.1 t ht).hasDerivWithinAt.sub (h₂.2.2.1 t ht).hasDerivWithinAt).derivWithin
        (h₁.2.1 t ht)
    dsimp only; rw [hd]
    exact (norm_sub_le _ _).trans (add_le_add (norm_derivWithin_le_c1BdNorm h₁ ht)
      (norm_derivWithin_le_c1BdNorm h₂ ht))

/-- Every Lorenz trajectory on a nontrivial compact interval `[a, b]` (`a < b`) belongs to
`C¹_bd([a, b]; ℝ³)`. -/
theorem isC1BoundedOn_Icc_of_isLorenzTrajectory {θ : ℝ³} {a b : ℝ} (hab : a < b) {X : ℝ → ℝ³}
    (hX : IsLorenzTrajectory θ (Icc a b) X) : IsC1BoundedOn (Icc a b) X := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hcont : ContinuousOn X (Icc a b) := fun t ht ↦ (hX t ht).continuousWithinAt
  have hd_eq : EqOn (derivWithin X (Icc a b)) (fun t ↦ lorenzField θ (X t)) (Icc a b) :=
    fun t ht ↦ (hX t ht).derivWithin (hud t ht)
  have hd_cont : ContinuousOn (derivWithin X (Icc a b)) (Icc a b) :=
    ((contDiff_lorenzField_right θ).continuous.comp_continuousOn hcont).congr hd_eq
  exact ⟨nonempty_Icc.mpr hab.le, hud, fun t ht ↦ (hX t ht).differentiableWithinAt,
    (isCompact_Icc.image_of_continuousOn hcont.norm).bddAbove,
    (isCompact_Icc.image_of_continuousOn hd_cont.norm).bddAbove⟩

/-- Explicit Lipschitz constant `√3 (1 + 4 M + 3 M²) / δ²` for full-state parameter recovery on
`lorenzNonDegeneracySet δ` over trajectories of `C¹_bd` norm at most `M`. -/
noncomputable def lorenzFullObsLipConst (δ M : ℝ) : ℝ :=
  Real.sqrt 3 * (1 + 4 * M + 3 * M ^ 2) / δ ^ 2
lemma lorenzFullObsLipConst_def (δ M : ℝ) :
    lorenzFullObsLipConst δ M = Real.sqrt 3 * (1 + 4 * M + 3 * M ^ 2) / δ ^ 2 := rfl
/-- Strict positivity of `lorenzFullObsLipConst δ M` for `0 < δ` and `0 ≤ M`. -/
theorem lorenzFullObsLipConst_pos {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    0 < lorenzFullObsLipConst δ M := by rw [lorenzFullObsLipConst_def]; positivity

private lemma abs_coord_le_norm (u : ℝ³) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i

private lemma abs_div_sub_div_le {a₁ a₂ b₁ b₂ δ : ℝ} (hδ : 0 < δ) (hb₁ : δ ≤ |b₁|)
    (hb₂ : δ ≤ |b₂|) :
    |a₁ / b₁ - a₂ / b₂| ≤ (|a₁ - a₂| * |b₂| + |a₂| * |b₁ - b₂|) / δ ^ 2 := by
  have hb₁_pos : 0 < |b₁| := hδ.trans_le hb₁
  have hb₁_ne : b₁ ≠ 0 := abs_pos.mp hb₁_pos
  have hb₂_ne : b₂ ≠ 0 := abs_pos.mp (hδ.trans_le hb₂)
  have hprod : δ ^ 2 ≤ |b₁ * b₂| := by rw [abs_mul, sq]; exact mul_le_mul hb₁ hb₂ hδ.le hb₁_pos.le
  rw [show a₁ / b₁ - a₂ / b₂ = ((a₁ - a₂) * b₂ - a₂ * (b₁ - b₂)) / (b₁ * b₂) by
    field_simp [hb₁_ne, hb₂_ne]; ring, abs_div]
  have hnum : |(a₁ - a₂) * b₂ - a₂ * (b₁ - b₂)| ≤ |a₁ - a₂| * |b₂| + |a₂| * |b₁ - b₂| := by
    simpa only [abs_mul] using abs_sub ((a₁ - a₂) * b₂) (a₂ * (b₁ - b₂))
  exact (div_le_div_of_nonneg_right hnum (abs_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ) hprod)

/-- Full-state inverse well-posedness estimate: if two `C¹_bd(I; ℝ³)` Lorenz trajectories `X₁, X₂`
for parameters `θ₁, θ₂` remain in `lorenzNonDegeneracySet δ` (`0 < δ`) on `I`, then `‖θ₁ - θ₂‖` is
bounded by `lorenzFullObsLipConst δ (max (c1BdNorm I X₁) (c1BdNorm I X₂)) * c1BdNorm I (X₁ - X₂)`.
-/
theorem norm_sub_le_lorenzFullObsLipConst_mul_c1BdNorm {θ₁ θ₂ : ℝ³} {I : Set ℝ} {δ : ℝ}
    (hδ : 0 < δ) {X₁ X₂ : ℝ → ℝ³} (hX₁ : IsLorenzTrajectory θ₁ I X₁)
    (hX₂ : IsLorenzTrajectory θ₂ I X₂) (hC1₁ : IsC1BoundedOn I X₁) (hC1₂ : IsC1BoundedOn I X₂)
    (hnd : ∀ t ∈ I, X₁ t ∈ lorenzNonDegeneracySet δ ∧ X₂ t ∈ lorenzNonDegeneracySet δ) :
    ‖θ₁ - θ₂‖ ≤
      lorenzFullObsLipConst δ (max (c1BdNorm I X₁) (c1BdNorm I X₂)) *
        c1BdNorm I (X₁ - X₂) := by
  obtain ⟨t₀, ht₀⟩ := hC1₁.1
  have hC1_sub : IsC1BoundedOn I (X₁ - X₂) := hC1₁.sub hC1₂
  let M : ℝ := max (c1BdNorm I X₁) (c1BdNorm I X₂); let E : ℝ := c1BdNorm I (X₁ - X₂)
  have hM_nonneg : 0 ≤ M := (c1BdNorm_nonneg hC1₁).trans (le_max_left _ _)
  have hE_nonneg : 0 ≤ E := c1BdNorm_nonneg hC1_sub
  let u₁ : ℝ³ := X₁ t₀; let u₂ : ℝ³ := X₂ t₀
  let v₁ : ℝ³ := derivWithin X₁ I t₀; let v₂ : ℝ³ := derivWithin X₂ I t₀
  have hud₀ : UniqueDiffWithinAt ℝ I t₀ := hC1₁.2.1 t₀ ht₀
  obtain ⟨hd1_10, hd1_0, hd1_2⟩ := abs_coords_ge_of_mem_lorenzNonDegeneracySet (hnd t₀ ht₀).1
  obtain ⟨hd2_10, hd2_0, hd2_2⟩ := abs_coords_ge_of_mem_lorenzNonDegeneracySet (hnd t₀ ht₀).2
  have hnd₁ : u₁ ∉ lorenzDegeneracySet := notMem_lorenzDegeneracySet_iff.mpr
    ⟨sub_ne_zero.mp (abs_pos.mp (hδ.trans_le hd1_10)),
      abs_pos.mp (hδ.trans_le hd1_0), abs_pos.mp (hδ.trans_le hd1_2)⟩
  have hnd₂ : u₂ ∉ lorenzDegeneracySet := notMem_lorenzDegeneracySet_iff.mpr
    ⟨sub_ne_zero.mp (abs_pos.mp (hδ.trans_le hd2_10)),
      abs_pos.mp (hδ.trans_le hd2_0), abs_pos.mp (hδ.trans_le hd2_2)⟩
  have hθ₁ : θ₁ = lorenzFullRecoveryMap u₁ v₁ :=
    (eq_lorenzFullRecoveryMap_of_isLorenzTrajectory hX₁ ht₀ hud₀ hnd₁).1
  have hθ₂ : θ₂ = lorenzFullRecoveryMap u₂ v₂ :=
    (eq_lorenzFullRecoveryMap_of_isLorenzTrajectory hX₂ ht₀ hud₀ hnd₂).1
  have hu₁M (i : Fin 3) : |u₁ i| ≤ M :=
    (abs_coord_le_norm u₁ i).trans ((norm_le_c1BdNorm hC1₁ ht₀).trans (le_max_left _ _))
  have hu₂M (i : Fin 3) : |u₂ i| ≤ M :=
    (abs_coord_le_norm u₂ i).trans ((norm_le_c1BdNorm hC1₂ ht₀).trans (le_max_right _ _))
  have hv₂M (i : Fin 3) : |v₂ i| ≤ M :=
    (abs_coord_le_norm v₂ i).trans
      ((norm_derivWithin_le_c1BdNorm hC1₂ ht₀).trans (le_max_right _ _))
  have hu_diff (i : Fin 3) : |u₁ i - u₂ i| ≤ E :=
    (abs_coord_le_norm (u₁ - u₂) i).trans (norm_le_c1BdNorm hC1_sub ht₀)
  have hv_sub : derivWithin (X₁ - X₂) I t₀ = v₁ - v₂ :=
    ((hC1₁.2.2.1 t₀ ht₀).hasDerivWithinAt.sub (hC1₂.2.2.1 t₀ ht₀).hasDerivWithinAt).derivWithin
      hud₀
  have hv_diff (i : Fin 3) : |v₁ i - v₂ i| ≤ E := by
    have hle := (abs_coord_le_norm (derivWithin (X₁ - X₂) I t₀) i).trans
      (norm_derivWithin_le_c1BdNorm hC1_sub ht₀)
    rwa [hv_sub] at hle
  let Lc : ℝ := (1 + 4 * M + 3 * M ^ 2) / δ ^ 2
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have h0_le : |θ₁ 0 - θ₂ 0| ≤ Lc * E := by
    rw [hθ₁, hθ₂, lorenzFullRecoveryMap_apply_zero, lorenzFullRecoveryMap_apply_zero]
    refine (abs_div_sub_div_le hδ hd1_10 hd2_10).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ2_pos]
    have hb₂ : |u₂ 1 - u₂ 0| ≤ 2 * M := by linarith [abs_sub (u₂ 1) (u₂ 0), hu₂M 1, hu₂M 0]
    have hbd : |(u₁ 1 - u₁ 0) - (u₂ 1 - u₂ 0)| ≤ 2 * E := by
      rw [show (u₁ 1 - u₁ 0) - (u₂ 1 - u₂ 0) = (u₁ 1 - u₂ 1) - (u₁ 0 - u₂ 0) by ring]
      linarith [abs_sub (u₁ 1 - u₂ 1) (u₁ 0 - u₂ 0), hu_diff 1, hu_diff 0]
    nlinarith [hv_diff 0, hv₂M 0, abs_nonneg (v₁ 0 - v₂ 0), abs_nonneg (v₂ 0), hM_nonneg,
      hE_nonneg, sq_nonneg M]
  have h1_le : |θ₁ 1 - θ₂ 1| ≤ Lc * E := by
    rw [hθ₁, hθ₂, lorenzFullRecoveryMap_apply_one, lorenzFullRecoveryMap_apply_one]
    refine (abs_div_sub_div_le hδ hd1_0 hd2_0).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ2_pos]
    have ha₂ : |v₂ 1 + u₂ 0 * u₂ 2 + u₂ 1| ≤ 2 * M + M ^ 2 := by
      have htri1 := abs_add_le (v₂ 1 + u₂ 0 * u₂ 2) (u₂ 1)
      have htri2 := abs_add_le (v₂ 1) (u₂ 0 * u₂ 2); rw [abs_mul] at htri2
      nlinarith [hv₂M 1, hu₂M 0, hu₂M 1, hu₂M 2, abs_nonneg (u₂ 0), hM_nonneg]
    have had : |(v₁ 1 + u₁ 0 * u₁ 2 + u₁ 1) - (v₂ 1 + u₂ 0 * u₂ 2 + u₂ 1)| ≤ (2 + 2 * M) * E := by
      rw [show (v₁ 1 + u₁ 0 * u₁ 2 + u₁ 1) - (v₂ 1 + u₂ 0 * u₂ 2 + u₂ 1) =
        (v₁ 1 - v₂ 1) + ((u₁ 0 - u₂ 0) * u₁ 2 + u₂ 0 * (u₁ 2 - u₂ 2)) + (u₁ 1 - u₂ 1) by ring]
      have htri1 := abs_add_le ((v₁ 1 - v₂ 1) + ((u₁ 0 - u₂ 0) * u₁ 2 + u₂ 0 * (u₁ 2 - u₂ 2)))
        (u₁ 1 - u₂ 1)
      have htri2 := abs_add_le (v₁ 1 - v₂ 1) ((u₁ 0 - u₂ 0) * u₁ 2 + u₂ 0 * (u₁ 2 - u₂ 2))
      have htri3 := abs_add_le ((u₁ 0 - u₂ 0) * u₁ 2) (u₂ 0 * (u₁ 2 - u₂ 2))
      rw [abs_mul, abs_mul] at htri3
      nlinarith [hv_diff 1, hu_diff 0, hu_diff 1, hu_diff 2, hu₁M 2, hu₂M 0,
        abs_nonneg (u₁ 0 - u₂ 0), abs_nonneg (u₂ 0), hM_nonneg, hE_nonneg]
    nlinarith [hu₂M 0, hu_diff 0, abs_nonneg (u₂ 0),
      abs_nonneg ((v₁ 1 + u₁ 0 * u₁ 2 + u₁ 1) - (v₂ 1 + u₂ 0 * u₂ 2 + u₂ 1)),
      abs_nonneg (v₂ 1 + u₂ 0 * u₂ 2 + u₂ 1), hM_nonneg, hE_nonneg]
  have h2_le : |θ₁ 2 - θ₂ 2| ≤ Lc * E := by
    rw [hθ₁, hθ₂, lorenzFullRecoveryMap_apply_two, lorenzFullRecoveryMap_apply_two]
    refine (abs_div_sub_div_le hδ hd1_2 hd2_2).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ2_pos]
    have ha₂ : |u₂ 0 * u₂ 1 - v₂ 2| ≤ M ^ 2 + M := by
      have htri := abs_sub (u₂ 0 * u₂ 1) (v₂ 2); rw [abs_mul] at htri
      nlinarith [hu₂M 0, hu₂M 1, hv₂M 2, abs_nonneg (u₂ 0), hM_nonneg]
    have had : |(u₁ 0 * u₁ 1 - v₁ 2) - (u₂ 0 * u₂ 1 - v₂ 2)| ≤ (1 + 2 * M) * E := by
      rw [show (u₁ 0 * u₁ 1 - v₁ 2) - (u₂ 0 * u₂ 1 - v₂ 2) =
        ((u₁ 0 - u₂ 0) * u₁ 1 + u₂ 0 * (u₁ 1 - u₂ 1)) - (v₁ 2 - v₂ 2) by ring]
      have htri1 := abs_sub ((u₁ 0 - u₂ 0) * u₁ 1 + u₂ 0 * (u₁ 1 - u₂ 1)) (v₁ 2 - v₂ 2)
      have htri2 := abs_add_le ((u₁ 0 - u₂ 0) * u₁ 1) (u₂ 0 * (u₁ 1 - u₂ 1))
      rw [abs_mul, abs_mul] at htri2
      nlinarith [hu_diff 0, hu_diff 1, hv_diff 2, hu₁M 1, hu₂M 0,
        abs_nonneg (u₁ 0 - u₂ 0), abs_nonneg (u₂ 0), hM_nonneg, hE_nonneg]
    nlinarith [hu₂M 2, hu_diff 2, abs_nonneg (u₂ 2),
      abs_nonneg ((u₁ 0 * u₁ 1 - v₁ 2) - (u₂ 0 * u₂ 1 - v₂ 2)),
      abs_nonneg (u₂ 0 * u₂ 1 - v₂ 2), hM_nonneg, hE_nonneg]
  have hsq {x : ℝ} (hx : |x| ≤ Lc * E) : x ^ 2 ≤ (Lc * E) ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg x]) hx
  refine le_of_sq_le_sq ?_ (mul_nonneg (lorenzFullObsLipConst_pos hδ hM_nonneg).le hE_nonneg)
  rw [norm_sq_eq_sum_coords]
  have h3 : (lorenzFullObsLipConst δ M * E) ^ 2 = 3 * (Lc * E) ^ 2 := by
    dsimp only [lorenzFullObsLipConst, Lc]
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  simp only [PiLp.sub_apply]; linarith [hsq h0_le, hsq h1_le, hsq h2_le]

/-! ### 2. Degenerate Equilibrium and `z`-Axis Trajectories -/

private def coordUnitVec (i : Fin 3) (r : ℝ) : ℝ³ :=
  match i with | 0 => vec3 r 0 0 | 1 => vec3 0 r 0 | 2 => vec3 0 0 r
private lemma norm_coordUnitVec (i : Fin 3) {r : ℝ} (hr : 0 ≤ r) : ‖coordUnitVec i r‖ = r :=
  (sq_eq_sq₀ (norm_nonneg _) hr).mp (by rw [norm_sq_eq_sum_coords]; fin_cases i <;>
    simp [coordUnitVec])
private lemma coordUnitVec_self (i : Fin 3) (r : ℝ) : coordUnitVec i r i = r := by
  fin_cases i <;> simp [coordUnitVec]
private lemma coordUnitVec_ne {i j : Fin 3} (hij : j ≠ i) (r : ℝ) : coordUnitVec i r j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [coordUnitVec]

private lemma not_isStructurallyLocallyIdentifiableAt_of_indep_coord {q : ℕ} {Θ U : Set ℝ³}
    (hU_sub : U ⊆ Θ) (hU_open : IsOpen U) (hU_ne : U.Nonempty) (I : Set ℝ)
    (O : ℝ³ → ℝ → EuclideanSpace ℝ (Fin q)) (i : Fin 3)
    (hindep : ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, (∀ j : Fin 3, j ≠ i → θ₂ j = θ₁ j) →
      ∀ t ∈ I, O θ₁ t = O θ₂ t) : ¬ IsStructurallyLocallyIdentifiableAt Θ I O i := by
  intro hloc
  have hnull := ae_iff.mp (isStructurallyLocallyIdentifiableAt_iff.mp hloc)
  have hbad : U ⊆ {θ₁ | ¬(θ₁ ∈ Θ → ∃ B ∈ 𝓝 θ₁, ∀ θ₂ ∈ Θ ∩ B,
      (∀ t ∈ I, O θ₁ t = O θ₂ t) → θ₂ i = θ₁ i)} := fun θ₁ hθ₁U hgood ↦ by
    obtain ⟨B, hB, huniq⟩ := hgood (hU_sub hθ₁U)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU_open.mem_nhds hθ₁U) hB)
    let θ₂ : ℝ³ := θ₁ + coordUnitVec i (r / 2)
    have hθ₂_mem : θ₂ ∈ U ∩ B := hball <| Metric.mem_ball.mpr <| by
      rw [dist_eq_norm, add_sub_cancel_left, norm_coordUnitVec i (half_pos hr).le]; linarith
    have heq : θ₂ i = θ₁ i := huniq θ₂ ⟨hU_sub hθ₂_mem.1, hθ₂_mem.2⟩
      (hindep θ₁ hθ₁U θ₂ hθ₂_mem.1 fun j hj ↦ by simp [θ₂, coordUnitVec_ne hj])
    simp only [θ₂, PiLp.add_apply, coordUnitVec_self] at heq; linarith
  exact (hU_open.measure_ne_zero MeasureTheory.volume hU_ne) (measure_mono_null hbad hnull)

/-- The constant zero curve `t ↦ (0, 0, 0)` is a complete Lorenz trajectory for every parameter
vector `θ ∈ ℝ³`. -/
theorem isCompleteLorenzTrajectory_zero (θ : ℝ³) :
    IsCompleteLorenzTrajectory θ (fun _ : ℝ ↦ (0 : ℝ³)) :=
  fun t ↦ by rw [lorenzField_zero]; exact hasDerivAt_const t (0 : ℝ³)
/-- For every parameter vector `θ ∈ ℝ³` and coordinate `i : Fin 3`, there exists `θ'` differing
from `θ` in coordinate `i` for which `(0, 0, 0)` is still a complete Lorenz trajectory. -/
theorem exists_ne_coord_isCompleteLorenzTrajectory_zero (θ : ℝ³) (i : Fin 3) :
    ∃ θ' : ℝ³, θ' i ≠ θ i ∧ IsCompleteLorenzTrajectory θ' (fun _ : ℝ ↦ (0 : ℝ³)) :=
  ⟨θ + coordUnitVec i 1, by simp [coordUnitVec_self], isCompleteLorenzTrajectory_zero _⟩
/-- Along the origin equilibrium trajectory `t ↦ (0, 0, 0)`, none of the three parameters
`σ, ρ, β` (`i : Fin 3`) is structurally locally identifiable on `ℝ³`. -/
theorem not_isStructurallyLocallyIdentifiableAt_zero_equil (I : Set ℝ) (i : Fin 3) :
    ¬ IsStructurallyLocallyIdentifiableAt Set.univ I (fun (_ : ℝ³) (_ : ℝ) ↦ (0 : ℝ³)) i :=
  not_isStructurallyLocallyIdentifiableAt_of_indep_coord Subset.rfl isOpen_univ ⟨0, trivial⟩ I _ i
    fun _ _ _ _ _ _ _ ↦ rfl
/-- The origin equilibrium parameter-to-trajectory map is structurally non-identifiable on
`ℝ³`. -/
theorem isStructurallyNonIdentifiable_zero_equil (I : Set ℝ) :
    IsStructurallyNonIdentifiable Set.univ I (fun (_ : ℝ³) (_ : ℝ) ↦ (0 : ℝ³)) :=
  ⟨0, not_isStructurallyLocallyIdentifiableAt_zero_equil I 0⟩

private lemma isLorenzTrajectory_const_iff {θ' e : ℝ³} {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_ud : UniqueDiffOn ℝ I) :
    IsLorenzTrajectory θ' I (fun _ : ℝ ↦ e) ↔ lorenzField θ' e = 0 := by
  refine ⟨fun hX ↦ ?_, fun he t _ ↦ by rw [he]; exact hasDerivWithinAt_const t I e⟩
  obtain ⟨t₀, ht₀⟩ := hI_ne
  exact ((hX t₀ ht₀).derivWithin (hI_ud t₀ ht₀)).symm.trans
    ((hasDerivWithinAt_const t₀ I e).derivWithin (hI_ud t₀ ht₀))

private lemma lorenzField_eq_zero_of_equil_coords {θ θ' e : ℝ³} (hβ : 0 < θ 2) (hρ : 1 < θ 1)
    (he10 : e 1 = e 0) (he2 : e 2 = θ 1 - 1) (hsq : e 0 ^ 2 = θ 2 * (θ 1 - 1)) :
    (e 2 + 1 = θ 1 ∧ e 0 ^ 2 / e 2 = θ 2) ∧
      (lorenzField θ' e = 0 ↔ θ' 1 = θ 1 ∧ θ' 2 = θ 2) := by
  have he2_pos : 0 < e 2 := by linarith
  have he0_ne : e 0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hsq; linarith [mul_pos hβ (sub_pos.mpr hρ)]
  refine ⟨⟨by linarith, by rw [hsq, he2, mul_div_cancel_right₀ _ (sub_pos.mpr hρ).ne']⟩,
    ⟨fun h0 ↦ ?_, fun ⟨h1, h2⟩ ↦ ext_coords (by simp [he10]) (by simp [he10, he2, h1])
      (by simp [he10, he2, h2, ← sq, hsq])⟩⟩
  have hc1 : e 0 * (θ' 1 - e 2) - e 1 = 0 := by simpa using congr_arg (· 1) h0
  have hc2 : e 0 * e 1 - θ' 2 * e 2 = 0 := by simpa using congr_arg (· 2) h0
  rw [he10] at hc1 hc2
  have hθ'1 : θ' 1 - e 2 - 1 = 0 :=
    (mul_eq_zero.mp (show e 0 * (θ' 1 - e 2 - 1) = 0 by linarith)).resolve_left he0_ne
  have hθ'2 : θ' 2 * e 2 = θ 2 * e 2 := by
    rw [he2] at hc2 ⊢; linarith [hsq, show e 0 * e 0 = e 0 ^ 2 by ring]
  exact ⟨by linarith, mul_right_cancel₀ he2_pos.ne' hθ'2⟩

/-- For `0 ≤ β` and `1 ≤ ρ`, the positive equilibrium `lorenzEquilPos θ` is a complete Lorenz
trajectory under `(σ', ρ, β)` for every `σ' ∈ ℝ`. -/
theorem isCompleteLorenzTrajectory_lorenzEquilPos {θ : ℝ³} (hβ : 0 ≤ θ 2) (hρ : 1 ≤ θ 1)
    (σ' : ℝ) : IsCompleteLorenzTrajectory (vec3 σ' (θ 1) (θ 2)) (fun _ : ℝ ↦ lorenzEquilPos θ) :=
    fun t ↦ by
  have heq : lorenzEquilPos (vec3 σ' (θ 1) (θ 2)) = lorenzEquilPos θ := ext_coords rfl rfl rfl
  have h0 : lorenzField (vec3 σ' (θ 1) (θ 2)) (lorenzEquilPos θ) = 0 := by
    rw [← heq]; exact isLorenzEquilibrium_pos (by simpa using hβ) (by simpa using hρ)
  rw [h0]; exact hasDerivAt_const t _
/-- Exact parameter characterization along the positive nontrivial equilibrium `lorenzEquilPos θ`
(`0 < β`, `1 < ρ`) on any nonempty set `I` with `UniqueDiffOn ℝ I`: `ρ = e 2 + 1` and
`β = (e 0)² / e 2` are uniquely determined, whereas `σ'` is completely unconstrained. -/
theorem isLorenzTrajectory_lorenzEquilPos_iff {θ θ' : ℝ³} (hβ : 0 < θ 2) (hρ : 1 < θ 1)
    {I : Set ℝ} (hI_ne : I.Nonempty) (hI_ud : UniqueDiffOn ℝ I) :
    (lorenzEquilPos θ 2 + 1 = θ 1 ∧ (lorenzEquilPos θ 0) ^ 2 / lorenzEquilPos θ 2 = θ 2) ∧
      (IsLorenzTrajectory θ' I (fun _ : ℝ ↦ lorenzEquilPos θ) ↔ θ' 1 = θ 1 ∧ θ' 2 = θ 2) := by
  have hsq : (lorenzEquilPos θ 0) ^ 2 = θ 2 * (θ 1 - 1) :=
    Real.sq_sqrt (mul_nonneg hβ.le (sub_nonneg.mpr hρ.le))
  obtain ⟨hrec, hiff⟩ := lorenzField_eq_zero_of_equil_coords (θ' := θ') hβ hρ rfl rfl hsq
  exact ⟨hrec, (isLorenzTrajectory_const_iff hI_ne hI_ud).trans hiff⟩

/-- For `0 ≤ β` and `1 ≤ ρ`, the negative equilibrium `lorenzEquilNeg θ` is a complete Lorenz
trajectory under `(σ', ρ, β)` for every `σ' ∈ ℝ`. -/
theorem isCompleteLorenzTrajectory_lorenzEquilNeg {θ : ℝ³} (hβ : 0 ≤ θ 2) (hρ : 1 ≤ θ 1)
    (σ' : ℝ) : IsCompleteLorenzTrajectory (vec3 σ' (θ 1) (θ 2)) (fun _ : ℝ ↦ lorenzEquilNeg θ) :=
    fun t ↦ by
  have heq : lorenzEquilNeg (vec3 σ' (θ 1) (θ 2)) = lorenzEquilNeg θ := ext_coords rfl rfl rfl
  have h0 : lorenzField (vec3 σ' (θ 1) (θ 2)) (lorenzEquilNeg θ) = 0 := by
    rw [← heq]; exact isLorenzEquilibrium_neg (by simpa using hβ) (by simpa using hρ)
  rw [h0]; exact hasDerivAt_const t _
/-- Exact parameter characterization along the negative nontrivial equilibrium `lorenzEquilNeg θ`
(`0 < β`, `1 < ρ`) on any nonempty set `I` with `UniqueDiffOn ℝ I`: `ρ = e 2 + 1` and
`β = (e 0)² / e 2` are uniquely determined, whereas `σ'` is completely unconstrained. -/
theorem isLorenzTrajectory_lorenzEquilNeg_iff {θ θ' : ℝ³} (hβ : 0 < θ 2) (hρ : 1 < θ 1)
    {I : Set ℝ} (hI_ne : I.Nonempty) (hI_ud : UniqueDiffOn ℝ I) :
    (lorenzEquilNeg θ 2 + 1 = θ 1 ∧ (lorenzEquilNeg θ 0) ^ 2 / lorenzEquilNeg θ 2 = θ 2) ∧
      (IsLorenzTrajectory θ' I (fun _ : ℝ ↦ lorenzEquilNeg θ) ↔ θ' 1 = θ 1 ∧ θ' 2 = θ 2) := by
  have hsq : (lorenzEquilNeg θ 0) ^ 2 = θ 2 * (θ 1 - 1) := by
    simp [Real.sq_sqrt (mul_nonneg hβ.le (sub_nonneg.mpr hρ.le))]
  obtain ⟨hrec, hiff⟩ := lorenzField_eq_zero_of_equil_coords (θ' := θ') hβ hρ rfl rfl hsq
  exact ⟨hrec, (isLorenzTrajectory_const_iff hI_ne hI_ud).trans hiff⟩

/-- On `{θ ∈ ℝ³ | 0 < θ 2 ∧ 1 < θ 1}` and any nonempty `I`, both `ρ` (`i = 1`) and `β` (`i = 2`)
are structurally globally identifiable from `lorenzEquilPos`. -/
theorem isStructurallyGloballyIdentifiableAt_lorenzEquilPos {I : Set ℝ} (hI : I.Nonempty) :
    IsStructurallyGloballyIdentifiableAt {θ : ℝ³ | 0 < θ 2 ∧ 1 < θ 1} I
        (fun θ _ ↦ lorenzEquilPos θ) 1 ∧
      IsStructurallyGloballyIdentifiableAt {θ : ℝ³ | 0 < θ 2 ∧ 1 < θ 1} I
        (fun θ _ ↦ lorenzEquilPos θ) 2 := by
  obtain ⟨t₀, ht₀⟩ := hI
  have hboth : ∀ θ₁ ∈ {θ : ℝ³ | 0 < θ 2 ∧ 1 < θ 1}, ∀ θ₂ ∈ {θ : ℝ³ | 0 < θ 2 ∧ 1 < θ 1},
      (∀ t ∈ I, lorenzEquilPos θ₁ = lorenzEquilPos θ₂) → θ₂ 1 = θ₁ 1 ∧ θ₂ 2 = θ₁ 2 := by
    intro θ₁ ⟨hβ₁, hρ₁⟩ θ₂ ⟨hβ₂, hρ₂⟩ hO
    have heq := hO t₀ ht₀
    have h2 : θ₁ 1 - 1 = θ₂ 1 - 1 := by simpa using congr_arg (· 2) heq
    have hρ_eq : θ₂ 1 = θ₁ 1 := by linarith
    have h0 : Real.sqrt (θ₁ 2 * (θ₁ 1 - 1)) = Real.sqrt (θ₂ 2 * (θ₂ 1 - 1)) := by
      simpa using congr_arg (· 0) heq
    have hsq : θ₁ 2 * (θ₁ 1 - 1) = θ₂ 2 * (θ₂ 1 - 1) :=
      (Real.sqrt_inj (mul_nonneg hβ₁.le (sub_nonneg.mpr hρ₁.le))
        (mul_nonneg hβ₂.le (sub_nonneg.mpr hρ₂.le))).mp h0
    rw [hρ_eq] at hsq
    exact ⟨hρ_eq, (mul_right_cancel₀ (sub_pos.mpr hρ₁).ne' hsq).symm⟩
  exact ⟨Filter.Eventually.of_forall fun θ₁ h₁ θ₂ h₂ hO ↦ (hboth θ₁ h₁ θ₂ h₂ hO).1,
    Filter.Eventually.of_forall fun θ₁ h₁ θ₂ h₂ hO ↦ (hboth θ₁ h₁ θ₂ h₂ hO).2⟩

/-- On `{θ ∈ ℝ³ | 0 < θ 2 ∧ 1 < θ 1}`, `σ` (`i = 0`) fails to be structurally locally
identifiable from `lorenzEquilPos`, so `lorenzEquilPos` is structurally non-identifiable. -/
theorem isStructurallyNonIdentifiable_lorenzEquilPos (I : Set ℝ) :
    ¬ IsStructurallyLocallyIdentifiableAt {θ : ℝ³ | 0 < θ 2 ∧ 1 < θ 1} I
        (fun θ _ ↦ lorenzEquilPos θ) 0 ∧
      IsStructurallyNonIdentifiable {θ : ℝ³ | 0 < θ 2 ∧ 1 < θ 1} I
        (fun θ _ ↦ lorenzEquilPos θ) := by
  have hopen : IsOpen {θ : ℝ³ | 0 < θ 2 ∧ 1 < θ 1} :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2)).inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))
  have hnot : ¬ IsStructurallyLocallyIdentifiableAt {θ : ℝ³ | 0 < θ 2 ∧ 1 < θ 1} I
      (fun θ _ ↦ lorenzEquilPos θ) 0 :=
    not_isStructurallyLocallyIdentifiableAt_of_indep_coord Subset.rfl hopen
      ⟨vec3 1 2 1, by norm_num⟩ I _ 0 fun _ _ _ _ hj _ _ ↦ by
        have h1 := hj 1 (by decide); have h2 := hj 2 (by decide)
        exact ext_coords (by simp [h1, h2]) (by simp [h1, h2]) (by simp [h1])
  exact ⟨hnot, ⟨0, hnot⟩⟩

/-- Degenerate `z`-axis trajectory `(0, 0, e^{-β t} z₀)` of the Lorenz-63 system. -/
noncomputable def lorenzZAxisTrajectory (β z₀ t : ℝ) : ℝ³ := vec3 0 0 (Real.exp (-β * t) * z₀)
lemma lorenzZAxisTrajectory_def (β z₀ t : ℝ) :
    lorenzZAxisTrajectory β z₀ t = vec3 0 0 (Real.exp (-β * t) * z₀) := rfl
@[simp, grind =] lemma lorenzZAxisTrajectory_apply_zero (β z₀ t : ℝ) :
    lorenzZAxisTrajectory β z₀ t 0 = 0 := rfl
@[simp, grind =] lemma lorenzZAxisTrajectory_apply_one (β z₀ t : ℝ) :
    lorenzZAxisTrajectory β z₀ t 1 = 0 := rfl
@[simp, grind =] lemma lorenzZAxisTrajectory_apply_two (β z₀ t : ℝ) :
    lorenzZAxisTrajectory β z₀ t 2 = Real.exp (-β * t) * z₀ := rfl
@[simp, grind =] lemma lorenzZAxisTrajectory_zero_time (β z₀ : ℝ) :
    lorenzZAxisTrajectory β z₀ 0 = vec3 0 0 z₀ := by simp [lorenzZAxisTrajectory]
/-- Time derivative of `lorenzZAxisTrajectory β z₀` at every `t ∈ ℝ`. -/
theorem hasDerivAt_lorenzZAxisTrajectory (β z₀ t : ℝ) :
    HasDerivAt (lorenzZAxisTrajectory β z₀) (vec3 0 0 (-β * (Real.exp (-β * t) * z₀))) t := by
  rw [hasDerivAt_iff_coords]; refine ⟨hasDerivAt_const t 0, hasDerivAt_const t 0, ?_⟩
  exact ((((hasDerivAt_id t).const_mul (-β)).exp).mul_const z₀).congr_deriv (by simp; ring)
/-- For all `σ', ρ', β, z₀ ∈ ℝ`, `lorenzZAxisTrajectory β z₀` is a complete Lorenz trajectory for
`(σ', ρ', β)`. -/
theorem isCompleteLorenzTrajectory_lorenzZAxisTrajectory (σ' ρ' β z₀ : ℝ) :
    IsCompleteLorenzTrajectory (vec3 σ' ρ' β) (lorenzZAxisTrajectory β z₀) := fun t ↦
  (hasDerivAt_lorenzZAxisTrajectory β z₀ t).congr_deriv (ext_coords (by simp) (by simp) (by simp))

/-- Exact parameter characterization along `lorenzZAxisTrajectory β z₀` (`z₀ ≠ 0`) on any
nonempty `I` with `UniqueDiffOn ℝ I`: `IsLorenzTrajectory θ' I (lorenzZAxisTrajectory β z₀)` holds
if and only if `θ' 2 = β`, leaving `θ' 0` (`σ'`) and `θ' 1` (`ρ'`) completely arbitrary. -/
theorem isLorenzTrajectory_lorenzZAxisTrajectory_iff {θ' : ℝ³} {β z₀ : ℝ} (hz₀ : z₀ ≠ 0)
    {I : Set ℝ} (hI_ne : I.Nonempty) (hI_ud : UniqueDiffOn ℝ I) :
    IsLorenzTrajectory θ' I (lorenzZAxisTrajectory β z₀) ↔ θ' 2 = β := by
  refine ⟨fun hX ↦ ?_, fun hβ ↦ ?_⟩
  · obtain ⟨t₀, ht₀⟩ := hI_ne
    have hd₁ := (hX t₀ ht₀).derivWithin (hI_ud t₀ ht₀)
    have hd₂ := ((hasDerivAt_lorenzZAxisTrajectory β z₀ t₀).hasDerivWithinAt (s := I)).derivWithin
      (hI_ud t₀ ht₀)
    have h2 : lorenzField θ' (lorenzZAxisTrajectory β z₀ t₀) 2 =
        -β * (Real.exp (-β * t₀) * z₀) := by simpa using congr_arg (· 2) (hd₁.symm.trans hd₂)
    simp only [lorenzField_apply_two, lorenzZAxisTrajectory_apply_zero,
      lorenzZAxisTrajectory_apply_two, zero_mul, zero_sub] at h2
    exact mul_right_cancel₀ (mul_ne_zero (Real.exp_ne_zero _) hz₀) (by linarith)
  · rw [← eq_vec3_coords θ', hβ]
    exact (isCompleteLorenzTrajectory_lorenzZAxisTrajectory (θ' 0) (θ' 1) β z₀).isLorenzTrajectory
      I

/-- Pointwise recovery `-z'(t₀) / z(t₀) = β` along `lorenzZAxisTrajectory β z₀` (`z₀ ≠ 0`). -/
theorem neg_derivWithin_div_lorenzZAxisTrajectory_eq {β z₀ : ℝ} (hz₀ : z₀ ≠ 0) {I : Set ℝ}
    (hI_ud : UniqueDiffOn ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    -derivWithin (fun t ↦ lorenzZAxisTrajectory β z₀ t 2) I t₀ /
      lorenzZAxisTrajectory β z₀ t₀ 2 = β := by
  have hd2 := ((hasDerivAt_iff_coords.mp (hasDerivAt_lorenzZAxisTrajectory β z₀ t₀)).2.2
    |>.hasDerivWithinAt (s := I)).derivWithin (hI_ud t₀ ht₀)
  rw [hd2, vec3_two_idx, lorenzZAxisTrajectory_apply_two, neg_mul, neg_neg,
    mul_div_cancel_right₀ _ (mul_ne_zero (Real.exp_ne_zero _) hz₀)]

/-- Along `θ ↦ lorenzZAxisTrajectory (θ 2) z₀` (`z₀ ≠ 0`), `β` (`i = 2`) is structurally globally
identifiable on `ℝ³` over any set `I` containing a nonzero time `t₁ ≠ 0`. -/
theorem isStructurallyGloballyIdentifiableAt_lorenzZAxisTrajectory_two {z₀ : ℝ} (hz₀ : z₀ ≠ 0)
    {I : Set ℝ} (hI : ∃ t₁ ∈ I, t₁ ≠ 0) :
    IsStructurallyGloballyIdentifiableAt Set.univ I
      (fun (θ : ℝ³) t ↦ lorenzZAxisTrajectory (θ 2) z₀ t) 2 := by
  obtain ⟨t₁, ht₁, ht₁_ne⟩ := hI
  refine Filter.Eventually.of_forall fun θ₁ _ θ₂ _ hO ↦ ?_
  have h2 : Real.exp (-θ₁ 2 * t₁) * z₀ = Real.exp (-θ₂ 2 * t₁) * z₀ := by
    simpa using congr_arg (· 2) (hO t₁ ht₁)
  exact neg_injective (mul_right_cancel₀ ht₁_ne (Real.exp_injective (mul_right_cancel₀ hz₀
    h2)).symm)

/-- Along `θ ↦ lorenzZAxisTrajectory (θ 2) z₀`, neither `σ` (`i = 0`) nor `ρ` (`i = 1`) is
structurally locally identifiable on `ℝ³`, so the `z`-axis trajectory family is structurally
non-identifiable. -/
theorem isStructurallyNonIdentifiable_lorenzZAxisTrajectory (z₀ : ℝ) (I : Set ℝ) :
    ¬ IsStructurallyLocallyIdentifiableAt Set.univ I
        (fun (θ : ℝ³) t ↦ lorenzZAxisTrajectory (θ 2) z₀ t) 0 ∧
      ¬ IsStructurallyLocallyIdentifiableAt Set.univ I
        (fun (θ : ℝ³) t ↦ lorenzZAxisTrajectory (θ 2) z₀ t) 1 ∧
      IsStructurallyNonIdentifiable Set.univ I
        (fun (θ : ℝ³) t ↦ lorenzZAxisTrajectory (θ 2) z₀ t) := by
  have h0 : ¬ IsStructurallyLocallyIdentifiableAt Set.univ I
      (fun (θ : ℝ³) t ↦ lorenzZAxisTrajectory (θ 2) z₀ t) 0 :=
    not_isStructurallyLocallyIdentifiableAt_of_indep_coord Subset.rfl isOpen_univ ⟨0, trivial⟩ I _
      0 fun _ _ _ _ hj t _ ↦ by simp [lorenzZAxisTrajectory, hj 2 (by decide)]
  have h1 : ¬ IsStructurallyLocallyIdentifiableAt Set.univ I
      (fun (θ : ℝ³) t ↦ lorenzZAxisTrajectory (θ 2) z₀ t) 1 :=
    not_isStructurallyLocallyIdentifiableAt_of_indep_coord Subset.rfl isOpen_univ ⟨0, trivial⟩ I _
      1 fun _ _ _ _ hj t _ ↦ by simp [lorenzZAxisTrajectory, hj 2 (by decide)]
  exact ⟨h0, h1, ⟨0, h0⟩⟩

/-! ### 3. Real-Analytic Dichotomy Away from Equilibria and the `z`-Axis -/

private lemma hasDerivAt_zero_of_eqOn_const_open {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {J : Set ℝ} (hJ_open : IsOpen J) {g : ℝ → E} {c : E}
    (hg : ∀ s ∈ J, g s = c) {t : ℝ} (ht : t ∈ J) : HasDerivAt g 0 t :=
  (hasDerivAt_const t c).congr_of_eventuallyEq (Filter.mem_of_superset (hJ_open.mem_nhds ht) hg)

private lemma false_of_x_eq_zero_on_open_preconnected {θ : ℝ³} (hσ : θ 0 ≠ 0) {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_ne : J.Nonempty) (hJ_pre : IsPreconnected J) {X : ℝ → ℝ³}
    (hX : ∀ t ∈ J, HasDerivAt X (lorenzField θ (X t)) t)
    (hnot_eq : ¬ ∃ e, IsLorenzEquilibrium θ e ∧ ∀ t ∈ J, X t = e)
    (hnot_z : ¬ ∃ t₀ ∈ J, ∃ z₀ ≠ 0, ∀ t ∈ J, X t = vec3 0 0 (Real.exp (-θ 2 * (t - t₀)) * z₀))
    (hx0 : ∀ t ∈ J, X t 0 = 0) : False := by
  have hy0 : ∀ t ∈ J, X t 1 = 0 := fun t ht ↦ by
    have hd0 := ((hasDerivAt_iff_coords.mp (hX t ht)).1).unique
      (hasDerivAt_zero_of_eqOn_const_open hJ_open hx0 ht)
    rw [lorenzField_apply_zero, hx0 t ht, sub_zero] at hd0
    exact (mul_eq_zero.mp hd0).resolve_left hσ
  obtain ⟨t₀, ht₀⟩ := hJ_ne
  let g : ℝ → ℝ := fun t ↦ Real.exp (θ 2 * (t - t₀)) * X t 2
  have hg_deriv : ∀ t ∈ J, HasDerivAt g 0 t := fun t ht ↦ by
    have hz := (hasDerivAt_iff_coords.mp (hX t ht)).2.2
    have hexp : HasDerivAt (fun s ↦ Real.exp (θ 2 * (s - t₀)))
        (Real.exp (θ 2 * (t - t₀)) * (θ 2 * 1)) t :=
      (((hasDerivAt_id t).sub_const t₀).const_mul (θ 2)).exp
    refine (hexp.mul hz).congr_deriv ?_
    rw [lorenzField_apply_two, hx0 t ht, zero_mul, zero_sub]; ring
  have hg_const : ∀ t ∈ J, g t = g t₀ := fun t ht ↦
    hJ_open.is_const_of_deriv_eq_zero hJ_pre
      (fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hg_deriv s hs).deriv) ht ht₀
  have hz_eq : ∀ t ∈ J, X t 2 = Real.exp (-θ 2 * (t - t₀)) * X t₀ 2 := fun t ht ↦ by
    have hgt := hg_const t ht; dsimp only [g] at hgt
    rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hgt
    calc
      X t 2 = Real.exp (-θ 2 * (t - t₀)) * (Real.exp (θ 2 * (t - t₀)) * X t 2) := by
        rw [← mul_assoc, ← Real.exp_add, show -θ 2 * (t - t₀) + θ 2 * (t - t₀) = 0 by ring,
          Real.exp_zero, one_mul]
      _ = Real.exp (-θ 2 * (t - t₀)) * X t₀ 2 := by rw [hgt]
  by_cases hz₀ : X t₀ 2 = 0
  · refine hnot_eq ⟨0, isLorenzEquilibrium_zero θ, fun t ht ↦ ?_⟩
    exact ext_coords (hx0 t ht) (hy0 t ht) (by rw [hz_eq t ht, hz₀, mul_zero]; simp)
  · exact hnot_z ⟨t₀, ht₀, X t₀ 2, hz₀, fun t ht ↦ ext_coords (hx0 t ht) (hy0 t ht) (hz_eq t ht)⟩

/-- Real-analytic dichotomy away from equilibria and the `z`-axis: if `σ ≠ 0`, `ρ ≠ 0`, and `X`
is a Lorenz trajectory on a nonempty open preconnected interval `J` that is neither a constant
equilibrium nor a `z`-axis trajectory, then there exists `t_* ∈ J` with
`X t_* ∉ lorenzDegeneracySet` (`X t_* 0 ≠ 0`, `X t_* 1 ≠ X t_* 0`, and `X t_* 2 ≠ 0`). -/
theorem exists_notMem_lorenzDegeneracySet_of_not_equil_not_zAxis {θ : ℝ³} (hσ : θ 0 ≠ 0)
    (hρ : θ 1 ≠ 0) {J : Set ℝ} (hJ_open : IsOpen J) (hJ_ne : J.Nonempty)
    (hJ_pre : IsPreconnected J) {X : ℝ → ℝ³} (hX : ∀ t ∈ J, HasDerivAt X (lorenzField θ (X t)) t)
    (hnot_eq : ¬ ∃ e, IsLorenzEquilibrium θ e ∧ ∀ t ∈ J, X t = e)
    (hnot_z : ¬ ∃ t₀ ∈ J, ∃ z₀ ≠ 0, ∀ t ∈ J, X t = vec3 0 0 (Real.exp (-θ 2 * (t - t₀)) * z₀)) :
    ∃ tStar ∈ J, X tStar ∉ lorenzDegeneracySet := by
  by_contra hnone; push Not at hnone
  have hanX : AnalyticOnNhd ℝ X J := analyticOnNhd_of_isOpen_hasDerivAt hJ_open hX
  have han (i : Fin 3) : AnalyticOnNhd ℝ (fun t ↦ X t i) J := fun t ht ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt (X t)).comp (hanX t ht)
  have hprod : ∀ t ∈ J, (X t 0 * (X t 1 - X t 0)) * X t 2 = 0 := fun t ht ↦ by
    rcases mem_lorenzDegeneracySet_iff.mp (hnone t ht) with h10 | h0 | h2
    · rw [h10, sub_self, mul_zero, zero_mul]
    · rw [h0, zero_mul, zero_mul]
    · rw [h2, mul_zero]
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero ((han 0).mul ((han 1).sub (han 0)))
      (han 2) hprod hJ_pre with h01 | hz0
  · rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (han 0) ((han 1).sub (han 0)) h01
        hJ_pre with hx0 | hyx
    · exact false_of_x_eq_zero_on_open_preconnected hσ hJ_open hJ_ne hJ_pre hX hnot_eq hnot_z hx0
    · have hy_eq_x : ∀ t ∈ J, X t 1 = X t 0 := fun t ht ↦ sub_eq_zero.mp (hyx t ht)
      have ⟨t₀, ht₀⟩ := hJ_ne
      have hx_deriv : ∀ t ∈ J, HasDerivAt (fun s ↦ X s 0) 0 t := fun t ht ↦ by
        refine ((hasDerivAt_iff_coords.mp (hX t ht)).1).congr_deriv ?_
        rw [lorenzField_apply_zero, hy_eq_x t ht, sub_self, mul_zero]
      have hx_const : ∀ t ∈ J, X t 0 = X t₀ 0 := fun t ht ↦
        hJ_open.is_const_of_deriv_eq_zero hJ_pre
          (fun s hs ↦ (hx_deriv s hs).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ (hx_deriv s hs).deriv) ht ht₀
      by_cases hc : X t₀ 0 = 0
      · exact false_of_x_eq_zero_on_open_preconnected hσ hJ_open hJ_ne hJ_pre hX hnot_eq hnot_z
          fun t ht ↦ (hx_const t ht).trans hc
      · have hy_const : ∀ t ∈ J, X t 1 = X t₀ 0 := fun t ht ↦ (hy_eq_x t ht).trans (hx_const t ht)
        have hz_const : ∀ t ∈ J, X t 2 = θ 1 - 1 := fun t ht ↦ by
          have hd1 := ((hasDerivAt_iff_coords.mp (hX t ht)).2.1).unique
            (hasDerivAt_zero_of_eqOn_const_open hJ_open hy_const ht)
          rw [lorenzField_apply_one, hx_const t ht, hy_const t ht] at hd1
          have hmul : X t₀ 0 * (θ 1 - 1 - X t 2) = 0 := by linarith
          linarith [(mul_eq_zero.mp hmul).resolve_left hc]
        have hX_const : ∀ t ∈ J, X t = X t₀ := fun t ht ↦ ext_coords (hx_const t ht)
          ((hy_const t ht).trans (hy_eq_x t₀ ht₀).symm) ((hz_const t ht).trans (hz_const t₀
            ht₀).symm)
        exact hnot_eq ⟨X t₀, (hX t₀ ht₀).unique (hasDerivAt_zero_of_eqOn_const_open hJ_open
          hX_const ht₀), hX_const⟩
  · have hxy0 : ∀ t ∈ J, X t 0 * X t 1 = 0 := fun t ht ↦ by
      have hd2 := ((hasDerivAt_iff_coords.mp (hX t ht)).2.2).unique
        (hasDerivAt_zero_of_eqOn_const_open hJ_open hz0 ht)
      rwa [lorenzField_apply_two, hz0 t ht, mul_zero, sub_zero] at hd2
    rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (han 0) (han 1) hxy0 hJ_pre
        with hx0 | hy0
    · exact false_of_x_eq_zero_on_open_preconnected hσ hJ_open hJ_ne hJ_pre hX hnot_eq hnot_z hx0
    · have hx0 : ∀ t ∈ J, X t 0 = 0 := fun t ht ↦ by
        have hd1 := ((hasDerivAt_iff_coords.mp (hX t ht)).2.1).unique
          (hasDerivAt_zero_of_eqOn_const_open hJ_open hy0 ht)
        rw [lorenzField_apply_one, hy0 t ht, hz0 t ht, sub_zero, sub_zero] at hd1
        exact (mul_eq_zero.mp hd1).resolve_right hρ
      exact false_of_x_eq_zero_on_open_preconnected hσ hJ_open hJ_ne hJ_pre hX hnot_eq hnot_z hx0

/-- Full subinterval well-posedness dichotomy: for `σ ≠ 0`, `ρ ≠ 0`, any Lorenz trajectory `X` on
a nonempty open preconnected interval `J` that is neither an equilibrium nor a `z`-axis
trajectory enters `lorenzNonDegeneracySet δ` (`0 < δ`) on some compact subinterval `[a, b] ⊆ J`
(`a < b`), on which `X` belongs to `C¹_bd([a, b]; ℝ³)` and satisfies the full-state Lipschitz
stability estimate against every second trajectory in `lorenzNonDegeneracySet δ`. -/
theorem exists_Icc_mem_lorenzNonDegeneracySet_of_not_equil_not_zAxis {θ : ℝ³} (hσ : θ 0 ≠ 0)
    (hρ : θ 1 ≠ 0) {J : Set ℝ} (hJ_open : IsOpen J) (hJ_ne : J.Nonempty)
    (hJ_pre : IsPreconnected J) {X : ℝ → ℝ³} (hX : ∀ t ∈ J, HasDerivAt X (lorenzField θ (X t)) t)
    (hnot_eq : ¬ ∃ e, IsLorenzEquilibrium θ e ∧ ∀ t ∈ J, X t = e)
    (hnot_z : ¬ ∃ t₀ ∈ J, ∃ z₀ ≠ 0, ∀ t ∈ J, X t = vec3 0 0 (Real.exp (-θ 2 * (t - t₀)) * z₀)) :
    ∃ a b δ : ℝ, a < b ∧ 0 < δ ∧ Icc a b ⊆ J ∧
      (∀ t ∈ Icc a b, X t ∈ lorenzNonDegeneracySet δ) ∧ IsC1BoundedOn (Icc a b) X ∧
      ∀ (θ₂ : ℝ³) (X₂ : ℝ → ℝ³), IsLorenzTrajectory θ₂ (Icc a b) X₂ →
        (∀ t ∈ Icc a b, X₂ t ∈ lorenzNonDegeneracySet δ) →
        ‖θ - θ₂‖ ≤ lorenzFullObsLipConst δ (max (c1BdNorm (Icc a b) X) (c1BdNorm (Icc a b) X₂)) *
          c1BdNorm (Icc a b) (X - X₂) := by
  obtain ⟨tStar, htStar, hnd⟩ := exists_notMem_lorenzDegeneracySet_of_not_equil_not_zAxis hσ hρ
    hJ_open hJ_ne hJ_pre hX hnot_eq hnot_z
  obtain ⟨hyx, hx, hz⟩ := notMem_lorenzDegeneracySet_iff.mp hnd
  let d₀ : ℝ := Metric.infDist (X tStar) lorenzDegeneracySet
  have hd₀_pos : 0 < d₀ := by
    dsimp only [d₀]; rw [infDist_lorenzDegeneracySet]
    exact lt_min (div_pos (abs_pos.mpr (sub_ne_zero.mpr hyx)) (Real.sqrt_pos.mpr zero_lt_two))
      (lt_min (abs_pos.mpr hx) (abs_pos.mpr hz))
  let δ : ℝ := d₀ / 2; have hδ_pos : 0 < δ := half_pos hd₀_pos
  obtain ⟨r₁, hr₁, hcont⟩ := Metric.continuousAt_iff.mp (hX tStar htStar).continuousAt δ hδ_pos
  obtain ⟨r₂, hr₂, hball⟩ := Metric.isOpen_iff.mp hJ_open tStar htStar
  let r : ℝ := min r₁ r₂ / 2; have hr_pos : 0 < r := half_pos (lt_min hr₁ hr₂)
  let a : ℝ := tStar - r; let b : ℝ := tStar + r
  have hab : a < b := by dsimp only [a, b]; linarith
  have hdist_lt {t : ℝ} (ht : t ∈ Icc a b) : dist t tStar ≤ r := by
    rw [Real.dist_eq, abs_le]
    exact ⟨by dsimp only [a] at ht; linarith [ht.1], by dsimp only [b] at ht; linarith [ht.2]⟩
  have hsub : Icc a b ⊆ J := fun t ht ↦ hball <| Metric.mem_ball.mpr <|
    (hdist_lt ht).trans_lt (by dsimp only [r]; linarith [min_le_right r₁ r₂])
  have hmem : ∀ t ∈ Icc a b, X t ∈ lorenzNonDegeneracySet δ := fun t ht ↦ by
    have hlt : dist (X t) (X tStar) < δ := hcont <|
      (hdist_lt ht).trans_lt (by dsimp only [r]; linarith [min_le_left r₁ r₂])
    have hlt' : dist (X tStar) (X t) < δ := by rwa [dist_comm]
    have htri : d₀ ≤ Metric.infDist (X t) lorenzDegeneracySet + dist (X tStar) (X t) :=
      Metric.infDist_le_infDist_add_dist
    rw [lorenzNonDegeneracySet_def, Set.mem_ofPred_eq]; linarith [show δ = d₀ / 2 from rfl]
  have hLor₁ : IsLorenzTrajectory θ (Icc a b) X := fun t ht ↦ (hX t (hsub ht)).hasDerivWithinAt
  have hC1₁ : IsC1BoundedOn (Icc a b) X := isC1BoundedOn_Icc_of_isLorenzTrajectory hab hLor₁
  refine ⟨a, b, δ, hab, hδ_pos, hsub, hmem, hC1₁, fun θ₂ X₂ hLor₂ hmem₂ ↦ ?_⟩
  exact norm_sub_le_lorenzFullObsLipConst_mul_c1BdNorm hδ_pos hLor₁ hLor₂ hC1₁
    (isC1BoundedOn_Icc_of_isLorenzTrajectory hab hLor₂) fun t ht ↦ ⟨hmem t ht, hmem₂ t ht⟩

/-- Intended-domain instantiation on the chaotic benchmark parameter `lorenzChaoticParam =
(10, 30, 8/3)` and reference initial state `(1, 1, 1)` (which starts on `lorenzDegeneracySet` at
`t = 0` since `y(0) = x(0) = 1`): on `(0, 1)`, the forward trajectory enters
`lorenzNonDegeneracySet δ` (`0 < δ`) over some compact subinterval `[a, b] ⊆ (0, 1)` (`a < b`). -/
theorem exists_Icc_lorenzNonDegeneracySet_chaotic_vec3_one :
    let X := fun t ↦ lorenzSemigroup lorenzChaoticParam t (vec3 1 1 1)
    ∃ a b δ : ℝ, a < b ∧ 0 < δ ∧ Icc a b ⊆ Ioo 0 1 ∧
      (∀ t ∈ Icc a b, X t ∈ lorenzNonDegeneracySet δ) ∧ IsC1BoundedOn (Icc a b) X := by
  let θ : ℝ³ := lorenzChaoticParam; let x₀ : ℝ³ := vec3 1 1 1
  let X : ℝ → ℝ³ := fun t ↦ lorenzSemigroup θ t x₀
  have hσ_pos : 0 < θ 0 := by norm_num [θ, lorenzChaoticParam_def]
  have hβ_pos : 0 < θ 2 := by norm_num [θ, lorenzChaoticParam_def]
  have hρ_ne : θ 1 ≠ 0 := by norm_num [θ, lorenzChaoticParam_def]
  have hX_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt X (lorenzField θ (X t)) t :=
    fun t ht ↦ hasDerivAt_lorenzSemigroup hσ_pos hβ_pos x₀ ht.1
  have htend : Tendsto X (𝓝[>] 0) (𝓝 x₀) := by
    have hc := ((hasDerivWithinAt_lorenzSemigroup hσ_pos hβ_pos x₀ le_rfl).mono
      Ioi_subset_Ici_self).continuousWithinAt
    rwa [ContinuousWithinAt, lorenzSemigroup_zero] at hc
  have hnot_eq : ¬ ∃ e, IsLorenzEquilibrium θ e ∧ ∀ t ∈ Ioo (0 : ℝ) 1, X t = e := by
    rintro ⟨e, he, hconst⟩
    have hev : X =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ e :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hconst
    rw [← tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm),
      isLorenzEquilibrium_iff] at he
    have h1 : lorenzField θ x₀ 1 = 0 := by simpa using congr_arg (· 1) he
    norm_num [θ, x₀, lorenzChaoticParam_def] at h1
  have hnot_z : ¬ ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ z₀ ≠ 0,
      ∀ t ∈ Ioo (0 : ℝ) 1, X t = vec3 0 0 (Real.exp (-θ 2 * (t - t₀)) * z₀) := by
    rintro ⟨t₀, -, z₀, -, hz⟩
    have htend0 : Tendsto (fun t ↦ X t 0) (𝓝[>] 0) (𝓝 (x₀ 0)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.tendsto x₀).comp htend
    have hev0 : (fun t ↦ X t 0) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ by simp [hz t ht]
    have h10 : x₀ 0 = 0 := tendsto_nhds_unique htend0 (tendsto_const_nhds.congr' hev0.symm)
    norm_num [x₀] at h10
  obtain ⟨a, b, δ, hab, hδ, hsub, hmem, hC1, -⟩ :=
    exists_Icc_mem_lorenzNonDegeneracySet_of_not_equil_not_zAxis hσ_pos.ne' hρ_ne isOpen_Ioo
      ⟨1 / 2, by norm_num⟩ isPreconnected_Ioo hX_deriv hnot_eq hnot_z
  exact ⟨a, b, δ, hab, hδ, hsub, hmem, hC1⟩

/-! ### 4. Third-Order `x`-Observation Input-Output Differential Equation -/

/-- Residual of the third-order `x`-only input-output differential equation for the Lorenz-63
system (`θ = (σ, ρ, β)`):
`x x⃛ - ẋ ẍ + (σ + β + 1) x ẍ - (σ + 1) ẋ² + x³ ẋ + σ x⁴ + β (σ + 1) x ẋ + σ β (1 - ρ) x²`.
-/
def lorenzInputOutputResidual (θ : ℝ³) (x x1 x2 x3 : ℝ) : ℝ :=
  x * x3 - x1 * x2 + (θ 0 + θ 2 + 1) * x * x2 - (θ 0 + 1) * x1 ^ 2 +
    x ^ 3 * x1 + θ 0 * x ^ 4 + θ 2 * (θ 0 + 1) * x * x1 + θ 0 * θ 2 * (1 - θ 1) * x ^ 2
lemma lorenzInputOutputResidual_def (θ : ℝ³) (x x1 x2 x3 : ℝ) :
    lorenzInputOutputResidual θ x x1 x2 x3 =
      x * x3 - x1 * x2 + (θ 0 + θ 2 + 1) * x * x2 - (θ 0 + 1) * x1 ^ 2 +
        x ^ 3 * x1 + θ 0 * x ^ 4 + θ 2 * (θ 0 + 1) * x * x1 + θ 0 * θ 2 * (1 - θ 1) * x ^ 2 :=
  rfl
@[simp, grind =] lemma lorenzInputOutputResidual_zero (θ : ℝ³) :
    lorenzInputOutputResidual θ 0 0 0 0 = 0 := by simp [lorenzInputOutputResidual]

/-- For every Lorenz trajectory `X` on an open set `J`, the observed first coordinate
`t ↦ X t 0` is `C^∞` on `J`. -/
theorem contDiffOn_lorenzCoordZero {θ : ℝ³} {J : Set ℝ} (hJ_open : IsOpen J) {X : ℝ → ℝ³}
    (hX : ∀ t ∈ J, HasDerivAt X (lorenzField θ (X t)) t) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ X t 0) J :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.comp_contDiffOn
    (analyticOnNhd_of_isOpen_hasDerivAt hJ_open hX).contDiffOn_of_completeSpace

/-- First derivative formula `deriv (fun s ↦ X s 0) t = σ (y(t) - x(t))` along any Lorenz
trajectory on an open set `J`. -/
theorem deriv_lorenzCoordZero_eq {θ : ℝ³} {J : Set ℝ} {X : ℝ → ℝ³}
    (hX : ∀ t ∈ J, HasDerivAt X (lorenzField θ (X t)) t) {t : ℝ} (ht : t ∈ J) :
    deriv (fun s ↦ X s 0) t = θ 0 * (X t 1 - X t 0) :=
  ((hasDerivAt_iff_coords.mp (hX t ht)).1).deriv

private lemma hasDerivAt_deriv_lorenzCoordZero {θ : ℝ³} {J : Set ℝ} (hJ_open : IsOpen J)
    {X : ℝ → ℝ³} (hX : ∀ t ∈ J, HasDerivAt X (lorenzField θ (X t)) t) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (deriv (fun s ↦ X s 0))
      (θ 0 * (X t 0 * (θ 1 - X t 2) - X t 1 - θ 0 * (X t 1 - X t 0))) t := by
  obtain ⟨hx1, hy1, -⟩ := hasDerivAt_iff_coords.mp (hX t ht)
  exact (((hy1.sub hx1).const_mul (θ 0)).congr_of_eventuallyEq <|
    Filter.mem_of_superset (hJ_open.mem_nhds ht) fun _ hs ↦ deriv_lorenzCoordZero_eq hX hs)

/-- Second derivative formula `deriv^[2] (fun s ↦ X s 0) t` in terms of `(X t 0, X t 1, X t 2)`
and `θ` along any Lorenz trajectory on an open set `J`. -/
theorem deriv_iterate_two_lorenzCoordZero_eq {θ : ℝ³} {J : Set ℝ} (hJ_open : IsOpen J)
    {X : ℝ → ℝ³} (hX : ∀ t ∈ J, HasDerivAt X (lorenzField θ (X t)) t) {t : ℝ} (ht : t ∈ J) :
    deriv^[2] (fun s ↦ X s 0) t =
      θ 0 * (X t 0 * (θ 1 - X t 2) - X t 1 - θ 0 * (X t 1 - X t 0)) :=
  (hasDerivAt_deriv_lorenzCoordZero hJ_open hX ht).deriv

/-- Third derivative formula `deriv^[3] (fun s ↦ X s 0) t` in terms of `(X t 0, X t 1, X t 2)`
and `θ` along any Lorenz trajectory on an open set `J`. -/
theorem deriv_iterate_three_lorenzCoordZero_eq {θ : ℝ³} {J : Set ℝ} (hJ_open : IsOpen J)
    {X : ℝ → ℝ³} (hX : ∀ t ∈ J, HasDerivAt X (lorenzField θ (X t)) t) {t : ℝ} (ht : t ∈ J) :
    deriv^[3] (fun s ↦ X s 0) t =
      θ 0 * (θ 0 * (X t 1 - X t 0) * (θ 1 - X t 2) - X t 0 * (X t 0 * X t 1 - θ 2 * X t 2) -
        (X t 0 * (θ 1 - X t 2) - X t 1) -
        θ 0 * (X t 0 * (θ 1 - X t 2) - X t 1 - θ 0 * (X t 1 - X t 0))) := by
  obtain ⟨hx1, hy1, hz1⟩ := hasDerivAt_iff_coords.mp (hX t ht)
  have hprod : HasDerivAt (fun s ↦ X s 0 * (θ 1 - X s 2))
      (θ 0 * (X t 1 - X t 0) * (θ 1 - X t 2) + X t 0 * (0 - (X t 0 * X t 1 - θ 2 * X t 2))) t :=
    hx1.mul ((hasDerivAt_const t (θ 1)).sub hz1)
  have h2 := (((hprod.sub hy1).sub ((hy1.sub hx1).const_mul (θ 0))).const_mul (θ 0)).congr_deriv
    (show θ 0 * ((θ 0 * (X t 1 - X t 0) * (θ 1 - X t 2) +
        X t 0 * (0 - (X t 0 * X t 1 - θ 2 * X t 2))) - (X t 0 * (θ 1 - X t 2) - X t 1) -
        θ 0 * ((X t 0 * (θ 1 - X t 2) - X t 1) - θ 0 * (X t 1 - X t 0))) =
      θ 0 * (θ 0 * (X t 1 - X t 0) * (θ 1 - X t 2) - X t 0 * (X t 0 * X t 1 - θ 2 * X t 2) -
        (X t 0 * (θ 1 - X t 2) - X t 1) -
        θ 0 * (X t 0 * (θ 1 - X t 2) - X t 1 - θ 0 * (X t 1 - X t 0))) by ring)
  exact (h2.congr_of_eventuallyEq <| Filter.mem_of_superset (hJ_open.mem_nhds ht) fun _ hs ↦
    deriv_iterate_two_lorenzCoordZero_eq hJ_open hX hs).deriv

/-- Along every Lorenz trajectory `X` on an open set `J`, the first coordinate `x(t) = X t 0`
satisfies the third-order input-output differential equation
`lorenzInputOutputResidual θ (x t) (deriv x t) (deriv^[2] x t) (deriv^[3] x t) = 0`. -/
theorem lorenzInputOutputResidual_eq_zero_of_hasDerivAt {θ : ℝ³} {J : Set ℝ} (hJ_open : IsOpen J)
    {X : ℝ → ℝ³} (hX : ∀ t ∈ J, HasDerivAt X (lorenzField θ (X t)) t) {t : ℝ} (ht : t ∈ J) :
    let x := fun s ↦ X s 0
    lorenzInputOutputResidual θ (x t) (deriv x t) (deriv^[2] x t) (deriv^[3] x t) = 0 := by
  intro x
  change lorenzInputOutputResidual θ (X t 0) (deriv (fun s ↦ X s 0) t)
    (deriv^[2] (fun s ↦ X s 0) t) (deriv^[3] (fun s ↦ X s 0) t) = 0
  rw [deriv_lorenzCoordZero_eq hX ht, deriv_iterate_two_lorenzCoordZero_eq hJ_open hX ht,
    deriv_iterate_three_lorenzCoordZero_eq hJ_open hX ht, lorenzInputOutputResidual_def]
  ring

/-- Complete-trajectory specialization of `lorenzInputOutputResidual_eq_zero_of_hasDerivAt` on
`ℝ`. -/
theorem lorenzInputOutputResidual_eq_zero_of_isComplete {θ : ℝ³} {X : ℝ → ℝ³}
    (hX : IsCompleteLorenzTrajectory θ X) (t : ℝ) :
    let x := fun s ↦ X s 0
    lorenzInputOutputResidual θ (x t) (deriv x t) (deriv^[2] x t) (deriv^[3] x t) = 0 :=
  lorenzInputOutputResidual_eq_zero_of_hasDerivAt isOpen_univ (fun s _ ↦ hX s) (mem_univ t)

/-- Along the degenerate `z`-axis trajectory `lorenzZAxisTrajectory βStar z₀`, the observed
`x`-component vanishes identically and satisfies `lorenzInputOutputResidual θ` for **every**
candidate parameter vector `θ ∈ ℝ³` (independently of `βStar` and `z₀`). -/
theorem lorenzInputOutputResidual_lorenzZAxisTrajectory (βStar z₀ : ℝ) (θ : ℝ³) (t : ℝ) :
    let x := fun s ↦ lorenzObsX (lorenzZAxisTrajectory βStar z₀ s)
    x t = 0 ∧
      lorenzInputOutputResidual θ (x t) (deriv x t) (deriv^[2] x t) (deriv^[3] x t) = 0 := by
  have hd0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) := funext fun s ↦ deriv_const s 0
  refine ⟨by simp, ?_⟩
  dsimp only; simp [Function.iterate_succ_apply', hd0]

/-- When only the `x`-coordinate is observed along the `z`-axis trajectory family
`θ ↦ lorenzZAxisTrajectory (θ 2) z₀`, none of the three parameters `σ, ρ, β` (`i : Fin 3`) is
structurally locally identifiable on `ℝ³` over any observation set `I`. -/
theorem not_isStructurallyLocallyIdentifiableAt_obsX_lorenzZAxisTrajectory (z₀ : ℝ) (I : Set ℝ)
    (i : Fin 3) :
    ¬ IsStructurallyLocallyIdentifiableAt Set.univ I
      (fun θ t ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ lorenzObsX (lorenzZAxisTrajectory (θ 2) z₀ t))
      i :=
  not_isStructurallyLocallyIdentifiableAt_of_indep_coord Subset.rfl isOpen_univ ⟨0, trivial⟩ I _ i
    fun _ _ _ _ _ _ _ ↦ by ext j; simp

end Papers.arxiv_2606_29291

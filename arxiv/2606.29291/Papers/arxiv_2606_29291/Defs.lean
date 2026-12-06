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

public import PaperLib.Dynamics.Semigroup.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup

import PaperLib.Analysis.ODE.AnalyticSystem
import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Dynamics.Semigroup.GlobalAttractor
import PaperLib.Dynamics.Semigroup.OmegaLimit
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Regular

/-!
# Lorenz-63 Semigroup, Global Attractor, Real-Analyticity, and Nudged System Definitions
Foundational objects and dynamical prerequisites for `arXiv:2606.29291v1` (Muhammad Jalil Ahmad,
Animikh Biswas, and Kathleen Hoffman) under standard Lean axioms on `EuclideanSpace ℝ (Fin 3)`.
## Main declarations
- `vec3`, `ext_coords`, `eq_vec3_coords`, `norm_sq_eq_sum_coords`, `inner_eq_sum_coords`,
  `hasDerivWithinAt_iff_coords`, `hasDerivAt_iff_coords`: coordinate helpers on `ℝ³`.
- `lorenzField`, `IsLorenzTrajectory`, `IsCompleteLorenzTrajectory`, `IsLorenzEquilibrium`,
  `lorenzEquilPos`, `lorenzEquilNeg`, `lorenzHopfThreshold`, `lorenzChaoticParam`,
  `lorenzNonChaoticParam`, `contDiff_lorenzField`, `analyticAt_lorenzField`,
  `lorenz_z_not_const_of_not_equilibrium`: Lorenz-63 dynamics, equilibria, and analyticity.
- `lorenzAbsorbingBall`, `lorenzAbsorbingRadius`, `lorenzSemigroup`, `lorenzGlobalAttractor`,
  `isCompactGlobalAttractor_lorenzGlobalAttractor`, `isConnected_lorenzGlobalAttractor`,
  `exists_nonEquilibrium_completeTrajectory_mem_attractor`: semigroup and global attractor.
- `nudgedLorenzField`, `IsNudgedLorenzTrajectory`, `lorenzMuThreshold`, `lorenzMismatchConst`,
  `lorenzSyncRate`, `lorenzDegeneracySet`, `lorenzNonDegeneracySet`, `lorenzObsX`,
  `lorenzDelayedCost`, `lorenzPostTransientCost`: nudged system, degeneracy locus, and costs.
## Source correspondence
- `arXiv:2606.29291v1`, Section 4 (`\label{lorenz}`, `\rho_H`,
  `\label{thm:wellposedness}` (ii), `C_{\mathrm{lim}}`), Section 5, and Appendix A.
## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2606_29291

open Bornology Filter Metric Set Topology
open scoped ContDiff RealInnerProductSpace
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Coordinate Helpers on `EuclideanSpace ℝ (Fin 3)` -/
/-- Three-component vector `(a, b, c)` in `EuclideanSpace ℝ (Fin 3)`. -/
def vec3 (a b c : ℝ) : ℝ³ := WithLp.toLp 2 ![a, b, c]
lemma vec3_def (a b c : ℝ) : vec3 a b c = WithLp.toLp 2 ![a, b, c] := rfl
@[simp, grind =] lemma vec3_zero_idx (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp, grind =] lemma vec3_one_idx (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp, grind =] lemma vec3_two_idx (a b c : ℝ) : vec3 a b c 2 = c := rfl
lemma ext_coords {u v : ℝ³} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption
lemma eq_vec3_coords (u : ℝ³) : vec3 (u 0) (u 1) (u 2) = u := ext_coords rfl rfl rfl
@[simp, grind =] lemma vec3_zero : vec3 0 0 0 = 0 := ext_coords rfl rfl rfl
@[simp, grind =] lemma vec3_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) : vec3 a₁ b₁ c₁ + vec3 a₂ b₂ c₂ = vec3
    (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := ext_coords rfl rfl rfl
@[simp, grind =] lemma vec3_sub (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) : vec3 a₁ b₁ c₁ - vec3 a₂ b₂ c₂ = vec3
    (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := ext_coords rfl rfl rfl
@[simp, grind =] lemma vec3_neg (a b c : ℝ) : -vec3 a b c = vec3 (-a) (-b) (-c) := ext_coords rfl
    rfl rfl
@[simp, grind =] lemma vec3_smul (r a b c : ℝ) : r • vec3 a b c = vec3 (r * a) (r * b) (r * c) :=
    ext_coords rfl rfl rfl
private lemma vec3_eq_sum_single (a b c : ℝ) : vec3 a b c = a • EuclideanSpace.single 0 1 + b •
    EuclideanSpace.single 1 1 + c • EuclideanSpace.single 2 1 := by refine ext_coords ?_ ?_ ?_
    <;> simp
lemma norm_sq_eq_sum_coords (u : ℝ³) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
private lemma dist_sq_eq_sum_coords (u v : ℝ³) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2
    + (u 2 - v 2) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq_sum_coords]; rfl
lemma inner_eq_sum_coords (u v : ℝ³) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma hasDerivWithinAt_coord {X : ℝ → ℝ³} {v : ℝ³} {I : Set ℝ} {t : ℝ} (i : Fin 3) (hX :
    HasDerivWithinAt X v I t) : HasDerivWithinAt (fun s ↦ X s i) (v i) I t := by
  simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ)
    i).hasFDerivAt.comp_hasDerivWithinAt t hX
lemma hasDerivWithinAt_iff_coords {X : ℝ → ℝ³} {v : ℝ³} {I : Set ℝ} {t : ℝ} : HasDerivWithinAt X
    v I t ↔ HasDerivWithinAt (fun s ↦ X s 0) (v 0) I t ∧ HasDerivWithinAt (fun s ↦ X s 1) (v 1) I
    t ∧ HasDerivWithinAt (fun s ↦ X s 2) (v 2) I t := by
  refine ⟨fun hX ↦ ⟨hasDerivWithinAt_coord 0 hX, hasDerivWithinAt_coord 1 hX,
    hasDerivWithinAt_coord 2 hX⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  have hvec : HasDerivWithinAt (fun s ↦ vec3 (X s 0) (X s 1) (X s 2)) (vec3 (v 0) (v 1) (v 2)) I
    t := by
    simp_rw [vec3_eq_sum_single]
    exact ((h0.smul_const _).add (h1.smul_const _)).add (h2.smul_const _)
  simpa only [eq_vec3_coords] using hvec
lemma hasDerivAt_iff_coords {X : ℝ → ℝ³} {v : ℝ³} {t : ℝ} : HasDerivAt X v t ↔ HasDerivAt
    (fun s ↦ X s 0) (v 0) t ∧ HasDerivAt (fun s ↦ X s 1) (v 1) t ∧ HasDerivAt (fun s ↦ X s 2)
    (v 2) t := by simp only [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_coords]

/-! ### 2. Lorenz-63 Vector Field, Equilibria, Subcritical Stability & Benchmark Regimes -/
/-- The Lorenz-63 vector field `(σ(y - x), x(ρ - z) - y, xy - βz)` for `θ = (σ, ρ, β)`. -/
def lorenzField (θ u : ℝ³) : ℝ³ := vec3 (θ 0 * (u 1 - u 0)) (u 0 * (θ 1 - u 2) - u 1) (u 0 * u 1
    - θ 2 * u 2)
lemma lorenzField_def (θ u : ℝ³) : lorenzField θ u = vec3 (θ 0 * (u 1 - u 0)) (u 0 * (θ 1 - u 2)
    - u 1) (u 0 * u 1 - θ 2 * u 2) := rfl
@[simp, grind =] lemma lorenzField_apply_zero (θ u : ℝ³) : lorenzField θ u 0 = θ 0 * (u 1 - u 0)
    := rfl
@[simp, grind =] lemma lorenzField_apply_one (θ u : ℝ³) : lorenzField θ u 1 = u 0 * (θ 1 - u 2) -
    u 1 := rfl
@[simp, grind =] lemma lorenzField_apply_two (θ u : ℝ³) : lorenzField θ u 2 = u 0 * u 1 - θ 2 * u
    2 := rfl
@[simp, grind =] lemma lorenzField_zero (θ : ℝ³) : lorenzField θ 0 = 0 := by simp [lorenzField]
/-- `X` is a trajectory of the Lorenz-63 system with parameter `θ` on `I ⊆ ℝ`. -/
def IsLorenzTrajectory (θ : ℝ³) (I : Set ℝ) (X : ℝ → ℝ³) : Prop := ∀ t ∈ I, HasDerivWithinAt X
    (lorenzField θ (X t)) I t
@[simp, grind =] lemma isLorenzTrajectory_iff {θ : ℝ³} {I : Set ℝ} {X : ℝ → ℝ³} :
    IsLorenzTrajectory θ I X ↔ ∀ t ∈ I, HasDerivWithinAt X (lorenzField θ (X t)) I t := Iff.rfl
/-- `X` is a complete two-sided trajectory of the Lorenz-63 system on all of `ℝ`. -/
def IsCompleteLorenzTrajectory (θ : ℝ³) (X : ℝ → ℝ³) : Prop := ∀ t : ℝ, HasDerivAt X (lorenzField
    θ (X t)) t
@[simp, grind =] lemma isCompleteLorenzTrajectory_iff {θ : ℝ³} {X : ℝ → ℝ³} :
    IsCompleteLorenzTrajectory θ X ↔ ∀ t : ℝ, HasDerivAt X (lorenzField θ (X t)) t := Iff.rfl
lemma IsCompleteLorenzTrajectory.isLorenzTrajectory {θ : ℝ³} {X : ℝ → ℝ³} (hX :
    IsCompleteLorenzTrajectory θ X) (I : Set ℝ) : IsLorenzTrajectory θ I X := fun t _ ↦ (hX
    t).hasDerivWithinAt
/-- `e` is an equilibrium point of the Lorenz-63 system with parameter `θ`. -/
def IsLorenzEquilibrium (θ e : ℝ³) : Prop := lorenzField θ e = 0
@[simp, grind =] lemma isLorenzEquilibrium_iff {θ e : ℝ³} : IsLorenzEquilibrium θ e ↔ lorenzField
    θ e = 0 := Iff.rfl
/-- Positive nontrivial Lorenz equilibrium `(√(β(ρ - 1)), √(β(ρ - 1)), ρ - 1)`. -/
noncomputable def lorenzEquilPos (θ : ℝ³) : ℝ³ := vec3 (Real.sqrt (θ 2 * (θ 1 - 1))) (Real.sqrt
    (θ 2 * (θ 1 - 1))) (θ 1 - 1)
lemma lorenzEquilPos_def (θ : ℝ³) : lorenzEquilPos θ = vec3 (Real.sqrt (θ 2 * (θ 1 - 1)))
    (Real.sqrt (θ 2 * (θ 1 - 1))) (θ 1 - 1) := rfl
@[simp, grind =] lemma lorenzEquilPos_apply_zero (θ : ℝ³) : lorenzEquilPos θ 0 = Real.sqrt (θ 2 *
    (θ 1 - 1)) := rfl
@[simp, grind =] lemma lorenzEquilPos_apply_one (θ : ℝ³) : lorenzEquilPos θ 1 = Real.sqrt (θ 2 *
    (θ 1 - 1)) := rfl
@[simp, grind =] lemma lorenzEquilPos_apply_two (θ : ℝ³) : lorenzEquilPos θ 2 = θ 1 - 1 := rfl
/-- Negative nontrivial Lorenz equilibrium `(-√(β(ρ - 1)), -√(β(ρ - 1)), ρ - 1)`. -/
noncomputable def lorenzEquilNeg (θ : ℝ³) : ℝ³ := vec3 (-Real.sqrt (θ 2 * (θ 1 - 1))) (-Real.sqrt
    (θ 2 * (θ 1 - 1))) (θ 1 - 1)
lemma lorenzEquilNeg_def (θ : ℝ³) : lorenzEquilNeg θ = vec3 (-Real.sqrt (θ 2 * (θ 1 - 1)))
    (-Real.sqrt (θ 2 * (θ 1 - 1))) (θ 1 - 1) := rfl
@[simp, grind =] lemma lorenzEquilNeg_apply_zero (θ : ℝ³) : lorenzEquilNeg θ 0 = -Real.sqrt (θ 2
    * (θ 1 - 1)) := rfl
@[simp, grind =] lemma lorenzEquilNeg_apply_one (θ : ℝ³) : lorenzEquilNeg θ 1 = -Real.sqrt (θ 2 *
    (θ 1 - 1)) := rfl
@[simp, grind =] lemma lorenzEquilNeg_apply_two (θ : ℝ³) : lorenzEquilNeg θ 2 = θ 1 - 1 := rfl
/-- The origin `0` is an equilibrium of the Lorenz-63 system for every parameter vector `θ`. -/
theorem isLorenzEquilibrium_zero (θ : ℝ³) : IsLorenzEquilibrium θ 0 := lorenzField_zero θ
lemma isLorenzEquilibrium_pos {θ : ℝ³} (hβ : 0 ≤ θ 2) (hρ : 1 ≤ θ 1) :
    IsLorenzEquilibrium θ (lorenzEquilPos θ) := ext_coords (by simp) (by simp) (by
  simp [← sq, Real.sq_sqrt (mul_nonneg hβ (sub_nonneg.mpr hρ))])
lemma isLorenzEquilibrium_neg {θ : ℝ³} (hβ : 0 ≤ θ 2) (hρ : 1 ≤ θ 1) :
    IsLorenzEquilibrium θ (lorenzEquilNeg θ) := ext_coords (by simp) (by simp) (by
  simp [← sq, Real.sq_sqrt (mul_nonneg hβ (sub_nonneg.mpr hρ))])
private lemma eq_zero_or_sq_eq_of_isLorenzEquilibrium {θ e : ℝ³} (hσ : θ 0 ≠ 0) (hβ : 0 < θ 2)
    (he : IsLorenzEquilibrium θ e) : e = 0 ∨ (e 1 = e 0 ∧ e 2 = θ 1 - 1 ∧ e 0 ^ 2 = θ 2 * (θ 1 -
    1)) := by
  have h0 : θ 0 * (e 1 - e 0) = 0 := by simpa using congr_arg (· 0) he
  have h1 : e 0 * (θ 1 - e 2) - e 1 = 0 := by simpa using congr_arg (· 1) he
  have h2 : e 0 * e 1 - θ 2 * e 2 = 0 := by simpa using congr_arg (· 2) he
  have he10 : e 1 = e 0 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hσ)
  rcases mul_eq_zero.mp (show e 0 * (θ 1 - 1 - e 2) = 0 by linarith) with he0 | he2
  · exact Or.inl (ext_coords he0 (he10.trans he0)
      ((mul_eq_zero.mp (by rw [he0, zero_mul] at h2; linarith)).resolve_left hβ.ne'))
  · refine Or.inr ⟨he10, by linarith, ?_⟩
    have he2_eq : e 2 = θ 1 - 1 := by linarith
    rw [he10, he2_eq] at h2; linarith [show e 0 * e 0 = e 0 ^ 2 by ring]
/-- When `σ ≠ 0`, `0 < β`, and `ρ ≤ 1`, the origin is the unique Lorenz equilibrium. -/
theorem isLorenzEquilibrium_iff_eq_zero {θ e : ℝ³} (hσ : θ 0 ≠ 0) (hβ : 0 < θ 2) (hρ : θ 1 ≤ 1) :
    IsLorenzEquilibrium θ e ↔ e = 0 := by
  refine ⟨fun he ↦ ?_, fun h ↦ h ▸ isLorenzEquilibrium_zero θ⟩
  rcases eq_zero_or_sq_eq_of_isLorenzEquilibrium hσ hβ he with rfl | ⟨he10, _, hsq⟩
  · rfl
  · have he0 : e 0 = 0 := sq_eq_zero_iff.mp (le_antisymm
      (hsq ▸ mul_nonpos_of_nonneg_of_nonpos hβ.le (by linarith)) (sq_nonneg _))
    have h2 : e 0 * e 1 - θ 2 * e 2 = 0 := by simpa using congr_arg (· 2) he
    rw [he0, zero_mul, zero_sub, neg_eq_zero] at h2
    exact ext_coords he0 (he10.trans he0) ((mul_eq_zero.mp h2).resolve_left hβ.ne')
/-- For `σ ≠ 0`, `0 < β`, `1 < ρ`, the Lorenz equilibria are `0` and `lorenzEquilPos/Neg θ`. -/
theorem isLorenzEquilibrium_iff_of_one_lt {θ e : ℝ³} (hσ : θ 0 ≠ 0) (hβ : 0 < θ 2) (hρ : 1 < θ 1)
    : IsLorenzEquilibrium θ e ↔ e = 0 ∨ e = lorenzEquilPos θ ∨ e = lorenzEquilNeg θ := by
  refine ⟨fun he ↦ ?_, ?_⟩
  · rcases eq_zero_or_sq_eq_of_isLorenzEquilibrium hσ hβ he with rfl | ⟨he10, he2_eq, hsq⟩
    · exact Or.inl rfl
    · rw [← Real.sq_sqrt (mul_nonneg hβ.le (by linarith))] at hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hn
      · exact Or.inr (Or.inl (ext_coords hp (he10.trans hp) he2_eq))
      · exact Or.inr (Or.inr (ext_coords hn (he10.trans hn) he2_eq))
  · rintro (rfl | rfl | rfl)
    exacts [isLorenzEquilibrium_zero θ, isLorenzEquilibrium_pos hβ.le hρ.le,
      isLorenzEquilibrium_neg hβ.le hρ.le]
/-- Global exponential decay of forward Lorenz trajectories to `0` for `0 < σ, β` and `ρ < 1`. -/
theorem exists_expDecay_of_lt_one {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) (hρ : θ 1 < 1) : ∃ C >
    0, ∃ rate > 0, ∀ (t₀ : ℝ) (X : ℝ → ℝ³), IsLorenzTrajectory θ (Ici t₀) X → ∀ t ≥ t₀, ‖X t‖ ≤ C
    * ‖X t₀‖ * Real.exp (-rate * (t - t₀)) := by
  let w : ℝ := (2 - θ 1) / θ 0; have hw : 0 < w := div_pos (by linarith) hσ
  have hd : 0 < 3 - θ 1 := by linarith
  let c₁ : ℝ := min w 1; let c₂ : ℝ := max w 1
  let c₃ : ℝ := min ((1 - θ 1) / 2) (min ((1 - θ 1) / (3 - θ 1)) (θ 2))
  have hc₁ : 0 < c₁ := lt_min hw zero_lt_one; have hc₂ : 0 < c₂ := lt_max_of_lt_right zero_lt_one
  have hc₃ : 0 < c₃ := lt_min (by linarith) (lt_min (div_pos (by linarith) hd) hβ)
  refine ⟨Real.sqrt (c₂ / c₁), Real.sqrt_pos.mpr (div_pos hc₂ hc₁), c₃ / c₂, div_pos hc₃ hc₂, fun
    t₀ X hX t ht ↦ ?_⟩
  let V (s : ℝ) : ℝ := w * (X s 0) ^ 2 + (X s 1) ^ 2 + (X s 2) ^ 2
  let V' (s : ℝ) : ℝ := 2 * (w * X s 0 * lorenzField θ (X s) 0 + X s 1 * lorenzField θ (X s) 1 +
    X s 2 * lorenzField θ (X s) 2)
  have hc (i : Fin 3) : ContinuousOn (fun s ↦ X s i) (Ici t₀) := (EuclideanSpace.proj (𝕜 := ℝ)
    i).continuous.comp_continuousOn fun s hs ↦ (hX s hs).continuousWithinAt
  have hVd : ∀ s ∈ Ici t₀, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
    obtain ⟨hd0, hd1, hd2⟩ := hasDerivWithinAt_iff_coords.mp ((hX s hs).mono (Ici_subset_Ici.mpr
      hs))
    refine ((((hd0.pow 2).const_mul w).add (hd1.pow 2)).add (hd2.pow 2)).congr_deriv ?_
    dsimp only [V']; ring
  have hdec : ∀ s ∈ Ici t₀, V' s ≤ -(2 * c₃) * ‖X s‖ ^ 2 := fun s _ ↦ by
    rw [norm_sq_eq_sum_coords]
    have hId : w * X s 0 * lorenzField θ (X s) 0 + X s 1 * lorenzField θ (X s) 1 + X s 2 *
      lorenzField θ (X s) 2 = -((1 - θ 1) / 2) * (X s 0) ^ 2 - ((1 - θ 1) / (3 - θ 1)) * (X s 1)
      ^ 2 - (2 / (3 - θ 1)) * (((3 - θ 1) / 2) * X s 0 - X s 1) ^ 2 - θ 2 * (X s 2) ^ 2 := by
      simp only [w, lorenzField_apply_zero, lorenzField_apply_one, lorenzField_apply_two]
      field_simp [hσ.ne', hd.ne']; ring
    dsimp only [V', c₃]; rw [hId]
    nlinarith [mul_nonneg (div_nonneg zero_le_two hd.le) (sq_nonneg (((3 - θ 1) / 2) * X s 0 - X
      s 1)), min_le_left ((1 - θ 1) / 2) (min ((1 - θ 1) / (3 - θ 1)) (θ 2)), (min_le_right ((1 -
      θ 1) / 2) _).trans (min_le_left ((1 - θ 1) / (3 - θ 1)) (θ 2)), (min_le_right ((1 - θ 1) /
      2) _).trans (min_le_right ((1 - θ 1) / (3 - θ 1)) (θ 2)), sq_nonneg (X s 0), sq_nonneg (X s
      1), sq_nonneg (X s 2)]
  have hVc : ContinuousOn V (Ici t₀) := (((continuousOn_const.mul ((hc 0).pow 2)).add ((hc 1).pow
    2)).add ((hc 2).pow 2))
  have hdecay := (ODE.quadraticLyapunov_exp_decay hc₁ hc₂ (by positivity : 0 ≤ 2 * c₃) hVc hVd
    (fun s _ ↦ by
      rw [norm_sq_eq_sum_coords]; dsimp only [V, c₁]
      nlinarith [min_le_left w 1, min_le_right w 1, sq_nonneg (X s 0), sq_nonneg (X s 1),
        sq_nonneg (X s 2)])
    (fun s _ ↦ by
      rw [norm_sq_eq_sum_coords]; dsimp only [V, c₂]
      nlinarith [le_max_left w 1, le_max_right w 1, sq_nonneg (X s 0), sq_nonneg (X s 1),
        sq_nonneg (X s 2)]) hdec ht).2
  rwa [show 2 * c₃ / (2 * c₂) = c₃ / c₂ by field_simp [hc₂.ne']] at hdecay
/-- Global asymptotic stability of `0` for `0 < σ`, `0 < β`, `ρ < 1`. -/
theorem tendsto_zero_of_isLorenzTrajectory_of_lt_one {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2)
    (hρ : θ 1 < 1) {t₀ : ℝ} {X : ℝ → ℝ³} (hX : IsLorenzTrajectory θ (Ici t₀) X) :
    Tendsto X atTop (𝓝 0) := by
  obtain ⟨C, _, rate, hrate, hbound⟩ := exists_expDecay_of_lt_one hσ hβ hρ
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim := Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hrate (C * ‖X t₀‖)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨t₀, fun t ht ↦ hbound t₀ X hX t ht⟩)
    ((hlim.comp (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)).congr fun _ ↦ rfl)
/-- Hopf bifurcation threshold `ρ_H = σ (σ + β + 3) / (σ - β - 1)` of the Lorenz-63 system. -/
noncomputable def lorenzHopfThreshold (σ β : ℝ) : ℝ := σ * (σ + β + 3) / (σ - β - 1)
lemma lorenzHopfThreshold_def (σ β : ℝ) :
    lorenzHopfThreshold σ β = σ * (σ + β + 3) / (σ - β - 1) := rfl
lemma one_lt_lorenzHopfThreshold {σ β : ℝ} (hβ : 0 < β) (hσβ : β + 1 < σ) :
    1 < lorenzHopfThreshold σ β := by
  rw [lorenzHopfThreshold_def, one_lt_div (by linarith)]; nlinarith
lemma lorenzHopfThreshold_pos {σ β : ℝ} (hβ : 0 < β) (hσβ : β + 1 < σ) :
    0 < lorenzHopfThreshold σ β := zero_lt_one.trans (one_lt_lorenzHopfThreshold hβ hσβ)
/-- Chaotic benchmark parameter vector `θ* = (10, 30, 8/3)`. -/
noncomputable def lorenzChaoticParam : ℝ³ := vec3 10 30 (8 / 3)
lemma lorenzChaoticParam_def : lorenzChaoticParam = vec3 10 30 (8 / 3) := rfl
/-- Non-chaotic benchmark parameter vector `θ* = (10, 14, 8/3)`. -/
noncomputable def lorenzNonChaoticParam : ℝ³ := vec3 10 14 (8 / 3)
lemma lorenzNonChaoticParam_def : lorenzNonChaoticParam = vec3 10 14 (8 / 3) := rfl
lemma lorenzNonChaoticParam_lt_hopfThreshold : 1 < lorenzNonChaoticParam 1 ∧
    lorenzNonChaoticParam 1 < lorenzHopfThreshold (lorenzNonChaoticParam 0)
    (lorenzNonChaoticParam 2) := by norm_num [lorenzNonChaoticParam, lorenzHopfThreshold_def]
lemma hopfThreshold_lt_lorenzChaoticParam :
    lorenzHopfThreshold (lorenzChaoticParam 0) (lorenzChaoticParam 2) < lorenzChaoticParam 1 := by
  norm_num [lorenzChaoticParam, lorenzHopfThreshold_def]

/-! ### 3. Smoothness, Real-Analyticity & Non-Constancy of the Third Coordinate -/
/-- Joint `C^∞` smoothness of `lorenzField` in `(θ, u)`. -/
theorem contDiff_lorenzField : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ³ × ℝ³ ↦ lorenzField p.1 p.2) := by
  simp_rw [lorenzField_def, vec3_eq_sum_single]
  have hθ (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ³ × ℝ³ ↦ p.1 i) := (EuclideanSpace.proj (𝕜
    := ℝ) i).contDiff.comp contDiff_fst
  have hu (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ³ × ℝ³ ↦ p.2 i) := (EuclideanSpace.proj (𝕜
    := ℝ) i).contDiff.comp contDiff_snd
  exact ((((hθ 0).mul ((hu 1).sub (hu 0))).smul contDiff_const).add ((((hu 0).mul ((hθ 1).sub (hu
    2))).sub (hu 1)).smul contDiff_const)).add ((((hu 0).mul (hu 1)).sub ((hθ 2).mul (hu
    2))).smul contDiff_const)
lemma contDiff_lorenzField_right (θ : ℝ³) : ContDiff ℝ (⊤ : ℕ∞) (lorenzField θ) :=
    contDiff_lorenzField.comp (contDiff_const.prodMk contDiff_id)
private lemma contDiffOn_one_lorenzField_univ (θ : ℝ³) : ContDiffOn ℝ 1 (lorenzField θ) univ :=
    ((contDiff_lorenzField_right θ).of_le (by simp)).contDiffOn
/-- Real-analyticity of `lorenzField θ` at every state `u ∈ ℝ³`. -/
theorem analyticAt_lorenzField (θ u : ℝ³) : AnalyticAt ℝ (lorenzField θ) u := by
  have hp (i : Fin 3) : AnalyticAt ℝ (fun v : ℝ³ ↦ v i) u := (EuclideanSpace.proj (𝕜 := ℝ)
    i).analyticAt u
  have hsum : AnalyticAt ℝ (fun v : ℝ³ ↦ (θ 0 * (v 1 - v 0)) • EuclideanSpace.single (𝕜 := ℝ) (0
    : Fin 3) 1 + (v 0 * (θ 1 - v 2) - v 1) • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 3) 1 + (v 0
    * v 1 - θ 2 * v 2) • EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) 1) u :=
    (((analyticAt_const.mul ((hp 1).sub (hp 0))).smul analyticAt_const).add ((((hp 0).mul
    (analyticAt_const.sub (hp 2))).sub (hp 1)).smul analyticAt_const)).add ((((hp 0).mul (hp
    1)).sub (analyticAt_const.mul (hp 2))).smul analyticAt_const)
  exact hsum.congr (Eventually.of_forall fun _ ↦ (vec3_eq_sum_single _ _ _).symm)
lemma eqOn_Ici_of_isLorenzTrajectory (θ : ℝ³) {t₀ : ℝ} {X₁ X₂ : ℝ → ℝ³} (h₁ : IsLorenzTrajectory
    θ (Ici t₀) X₁) (h₂ : IsLorenzTrajectory θ (Ici t₀) X₂) (h0 : X₁ t₀ = X₂ t₀) : EqOn X₁ X₂ (Ici
    t₀) := by
  have hshift {X : ℝ → ℝ³} (hX : IsLorenzTrajectory θ (Ici t₀) X) : ∀ s ∈ Ici (0 : ℝ), X (s + t₀)
    ∈ (univ : Set ℝ³) ∧ HasDerivWithinAt (fun r ↦ X (r + t₀)) (lorenzField θ (X (s + t₀))) (Ici
    0) s := fun s hs ↦
    have hm : MapsTo (fun r : ℝ ↦ r + t₀) (Ici 0) (Ici t₀) := fun r hr ↦ by
      rw [mem_Ici] at hr ⊢; linarith
    ⟨trivial, by simpa [Function.comp_def] using
      (hX (s + t₀) (hm hs)).scomp s ((hasDerivAt_id s).add_const t₀).hasDerivWithinAt hm⟩
  have heq := ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ (contDiffOn_one_lorenzField_univ θ)
    (hshift h₁) (hshift h₂) (by simpa using h0)
  exact fun t ht ↦ by simpa [sub_add_cancel] using heq (sub_nonneg.mpr ht)
/-- Any Lorenz trajectory on `[a, b]` is real-analytic on `(a, b)`. -/
theorem analyticOnNhd_isLorenzTrajectory_Ioo {θ : ℝ³} {a b : ℝ} {X : ℝ → ℝ³} (hX :
    IsLorenzTrajectory θ (Icc a b) X) : AnalyticOnNhd ℝ X (Ioo a b) :=
    ODE.analyticOnNhd_Ioo_of_hasDerivWithinAt_Icc hX fun t _ ↦ analyticAt_lorenzField θ (X t)
lemma analyticOnNhd_of_isOpen_hasDerivAt {θ : ℝ³} {I : Set ℝ} (hI : IsOpen I) {X : ℝ → ℝ³} (hX :
    ∀ t ∈ I, HasDerivAt X (lorenzField θ (X t)) t) : AnalyticOnNhd ℝ X I := by
  intro t₀ ht₀; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI t₀ ht₀
  have hsub : Icc (t₀ - ε / 2) (t₀ + ε / 2) ⊆ I := fun s hs ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact analyticOnNhd_isLorenzTrajectory_Ioo (fun s hs ↦ (hX s (hsub hs)).hasDerivWithinAt) t₀
    ⟨by linarith, by linarith⟩
lemma analyticOnNhd_of_isCompleteLorenzTrajectory {θ : ℝ³} {X : ℝ → ℝ³} (hX :
    IsCompleteLorenzTrajectory θ X) : AnalyticOnNhd ℝ X univ :=
    analyticOnNhd_of_isOpen_hasDerivAt isOpen_univ fun t _ ↦ hX t
private lemma eq_const_on_Ioo_of_two_values {a b r₁ r₂ : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo
    a b)) (hval : ∀ t ∈ Ioo a b, f t = r₁ ∨ f t = r₂) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂
    ∈ Ioo a b) : f t₁ = f t₂ := by
  by_contra hne
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · exact this ht₂ ht₁ (Ne.symm hne) (le_of_not_ge hle)
  have hsub : Icc t₁ t₂ ⊆ Ioo a b := fun s hs ↦ ⟨ht₁.1.trans_le hs.1, hs.2.trans_lt ht₂.2⟩
  obtain ⟨s, hs, hfs⟩ : ∃ s ∈ Icc t₁ t₂, f s = (f t₁ + f t₂) / 2 := by
    rcases lt_or_gt_of_ne hne with _ | _
    · exact intermediate_value_Icc hle (hf.mono hsub) ⟨by linarith, by linarith⟩
    · exact intermediate_value_Icc' hle (hf.mono hsub) ⟨by linarith, by linarith⟩
  rcases hval t₁ ht₁ with _ | _ <;> rcases hval t₂ ht₂ with _ | _ <;>
    rcases hval s (hsub hs) with _ | _ <;> exact hne (by linarith)
private lemma hasDerivAt_zero_of_eq_const_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ
    E] {a b : ℝ} {g : ℝ → E} {c : E} (hg : ∀ s ∈ Ioo a b, g s = c) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt g 0 t := (hasDerivAt_const t c).congr_of_eventuallyEq (Filter.mem_of_superset
    (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hg s hs)
/-- For `0 < σ`, `0 < β`, and `ρ ≠ 0`, along any Lorenz trajectory on `(a, b)` (`a < b`) not
constant at an equilibrium, the third coordinate `X t 2` cannot be constant on `(a, b)`. -/
theorem lorenz_z_not_const_of_not_equilibrium {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) (hρ : θ 1 ≠
    0) {a b : ℝ} (hab : a < b) {X : ℝ → ℝ³} (hX : ∀ t ∈ Ioo a b, HasDerivAt X (lorenzField θ (X
    t)) t) (hne : ¬ ∃ e, IsLorenzEquilibrium θ e ∧ ∀ t ∈ Ioo a b, X t = e) : ¬ ∃ zBar : ℝ, ∀ t ∈
    Ioo a b, X t 2 = zBar := by
  rintro ⟨zBar, hz⟩; let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp only [t₀]; linarith, by dsimp only [t₀]; linarith⟩
  set c : ℝ := θ 2 * zBar; have hxy : ∀ t ∈ Ioo a b, X t 0 * X t 1 = c := fun t ht ↦ by
    have h0 := ((hasDerivAt_iff_coords.mp (hX t ht)).2.2).unique (hasDerivAt_zero_of_eq_const_Ioo
      hz ht)
    simp only [lorenzField_apply_two, hz t ht] at h0; linarith
  by_cases hc : c = 0
  · have hz0 : zBar = 0 := (mul_eq_zero.mp hc).resolve_left hβ.ne'
    have hanX : AnalyticOnNhd ℝ X (Ioo a b) := analyticOnNhd_of_isOpen_hasDerivAt isOpen_Ioo hX
    have han (i : Fin 3) : AnalyticOnNhd ℝ (fun t ↦ X t i) (Ioo a b) := fun t ht ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt (X t)).comp (hanX t ht)
    refine hne ⟨0, isLorenzEquilibrium_zero θ, ?_⟩
    rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (han 0) (han 1)
        (fun t ht ↦ (hxy t ht).trans hc) isPreconnected_Ioo with hx0 | hy0 <;> intro t ht
    · have heq := ((hasDerivAt_iff_coords.mp (hX t ht)).1).unique
        (hasDerivAt_zero_of_eq_const_Ioo hx0 ht)
      rw [lorenzField_apply_zero, hx0 t ht, sub_zero] at heq
      exact ext_coords (hx0 t ht) ((mul_eq_zero.mp heq).resolve_left hσ.ne') ((hz t ht).trans
        hz0)
    · have heq := ((hasDerivAt_iff_coords.mp (hX t ht)).2.1).unique
        (hasDerivAt_zero_of_eq_const_Ioo hy0 ht)
      rw [lorenzField_apply_one, hy0 t ht, hz t ht, hz0, sub_zero, sub_zero] at heq
      exact ext_coords ((mul_eq_zero.mp heq).resolve_right hρ) (hy0 t ht) ((hz t ht).trans hz0)
  · have hx_ne : ∀ t ∈ Ioo a b, X t 0 ≠ 0 := fun t ht h0 ↦ hc (by rw [← hxy t ht, h0, zero_mul])
    have hy_div : ∀ t ∈ Ioo a b, X t 1 = c / X t 0 := fun t ht ↦ by
      rw [eq_div_iff (hx_ne t ht), mul_comm]; exact hxy t ht
    set A : ℝ := θ 1 - zBar; set B : ℝ := -c * (1 + θ 0); set C : ℝ := θ 0 * c ^ 2
    have hC_pos : 0 < C := mul_pos hσ (sq_pos_of_ne_zero hc); let u (t : ℝ) : ℝ := (X t 0) ^ 2
    have hquad : ∀ t ∈ Ioo a b, A * (u t) ^ 2 + B * u t + C = 0 := fun t ht ↦ by
      have hxt_ne := hx_ne t ht; obtain ⟨hd0, hd1, -⟩ := hasDerivAt_iff_coords.mp (hX t ht)
      have hd_div : HasDerivAt (fun s ↦ c / X s 0) (-c * (θ 0 * (X t 1 - X t 0)) / (X t 0) ^ 2) t
        := by
        simpa [div_eq_mul_inv, neg_mul, mul_assoc, mul_comm, mul_left_comm] using (hd0.inv
          hxt_ne).const_mul c
      have heq := hd1.unique (hd_div.congr_of_eventuallyEq (Filter.mem_of_superset
        (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hy_div s hs))
      rw [lorenzField_apply_one, hz t ht, hy_div t ht] at heq
      field_simp [hxt_ne] at heq; dsimp only [A, B, C, u]; nlinarith [heq, sq_nonneg (X t 0)]
    have hx_cont : ContinuousOn (fun t ↦ X t 0) (Ioo a b) := fun t ht ↦
      ((hasDerivAt_iff_coords.mp (hX t ht)).1).continuousAt.continuousWithinAt
    have hu_const : ∀ t ∈ Ioo a b, u t = u t₀ := by
      by_cases hA : A = 0
      · intro t ht
        have hB_ne : B ≠ 0 := fun hB0 ↦ by have := hquad t₀ ht₀; rw [hA, hB0] at this; linarith
        have ht_eq := hquad t ht; have ht0_eq := hquad t₀ ht₀
        rw [hA, zero_mul, zero_add] at ht_eq ht0_eq; exact mul_left_cancel₀ hB_ne (by linarith)
      · refine fun t ht ↦ eq_const_on_Ioo_of_two_values (f := u) (r₁ := u t₀)
          (r₂ := -(A * u t₀ + B) / A) (hx_cont.pow 2) (fun s hs ↦ ?_) ht ht₀
        rcases mul_eq_zero.mp (show (u s - u t₀) * (A * u s + A * u t₀ + B) = 0 by
            linarith [hquad s hs, hquad t₀ ht₀]) with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr ((eq_div_iff hA).mpr (by linarith))
    have hx_const : ∀ t ∈ Ioo a b, X t 0 = X t₀ 0 := fun t ht ↦ eq_const_on_Ioo_of_two_values
      hx_cont (fun s hs ↦ sq_eq_sq_iff_eq_or_eq_neg.mp (hu_const s hs)) ht ht₀
    have hX_const : ∀ t ∈ Ioo a b, X t = X t₀ := fun t ht ↦ ext_coords (hx_const t ht) (by rw
      [hy_div t ht, hy_div t₀ ht₀, hx_const t ht]) ((hz t ht).trans (hz t₀ ht₀).symm)
    exact hne ⟨X t₀, (hX t₀ ht₀).unique (hasDerivAt_zero_of_eq_const_Ioo hX_const ht₀), hX_const⟩
/-- Complete-trajectory specialization of `lorenz_z_not_const_of_not_equilibrium`. -/
theorem lorenz_z_not_const_of_isCompleteLorenzTrajectory {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2)
    (hρ : θ 1 ≠ 0) {X : ℝ → ℝ³} (hX : IsCompleteLorenzTrajectory θ X) (hne : ¬ ∃ e,
    IsLorenzEquilibrium θ e ∧ ∀ t : ℝ, X t = e) {a b : ℝ} (hab : a < b) : ¬ ∃ zBar : ℝ, ∀ t ∈ Ioo
    a b, X t 2 = zBar := by
  refine lorenz_z_not_const_of_not_equilibrium hσ hβ hρ hab (fun t _ ↦ hX t) fun ⟨e, he, hI⟩ ↦ ?_
  have hanX := analyticOnNhd_of_isCompleteLorenzTrajectory hX
  have hanC : AnalyticOnNhd ℝ (fun _ : ℝ ↦ e) univ := fun _ _ ↦ analyticAt_const
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  exact hne ⟨e, he, fun t ↦ congr_fun (hanX.eq_of_eventuallyEq hanC (Filter.mem_of_superset
    (isOpen_Ioo.mem_nhds ht₀) hI)) t⟩

/-! ### 4. Dissipativity, Semigroup & Compact Connected Global Attractor -/
private noncomputable def lorenzRate (θ : ℝ³) : ℝ := min (θ 0) (min 1 (θ 2 / 2))
private lemma lorenzRate_pos {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) : 0 < lorenzRate θ := lt_min
    hσ (lt_min zero_lt_one (half_pos hβ))
private noncomputable def lorenzShiftRad (θ : ℝ³) : ℝ := Real.sqrt (θ 2 * (θ 0 + θ 1) ^ 2 / (2 *
    lorenzRate θ) + 1)
private lemma one_le_lorenzShiftRad {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) : 1 ≤ lorenzShiftRad θ
    := by
  have hm := lorenzRate_pos hσ hβ; rw [lorenzShiftRad, Real.le_sqrt zero_le_one (by positivity)]
  linarith [show 0 ≤ θ 2 * (θ 0 + θ 1) ^ 2 / (2 * lorenzRate θ) by positivity]
/-- Forward-invariant compact absorbing ball around `(0, 0, σ + ρ)`. -/
noncomputable def lorenzAbsorbingBall (θ : ℝ³) : Set ℝ³ := closedBall (vec3 0 0 (θ 0 + θ 1))
    (Real.sqrt (θ 2 * (θ 0 + θ 1) ^ 2 / (2 * min (θ 0) (min 1 (θ 2 / 2))) + 1))
lemma lorenzAbsorbingBall_def (θ : ℝ³) : lorenzAbsorbingBall θ = closedBall (vec3 0 0 (θ 0 + θ
    1)) (Real.sqrt (θ 2 * (θ 0 + θ 1) ^ 2 / (2 * min (θ 0) (min 1 (θ 2 / 2))) + 1)) := rfl
/-- Origin-centered absorbing radius for the Lorenz-63 system. -/
noncomputable def lorenzAbsorbingRadius (θ : ℝ³) : ℝ :=
  |θ 0 + θ 1| + Real.sqrt (θ 2 * (θ 0 + θ 1) ^ 2 / (2 * min (θ 0) (min 1 (θ 2 / 2))) + 1)
lemma lorenzAbsorbingRadius_def (θ : ℝ³) : lorenzAbsorbingRadius θ =
    |θ 0 + θ 1| + Real.sqrt (θ 2 * (θ 0 + θ 1) ^ 2 / (2 * min (θ 0) (min 1 (θ 2 / 2))) + 1) := rfl
lemma lorenzAbsorbingRadius_pos {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) : 0 <
    lorenzAbsorbingRadius θ := by
  linarith [one_le_lorenzShiftRad hσ hβ, abs_nonneg (θ 0 + θ 1), show lorenzAbsorbingRadius θ =
    |θ 0 + θ 1| + lorenzShiftRad θ from rfl]
lemma lorenzAbsorbingBall_subset_closedBall (θ : ℝ³) : lorenzAbsorbingBall θ ⊆ closedBall 0
    (lorenzAbsorbingRadius θ) := by
  intro u hu
  rw [show lorenzAbsorbingBall θ = closedBall (vec3 0 0 (θ 0 + θ 1)) (lorenzShiftRad θ) from rfl,
    mem_closedBall] at hu
  rw [mem_closedBall_zero_iff, show lorenzAbsorbingRadius θ = |θ 0 + θ 1| + lorenzShiftRad θ from
    rfl]
  have hc : ‖vec3 0 0 (θ 0 + θ 1)‖ = |θ 0 + θ 1| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_sum_coords]; simp
  linarith [norm_le_norm_sub_add u (vec3 0 0 (θ 0 + θ 1)), dist_eq_norm u (vec3 0 0 (θ 0 + θ 1))]
private lemma dist_shiftedCenter_sq_le_Ico {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) {T : ℝ} {X : ℝ
    → ℝ³} (hX : ∀ t ∈ Ico 0 T, HasDerivWithinAt X (lorenzField θ (X t)) (Ici 0) t) {t : ℝ} (ht :
    t ∈ Ico 0 T) :
    let c := vec3 0 0 (θ 0 + θ 1); let m := lorenzRate θ
    dist (X t) c ^ 2 ≤ dist (X 0) c ^ 2 * Real.exp (-(2 * m) * t) +
      (θ 2 * (θ 0 + θ 1) ^ 2 / (2 * m)) * (1 - Real.exp (-(2 * m) * t)) := by
  intro c m; have hm : 0 < m := lorenzRate_pos hσ hβ; let W : ℝ → ℝ := fun s ↦ ‖X s - c‖ ^ 2
  let W' : ℝ → ℝ := fun s ↦ 2 * ⟪X s - c, lorenzField θ (X s)⟫
  have hXc : ContinuousOn X (Ico 0 T) := fun s hs ↦ ((hX s hs).mono
    Ico_subset_Ici_self).continuousWithinAt
  have hWc : ContinuousOn W (Ico 0 T) := (hXc.sub continuousOn_const).norm.pow 2
  have hWd : ∀ s ∈ Ico 0 T, HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦
    ODE.hasDerivWithinAt_norm_sq (((hX s hs).sub_const c).mono (Ici_subset_Ici.mpr hs.1))
  have hle : ∀ s ∈ Ico 0 T, W' s ≤ -(2 * m) * W s + θ 2 * (θ 0 + θ 1) ^ 2 := fun s _ ↦ by
    have hinner : ⟪X s - c, lorenzField θ (X s)⟫ = -θ 0 * (X s 0) ^ 2 - (X s 1) ^ 2 - (θ 2 / 2) *
      (X s 2 - (θ 0 + θ 1)) ^ 2 - (θ 2 / 2) * (X s 2) ^ 2 + (θ 2 / 2) * (θ 0 + θ 1) ^ 2 := by
      rw [inner_eq_sum_coords]; simp only [c, PiLp.sub_apply, vec3_zero_idx, vec3_one_idx,
        vec3_two_idx, lorenzField_apply_zero, lorenzField_apply_one, lorenzField_apply_two]; ring
    have hW_eq : W s = (X s 0) ^ 2 + (X s 1) ^ 2 + (X s 2 - (θ 0 + θ 1)) ^ 2 := by
      dsimp only [W]; rw [norm_sq_eq_sum_coords]; simp [c]
    have hm0 : m ≤ θ 0 := min_le_left _ _
    have hm1 : m ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hm2 : m ≤ θ 2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [W']; rw [hinner, hW_eq]; nlinarith [sq_nonneg (X s 0), sq_nonneg (X s 1),
      sq_nonneg (X s 2 - (θ 0 + θ 1)), sq_nonneg (X s 2), hβ]
  simpa only [W, dist_eq_norm] using ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico_zero (by
    positivity : 0 < 2 * m) hWc hWd hle ht
private lemma mem_shiftedBall_of_Ico {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) {R T : ℝ} (hR :
    lorenzShiftRad θ ≤ R) {X : ℝ → ℝ³} (hX0 : X 0 ∈ closedBall (vec3 0 0 (θ 0 + θ 1)) R) (hX : ∀
    t ∈ Ico 0 T, HasDerivWithinAt X (lorenzField θ (X t)) (Ici 0) t) {t : ℝ} (ht : t ∈ Ico 0 T) :
    X t ∈ closedBall (vec3 0 0 (θ 0 + θ 1)) R := by
  let c := vec3 0 0 (θ 0 + θ 1); have hsr := one_le_lorenzShiftRad hσ hβ
  have hR_pos : 0 < R := by linarith
  rw [mem_closedBall] at hX0 ⊢; have hbd := dist_shiftedCenter_sq_le_Ico hσ hβ hX ht
  have hm := lorenzRate_pos hσ hβ
  have hL : θ 2 * (θ 0 + θ 1) ^ 2 / (2 * lorenzRate θ) ≤ R ^ 2 := by
    have h2 : (lorenzShiftRad θ) ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith) hR
    rw [lorenzShiftRad, Real.sq_sqrt (by positivity)] at h2; linarith
  have hx0R : dist (X 0) c ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [dist_nonneg (x := X 0) (y :=
    c)]) hX0
  have hexp : Real.exp (-(2 * lorenzRate θ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith
    [ht.1])
  exact le_of_sq_le_sq (by nlinarith [Real.exp_pos (-(2 * lorenzRate θ) * t)]) hR_pos.le
lemma exists_lorenzForwardTrajectory {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) (x₀ : ℝ³) : ∃ γ : ℝ →
    ℝ³, γ 0 = x₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (lorenzField θ (γ t)) t := by
  let c := vec3 0 0 (θ 0 + θ 1); let R : ℝ := max (dist x₀ c) (lorenzShiftRad θ)
  obtain ⟨γ, hγ0, hγ, _⟩ := ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ
    (contDiffOn_one_lorenzField_univ θ) (mem_univ x₀) (isCompact_closedBall c R) (subset_univ _)
    (fun T γ _ hγ0 hγ t ht ↦ mem_shiftedBall_of_Ico hσ hβ (le_max_right _ _) (mem_closedBall.mpr
    (hγ0 ▸ le_max_left _ _)) (fun s hs ↦ (hγ s hs).2) ht)
  exact ⟨γ, hγ0, fun t ht ↦ (hγ t ht).2.2⟩
/-- Forward dynamical semigroup `S_θ(t)(x₀)` of the Lorenz-63 system for `0 < σ` and `0 < β`. -/
noncomputable def lorenzSemigroup (θ : ℝ³) (t : ℝ) (x₀ : ℝ³) : ℝ³ := @dite _ (0 < θ 0 ∧ 0 < θ 2)
    (Classical.propDecidable _) (fun hθ ↦ @ite _ (0 ≤ t) (Classical.propDecidable _)
    ((exists_lorenzForwardTrajectory hθ.1 hθ.2 x₀).choose t) x₀) (fun _ ↦ x₀)
@[simp, grind =] theorem lorenzSemigroup_zero (θ x₀ : ℝ³) : lorenzSemigroup θ 0 x₀ = x₀ := by
  dsimp only [lorenzSemigroup]; split_ifs with hθ h0
  · exact (exists_lorenzForwardTrajectory hθ.1 hθ.2 x₀).choose_spec.1
  · exact (h0 le_rfl).elim
  · rfl
private lemma eqOn_lorenzSemigroup_choose {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) (x₀ : ℝ³) : EqOn
    (fun s ↦ lorenzSemigroup θ s x₀) (exists_lorenzForwardTrajectory hσ hβ x₀).choose (Ici 0) :=
    fun s (hs : 0 ≤ s) ↦ by simp [lorenzSemigroup, show 0 < θ 0 ∧ 0 < θ 2 from ⟨hσ, hβ⟩, hs]
lemma hasDerivWithinAt_lorenzSemigroup {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) (x₀ : ℝ³) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (fun s ↦ lorenzSemigroup θ s x₀) (lorenzField θ
    (lorenzSemigroup θ t x₀)) (Ici 0) t := by
  have heq := eqOn_lorenzSemigroup_choose hσ hβ x₀; have hval := heq ht
  have hd := ((exists_lorenzForwardTrajectory hσ hβ x₀).choose_spec.2 t ht).hasDerivWithinAt (s
    := Ici 0)
  exact (hd.congr heq hval).congr_deriv (by rw [← hval])
/-- Two-sided derivative of `s ↦ lorenzSemigroup θ s x₀` at strictly positive times `0 < t`. -/
theorem hasDerivAt_lorenzSemigroup {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) (x₀ : ℝ³) {t : ℝ} (ht :
    0 < t) : HasDerivAt (fun s ↦ lorenzSemigroup θ s x₀) (lorenzField θ (lorenzSemigroup θ t x₀))
    t := (hasDerivWithinAt_lorenzSemigroup hσ hβ x₀ ht.le).hasDerivAt (Ici_mem_nhds ht)
lemma isLorenzTrajectory_lorenzSemigroup {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) (x₀ : ℝ³) :
    IsLorenzTrajectory θ (Ici 0) (fun s ↦ lorenzSemigroup θ s x₀) := fun _ ht ↦
    hasDerivWithinAt_lorenzSemigroup hσ hβ x₀ ht
/-- Forward uniqueness for `lorenzSemigroup θ` on `[0, ∞)`. -/
theorem eq_lorenzSemigroup_of_hasDerivWithinAt {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) {x₀ : ℝ³}
    {δ : ℝ → ℝ³} (hδ0 : δ 0 = x₀) (hδ : IsLorenzTrajectory θ (Ici 0) δ) {t : ℝ} (ht : 0 ≤ t) : δ
    t = lorenzSemigroup θ t x₀ := eqOn_Ici_of_isLorenzTrajectory θ hδ
    (isLorenzTrajectory_lorenzSemigroup hσ hβ x₀) (hδ0.trans (lorenzSemigroup_zero θ x₀).symm) ht
/-- Semigroup property `S_θ(t + s)(x₀) = S_θ(t)(S_θ(s)(x₀))` for `0 ≤ t`, `0 ≤ s`. -/
theorem lorenzSemigroup_add {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) {t s : ℝ} (ht : 0 ≤ t) (hs : 0
    ≤ s) (x₀ : ℝ³) : lorenzSemigroup θ (t + s) x₀ = lorenzSemigroup θ t (lorenzSemigroup θ s x₀)
    := by
  have hm : MapsTo (fun u : ℝ ↦ u + s) (Ici 0) (Ici 0) := fun _ hu ↦ add_nonneg hu hs
  refine eq_lorenzSemigroup_of_hasDerivWithinAt hσ hβ (δ := fun r ↦ lorenzSemigroup θ (r + s) x₀)
    (by simp) (fun r (hr : 0 ≤ r) ↦ ?_) ht
  simpa [Function.comp_def] using (hasDerivWithinAt_lorenzSemigroup hσ hβ x₀ (add_nonneg hr
    hs)).scomp r ((hasDerivAt_id r).add_const s).hasDerivWithinAt hm
lemma lorenzSemigroup_eq_of_isLorenzEquilibrium {θ e : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) (he :
    IsLorenzEquilibrium θ e) {t : ℝ} (ht : 0 ≤ t) : lorenzSemigroup θ t e = e := by
  symm; refine eq_lorenzSemigroup_of_hasDerivWithinAt hσ hβ (δ := fun _ ↦ e) rfl (fun s _ ↦ ?_) ht
  rw [isLorenzEquilibrium_iff.mp he]; exact hasDerivWithinAt_const s (Ici 0) e
private lemma mem_shiftedBall_lorenzSemigroup {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) {R : ℝ} (hR
    : lorenzShiftRad θ ≤ R) {x₀ : ℝ³} (hx₀ : x₀ ∈ closedBall (vec3 0 0 (θ 0 + θ 1)) R) {t : ℝ}
    (ht : 0 ≤ t) : lorenzSemigroup θ t x₀ ∈ closedBall (vec3 0 0 (θ 0 + θ 1)) R :=
    mem_shiftedBall_of_Ico hσ hβ (T := t + 1) hR (by simpa using hx₀) (fun _ hs ↦
    hasDerivWithinAt_lorenzSemigroup hσ hβ x₀ hs.1) ⟨ht, lt_add_one t⟩
/-- `lorenzSemigroup θ` forms a continuous dynamical semigroup for `0 < σ` and `0 < β`. -/
theorem isContinuousSemigroup_lorenzSemigroup {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) :
    Dynamics.Semigroup.IsContinuousSemigroup (lorenzSemigroup θ) := by
  refine ⟨lorenzSemigroup_zero θ, fun t s ht hs x ↦ lorenzSemigroup_add hσ hβ ht hs x, fun t ht ↦
    continuous_iff_continuousAt.mpr fun x₀ ↦ ?_⟩
  let c := vec3 0 0 (θ 0 + θ 1); let R : ℝ := max (dist x₀ c + 1) (lorenzShiftRad θ)
  let K : Set ℝ³ := closedBall c R
  obtain ⟨L, hLip⟩ := ((contDiff_lorenzField_right θ).contDiffOn (s := K)).exists_lipschitzOnWith
    (by simp) (convex_closedBall c R) (isCompact_closedBall c R)
  rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨min 1 ((ε / 2) * Real.exp (-(L : ℝ) * t)), lt_min zero_lt_one (mul_pos (half_pos hε)
    (Real.exp_pos _)), fun y hy ↦ ?_⟩
  have hx₀K : x₀ ∈ K := mem_closedBall.mpr ((by linarith : dist x₀ c ≤ dist x₀ c + 1).trans
    (le_max_left _ _))
  have hyK : y ∈ K := mem_closedBall.mpr <| ((dist_triangle y x₀ c).trans
    (by linarith [hy.trans_le (min_le_left _ _)])).trans (le_max_left _ _)
  have hcont (z : ℝ³) : ContinuousOn (fun s ↦ lorenzSemigroup θ s z) (Icc 0 t) := fun s hs ↦
    ((hasDerivWithinAt_lorenzSemigroup hσ hβ z hs.1).mono Icc_subset_Ici_self).continuousWithinAt
  have hder (z : ℝ³) : ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun r ↦ lorenzSemigroup θ r z)
      (lorenzField θ (lorenzSemigroup θ s z)) (Ici s) s := fun s hs ↦
    (hasDerivWithinAt_lorenzSemigroup hσ hβ z hs.1).mono (Ici_subset_Ici.mpr hs.1)
  have hmem (z : ℝ³) (hz : z ∈ K) : ∀ s ∈ Ico 0 t, lorenzSemigroup θ s z ∈ K := fun s hs ↦
    mem_shiftedBall_lorenzSemigroup hσ hβ (le_max_right _ _) hz hs.1
  have hgron := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ lorenzField θ) (s := fun _ ↦ K)
    (K := L) (a := 0) (b := t) (δ := dist y x₀) (fun _ _ ↦ hLip) (hcont y) (hder y) (hmem y hyK)
    (hcont x₀) (hder x₀) (hmem x₀ hx₀K) (by simp) t ⟨ht, le_rfl⟩
  rw [sub_zero] at hgron
  have hmul : dist y x₀ * Real.exp ((L : ℝ) * t) <
      ((ε / 2) * Real.exp (-(L : ℝ) * t)) * Real.exp ((L : ℝ) * t) :=
    mul_lt_mul_of_pos_right (hy.trans_le (min_le_right _ _)) (Real.exp_pos _)
  rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  linarith
lemma isForwardInvariant_lorenzAbsorbingBall {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) :
    IsForwardInvariant (lorenzSemigroup θ) (lorenzAbsorbingBall θ) :=
  fun _ ht _ hx ↦ mem_shiftedBall_lorenzSemigroup hσ hβ le_rfl hx ht
/-- `lorenzAbsorbingBall θ` is a bounded absorbing set for `lorenzSemigroup θ`. -/
theorem isAbsorbingSet_lorenzAbsorbingBall {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) :
    Dynamics.Semigroup.IsAbsorbingSet (lorenzSemigroup θ) (lorenzAbsorbingBall θ) := by
  rw [Dynamics.Semigroup.isAbsorbingSet_iff]; intro D hD
  let c := vec3 0 0 (θ 0 + θ 1); let m := lorenzRate θ; have hm := lorenzRate_pos hσ hβ
  obtain ⟨M, hM⟩ := hD.subset_closedBall c
  have hlim := Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero
    (by positivity : 0 < 2 * m) ((max M 0) ^ 2)
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 1 zero_lt_one)
  refine ⟨max T 0, le_max_right T 0, fun t ht ↦ ?_⟩; rintro _ ⟨x, hxD, rfl⟩
  rw [show lorenzAbsorbingBall θ = closedBall c (lorenzShiftRad θ) from rfl, mem_closedBall]
  have hbd := dist_shiftedCenter_sq_le_Ico hσ hβ (T := t + 1)
    (fun _ hs ↦ hasDerivWithinAt_lorenzSemigroup hσ hβ x hs.1)
    ⟨(le_max_right T 0).trans ht, lt_add_one t⟩
  rw [lorenzSemigroup_zero] at hbd
  have hxM : dist x c ^ 2 ≤ (max M 0) ^ 2 :=
    sq_le_sq' (by linarith [dist_nonneg (x := x) (y := c), le_max_right M 0])
      ((mem_closedBall.mp (hM hxD)).trans (le_max_left M 0))
  have h1 : dist x c ^ 2 * Real.exp (-(2 * m) * t) < 1 :=
    (mul_le_mul_of_nonneg_right hxM (Real.exp_pos _).le).trans_lt
      (hT t ((le_max_left T 0).trans ht))
  have hsq : dist (lorenzSemigroup θ t x) c ^ 2 ≤ (lorenzShiftRad θ) ^ 2 := by
    rw [lorenzShiftRad, Real.sq_sqrt (by positivity)]
    nlinarith [Real.exp_pos (-(2 * m) * t),
      show 0 ≤ θ 2 * (θ 0 + θ 1) ^ 2 / (2 * m) by positivity]
  exact le_of_sq_le_sq hsq (zero_le_one.trans (one_le_lorenzShiftRad hσ hβ))
/-- Global attractor `𝒜_θ = ω(lorenzAbsorbingBall θ)` of the Lorenz-63 semigroup. -/
noncomputable def lorenzGlobalAttractor (θ : ℝ³) : Set ℝ³ := omegaLimit atTop (lorenzSemigroup θ)
    (lorenzAbsorbingBall θ)
lemma lorenzGlobalAttractor_def (θ : ℝ³) : lorenzGlobalAttractor θ = omegaLimit atTop
    (lorenzSemigroup θ) (lorenzAbsorbingBall θ) := rfl
/-- `lorenzGlobalAttractor θ` is the unique compact global attractor of `lorenzSemigroup θ`. -/
theorem isCompactGlobalAttractor_lorenzGlobalAttractor {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) :
    Dynamics.Semigroup.IsCompactGlobalAttractor (lorenzSemigroup θ) (lorenzGlobalAttractor θ) :=
    by
  have hB_abs := isAbsorbingSet_lorenzAbsorbingBall hσ hβ
  have hB_comp : IsCompact (lorenzAbsorbingBall θ) := isCompact_closedBall _ _
  have hac : Dynamics.Semigroup.IsAsymptoticallyCompact (lorenzSemigroup θ) := by
    refine ⟨lorenzAbsorbingBall θ, hB_comp, fun D hD ↦ ?_⟩
    obtain ⟨t_D, _, hsub⟩ := (Dynamics.Semigroup.isAbsorbingSet_iff.mp hB_abs) D hD
    rw [Dynamics.Semigroup.uniformlyAttracts_iff]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop t_D] with t ht
    exact (hB_comp.isClosed.hausdorffESemidist_eq_zero_iff.mpr (hsub ht)).symm
  exact Dynamics.Semigroup.isCompactGlobalAttractor_omegaLimit_of_isAsymptoticallySmooth
    (isContinuousSemigroup_lorenzSemigroup hσ hβ) isBounded_closedBall hB_abs
    (Dynamics.Semigroup.isAsymptoticallySmooth_of_isAsymptoticallyCompact hac)
lemma norm_le_lorenzAbsorbingRadius_of_mem_lorenzGlobalAttractor {θ u : ℝ³} (hσ : 0 < θ 0) (hβ :
    0 < θ 2) (hu : u ∈ lorenzGlobalAttractor θ) : ‖u‖ ≤ lorenzAbsorbingRadius θ := by
  have hsub : lorenzGlobalAttractor θ ⊆ lorenzAbsorbingBall θ := by
    simpa only [lorenzGlobalAttractor, lorenzAbsorbingBall, isClosed_closedBall.closure_eq] using
      Dynamics.Semigroup.omegaLimit_subset_closure_of_isForwardInvariant
      (isForwardInvariant_lorenzAbsorbingBall hσ hβ)
  exact mem_closedBall_zero_iff.mp (lorenzAbsorbingBall_subset_closedBall θ (hsub hu))
/-- Existence of a positive uniform norm bound on `lorenzGlobalAttractor θ`. -/
theorem exists_uniformBound_lorenzGlobalAttractor {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) : ∃ K >
    0, ∀ u ∈ lorenzGlobalAttractor θ, ‖u‖ ≤ K := ⟨lorenzAbsorbingRadius θ,
    lorenzAbsorbingRadius_pos hσ hβ, fun _ hu ↦
    norm_le_lorenzAbsorbingRadius_of_mem_lorenzGlobalAttractor hσ hβ hu⟩
lemma mem_lorenzGlobalAttractor_of_isLorenzEquilibrium {θ e : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2)
    (he : IsLorenzEquilibrium θ e) : e ∈ lorenzGlobalAttractor θ := by
  have hA := isCompactGlobalAttractor_lorenzGlobalAttractor hσ hβ
  have hinv : Dynamics.Semigroup.IsStrictlyInvariant (lorenzSemigroup θ) {e} :=
    Dynamics.Semigroup.isStrictlyInvariant_iff.mpr fun t ht ↦ by
      rw [image_singleton, lorenzSemigroup_eq_of_isLorenzEquilibrium hσ hβ he ht]
  exact Dynamics.Semigroup.subset_of_isStrictlyInvariant_of_uniformlyAttracts hinv
    hA.isCompact.isClosed (hA.uniformlyAttracts isBounded_singleton) (mem_singleton e)
lemma zero_mem_lorenzGlobalAttractor {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) : (0 : ℝ³) ∈
    lorenzGlobalAttractor θ := mem_lorenzGlobalAttractor_of_isLorenzEquilibrium hσ hβ
    (isLorenzEquilibrium_zero θ)
private lemma isPreconnected_iInter_of_antitone_compact {E : Type*} [TopologicalSpace E]
    [NormalSpace E] [T2Space E] {K : ℕ → Set E} (hanti : Antitone K) (hcomp : ∀ n, IsCompact (K
    n)) (hpre : ∀ n, IsPreconnected (K n)) : IsPreconnected (⋂ n, K n) := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_iInter fun n ↦ (hcomp
    n).isClosed)]
  intro a b ha hb hab hdisj; obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := normal_separation ha hb hdisj
  obtain ⟨n, hn⟩ : ∃ n, K n ⊆ u ∪ v := by
    by_contra hnot; push Not at hnot
    let D (n : ℕ) : Set E := K n ∩ (u ∪ v)ᶜ
    have hDc (n : ℕ) : IsCompact (D n) := (hcomp n).inter_right (hu.union hv).isClosed_compl
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D (fun n
      _ hx ↦ ⟨hanti (Nat.le_succ n) hx.1, hx.2⟩) (fun n ↦ sdiff_nonempty.mpr (hnot n)) (hDc 0)
      (fun n ↦ (hDc n).isClosed)
    exact (mem_iInter.mp hx 0).2 ((hab.trans (union_subset_union hau hbv)) (mem_iInter.mpr fun n
      ↦ (mem_iInter.mp hx n).1))
  by_cases hKu : (K n ∩ u).Nonempty
  · by_cases hKv : (K n ∩ v).Nonempty
    · obtain ⟨_, _, hyuv⟩ := hpre n u v hu hv hn hKu hKv
      exact (Set.disjoint_iff.mp huv hyuv).elim
    · exact Or.inl fun x hx ↦ (hab hx).resolve_right fun hb ↦ hKv ⟨x, mem_iInter.mp hx n, hbv hb⟩
  · exact Or.inr fun x hx ↦ (hab hx).resolve_left fun ha ↦ hKu ⟨x, mem_iInter.mp hx n, hau ha⟩
/-- `lorenzGlobalAttractor θ` is preconnected for `0 < σ` and `0 < β`. -/
theorem isPreconnected_lorenzGlobalAttractor {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) :
    IsPreconnected (lorenzGlobalAttractor θ) := by
  have hS := isContinuousSemigroup_lorenzSemigroup hσ hβ
  have hinv := isForwardInvariant_lorenzAbsorbingBall hσ hβ
  let B₀ := lorenzAbsorbingBall θ; let K (n : ℕ) : Set ℝ³ := lorenzSemigroup θ (n : ℝ) '' B₀
  have hK_comp (n : ℕ) : IsCompact (K n) := (isCompact_closedBall _ _).image (hS.continuous_map
    (Nat.cast_nonneg n))
  have hK_pre (n : ℕ) : IsPreconnected (K n) := (convex_closedBall _ _).isPreconnected.image _
    (hS.continuous_map (Nat.cast_nonneg n)).continuousOn
  have hstep {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) : lorenzSemigroup θ r '' B₀ ⊆ lorenzSemigroup θ
    s '' B₀ := by
    rw [show r = s + (r - s) by ring, hS.image_add hs (sub_nonneg.mpr hsr) B₀]
    exact image_mono (Dynamics.Semigroup.isForwardInvariant_iff_image_subset.mp hinv
      (sub_nonneg.mpr hsr))
  have hA_eq : lorenzGlobalAttractor θ = ⋂ n : ℕ, K n := by
    rw [lorenzGlobalAttractor, Dynamics.Semigroup.omegaLimit_atTop_eq_biInter_tailOrbit]
    refine Subset.antisymm (fun x hx ↦ mem_iInter.mpr fun n ↦ ?_) (fun x hx ↦ mem_iInter₂.mpr fun
      t ht ↦ ?_)
    · have hn := mem_iInter₂.mp hx (n : ℝ) (Nat.cast_nonneg n)
      rwa [Dynamics.Semigroup.tailOrbit_eq_image_of_isForwardInvariant hS hinv
        (Nat.cast_nonneg n), (hK_comp n).isClosed.closure_eq] at hn
    · rw [Dynamics.Semigroup.tailOrbit_eq_image_of_isForwardInvariant hS hinv ht]
      exact subset_closure (hstep ht (Nat.le_ceil t) (mem_iInter.mp hx ⌈t⌉₊))
  exact hA_eq ▸ isPreconnected_iInter_of_antitone_compact (fun m n hmn ↦ hstep (Nat.cast_nonneg
    m) (Nat.cast_le.mpr hmn)) hK_comp hK_pre
/-- `lorenzGlobalAttractor θ` is connected and nonempty for `0 < σ` and `0 < β`. -/
theorem isConnected_lorenzGlobalAttractor {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) : IsConnected
    (lorenzGlobalAttractor θ) := ⟨⟨0, zero_mem_lorenzGlobalAttractor hσ hβ⟩,
    isPreconnected_lorenzGlobalAttractor hσ hβ⟩
/-- Every point `a₀ ∈ lorenzGlobalAttractor θ` lifts to a complete trajectory on the attractor. -/
theorem exists_completeTrajectory_mem_lorenzGlobalAttractor {θ a₀ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 <
    θ 2) (ha₀ : a₀ ∈ lorenzGlobalAttractor θ) : ∃ X : ℝ → ℝ³, IsCompleteLorenzTrajectory θ X ∧ X
    0 = a₀ ∧ ∀ t : ℝ, X t ∈ lorenzGlobalAttractor θ := by
  let A := lorenzGlobalAttractor θ
  have hA := isCompactGlobalAttractor_lorenzGlobalAttractor hσ hβ
  have hstrict : lorenzSemigroup θ 1 '' A = A := Dynamics.Semigroup.isStrictlyInvariant_iff.mp
    hA.isStrictlyInvariant zero_le_one
  have hpre (y : A) : ∃ z : A, lorenzSemigroup θ 1 z.1 = y.1 := by
    obtain ⟨z, hzA, hzy⟩ := show y.1 ∈ lorenzSemigroup θ 1 '' A from hstrict.symm ▸ y.2
    exact ⟨⟨z, hzA⟩, hzy⟩
  let seq : ℕ → A := Nat.rec ⟨a₀, ha₀⟩ (fun _ prev ↦ (hpre prev).choose)
  have hseq_add (n d : ℕ) : lorenzSemigroup θ (d : ℝ) (seq (n + d)).1 = (seq n).1 := by
    induction d with
    | zero => simp [lorenzSemigroup_zero]
    | succ d ih =>
        rw [show ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 by push_cast; ring, lorenzSemigroup_add hσ hβ
          (Nat.cast_nonneg d) zero_le_one, show n + (d + 1) = (n + d) + 1 by omega, (hpre (seq (n
          + d))).choose_spec, ih]
  have hcompat (t : ℝ) (m n : ℕ) (hm : 0 ≤ t + (m : ℝ)) (hn : 0 ≤ t + (n : ℝ)) : lorenzSemigroup
    θ (t + (m : ℝ)) (seq m).1 = lorenzSemigroup θ (t + (n : ℝ)) (seq n).1 := by
    wlog hle : n ≤ m generalizing m n
    · exact (this n m hn hm (Nat.le_of_not_le hle)).symm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [show t + ((n + d : ℕ) : ℝ) = (t + (n : ℝ)) + (d : ℝ) by push_cast; ring,
      lorenzSemigroup_add hσ hβ hn (Nat.cast_nonneg d), hseq_add n d]
  let idx (t : ℝ) : ℕ := ⌈-t⌉₊ + 1; have hidx_pos (t : ℝ) : 0 < t + (idx t : ℝ) := by
    dsimp only [idx]; push_cast; linarith [Nat.le_ceil (-t)]
  let X (t : ℝ) : ℝ³ := lorenzSemigroup θ (t + (idx t : ℝ)) (seq (idx t)).1
  refine ⟨X, fun t₀ ↦ ?_, ?_, fun t ↦ ?_⟩
  · let N : ℕ := ⌈-t₀⌉₊ + 2
    have hN_lt : -(N : ℝ) < t₀ := by dsimp only [N]; push_cast; linarith [Nat.le_ceil (-t₀)]
    have ht₀N : 0 < t₀ + (N : ℝ) := by linarith
    have hev : X =ᶠ[𝓝 t₀] fun s ↦ lorenzSemigroup θ (s + (N : ℝ)) (seq N).1 := by
      filter_upwards [Ioi_mem_nhds hN_lt] with s (hs : -(N : ℝ) < s)
      exact hcompat s (idx s) N (hidx_pos s).le (by linarith)
    have hdN : HasDerivAt (fun s ↦ lorenzSemigroup θ (s + (N : ℝ)) (seq N).1) (lorenzField θ
      (lorenzSemigroup θ (t₀ + (N : ℝ)) (seq N).1)) t₀ := by
      simpa [Function.comp_def] using (hasDerivAt_lorenzSemigroup hσ hβ (seq N).1 ht₀N).scomp t₀
        ((hasDerivAt_id t₀).add_const (N : ℝ))
    rw [hev.eq_of_nhds]; exact hdN.congr_of_eventuallyEq hev
  · simpa [X, lorenzSemigroup_zero, seq] using hcompat 0 (idx 0) 0 (hidx_pos 0).le (by positivity)
  · exact hA.isStrictlyInvariant.isForwardInvariant.mem_of_mem (hidx_pos t).le (seq (idx t)).2
/-- For `0 < σ`, `0 < β`, `1 < ρ`, the attractor carries a non-equilibrium complete trajectory. -/
theorem exists_nonEquilibrium_completeTrajectory_mem_attractor {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 <
    θ 2) (hρ : 1 < θ 1) : ∃ X : ℝ → ℝ³, IsCompleteLorenzTrajectory θ X ∧ (∀ t : ℝ, X t ∈
    lorenzGlobalAttractor θ) ∧ ¬ IsLorenzEquilibrium θ (X 0) ∧ ¬ ∃ e, IsLorenzEquilibrium θ e ∧ ∀
    t : ℝ, X t = e := by
  let ePos := lorenzEquilPos θ; have hePos_mem :=
    mem_lorenzGlobalAttractor_of_isLorenzEquilibrium hσ hβ (isLorenzEquilibrium_pos hβ.le hρ.le)
  have hr_pos : 0 < ‖ePos‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h2 : ePos 2 = 0 := by rw [h0]; simp
    simp only [ePos, lorenzEquilPos_apply_two] at h2; linarith
  have heNeg_norm : ‖lorenzEquilNeg θ‖ = ‖ePos‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [norm_sq_eq_sum_coords, norm_sq_eq_sum_coords]; simp [ePos])
  obtain ⟨a₀, ha₀_mem, ha₀_norm⟩ := (isPreconnected_lorenzGlobalAttractor hσ
    hβ).intermediate_value (zero_mem_lorenzGlobalAttractor hσ hβ) hePos_mem
    continuous_norm.continuousOn ⟨by rw [norm_zero]; positivity, (half_lt_self hr_pos).le⟩
  dsimp only at ha₀_norm; have ha₀_not_eq : ¬ IsLorenzEquilibrium θ a₀ := by
    rw [isLorenzEquilibrium_iff_of_one_lt hσ.ne' hβ hρ]; rintro (rfl | rfl | rfl)
    · rw [norm_zero] at ha₀_norm; linarith
    · linarith
    · rw [heNeg_norm] at ha₀_norm; linarith
  obtain ⟨X, hX_traj, hX0, hX_mem⟩ := exists_completeTrajectory_mem_lorenzGlobalAttractor hσ hβ
    ha₀_mem
  have hX0_not : ¬ IsLorenzEquilibrium θ (X 0) := hX0.symm ▸ ha₀_not_eq
  exact ⟨X, hX_traj, hX_mem, hX0_not, fun ⟨e, he, hall⟩ ↦ hX0_not (hall 0 ▸ he)⟩

/-! ### 5. Nudged Lorenz System, Synchronization Constants, Degeneracy Sets & Cost Functionals -/
/-- The `x`-nudged Lorenz-63 vector field on `ℝ³`. -/
def nudgedLorenzField (θTilde : ℝ³) (μ : ℝ) (xObs : ℝ → ℝ) (t : ℝ) (u : ℝ³) : ℝ³ := vec3 (θTilde
    0 * (u 1 - u 0) + μ * (xObs t - u 0)) (u 0 * (θTilde 1 - u 2) - u 1) (u 0 * u 1 - θTilde 2 *
    u 2)
lemma nudgedLorenzField_def (θTilde : ℝ³) (μ : ℝ) (xObs : ℝ → ℝ) (t : ℝ) (u : ℝ³) :
    nudgedLorenzField θTilde μ xObs t u = vec3 (θTilde 0 * (u 1 - u 0) + μ * (xObs t - u 0)) (u 0
    * (θTilde 1 - u 2) - u 1) (u 0 * u 1 - θTilde 2 * u 2) := rfl
@[simp, grind =] lemma nudgedLorenzField_apply_zero (θTilde : ℝ³) (μ : ℝ) (xObs : ℝ → ℝ) (t : ℝ)
    (u : ℝ³) : nudgedLorenzField θTilde μ xObs t u 0 = θTilde 0 * (u 1 - u 0) + μ * (xObs t - u
    0) := rfl
@[simp, grind =] lemma nudgedLorenzField_apply_one (θTilde : ℝ³) (μ : ℝ) (xObs : ℝ → ℝ) (t : ℝ)
    (u : ℝ³) : nudgedLorenzField θTilde μ xObs t u 1 = u 0 * (θTilde 1 - u 2) - u 1 := rfl
@[simp, grind =] lemma nudgedLorenzField_apply_two (θTilde : ℝ³) (μ : ℝ) (xObs : ℝ → ℝ) (t : ℝ)
    (u : ℝ³) : nudgedLorenzField θTilde μ xObs t u 2 = u 0 * u 1 - θTilde 2 * u 2 := rfl
lemma nudgedLorenzField_eq_lorenzField_add (θTilde : ℝ³) (μ : ℝ) (xObs : ℝ → ℝ) (t : ℝ) (u : ℝ³) :
    nudgedLorenzField θTilde μ xObs t u = lorenzField θTilde u + vec3 (μ * (xObs t - u 0)) 0 0 :=
  ext_coords (by simp) (by simp) (by simp)
@[simp, grind =] lemma nudgedLorenzField_zero_mu (θTilde : ℝ³) (xObs : ℝ → ℝ) (t : ℝ) (u : ℝ³) :
    nudgedLorenzField θTilde 0 xObs t u = lorenzField θTilde u :=
  ext_coords (by simp) (by simp) (by simp)
/-- `X` is a trajectory of the `x`-nudged Lorenz-63 system on `I ⊆ ℝ`. -/
def IsNudgedLorenzTrajectory (θTilde : ℝ³) (μ : ℝ) (xObs : ℝ → ℝ) (I : Set ℝ) (X : ℝ → ℝ³) : Prop
    := ∀ t ∈ I, HasDerivWithinAt X (nudgedLorenzField θTilde μ xObs t (X t)) I t
@[simp, grind =] lemma isNudgedLorenzTrajectory_iff {θTilde : ℝ³} {μ : ℝ} {xObs : ℝ → ℝ} {I : Set
    ℝ} {X : ℝ → ℝ³} : IsNudgedLorenzTrajectory θTilde μ xObs I X ↔ ∀ t ∈ I, HasDerivWithinAt X
    (nudgedLorenzField θTilde μ xObs t (X t)) I t := Iff.rfl
/-- Nudging synchronization threshold `(|σ̃ + ρ̃| + K)² + K² / β̃ + 1/4 - σ̃`. -/
noncomputable def lorenzMuThreshold (K : ℝ) (θTilde : ℝ³) : ℝ := (|θTilde 0 + θTilde 1| + K) ^ 2
    + K ^ 2 / θTilde 2 + 1 / 4 - θTilde 0
lemma lorenzMuThreshold_def (K : ℝ) (θTilde : ℝ³) : lorenzMuThreshold K θTilde = (|θTilde 0 +
    θTilde 1| + K) ^ 2 + K ^ 2 / θTilde 2 + 1 / 4 - θTilde 0 := rfl
/-- Parameter-mismatch constant `C_K = K² max{4, 1, 1 / β̃}`. -/
noncomputable def lorenzMismatchConst (K βTilde : ℝ) : ℝ := K ^ 2 * max 4 (max 1 (1 / βTilde))
lemma lorenzMismatchConst_def (K βTilde : ℝ) : lorenzMismatchConst K βTilde = K ^ 2 * max 4 (max
    1 (1 / βTilde)) := rfl
lemma lorenzMismatchConst_nonneg (K βTilde : ℝ) : 0 ≤ lorenzMismatchConst K βTilde := mul_nonneg
    (sq_nonneg K) (le_trans (by norm_num : (0 : ℝ) ≤ 4) (le_max_left _ _))
/-- Synchronization rate `γ = min{σ̃ + μ - (|σ̃ + ρ̃| + K)² - K² / β̃ - 1/4, 1/2, β̃ / 2}`. -/
noncomputable def lorenzSyncRate (K : ℝ) (θTilde : ℝ³) (μ : ℝ) : ℝ := min (θTilde 0 + μ -
    (|θTilde 0 + θTilde 1| + K) ^ 2 - K ^ 2 / θTilde 2 - 1 / 4) (min (1 / 2) (θTilde 2 / 2))
lemma lorenzSyncRate_def (K : ℝ) (θTilde : ℝ³) (μ : ℝ) : lorenzSyncRate K θTilde μ = min (θTilde
    0 + μ - (|θTilde 0 + θTilde 1| + K) ^ 2 - K ^ 2 / θTilde 2 - 1 / 4) (min (1 / 2) (θTilde 2 /
    2)) := rfl
/-- Strict positivity of `lorenzSyncRate K θTilde μ` when `0 < β̃` and `μ` exceeds threshold. -/
theorem lorenzSyncRate_pos {K : ℝ} {θTilde : ℝ³} {μ : ℝ} (hβ : 0 < θTilde 2)
    (hμ : lorenzMuThreshold K θTilde < μ) : 0 < lorenzSyncRate K θTilde μ :=
  lt_min (by rw [lorenzMuThreshold_def] at hμ; linarith) (lt_min (by norm_num) (half_pos hβ))
/-- Full-state identifiability degeneracy locus `𝒮 = {(x, y, z) : y = x ∨ x = 0 ∨ z = 0}`. -/
def lorenzDegeneracySet : Set ℝ³ := {u | u 1 = u 0 ∨ u 0 = 0 ∨ u 2 = 0}
lemma lorenzDegeneracySet_def : lorenzDegeneracySet = {u | u 1 = u 0 ∨ u 0 = 0 ∨ u 2 = 0} := rfl
@[simp, grind =] lemma mem_lorenzDegeneracySet_iff {u : ℝ³} : u ∈ lorenzDegeneracySet ↔ u 1 = u 0
    ∨ u 0 = 0 ∨ u 2 = 0 := Iff.rfl
/-- `δ`-separated non-degeneracy locus `𝒮_δ = {u ∈ ℝ³ : δ ≤ d(u, 𝒮)}`. -/
def lorenzNonDegeneracySet (δ : ℝ) : Set ℝ³ := {u | δ ≤ Metric.infDist u lorenzDegeneracySet}
lemma lorenzNonDegeneracySet_def (δ : ℝ) : lorenzNonDegeneracySet δ = {u | δ ≤ Metric.infDist u
    lorenzDegeneracySet} := rfl
lemma infDist_lorenzDegeneracySet (u : ℝ³) : Metric.infDist u lorenzDegeneracySet = min (|u 1 - u
    0| / Real.sqrt 2) (min |u 0| |u 2|) := by
  have hne : lorenzDegeneracySet.Nonempty := ⟨0, by simp⟩
  have hup {v : ℝ³} (hv : v ∈ lorenzDegeneracySet) {d : ℝ} (hd : 0 ≤ d) (h2 : dist u v ^ 2 ≤ d ^
    2) : Metric.infDist u lorenzDegeneracySet ≤ d := (Metric.infDist_le_dist_of_mem hv).trans
    (le_of_sq_le_sq h2 hd)
  refine le_antisymm (le_min ?_ (le_min ?_ ?_)) ((Metric.le_infDist hne).mpr fun v hv ↦ ?_)
  · exact hup (v := vec3 ((u 0 + u 1) / 2) ((u 0 + u 1) / 2) (u 2)) (Or.inl rfl) (by positivity)
      (by rw [dist_sq_eq_sum_coords, div_pow, sq_abs, Real.sq_sqrt zero_le_two]; simp; linarith)
  · exact hup (v := vec3 0 (u 1) (u 2)) (Or.inr (Or.inl rfl)) (abs_nonneg _)
      (by rw [dist_sq_eq_sum_coords, sq_abs]; simp)
  · exact hup (v := vec3 (u 0) (u 1) 0) (Or.inr (Or.inr rfl)) (abs_nonneg _)
      (by rw [dist_sq_eq_sum_coords, sq_abs]; simp)
  · rcases hv with hv10 | hv0 | hv2
    · refine (min_le_left _ _).trans (le_of_sq_le_sq ?_ dist_nonneg)
      rw [dist_sq_eq_sum_coords, hv10, div_pow, sq_abs, Real.sq_sqrt zero_le_two]
      linarith [show 0 ≤ 2 * (v 0 - (u 0 + u 1) / 2) ^ 2 + (u 2 - v 2) ^ 2 by positivity]
    · refine ((min_le_right _ _).trans (min_le_left _ _)).trans (le_of_sq_le_sq ?_ dist_nonneg)
      rw [dist_sq_eq_sum_coords, hv0, sub_zero, sq_abs]
      nlinarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]
    · refine ((min_le_right _ _).trans (min_le_right _ _)).trans (le_of_sq_le_sq ?_ dist_nonneg)
      rw [dist_sq_eq_sum_coords, hv2, sub_zero, sq_abs]
      nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
/-- Coordinate characterization of membership in `lorenzNonDegeneracySet δ`. -/
@[simp, grind =] theorem mem_lorenzNonDegeneracySet_iff {δ : ℝ} {u : ℝ³} : u ∈
    lorenzNonDegeneracySet δ ↔ δ ≤ |u 1 - u 0| / Real.sqrt 2 ∧ δ ≤ |u 0| ∧ δ ≤ |u 2| := by
  simp [lorenzNonDegeneracySet_def, infDist_lorenzDegeneracySet, le_min_iff]
lemma abs_coords_ge_of_mem_lorenzNonDegeneracySet {δ : ℝ} {u : ℝ³} (hu : u ∈
    lorenzNonDegeneracySet δ) : δ ≤ |u 1 - u 0| ∧ δ ≤ |u 0| ∧ δ ≤ |u 2| := by
  obtain ⟨h10, h0, h2⟩ := mem_lorenzNonDegeneracySet_iff.mp hu
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
  exact ⟨h10.trans (div_le_self (abs_nonneg _) hsqrt2), h0, h2⟩
/-- Continuous linear observation operator `H(x, y, z) = x` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def lorenzObsX : ℝ³ →L[ℝ] ℝ := EuclideanSpace.proj 0
lemma lorenzObsX_def : lorenzObsX = EuclideanSpace.proj (𝕜 := ℝ) 0 := rfl
@[simp, grind =] lemma lorenzObsX_apply (u : ℝ³) : lorenzObsX u = u 0 := rfl
/-- Delayed observation-mismatch cost `(1 / T) ∫_{τ}^{τ + T} (x̃(t) - x_obs(t))² dt`. -/
noncomputable def lorenzDelayedCost (xObs xTilde : ℝ → ℝ) (τ T : ℝ) : ℝ := (1 / T) * ∫ t in τ..(τ
    + T), (xTilde t - xObs t) ^ 2
lemma lorenzDelayedCost_def (xObs xTilde : ℝ → ℝ) (τ T : ℝ) : lorenzDelayedCost xObs xTilde τ T =
    (1 / T) * ∫ t in τ..(τ + T), (xTilde t - xObs t) ^ 2 := rfl
lemma lorenzDelayedCost_nonneg (xObs xTilde : ℝ → ℝ) (τ : ℝ) {T : ℝ} (hT : 0 ≤ T) : 0 ≤
    lorenzDelayedCost xObs xTilde τ T := mul_nonneg (one_div_nonneg.mpr hT)
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
/-- Post-transient cost functional `limsup_{τ → ∞} C(τ, T)`. -/
noncomputable def lorenzPostTransientCost (xObs xTilde : ℝ → ℝ) (T : ℝ) : ℝ := Filter.limsup (fun
    τ ↦ lorenzDelayedCost xObs xTilde τ T) atTop
lemma lorenzPostTransientCost_def (xObs xTilde : ℝ → ℝ) (T : ℝ) : lorenzPostTransientCost xObs
    xTilde T = Filter.limsup (fun τ ↦ lorenzDelayedCost xObs xTilde τ T) atTop := rfl
end Papers.arxiv_2606_29291

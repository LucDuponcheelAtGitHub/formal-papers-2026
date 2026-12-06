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

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.ODE.Gronwall
import Papers.arxiv_2606_29291.Synchronization

/-!
# Absorbing Bounds, Global Forward Nudged Flow, and Entire-Line Determining Map

`μ`-independent absorbing bounds, global forward existence and uniqueness, uniform `L^∞` Lipschitz
stability, and the entire-line bounded determining-map trajectory `Φ_{θ̃,μ}(xObs)` for the
`x`-nudged Lorenz-63 system of `arXiv:2606.29291v1` (Muhammad Jalil Ahmad, Animikh Biswas, and
Kathleen Hoffman) under standard Lean axioms.

## Main declarations

- `nudgedYZBound`, `nudgedTrappingSet`, `mem_nudgedTrappingSet_iff`, `nudgedAbsorbingRadius`,
  `nudgedAbsorbingRadius_pos`, `le_nudgedAbsorbingRadius`, `nudgedTrappingSet_subset_closedBall`,
  `mem_nudgedTrappingSet_of_mem`, `mem_closedBall_nudgedAbsorbingRadius_of_mem_trapping`,
  `exists_time_closedBall_nudgedAbsorbingRadius_add_one`: `μ`-independent absorbing bounds for the
  `x`-nudged Lorenz-63 system.
- `eqOn_Icc_of_isNudgedLorenzTrajectory`, `eqOn_Ici_of_isNudgedLorenzTrajectory`,
  `nudgedLorenzGlobalSol`, `nudgedLorenzGlobalSol_def`, `nudgedLorenzGlobalSol_init`,
  `isNudgedLorenzTrajectory_nudgedLorenzGlobalSol`, `hasDerivAt_nudgedLorenzGlobalSol`,
  `eq_nudgedLorenzGlobalSol_of_isNudged`: global forward existence and uniqueness on `[t₀, ∞)`.
- `norm_sub_nudged_le_exp_add_sup`, `norm_sub_nudged_le_sup_of_eq_init`,
  `norm_sub_nudged_le_sup_of_bounded_entire`: Theorem 1(iii) uniform `L^∞` Lipschitz stability
  estimates.
- `nudgedDeterminingTrajectory`, `nudgedDeterminingTrajectory_def`,
  `norm_nudgedDeterminingTrajectory_le`, `hasDerivAt_nudgedDeterminingTrajectory`,
  `eq_nudgedDeterminingTrajectory_of_bounded`,
  `nudgedDeterminingTrajectory_eq_of_isCompleteLorenzTrajectory`: construction, `C¹` ODE
  satisfaction, uniqueness, and exact state recovery for the entire-line determining map.

## Source correspondence

- `arXiv:2606.29291v1`, `main.tex` Section 4.1 (`\label{thm2}` (iii), `μ`-independent absorbing
  bounds, and entire-line determining map `Φ_{θ̃,μ}`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2606_29291

open Bornology Filter Metric Set Topology
open scoped ContDiff NNReal RealInnerProductSpace
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. `μ`-Independent Absorbing Bounds & Global Forward Nudged Flow -/

private lemma coord_abs_le_norm (u : ℝ³) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i

private lemma mul_abs_le_young (c a b M r : ℝ) (hr : 0 < r) (hc : |c| ≤ M) :
    c * a * b ≤ M ^ 2 / (2 * r) * a ^ 2 + r / 2 * b ^ 2 := by
  have h1 : c * a * b ≤ M * |a| * |b| :=
    (le_abs_self _).trans <| by rw [abs_mul, abs_mul]; gcongr
  refine h1.trans ?_
  rw [← sq_abs a, ← sq_abs b, ← sub_nonneg, show M ^ 2 / (2 * r) * |a| ^ 2 + r / 2 * |b| ^ 2 -
      M * |a| * |b| = (M * |a| - r * |b|) ^ 2 / (2 * r) by field_simp [hr.ne']; ring]
  exact div_nonneg (sq_nonneg _) (by positivity)

private lemma mul_abs_le_sq_half (c a b M : ℝ) (hc : |c| ≤ M) :
    c * a * b ≤ M ^ 2 * a ^ 2 + 1 / 4 * b ^ 2 := by
  have h := mul_abs_le_young c a b M (1 / 2) (by norm_num) hc
  rwa [show (2 : ℝ) * (1 / 2) = 1 by ring, div_one, show (1 / 2 : ℝ) / 2 = 1 / 4 by ring] at h

private lemma lorenzSyncRate_le (K : ℝ) (θTilde : ℝ³) (μ : ℝ) :
    lorenzSyncRate K θTilde μ ≤
        θTilde 0 + μ - (|θTilde 0 + θTilde 1| + K) ^ 2 - K ^ 2 / θTilde 2 - 1 / 4 ∧
      lorenzSyncRate K θTilde μ ≤ 1 / 2 ∧ lorenzSyncRate K θTilde μ ≤ θTilde 2 / 2 := by
  rw [lorenzSyncRate_def]
  exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

private lemma norm_sq_sub_le_affine_exp {F₁ F₂ : ℝ → ℝ³ → ℝ³} {X₁ X₂ : ℝ → ℝ³}
    {t₀ t rate c : ℝ} (hrate : 0 < rate)
    (hX₁ : ∀ s ∈ Ici t₀, HasDerivWithinAt X₁ (F₁ s (X₁ s)) (Ici t₀) s)
    (hX₂ : ∀ s ∈ Ici t₀, HasDerivWithinAt X₂ (F₂ s (X₂ s)) (Ici t₀) s)
    (hineq : ∀ s ∈ Ici t₀,
      2 * ⟪X₁ s - X₂ s, F₁ s (X₁ s) - F₂ s (X₂ s)⟫ ≤ -rate * ‖X₁ s - X₂ s‖ ^ 2 + c)
    (ht : t₀ ≤ t) :
    ‖X₁ t - X₂ t‖ ^ 2 ≤ ‖X₁ t₀ - X₂ t₀‖ ^ 2 * Real.exp (-rate * (t - t₀)) +
      (c / rate) * (1 - Real.exp (-rate * (t - t₀))) :=
  ODE.le_affine_exp_of_hasDerivWithinAt_le hrate
    ((ContinuousOn.sub (fun s hs ↦ (hX₁ s hs).continuousWithinAt)
      (fun s hs ↦ (hX₂ s hs).continuousWithinAt)).norm.pow 2)
    (fun s hs ↦ ODE.hasDerivWithinAt_norm_sq
      (((hX₁ s hs).sub (hX₂ s hs)).mono (Ici_subset_Ici.mpr hs))) hineq ht

/-- Uniform `μ`-independent bound on `(ỹ)² + (z̃ - ρ̃)²` for the `(ỹ, z̃)` subsystem of the
`x`-nudged Lorenz-63 system. -/
noncomputable def nudgedYZBound (θTilde : ℝ³) : ℝ :=
  θTilde 2 * (θTilde 1) ^ 2 / (2 * min 1 (θTilde 2 / 2))
lemma nudgedYZBound_def (θTilde : ℝ³) :
    nudgedYZBound θTilde = θTilde 2 * (θTilde 1) ^ 2 / (2 * min 1 (θTilde 2 / 2)) := by rfl

/-- Nonnegativity of `nudgedYZBound θTilde` when `0 < θTilde 2`. -/
lemma nudgedYZBound_nonneg {θTilde : ℝ³} (hβ : 0 < θTilde 2) : 0 ≤ nudgedYZBound θTilde := by
  have hm : 0 < min 1 (θTilde 2 / 2) := lt_min zero_lt_one (half_pos hβ)
  rw [nudgedYZBound_def]; positivity

/-- `μ`-independent forward-invariant coordinate box trapping all `x`-nudged trajectories driven
by observations satisfying `|xObs| ≤ K`. -/
noncomputable def nudgedTrappingSet (K : ℝ) (θTilde : ℝ³) : Set ℝ³ :=
  {u : ℝ³ | (u 1) ^ 2 + (u 2 - θTilde 1) ^ 2 ≤ nudgedYZBound θTilde + 1 ∧
    (u 0) ^ 2 ≤ max (nudgedYZBound θTilde + 1) (K ^ 2)}
lemma nudgedTrappingSet_def (K : ℝ) (θTilde : ℝ³) :
    nudgedTrappingSet K θTilde =
      {u : ℝ³ | (u 1) ^ 2 + (u 2 - θTilde 1) ^ 2 ≤ nudgedYZBound θTilde + 1 ∧
        (u 0) ^ 2 ≤ max (nudgedYZBound θTilde + 1) (K ^ 2)} := by rfl
@[simp, grind =] lemma mem_nudgedTrappingSet_iff {K : ℝ} {θTilde u : ℝ³} :
    u ∈ nudgedTrappingSet K θTilde ↔
      (u 1) ^ 2 + (u 2 - θTilde 1) ^ 2 ≤ nudgedYZBound θTilde + 1 ∧
        (u 0) ^ 2 ≤ max (nudgedYZBound θTilde + 1) (K ^ 2) := by rfl

/-- The origin belongs to `nudgedTrappingSet K θTilde` whenever `0 < θTilde 2`. -/
lemma zero_mem_nudgedTrappingSet (K : ℝ) {θTilde : ℝ³} (hβ : 0 < θTilde 2) :
    (0 : ℝ³) ∈ nudgedTrappingSet K θTilde := by
  have hm : 0 < min 1 (θTilde 2 / 2) := lt_min zero_lt_one (half_pos hβ)
  have hB : (θTilde 1) ^ 2 ≤ nudgedYZBound θTilde := by
    rw [nudgedYZBound_def, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (θTilde 1), min_le_right (1 : ℝ) (θTilde 2 / 2)]
  rw [mem_nudgedTrappingSet_iff]
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
    even_two, Even.neg_pow, zero_add]
  exact ⟨by linarith, le_max_of_le_left (by linarith [sq_nonneg (θTilde 1)])⟩

/-- Explicit `μ`-independent absorbing radius for `x`-nudged trajectories driven by `|xObs| ≤ K`,
enclosing `nudgedTrappingSet K θ̃` inside `closedBall 0 (nudgedAbsorbingRadius K θ̃)`. -/
noncomputable def nudgedAbsorbingRadius (K : ℝ) (θTilde : ℝ³) : ℝ :=
  Real.sqrt (max (nudgedYZBound θTilde + 1) (K ^ 2) +
    (Real.sqrt (nudgedYZBound θTilde + 1) + |θTilde 1|) ^ 2)
lemma nudgedAbsorbingRadius_def (K : ℝ) (θTilde : ℝ³) :
    nudgedAbsorbingRadius K θTilde =
      Real.sqrt (max (nudgedYZBound θTilde + 1) (K ^ 2) +
        (Real.sqrt (nudgedYZBound θTilde + 1) + |θTilde 1|) ^ 2) := by rfl

/-- Strict positivity of `nudgedAbsorbingRadius K θTilde` when `0 < θTilde 2`. -/
lemma nudgedAbsorbingRadius_pos {K : ℝ} {θTilde : ℝ³} (hβ : 0 < θTilde 2) :
    0 < nudgedAbsorbingRadius K θTilde := by
  rw [nudgedAbsorbingRadius_def, Real.sqrt_pos]
  linarith [nudgedYZBound_nonneg hβ, le_max_left (nudgedYZBound θTilde + 1) (K ^ 2),
    sq_nonneg (Real.sqrt (nudgedYZBound θTilde + 1) + |θTilde 1|)]

/-- `nudgedAbsorbingRadius K θTilde` dominates `K` whenever `0 ≤ K` and `0 < θTilde 2`. -/
lemma le_nudgedAbsorbingRadius {K : ℝ} (hK : 0 ≤ K) {θTilde : ℝ³} (hβ : 0 < θTilde 2) :
    K ≤ nudgedAbsorbingRadius K θTilde := by
  have hB := nudgedYZBound_nonneg hβ
  rw [nudgedAbsorbingRadius_def, Real.le_sqrt hK (by positivity)]
  linarith [le_max_right (nudgedYZBound θTilde + 1) (K ^ 2),
    sq_nonneg (Real.sqrt (nudgedYZBound θTilde + 1) + |θTilde 1|)]

private lemma coord_sq_add_coord_sq_le_of_shifted {y z ρ B : ℝ} (hB : 0 ≤ B)
    (hyz : y ^ 2 + (z - ρ) ^ 2 ≤ B) : y ^ 2 + z ^ 2 ≤ (Real.sqrt B + |ρ|) ^ 2 := by
  have hdiff : |z - ρ| ≤ Real.sqrt B := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
  have hz2 : z ^ 2 ≤ (|z - ρ| + |ρ|) ^ 2 := by
    rw [← sq_abs z]; exact sq_le_sq' (by linarith [abs_nonneg z, abs_sub_abs_le_abs_sub z ρ])
      (by linarith [abs_sub_abs_le_abs_sub z ρ])
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff zero_le_two)
    (abs_nonneg ρ), Real.sq_sqrt hB, sq_abs (z - ρ), sq_abs ρ]

/-- `nudgedTrappingSet K θTilde` is contained in `closedBall 0 (nudgedAbsorbingRadius K θTilde)`. -/
lemma nudgedTrappingSet_subset_closedBall {K : ℝ} {θTilde : ℝ³} (hβ : 0 < θTilde 2) :
    nudgedTrappingSet K θTilde ⊆ closedBall 0 (nudgedAbsorbingRadius K θTilde) := by
  intro u hu; obtain ⟨hyz, hx0⟩ := mem_nudgedTrappingSet_iff.mp hu
  have hB := nudgedYZBound_nonneg hβ
  have h12 := coord_sq_add_coord_sq_le_of_shifted (by linarith : 0 ≤ nudgedYZBound θTilde + 1) hyz
  rw [mem_closedBall_zero_iff, nudgedAbsorbingRadius_def, ← Real.sqrt_sq (norm_nonneg u)]
  exact Real.sqrt_le_sqrt (by rw [norm_sq_eq_sum_coords]; linarith)

private lemma nudgedYZ_bound_Ico {θTilde : ℝ³} {μ : ℝ} {xObs : ℝ → ℝ} {a b : ℝ} {X : ℝ → ℝ³}
    (hβ : 0 < θTilde 2) (hXc : ContinuousOn X (Ico a b))
    (hX : ∀ t ∈ Ico a b, HasDerivWithinAt X (nudgedLorenzField θTilde μ xObs t (X t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Ico a b) :
    (X t 1) ^ 2 + (X t 2 - θTilde 1) ^ 2 ≤
      ((X a 1) ^ 2 + (X a 2 - θTilde 1) ^ 2) * Real.exp (-(2 * min 1 (θTilde 2 / 2)) * (t - a)) +
        nudgedYZBound θTilde * (1 - Real.exp (-(2 * min 1 (θTilde 2 / 2)) * (t - a))) := by
  set m := min 1 (θTilde 2 / 2)
  have hm : 0 < m := lt_min zero_lt_one (half_pos hβ)
  let U : ℝ → ℝ := fun s ↦ (X s 1) ^ 2 + (X s 2 - θTilde 1) ^ 2
  let U' : ℝ → ℝ := fun s ↦ 2 * (X s 1 * nudgedLorenzField θTilde μ xObs s (X s) 1 +
    (X s 2 - θTilde 1) * nudgedLorenzField θTilde μ xObs s (X s) 2)
  have hUc : ContinuousOn U (Ico a b) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hXc |>.pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_continuousOn hXc |>.sub
        continuousOn_const).pow 2)
  have hUd : ∀ s ∈ Ico a b, HasDerivWithinAt U (U' s) (Ici s) s := fun s hs ↦ by
    obtain ⟨_, hd1, hd2⟩ := hasDerivWithinAt_iff_coords.mp (hX s hs)
    exact ((hd1.pow 2).add ((hd2.sub_const _).pow 2)).congr_deriv (by dsimp only [U']; ring)
  have hUle : ∀ s ∈ Ico a b, U' s ≤ -(2 * m) * U s + θTilde 2 * (θTilde 1) ^ 2 := fun s _ ↦ by
    have hm1 := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (θTilde 2 / 2)) (sq_nonneg (X s 1))
    have hm2 := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (θTilde 2 / 2))
      (sq_nonneg (X s 2 - θTilde 1))
    have hid : U' s = -2 * (X s 1) ^ 2 - θTilde 2 * (X s 2 - θTilde 1) ^ 2 -
        θTilde 2 * (X s 2) ^ 2 + θTilde 2 * (θTilde 1) ^ 2 := by
      dsimp only [U']; simp only [nudgedLorenzField_apply_one, nudgedLorenzField_apply_two]; ring
    dsimp only [U]; rw [hid]; nlinarith [sq_nonneg (X s 2), hβ]
  simpa only [U, nudgedYZBound_def] using
    ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico (by positivity : 0 < 2 * m) hUc hUd hUle ht

private lemma nudgedX_sq_bound_Ico {θTilde : ℝ³} {μ K M_y : ℝ} {xObs : ℝ → ℝ} {a b : ℝ}
    {X : ℝ → ℝ³} (hσ : 0 < θTilde 0) (hμ : 0 ≤ μ)
    (hObs : ∀ t ∈ Ico a b, |xObs t| ≤ K) (hy : ∀ t ∈ Ico a b, |X t 1| ≤ M_y)
    (hXc : ContinuousOn X (Ico a b))
    (hX : ∀ t ∈ Ico a b, HasDerivWithinAt X (nudgedLorenzField θTilde μ xObs t (X t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Ico a b) :
    (X t 0) ^ 2 ≤ (X a 0) ^ 2 * Real.exp (-(θTilde 0 + μ) * (t - a)) +
      ((θTilde 0 * M_y + μ * K) ^ 2 / (θTilde 0 + μ) ^ 2) *
        (1 - Real.exp (-(θTilde 0 + μ) * (t - a))) := by
  have hrate : 0 < θTilde 0 + μ := by linarith
  let W : ℝ → ℝ := fun s ↦ (X s 0) ^ 2
  let W' : ℝ → ℝ := fun s ↦ 2 * X s 0 * nudgedLorenzField θTilde μ xObs s (X s) 0
  have hWc : ContinuousOn W (Ico a b) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hXc).pow 2
  have hWd : ∀ s ∈ Ico a b, HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦ by
    obtain ⟨hd0, _, _⟩ := hasDerivWithinAt_iff_coords.mp (hX s hs)
    exact (hd0.pow 2).congr_deriv (by dsimp only [W']; ring)
  let c : ℝ := (θTilde 0 * M_y + μ * K) ^ 2 / (θTilde 0 + μ)
  have hWle : ∀ s ∈ Ico a b, W' s ≤ -(θTilde 0 + μ) * W s + c := fun s hs ↦ by
    have h0 : W' s = -2 * (θTilde 0 + μ) * (X s 0) ^ 2 +
        2 * (θTilde 0 * X s 1 + μ * xObs s) * 1 * X s 0 := by
      dsimp only [W']; rw [nudgedLorenzField_apply_zero]; ring
    have hlin : |2 * (θTilde 0 * X s 1 + μ * xObs s)| ≤ 2 * (θTilde 0 * M_y + μ * K) := by
      rw [abs_mul, abs_of_pos two_pos]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) zero_le_two
      rw [abs_mul, abs_mul, abs_of_pos hσ, abs_of_nonneg hμ]; gcongr; exacts [hy s hs, hObs s hs]
    have hquad := mul_abs_le_young (2 * (θTilde 0 * X s 1 + μ * xObs s)) 1 (X s 0)
      (2 * (θTilde 0 * M_y + μ * K)) (2 * (θTilde 0 + μ)) (by positivity) hlin
    rw [show (2 * (θTilde 0 * M_y + μ * K)) ^ 2 / (2 * (2 * (θTilde 0 + μ))) * 1 ^ 2 = c by
      dsimp only [c]; field_simp [hrate.ne'],
      show 2 * (θTilde 0 + μ) / 2 = θTilde 0 + μ by ring] at hquad
    dsimp only [W]; linarith
  have hgr := ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico hrate hWc hWd hWle ht
  rwa [← show c / (θTilde 0 + μ) = (θTilde 0 * M_y + μ * K) ^ 2 / (θTilde 0 + μ) ^ 2 by
    dsimp only [c]; rw [div_div, ← sq]]

private lemma nudged_weighted_ratio_le {σ μ K M : ℝ} (hσ : 0 < σ) (hμ : 0 ≤ μ) (hK : 0 ≤ K)
    (hM : 0 ≤ M) : (σ * M + μ * K) ^ 2 / (σ + μ) ^ 2 ≤ max (M ^ 2) (K ^ 2) := by
  rw [div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < σ + μ))]
  have hsq : (σ * M + μ * K) ^ 2 ≤ ((σ + μ) * max M K) ^ 2 :=
    sq_le_sq' (by nlinarith [le_max_left M K]) (by nlinarith [le_max_left M K, le_max_right M K])
  have hmax_sq : (max M K) ^ 2 ≤ max (M ^ 2) (K ^ 2) := by
    rcases le_total M K with hMK | hKM
    · rw [max_eq_right hMK]; exact le_max_right _ _
    · rw [max_eq_left hKM]; exact le_max_left _ _
  rw [mul_pow] at hsq
  exact hsq.trans ((mul_le_mul_of_nonneg_left hmax_sq (sq_nonneg _)).trans_eq (mul_comm _ _))

private lemma nudged_apriori_Ico {K μ a b : ℝ} {θTilde : ℝ³} {xObs : ℝ → ℝ} {X : ℝ → ℝ³}
    (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ : 0 ≤ μ) (hK : 0 ≤ K)
    (hObs : ∀ t ∈ Ico a b, |xObs t| ≤ K) (hXc : ContinuousOn X (Ico a b))
    (hX : ∀ t ∈ Ico a b, HasDerivWithinAt X (nudgedLorenzField θTilde μ xObs t (X t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Ico a b) :
    (X t 1) ^ 2 + (X t 2 - θTilde 1) ^ 2 ≤
        max ((X a 1) ^ 2 + (X a 2 - θTilde 1) ^ 2) (nudgedYZBound θTilde) ∧
      (X t 0) ^ 2 ≤
        max ((X a 0) ^ 2) (max (max ((X a 1) ^ 2 + (X a 2 - θTilde 1) ^ 2) (nudgedYZBound θTilde))
          (K ^ 2)) := by
  set Ua := (X a 1) ^ 2 + (X a 2 - θTilde 1) ^ 2
  set R_yz := max Ua (nudgedYZBound θTilde)
  have hR_yz : 0 ≤ R_yz := (nudgedYZBound_nonneg hβ).trans (le_max_right _ _)
  have hYZ : ∀ s ∈ Ico a b, (X s 1) ^ 2 + (X s 2 - θTilde 1) ^ 2 ≤ R_yz := fun s hs ↦ by
    have hm : 0 < min 1 (θTilde 2 / 2) := lt_min zero_lt_one (half_pos hβ)
    have hexp_le := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity : 0 ≤ 2 * min 1 (θTilde 2 / 2))) (sub_nonneg.mpr hs.1))
    nlinarith [nudgedYZ_bound_Ico hβ hXc hX hs,
      Real.exp_pos (-(2 * min 1 (θTilde 2 / 2)) * (s - a)),
      le_max_left Ua (nudgedYZBound θTilde), le_max_right Ua (nudgedYZBound θTilde)]
  let M_y := Real.sqrt R_yz
  have hy_bd : ∀ s ∈ Ico a b, |X s 1| ≤ M_y := fun s hs ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [hYZ s hs, sq_nonneg (X s 2 - θTilde 1)])
  have hrat : (θTilde 0 * M_y + μ * K) ^ 2 / (θTilde 0 + μ) ^ 2 ≤ max R_yz (K ^ 2) := by
    have h := nudged_weighted_ratio_le hσ hμ hK (Real.sqrt_nonneg R_yz)
    rwa [Real.sq_sqrt hR_yz] at h
  have hrate : 0 < θTilde 0 + μ := by linarith
  have hexp_le := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) (sub_nonneg.mpr ht.1))
  have hx0 := nudgedX_sq_bound_Ico hσ hμ hObs hy_bd hXc hX ht
  have hxa : (X a 0) ^ 2 ≤ max ((X a 0) ^ 2) (max R_yz (K ^ 2)) := le_max_left _ _
  have hrat2 := hrat.trans (le_max_right ((X a 0) ^ 2) (max R_yz (K ^ 2)))
  exact ⟨hYZ t ht, by nlinarith [Real.exp_pos (-(θTilde 0 + μ) * (t - a))]⟩

/-- Forward invariance of `nudgedTrappingSet K θ̃`, yielding the `μ`-independent containment inside
`closedBall 0 (nudgedAbsorbingRadius K θ̃)`. -/
theorem mem_nudgedTrappingSet_of_mem {K μ t₀ : ℝ} {θTilde : ℝ³} {xObs : ℝ → ℝ} {X : ℝ → ℝ³}
    (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ : 0 ≤ μ) (hObs : ∀ t ∈ Ici t₀, |xObs t| ≤ K)
    (hX : IsNudgedLorenzTrajectory θTilde μ xObs (Ici t₀) X)
    (hX₀ : X t₀ ∈ nudgedTrappingSet K θTilde) {t : ℝ} (ht : t₀ ≤ t) :
    X t ∈ nudgedTrappingSet K θTilde := by
  have hK : 0 ≤ K := (abs_nonneg (xObs t₀)).trans (hObs t₀ le_rfl)
  obtain ⟨h0_yz, h0_x⟩ := mem_nudgedTrappingSet_iff.mp hX₀
  obtain ⟨h1, h2⟩ := nudged_apriori_Ico hσ hβ hμ hK (fun s hs ↦ hObs s hs.1)
    (fun s hs ↦ ((hX s hs.1).mono Ico_subset_Ici_self).continuousWithinAt)
    (fun s hs ↦ (hX s hs.1).mono (Ici_subset_Ici.mpr hs.1)) ⟨ht, lt_add_one t⟩
  have h_yz : max ((X t₀ 1) ^ 2 + (X t₀ 2 - θTilde 1) ^ 2) (nudgedYZBound θTilde) ≤
      nudgedYZBound θTilde + 1 := max_le h0_yz (by linarith)
  exact mem_nudgedTrappingSet_iff.mpr ⟨h1.trans h_yz,
    h2.trans (max_le h0_x (max_le (h_yz.trans (le_max_left _ _)) (le_max_right _ _)))⟩

/-- Any `x`-nudged trajectory initialized in `nudgedTrappingSet K θ̃` stays in
`closedBall 0 (nudgedAbsorbingRadius K θ̃)` for all `t ≥ t₀` (independent of `μ ≥ 0`). -/
theorem mem_closedBall_nudgedAbsorbingRadius_of_mem_trapping {K μ t₀ : ℝ} {θTilde : ℝ³}
    {xObs : ℝ → ℝ} {X : ℝ → ℝ³} (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ : 0 ≤ μ)
    (hObs : ∀ t ∈ Ici t₀, |xObs t| ≤ K)
    (hX : IsNudgedLorenzTrajectory θTilde μ xObs (Ici t₀) X)
    (hX₀ : X t₀ ∈ nudgedTrappingSet K θTilde) {t : ℝ} (ht : t₀ ≤ t) :
    X t ∈ closedBall 0 (nudgedAbsorbingRadius K θTilde) :=
  nudgedTrappingSet_subset_closedBall hβ (mem_nudgedTrappingSet_of_mem hσ hβ hμ hObs hX hX₀ ht)

/-- Finite-time `μ`-independent absorption into `closedBall 0 (nudgedAbsorbingRadius K θ̃ + 1)` from
arbitrary initial conditions `x̃₀` when `|xObs t| ≤ K` on `[t₀, ∞)`. -/
theorem exists_time_closedBall_nudgedAbsorbingRadius_add_one {K μ t₀ : ℝ} {θTilde : ℝ³}
    {xObs : ℝ → ℝ} {X : ℝ → ℝ³} (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ : 0 ≤ μ)
    (hObs : ∀ t ∈ Ici t₀, |xObs t| ≤ K)
    (hX : IsNudgedLorenzTrajectory θTilde μ xObs (Ici t₀) X) :
    ∃ T ≥ t₀, ∀ t ≥ T, X t ∈ closedBall 0 (nudgedAbsorbingRadius K θTilde + 1) := by
  have hK : 0 ≤ K := (abs_nonneg (xObs t₀)).trans (hObs t₀ le_rfl)
  set B := nudgedYZBound θTilde; have hB : 0 ≤ B := nudgedYZBound_nonneg hβ
  set m := min 1 (θTilde 2 / 2); have hm : 0 < m := lt_min zero_lt_one (half_pos hβ)
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.mp ((tendsto_order.mp
    (Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero
      (by positivity : 0 < 2 * m) ((X t₀ 1) ^ 2 + (X t₀ 2 - θTilde 1) ^ 2))).2 1 zero_lt_one)
  let T₁ := t₀ + max S₁ 0
  have hT₁ : t₀ ≤ T₁ := by dsimp only [T₁]; linarith [le_max_right S₁ 0]
  have hyz_after : ∀ s ≥ T₁, (X s 1) ^ 2 + (X s 2 - θTilde 1) ^ 2 ≤ B + 1 := fun s hs ↦ by
    have hbd := nudgedYZ_bound_Ico hβ
      (fun r hr ↦ ((hX r hr.1).mono Ico_subset_Ici_self).continuousWithinAt)
      (fun r hr ↦ (hX r hr.1).mono (Ici_subset_Ici.mpr hr.1)) ⟨hT₁.trans hs, lt_add_one s⟩
    have hexp1 : ((X t₀ 1) ^ 2 + (X t₀ 2 - θTilde 1) ^ 2) * Real.exp (-(2 * m) * (s - t₀)) < 1 :=
      hS₁ (s - t₀) (by dsimp only [T₁] at hs; linarith [le_max_left S₁ 0])
    have hexp_le := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity : 0 ≤ 2 * m)) (sub_nonneg.mpr (hT₁.trans hs)))
    nlinarith [Real.exp_pos (-(2 * m) * (s - t₀))]
  have hrate : 0 < θTilde 0 + μ := by linarith
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.mp ((tendsto_order.mp
    (Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hrate ((X T₁ 0) ^ 2))).2
      1 zero_lt_one)
  let T₂ := T₁ + max S₂ 0
  have hT₂ : T₁ ≤ T₂ := by dsimp only [T₂]; linarith [le_max_right S₂ 0]
  refine ⟨T₂, hT₁.trans hT₂, fun t ht ↦ ?_⟩
  let M_y := Real.sqrt (B + 1)
  have hy_bd : ∀ s ∈ Ico T₁ (t + 1), |X s 1| ≤ M_y := fun s hs ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [hyz_after s hs.1, sq_nonneg (X s 2 - θTilde 1)])
  have hXc₁ : ContinuousOn X (Ico T₁ (t + 1)) := fun s hs ↦
    ((hX s (hT₁.trans hs.1)).continuousWithinAt).mono (fun r hr ↦ hT₁.trans hr.1)
  have hx0 := nudgedX_sq_bound_Ico hσ hμ (fun s hs ↦ hObs s (hT₁.trans hs.1)) hy_bd hXc₁
    (fun s hs ↦ (hX s (hT₁.trans hs.1)).mono (Ici_subset_Ici.mpr (hT₁.trans hs.1)))
    ⟨hT₂.trans ht, lt_add_one t⟩
  have hrat : (θTilde 0 * M_y + μ * K) ^ 2 / (θTilde 0 + μ) ^ 2 ≤ max (B + 1) (K ^ 2) := by
    have h := nudged_weighted_ratio_le hσ hμ hK (Real.sqrt_nonneg (B + 1))
    rwa [Real.sq_sqrt (by linarith : 0 ≤ B + 1)] at h
  have hexp_x1 : (X T₁ 0) ^ 2 * Real.exp (-(θTilde 0 + μ) * (t - T₁)) < 1 := by
    simpa [neg_mul] using hS₂ (t - T₁) (by dsimp only [T₂] at ht; linarith [le_max_left S₂ 0])
  have hexp_le := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) (sub_nonneg.mpr (hT₂.trans ht)))
  have hx_sq : (X t 0) ^ 2 ≤ max (B + 1) (K ^ 2) + 1 := by
    nlinarith [show 0 ≤ (θTilde 0 * M_y + μ * K) ^ 2 / (θTilde 0 + μ) ^ 2 by positivity,
      Real.exp_pos (-(θTilde 0 + μ) * (t - T₁))]
  have hu12 := coord_sq_add_coord_sq_le_of_shifted (by linarith : 0 ≤ B + 1)
    (hyz_after t (hT₂.trans ht))
  have hR_pos := nudgedAbsorbingRadius_pos hβ (K := K) (θTilde := θTilde)
  have hR_sq : nudgedAbsorbingRadius K θTilde ^ 2 = max (B + 1) (K ^ 2) + (M_y + |θTilde 1|) ^ 2 :=
    by rw [nudgedAbsorbingRadius_def, Real.sq_sqrt (by positivity)]
  rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg (X t)), Real.sqrt_le_iff]
  exact ⟨by positivity, by rw [norm_sq_eq_sum_coords]; nlinarith⟩

private lemma contDiff_nudgedAutPart (θTilde : ℝ³) (μ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ³ ↦ lorenzField θTilde u + vec3 (-μ * u 0) 0 0) := by
  have heq : (fun u : ℝ³ ↦ vec3 (-μ * u 0) 0 0) =
      fun u ↦ (-μ * u 0) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 3) 1 := by
    ext u i; fin_cases i <;> simp
  exact (contDiff_lorenzField_right θTilde).add <| by
    rw [heq]; exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).smul
      contDiff_const

private lemma nudgedAutPart_add_forcing (θTilde : ℝ³) (μ : ℝ) (xObs : ℝ → ℝ) (t : ℝ) (u : ℝ³) :
    (lorenzField θTilde u + vec3 (-μ * u 0) 0 0) + vec3 (μ * xObs t) 0 0 =
      nudgedLorenzField θTilde μ xObs t u := by
  rw [nudgedLorenzField_eq_lorenzField_add, add_assoc]
  exact congrArg (lorenzField θTilde u + ·) (ext_coords (by simp; ring) (by simp) (by simp))

/-- Uniqueness of `x`-nudged Lorenz-63 trajectories on `[a, b]` with identical initial state at
`a`. -/
theorem eqOn_Icc_of_isNudgedLorenzTrajectory (θTilde : ℝ³) (μ : ℝ) (xObs : ℝ → ℝ) {a b : ℝ}
    {X₁ X₂ : ℝ → ℝ³} (h₁ : IsNudgedLorenzTrajectory θTilde μ xObs (Icc a b) X₁)
    (h₂ : IsNudgedLorenzTrajectory θTilde μ xObs (Icc a b) X₂) (h0 : X₁ a = X₂ a) :
    EqOn X₁ X₂ (Icc a b) := by
  intro t ht
  have hc₁ : ContinuousOn X₁ (Icc a t) := fun s hs ↦
    ((h₁ s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2)).continuousWithinAt
  have hc₂ : ContinuousOn X₂ (Icc a t) := fun s hs ↦
    ((h₂ s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2)).continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂
  let B : Set ℝ³ := closedBall 0 (max 0 (max R₁ R₂))
  obtain ⟨L, hLip⟩ := ((contDiff_nudgedAutPart θTilde μ).contDiffOn (s := B)).exists_lipschitzOnWith
    (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hLip_t (s : ℝ) : LipschitzOnWith L (nudgedLorenzField θTilde μ xObs s) B := by
    have heq : nudgedLorenzField θTilde μ xObs s =
        fun u ↦ (lorenzField θTilde u + vec3 (-μ * u 0) 0 0) + vec3 (μ * xObs s) 0 0 := by
      ext u i; exact (congrArg (· i) (nudgedAutPart_add_forcing θTilde μ xObs s u)).symm
    rw [heq]; intro u hu v hv; simpa [edist_add_right] using hLip hu hv
  have hder {X : ℝ → ℝ³} (hX : IsNudgedLorenzTrajectory θTilde μ xObs (Icc a b) X) :
      ∀ s ∈ Ico a t, HasDerivWithinAt X (nudgedLorenzField θTilde μ xObs s (X s)) (Ici s) s :=
    fun s hs ↦ (hX s ⟨hs.1, hs.2.le.trans ht.2⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE (hs.2.trans_le ht.2)) (Icc_subset_Icc_left hs.1))
  exact dist_le_zero.mp <| by
    simpa using dist_le_of_trajectories_ODE_of_mem (v := nudgedLorenzField θTilde μ xObs)
      (s := fun _ ↦ B) (K := L) (a := a) (b := t) (δ := 0) (fun s _ ↦ hLip_t s) hc₁ (hder h₁)
      (fun s hs ↦ mem_closedBall_zero_iff.mpr <|
        (hR₁ s (Ico_subset_Icc_self hs)).trans ((le_max_left _ _).trans (le_max_right _ _)))
      hc₂ (hder h₂) (fun s hs ↦ mem_closedBall_zero_iff.mpr <|
        (hR₂ s (Ico_subset_Icc_self hs)).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (by simp [h0]) t ⟨ht.1, le_rfl⟩

/-- Forward uniqueness of `x`-nudged Lorenz-63 trajectories on `[t₀, ∞)`. -/
theorem eqOn_Ici_of_isNudgedLorenzTrajectory (θTilde : ℝ³) (μ : ℝ) (xObs : ℝ → ℝ) {t₀ : ℝ}
    {X₁ X₂ : ℝ → ℝ³} (h₁ : IsNudgedLorenzTrajectory θTilde μ xObs (Ici t₀) X₁)
    (h₂ : IsNudgedLorenzTrajectory θTilde μ xObs (Ici t₀) X₂) (h0 : X₁ t₀ = X₂ t₀) :
    EqOn X₁ X₂ (Ici t₀) := fun _ ht ↦
  eqOn_Icc_of_isNudgedLorenzTrajectory θTilde μ xObs
    (fun s hs ↦ (h₁ s hs.1).mono Icc_subset_Ici_self)
    (fun s hs ↦ (h₂ s hs.1).mono Icc_subset_Ici_self) h0 ⟨ht, le_rfl⟩

private lemma exists_nudged_Icc {θTilde : ℝ³} {μ t₀ b : ℝ} {xObs : ℝ → ℝ} (ht₀b : t₀ ≤ b)
    (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ : 0 ≤ μ) (hObs_cont : ContinuousOn xObs (Icc t₀ b))
    (xTilde₀ : ℝ³) :
    ∃ X : ℝ → ℝ³, X t₀ = xTilde₀ ∧ IsNudgedLorenzTrajectory θTilde μ xObs (Icc t₀ b) X := by
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hObs_cont
  let K := max K₀ 0; have hK : 0 ≤ K := le_max_right _ _
  have hObs_bd : ∀ s ∈ Icc t₀ b, |xObs s| ≤ K := fun s hs ↦
    (Real.norm_eq_abs (xObs s) ▸ hK₀ s hs).trans (le_max_left _ _)
  set B_yz := max ((xTilde₀ 1) ^ 2 + (xTilde₀ 2 - θTilde 1) ^ 2) (nudgedYZBound θTilde)
  set B_x := max ((xTilde₀ 0) ^ 2) (max B_yz (K ^ 2))
  have hByz_nn : 0 ≤ B_yz := (nudgedYZBound_nonneg hβ).trans (le_max_right _ _)
  have hBx_nn : 0 ≤ B_x := (sq_nonneg _).trans (le_max_left _ _)
  let R₀ : ℝ := Real.sqrt (B_x + (Real.sqrt B_yz + |θTilde 1|) ^ 2)
  let R : ℝ := R₀ + 1
  let bump : ContDiffBump (0 : ℝ³) := ⟨R, R + 1, by positivity, lt_add_one R⟩
  let G : ℝ³ → ℝ³ := fun u ↦ lorenzField θTilde u + vec3 (-μ * u 0) 0 0
  let g : ℝ³ → ℝ³ := fun u ↦ bump u • G u
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := bump.contDiff.smul (contDiff_nudgedAutPart θTilde μ)
  let F_cut : ℝ → ℝ³ → ℝ³ := fun t u ↦ g u + vec3 (μ * xObs t) 0 0
  have hw_cont : ContinuousOn (fun t ↦ vec3 (μ * xObs t) 0 0) (Icc t₀ b) := by
    rw [show (fun t ↦ vec3 (μ * xObs t) 0 0) =
        fun t ↦ (μ * xObs t) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 3) 1 by
      ext t i; fin_cases i <;> simp]
    exact (continuousOn_const.mul hObs_cont).smul continuousOn_const
  have hF_cont : ContinuousOn (Function.uncurry F_cut) (Icc t₀ b ×ˢ univ) :=
    (hg_cd.continuous.comp continuous_snd).continuousOn.add
      (hw_cont.comp continuousOn_fst fun _ hp ↦ hp.1)
  obtain ⟨L_g, hL_g⟩ := (isCompact_closedBall (0 : ℝ³) (R + 1)).exists_bound_of_continuousOn
    (hg_cd.continuous_fderiv (by simp)).continuousOn
  let K_lip := max L_g 0
  have hderiv_le : ∀ u : ℝ³, ‖fderiv ℝ g u‖ ≤ K_lip := fun u ↦ by
    by_cases hu : u ∈ closedBall (0 : ℝ³) (R + 1)
    · exact (hL_g u hu).trans (le_max_left _ _)
    · have hev : g =ᶠ[𝓝 u] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hu] with z hz
        simp [g, bump.zero_of_le_dist (le_of_not_ge (hz ∘ mem_closedBall.mpr))]
      rw [hev.fderiv_eq]; simp [K_lip]
  have hF_lip : ∀ t ∈ Icc t₀ b, ∀ u v, ‖F_cut t u - F_cut t v‖ ≤ K_lip * ‖u - v‖ := fun t _ u v ↦ by
    rw [show F_cut t u - F_cut t v = g u - g v by simp [F_cut]]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hg_cd.differentiable (by simp) z) (fun z _ ↦ hderiv_le z) (mem_univ v) (mem_univ u)
  have ht₀_mem : t₀ ∈ Icc t₀ b := left_mem_Icc.mpr ht₀b
  let γ := ODE.nonautFlow F_cut t₀ b t₀ xTilde₀
  have hγ_init : γ t₀ = xTilde₀ := ODE.nonautFlow_init F_cut ht₀_mem xTilde₀
  have hγ_cont : ContinuousOn γ (Icc t₀ b) :=
    ODE.continuousOn_nonautFlow ht₀_mem hF_cont hF_lip xTilde₀
  have hγ_deriv : ∀ s ∈ Icc t₀ b, HasDerivWithinAt γ (F_cut s (γ s)) (Icc t₀ b) s :=
    fun s hs ↦ ODE.hasDerivWithinAt_nonautFlow ht₀_mem hF_cont hF_lip xTilde₀ hs
  have hx₀_bd : ‖xTilde₀‖ ≤ R₀ := by
    have h12 := coord_sq_add_coord_sq_le_of_shifted hByz_nn
      (le_max_left _ _ : (xTilde₀ 1) ^ 2 + (xTilde₀ 2 - θTilde 1) ^ 2 ≤ B_yz)
    rw [← Real.sqrt_sq (norm_nonneg xTilde₀)]
    exact Real.sqrt_le_sqrt (by
      rw [norm_sq_eq_sum_coords]; linarith [le_max_left ((xTilde₀ 0) ^ 2) (max B_yz (K ^ 2))])
  have hγ_ball : ∀ s ∈ Icc t₀ b, ‖γ s‖ ≤ R₀ + 1 / 2 := fun s hs ↦ by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {r ∈ Icc t₀ s | R₀ + 1 / 2 ≤ ‖γ r‖}
    have hS_closed : IsClosed S :=
      (hγ_cont.mono (Icc_subset_Icc_right hs.2)).norm.preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    let tStar := sInf S
    have htStar : tStar ∈ S := hS_closed.csInf_mem ⟨s, ⟨ht₀_mem.1.trans hs.1, le_rfl⟩, hnot.le⟩
      ⟨t₀, fun _ hr ↦ hr.1.1⟩
    have ht₀_lt : t₀ < tStar := lt_of_le_of_ne htStar.1.1 fun h_eq ↦ by
      have hts := h_eq ▸ htStar.2; rw [hγ_init] at hts; linarith
    have hbefore : ∀ r ∈ Ico t₀ tStar, ‖γ r‖ < R₀ + 1 / 2 := fun r hr ↦ by
      by_contra hge; exact (not_le_of_gt hr.2)
        (csInf_le ⟨t₀, fun _ h ↦ h.1.1⟩ ⟨⟨hr.1, hr.2.le.trans htStar.1.2⟩, not_lt.mp hge⟩)
    have hsub_tStar : Icc t₀ tStar ⊆ Icc t₀ b := Icc_subset_Icc_right (htStar.1.2.trans hs.2)
    have hode_Ico : ∀ r ∈ Ico t₀ tStar,
        HasDerivWithinAt γ (nudgedLorenzField θTilde μ xObs r (γ r)) (Ici r) r := fun r hr ↦ by
      have hbump : bump (γ r) = 1 := bump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr <|
        (hbefore r hr).le.trans (by change R₀ + 1 / 2 ≤ R₀ + 1; linarith))
      have hd : HasDerivWithinAt γ (nudgedLorenzField θTilde μ xObs r (γ r)) (Icc t₀ b) r := by
        simpa only [F_cut, g, hbump, one_smul, G, nudgedAutPart_add_forcing] using
          hγ_deriv r (hsub_tStar (Ico_subset_Icc_self hr))
      exact hd.mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE (hr.2.trans_le (htStar.1.2.trans hs.2)))
          (Icc_subset_Icc_left hr.1))
    have hsub_ico : Ico t₀ tStar ⊆ Icc t₀ b := Ico_subset_Icc_self.trans hsub_tStar
    have hγ_ico : ContinuousOn γ (Ico t₀ tStar) := hγ_cont.mono hsub_ico
    have hγ_tStar : ContinuousWithinAt γ (Ico t₀ tStar) tStar :=
      (hγ_cont tStar (hsub_tStar ⟨ht₀_lt.le, le_rfl⟩)).mono hsub_ico
    have hne : (𝓝[Ico t₀ tStar] tStar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT ht₀_lt]; infer_instance
    have hlim_yz : (γ tStar 1) ^ 2 + (γ tStar 2 - θTilde 1) ^ 2 ≤ B_yz := by
      have hcont : ContinuousWithinAt (fun r ↦ (γ r 1) ^ 2 + (γ r 2 - θTilde 1) ^ 2)
          (Ico t₀ tStar) tStar :=
        ((((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt.comp_continuousWithinAt
            hγ_tStar).pow 2).add
          ((((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.continuousAt.comp_continuousWithinAt
            hγ_tStar).sub continuousWithinAt_const).pow 2))
      refine le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
      simpa only [hγ_init] using (nudged_apriori_Ico hσ hβ hμ hK
        (fun u hu ↦ hObs_bd u (hsub_ico hu)) hγ_ico hode_Ico hr).1
    have hlim_x : (γ tStar 0) ^ 2 ≤ B_x := by
      have hcont : ContinuousWithinAt (fun r ↦ (γ r 0) ^ 2) (Ico t₀ tStar) tStar :=
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt.comp_continuousWithinAt
          hγ_tStar).pow 2
      refine le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
      simpa only [hγ_init] using (nudged_apriori_Ico hσ hβ hμ hK
        (fun u hu ↦ hObs_bd u (hsub_ico hu)) hγ_ico hode_Ico hr).2
    have h12 := coord_sq_add_coord_sq_le_of_shifted hByz_nn hlim_yz
    have hnorm_tStar : ‖γ tStar‖ ≤ R₀ := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by rw [norm_sq_eq_sum_coords]; linarith)
    linarith [htStar.2]
  refine ⟨γ, hγ_init, fun s hs ↦ ?_⟩
  have hbump : bump (γ s) = 1 := bump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr <|
    (hγ_ball s hs).trans (by change R₀ + 1 / 2 ≤ R₀ + 1; linarith))
  simpa only [F_cut, g, hbump, one_smul, G, nudgedAutPart_add_forcing] using hγ_deriv s hs

private lemma exists_nudged_Ici {θTilde : ℝ³} {μ t₀ : ℝ} {xObs : ℝ → ℝ}
    (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ : 0 ≤ μ) (hObs : ContinuousOn xObs (Ici t₀))
    (xTilde₀ : ℝ³) :
    ∃ X : ℝ → ℝ³, X t₀ = xTilde₀ ∧ IsNudgedLorenzTrajectory θTilde μ xObs (Ici t₀) X := by
  let Xn (n : ℕ) := (exists_nudged_Icc (le_add_of_nonneg_right (Nat.cast_nonneg n) :
    t₀ ≤ t₀ + n) hσ hβ hμ (hObs.mono Icc_subset_Ici_self) xTilde₀).choose
  have hXn (n : ℕ) : Xn n t₀ = xTilde₀ ∧
      IsNudgedLorenzTrajectory θTilde μ xObs (Icc t₀ (t₀ + n)) (Xn n) :=
    (exists_nudged_Icc (le_add_of_nonneg_right (Nat.cast_nonneg n) : t₀ ≤ t₀ + n) hσ hβ hμ
      (hObs.mono Icc_subset_Ici_self) xTilde₀).choose_spec
  let X (t : ℝ) : ℝ³ := Xn (⌈max (t - t₀) 0⌉₊ + 1) t
  refine ⟨X, by simp [X, (hXn _).1], fun s hs ↦ ?_⟩
  let M : ℕ := ⌈s - t₀⌉₊ + 1
  have hbM_gt : s < t₀ + M := by dsimp only [M]; push_cast; linarith [Nat.le_ceil (s - t₀)]
  have heq_sub : ∀ r ∈ Ici t₀ ∩ Iio (t₀ + M), X r = Xn M r := fun r hr ↦ by
    let Nr : ℕ := ⌈max (r - t₀) 0⌉₊ + 1
    have hbr_gt : r < t₀ + Nr := by
      dsimp only [Nr]; push_cast; linarith [Nat.le_ceil (max (r - t₀) 0), le_max_left (r - t₀) 0]
    exact eqOn_Icc_of_isNudgedLorenzTrajectory θTilde μ xObs
      (fun u hu ↦ ((hXn Nr).2 u ⟨hu.1, hu.2.trans hbr_gt.le⟩).mono (Icc_subset_Icc_right hbr_gt.le))
      (fun u hu ↦ ((hXn M).2 u ⟨hu.1, hu.2.trans hr.2.le⟩).mono (Icc_subset_Icc_right hr.2.le))
      ((hXn Nr).1.trans (hXn M).1.symm) ⟨hr.1, le_rfl⟩
  have hev : X =ᶠ[𝓝[Ici t₀] s] Xn M := Filter.mem_of_superset
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hbM_gt))) heq_sub
  have hd_M : HasDerivWithinAt (Xn M) (nudgedLorenzField θTilde μ xObs s (Xn M s)) (Ici t₀) s :=
    ((hXn M).2 s ⟨hs, hbM_gt.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds hbM_gt))) fun r hr ↦ ⟨hr.1, hr.2.le⟩)
  have hs_eq : X s = Xn M s := heq_sub s ⟨hs, hbM_gt⟩
  exact (hd_M.congr_of_eventuallyEq hev hs_eq).congr_deriv (by rw [hs_eq])

/-- Global forward solution of the `x`-nudged Lorenz-63 system initialized at `X(t₀) = x̃₀`. -/
noncomputable def nudgedLorenzGlobalSol (xObs : ℝ → ℝ) (t₀ : ℝ) (xTilde₀ θTilde : ℝ³)
    (μ t : ℝ) : ℝ³ :=
  @dite _ (∃ X : ℝ → ℝ³, X t₀ = xTilde₀ ∧ IsNudgedLorenzTrajectory θTilde μ xObs (Ici t₀) X)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h t) (fun _ ↦ xTilde₀)
lemma nudgedLorenzGlobalSol_def (xObs : ℝ → ℝ) (t₀ : ℝ) (xTilde₀ θTilde : ℝ³) (μ t : ℝ) :
    nudgedLorenzGlobalSol xObs t₀ xTilde₀ θTilde μ t =
      @dite _ (∃ X : ℝ → ℝ³, X t₀ = xTilde₀ ∧ IsNudgedLorenzTrajectory θTilde μ xObs (Ici t₀) X)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h t) (fun _ ↦ xTilde₀) := by rfl
@[simp, grind =] lemma nudgedLorenzGlobalSol_init (xObs : ℝ → ℝ) (t₀ : ℝ) (xTilde₀ θTilde : ℝ³)
    (μ : ℝ) : nudgedLorenzGlobalSol xObs t₀ xTilde₀ θTilde μ t₀ = xTilde₀ := by
  rw [nudgedLorenzGlobalSol_def]; split_ifs with h
  · exact (Classical.choose_spec h).1
  · rfl

/-- `nudgedLorenzGlobalSol xObs t₀ xTilde₀ θTilde μ` solves `nudgedLorenzField` on `[t₀, ∞)`. -/
theorem isNudgedLorenzTrajectory_nudgedLorenzGlobalSol {xObs : ℝ → ℝ} {t₀ : ℝ}
    {xTilde₀ θTilde : ℝ³} {μ : ℝ} (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ : 0 ≤ μ)
    (hObs : ContinuousOn xObs (Ici t₀)) :
    IsNudgedLorenzTrajectory θTilde μ xObs (Ici t₀)
      (nudgedLorenzGlobalSol xObs t₀ xTilde₀ θTilde μ) := by
  have hex := exists_nudged_Ici hσ hβ hμ hObs xTilde₀
  have hspec := (Classical.choose_spec hex).2
  rwa [show Classical.choose hex = nudgedLorenzGlobalSol xObs t₀ xTilde₀ θTilde μ from
    funext fun t ↦ (by rw [nudgedLorenzGlobalSol_def, dite_eq_left hex])] at hspec

/-- Two-sided derivative of `nudgedLorenzGlobalSol` at times `t > t₀`. -/
theorem hasDerivAt_nudgedLorenzGlobalSol {xObs : ℝ → ℝ} {t₀ t : ℝ} {xTilde₀ θTilde : ℝ³} {μ : ℝ}
    (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ : 0 ≤ μ) (hObs : ContinuousOn xObs (Ici t₀))
    (ht : t₀ < t) :
    HasDerivAt (nudgedLorenzGlobalSol xObs t₀ xTilde₀ θTilde μ)
      (nudgedLorenzField θTilde μ xObs t (nudgedLorenzGlobalSol xObs t₀ xTilde₀ θTilde μ t)) t :=
  (isNudgedLorenzTrajectory_nudgedLorenzGlobalSol hσ hβ hμ hObs t ht.le).hasDerivAt
    (Ici_mem_nhds ht)

/-- Uniqueness characterizing `nudgedLorenzGlobalSol` on `[t₀, ∞)`. -/
theorem eq_nudgedLorenzGlobalSol_of_isNudged {xObs : ℝ → ℝ} {t₀ t : ℝ} {xTilde₀ θTilde : ℝ³}
    {μ : ℝ} {X : ℝ → ℝ³} (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ : 0 ≤ μ)
    (hObs : ContinuousOn xObs (Ici t₀)) (hX₀ : X t₀ = xTilde₀)
    (hX : IsNudgedLorenzTrajectory θTilde μ xObs (Ici t₀) X) (ht : t₀ ≤ t) :
    X t = nudgedLorenzGlobalSol xObs t₀ xTilde₀ θTilde μ t :=
  eqOn_Ici_of_isNudgedLorenzTrajectory θTilde μ xObs hX
    (isNudgedLorenzTrajectory_nudgedLorenzGlobalSol hσ hβ hμ hObs)
    (hX₀.trans (nudgedLorenzGlobalSol_init xObs t₀ xTilde₀ θTilde μ).symm) ht

/-! ### 2. Theorem 1(iii) (`\label{thm2}` (iii)) & Entire-Line Determining Map -/

private lemma nudged_twoObs_lyapunov_deriv_le {K₁ μ : ℝ} {θTilde : ℝ³} (hβ : 0 < θTilde 2)
    {x₁ x₂ : ℝ} {u v : ℝ³} (hu : ‖u‖ ≤ K₁) :
    2 * ⟪u - v, nudgedLorenzField θTilde μ (fun _ ↦ x₁) 0 u -
        nudgedLorenzField θTilde μ (fun _ ↦ x₂) 0 v⟫ ≤
      -2 * lorenzSyncRate K₁ θTilde μ * ‖u - v‖ ^ 2 + 2 * μ ^ 2 * (x₁ - x₂) ^ 2 := by
  set γ := lorenzSyncRate K₁ θTilde μ
  obtain ⟨hγ1, hγ2, hγ3⟩ := lorenzSyncRate_le K₁ θTilde μ
  have hinner : ⟪u - v, nudgedLorenzField θTilde μ (fun _ ↦ x₁) 0 u -
        nudgedLorenzField θTilde μ (fun _ ↦ x₂) 0 v⟫ =
      -(θTilde 0 + μ) * (u 0 - v 0) ^ 2 - (u 1 - v 1) ^ 2 - θTilde 2 * (u 2 - v 2) ^ 2 +
        (θTilde 0 + θTilde 1 - u 2) * (u 0 - v 0) * (u 1 - v 1) +
        u 1 * (u 0 - v 0) * (u 2 - v 2) + μ * (x₁ - x₂) * (u 0 - v 0) := by
    have hcancel := lorenz_nonlinear_cancel (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
    rw [inner_eq_sum_coords]
    simp only [PiLp.sub_apply, nudgedLorenzField_apply_zero, nudgedLorenzField_apply_one,
      nudgedLorenzField_apply_two]
    linarith
  have hxy := mul_abs_le_sq_half (θTilde 0 + θTilde 1 - u 2) (u 0 - v 0) (u 1 - v 1)
    (|θTilde 0 + θTilde 1| + K₁)
    ((abs_sub _ _).trans (add_le_add le_rfl ((coord_abs_le_norm u 2).trans hu)))
  have hxz := mul_abs_le_young (u 1) (u 0 - v 0) (u 2 - v 2) K₁ (θTilde 2 / 2) (half_pos hβ)
    ((coord_abs_le_norm u 1).trans hu)
  have hobs : μ * (x₁ - x₂) * (u 0 - v 0) ≤ μ ^ 2 * (x₁ - x₂) ^ 2 + (u 0 - v 0) ^ 2 / 4 := by
    nlinarith [sq_nonneg (μ * (x₁ - x₂) - (u 0 - v 0) / 2)]
  have hnorm_uv : γ * ‖u - v‖ ^ 2 =
      γ * (u 0 - v 0) ^ 2 + γ * (u 1 - v 1) ^ 2 + γ * (u 2 - v 2) ^ 2 := by
    rw [norm_sq_eq_sum_coords]; simp only [PiLp.sub_apply]; ring
  rw [show 2 * (θTilde 2 / 2) = θTilde 2 by ring,
    show θTilde 2 / 2 / 2 = θTilde 2 / 4 by ring] at hxz
  have hg0 := mul_le_mul_of_nonneg_right hγ1 (sq_nonneg (u 0 - v 0))
  have hg1 := mul_le_mul_of_nonneg_right hγ2 (sq_nonneg (u 1 - v 1))
  have hg2 := mul_le_mul_of_nonneg_right hγ3 (sq_nonneg (u 2 - v 2))
  dsimp only [γ] at hnorm_uv ⊢
  linarith [sq_nonneg (u 1 - v 1), mul_nonneg hβ.le (sq_nonneg (u 2 - v 2))]

/-- Quantitative exponential + `L^∞` Lipschitz estimate between two `x`-nudged Lorenz-63
trajectories driven by bounded observations `x₁, x₂` on `I ⊇ [t₀, ∞)`. -/
theorem norm_sub_nudged_le_exp_add_sup {K₁ μ t₀ : ℝ} {θTilde : ℝ³} {I : Set ℝ}
    {x₁ x₂ : ℝ → ℝ} {X₁ X₂ : ℝ → ℝ³} (hβ : 0 < θTilde 2)
    (hμ : lorenzMuThreshold K₁ θTilde < μ) (hsub : Ici t₀ ⊆ I)
    (hX₁ : IsNudgedLorenzTrajectory θTilde μ x₁ (Ici t₀) X₁)
    (hX₂ : IsNudgedLorenzTrajectory θTilde μ x₂ (Ici t₀) X₂)
    (hX₁_bd : ∀ t ∈ Ici t₀, ‖X₁ t‖ ≤ K₁)
    (hObs_bdd : BddAbove ((fun s ↦ |x₁ s - x₂ s|) '' I)) {t : ℝ} (ht : t₀ ≤ t) :
    ‖X₁ t - X₂ t‖ ≤ Real.exp (-lorenzSyncRate K₁ θTilde μ * (t - t₀)) * ‖X₁ t₀ - X₂ t₀‖ +
      (|μ| / Real.sqrt (lorenzSyncRate K₁ θTilde μ)) * sSup ((fun s ↦ |x₁ s - x₂ s|) '' I) := by
  set γ := lorenzSyncRate K₁ θTilde μ
  have hγ : 0 < γ := lorenzSyncRate_pos hβ hμ
  set M_obs := sSup ((fun s ↦ |x₁ s - x₂ s|) '' I)
  have hM_nn : 0 ≤ M_obs := (abs_nonneg _).trans (le_csSup hObs_bdd ⟨t₀, hsub le_rfl, rfl⟩)
  have hineq : ∀ s ∈ Ici t₀, 2 * ⟪X₁ s - X₂ s,
      nudgedLorenzField θTilde μ x₁ s (X₁ s) - nudgedLorenzField θTilde μ x₂ s (X₂ s)⟫ ≤
        -(2 * γ) * ‖X₁ s - X₂ s‖ ^ 2 + 2 * μ ^ 2 * M_obs ^ 2 := fun s hs ↦ by
    have heq₁ : nudgedLorenzField θTilde μ x₁ s (X₁ s) =
        nudgedLorenzField θTilde μ (fun _ ↦ x₁ s) 0 (X₁ s) := ext_coords rfl rfl rfl
    have heq₂ : nudgedLorenzField θTilde μ x₂ s (X₂ s) =
        nudgedLorenzField θTilde μ (fun _ ↦ x₂ s) 0 (X₂ s) := ext_coords rfl rfl rfl
    have h0 := nudged_twoObs_lyapunov_deriv_le (μ := μ) (θTilde := θTilde) hβ
      (x₁ := x₁ s) (x₂ := x₂ s) (v := X₂ s) (hX₁_bd s hs)
    rw [← heq₁, ← heq₂] at h0
    have hobs_le : (x₁ s - x₂ s) ^ 2 ≤ M_obs ^ 2 := by
      rw [← sq_abs (x₁ s - x₂ s)]
      exact sq_le_sq' (by linarith [abs_nonneg (x₁ s - x₂ s)]) (le_csSup hObs_bdd ⟨s, hsub hs, rfl⟩)
    have hmul := mul_le_mul_of_nonneg_left hobs_le (by positivity : 0 ≤ 2 * μ ^ 2)
    dsimp only [neg_mul] at *; linarith
  have hgr := norm_sq_sub_le_affine_exp (by positivity : 0 < 2 * γ) hX₁ hX₂ hineq ht
  rw [show 2 * μ ^ 2 * M_obs ^ 2 / (2 * γ) = (|μ| / Real.sqrt γ * M_obs) ^ 2 by
      rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt hγ.le]; field_simp [hγ.ne'],
    show -(2 * γ) * (t - t₀) = -2 * γ * (t - t₀) by ring] at hgr
  have hprod : (|μ| / Real.sqrt γ * M_obs) ^ 2 * (1 - Real.exp (-2 * γ * (t - t₀))) ≤
      (|μ| / Real.sqrt γ * M_obs) ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) (by linarith [Real.exp_pos (-2 * γ * (t - t₀))])
  have hsq_le : ‖X₁ t - X₂ t‖ ^ 2 ≤
      (Real.exp (-γ * (t - t₀)) * ‖X₁ t₀ - X₂ t₀‖) ^ 2 + (|μ| / Real.sqrt γ * M_obs) ^ 2 := by
    have h0 : ‖X₁ t - X₂ t‖ ^ 2 ≤
        ‖X₁ t₀ - X₂ t₀‖ ^ 2 * Real.exp (-2 * γ * (t - t₀)) + (|μ| / Real.sqrt γ * M_obs) ^ 2 :=
      hgr.trans (by linarith)
    rwa [show Real.exp (-2 * γ * (t - t₀)) = (Real.exp (-γ * (t - t₀))) ^ 2 by
      rw [sq, ← Real.exp_add]; congr 1; ring, mul_comm (‖X₁ t₀ - X₂ t₀‖ ^ 2), ← mul_pow] at h0
  refine (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  nlinarith [mul_nonneg (by positivity : 0 ≤ Real.exp (-γ * (t - t₀)) * ‖X₁ t₀ - X₂ t₀‖)
    (by positivity : 0 ≤ |μ| / Real.sqrt γ * M_obs)]

/-- Uniform `L^∞` Lipschitz estimate on `[t₀, ∞)` for two `x`-nudged Lorenz-63 trajectories with
identical initial state `X₁ t₀ = X₂ t₀`. -/
theorem norm_sub_nudged_le_sup_of_eq_init {K₁ μ t₀ : ℝ} {θTilde : ℝ³} {I : Set ℝ}
    {x₁ x₂ : ℝ → ℝ} {X₁ X₂ : ℝ → ℝ³} (hβ : 0 < θTilde 2)
    (hμ : lorenzMuThreshold K₁ θTilde < μ) (hsub : Ici t₀ ⊆ I)
    (hX₁ : IsNudgedLorenzTrajectory θTilde μ x₁ (Ici t₀) X₁)
    (hX₂ : IsNudgedLorenzTrajectory θTilde μ x₂ (Ici t₀) X₂)
    (hX₁_bd : ∀ t ∈ Ici t₀, ‖X₁ t‖ ≤ K₁) (h0 : X₁ t₀ = X₂ t₀)
    (hObs_bdd : BddAbove ((fun s ↦ |x₁ s - x₂ s|) '' I)) {t : ℝ} (ht : t₀ ≤ t) :
    ‖X₁ t - X₂ t‖ ≤
      (|μ| / Real.sqrt (lorenzSyncRate K₁ θTilde μ)) * sSup ((fun s ↦ |x₁ s - x₂ s|) '' I) := by
  simpa [h0] using norm_sub_nudged_le_exp_add_sup hβ hμ hsub hX₁ hX₂ hX₁_bd hObs_bdd ht

/-- Entire-line `L^∞` Lipschitz estimate on `ℝ` between bounded `x`-nudged Lorenz-63
trajectories. -/
theorem norm_sub_nudged_le_sup_of_bounded_entire {K₁ K₂ μ : ℝ} {θTilde : ℝ³}
    {x₁ x₂ : ℝ → ℝ} {X₁ X₂ : ℝ → ℝ³} (hβ : 0 < θTilde 2)
    (hμ : lorenzMuThreshold K₁ θTilde < μ)
    (hX₁ : ∀ t : ℝ, HasDerivAt X₁ (nudgedLorenzField θTilde μ x₁ t (X₁ t)) t)
    (hX₂ : ∀ t : ℝ, HasDerivAt X₂ (nudgedLorenzField θTilde μ x₂ t (X₂ t)) t)
    (hX₁_bd : ∀ t : ℝ, ‖X₁ t‖ ≤ K₁) (hX₂_bd : ∀ t : ℝ, ‖X₂ t‖ ≤ K₂)
    (hObs_bdd : BddAbove (range (fun s ↦ |x₁ s - x₂ s|))) (t : ℝ) :
    ‖X₁ t - X₂ t‖ ≤
      (|μ| / Real.sqrt (lorenzSyncRate K₁ θTilde μ)) * sSup (range (fun s ↦ |x₁ s - x₂ s|)) := by
  set γ := lorenzSyncRate K₁ θTilde μ
  have hγ : 0 < γ := lorenzSyncRate_pos hβ hμ
  rw [← image_univ] at hObs_bdd ⊢
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa only [zero_add] using
      (Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero
        hγ (Real.exp (-γ * t) * (K₁ + K₂))).add tendsto_const_nhds) fun s ↦ ?_
  have h1 := norm_sub_nudged_le_exp_add_sup (t₀ := -max (-t) s) (I := univ) (t := t) hβ hμ
    (subset_univ _) (fun r _ ↦ (hX₁ r).hasDerivWithinAt) (fun r _ ↦ (hX₂ r).hasDerivWithinAt)
    (fun r _ ↦ hX₁_bd r) hObs_bdd (by linarith [le_max_left (-t) s])
  have hnorm : ‖X₁ (-max (-t) s) - X₂ (-max (-t) s)‖ ≤ K₁ + K₂ :=
    (norm_sub_le _ _).trans (add_le_add (hX₁_bd _) (hX₂_bd _))
  have hexp_le : Real.exp (-γ * (t - -max (-t) s)) ≤ Real.exp (-γ * t) * Real.exp (-γ * s) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [le_max_right (-t) s])
  have hK_nn : 0 ≤ K₁ + K₂ :=
    add_nonneg ((norm_nonneg _).trans (hX₁_bd 0)) ((norm_nonneg _).trans (hX₂_bd 0))
  have hmul : Real.exp (-γ * (t - -max (-t) s)) * ‖X₁ (-max (-t) s) - X₂ (-max (-t) s)‖ ≤
      (Real.exp (-γ * t) * (K₁ + K₂)) * Real.exp (-γ * s) :=
    (mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le).trans
      ((mul_le_mul_of_nonneg_right hexp_le hK_nn).trans_eq (by ring))
  exact h1.trans (by linarith)

/-- Canonical entire-line bounded determining-map trajectory `Φ_{θ̃,μ}(xObs)` constructed as the
pullback limit as `n → ∞` of `nudgedLorenzGlobalSol xObs (-n) 0 θ̃ μ`. -/
noncomputable def nudgedDeterminingTrajectory (xObs : ℝ → ℝ) (θTilde : ℝ³) (μ t : ℝ) : ℝ³ :=
  limUnder atTop (fun n : ℕ ↦ nudgedLorenzGlobalSol xObs (-(n : ℝ)) 0 θTilde μ t)
lemma nudgedDeterminingTrajectory_def (xObs : ℝ → ℝ) (θTilde : ℝ³) (μ t : ℝ) :
    nudgedDeterminingTrajectory xObs θTilde μ t =
      limUnder atTop (fun n : ℕ ↦ nudgedLorenzGlobalSol xObs (-(n : ℝ)) 0 θTilde μ t) := by rfl

private lemma norm_nudgedLorenzGlobalSol_pullback_le {K μ : ℝ} {θTilde : ℝ³} {xObs : ℝ → ℝ}
    (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ₀ : 0 ≤ μ) (hx_cont : Continuous xObs)
    (hx_bd : ∀ t : ℝ, |xObs t| ≤ K) (n : ℕ) {t : ℝ} (ht : -(n : ℝ) ≤ t) :
    ‖nudgedLorenzGlobalSol xObs (-(n : ℝ)) 0 θTilde μ t‖ ≤ nudgedAbsorbingRadius K θTilde :=
  mem_closedBall_zero_iff.mp <| mem_closedBall_nudgedAbsorbingRadius_of_mem_trapping hσ hβ hμ₀
    (fun s _ ↦ hx_bd s)
    (isNudgedLorenzTrajectory_nudgedLorenzGlobalSol hσ hβ hμ₀ hx_cont.continuousOn)
    (by rw [nudgedLorenzGlobalSol_init]; exact zero_mem_nudgedTrappingSet K hβ) ht

private lemma pullback_uniformCauchySeqOn {K μ : ℝ} {θTilde : ℝ³} {xObs : ℝ → ℝ}
    (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ₀ : 0 ≤ μ)
    (hμ : lorenzMuThreshold (nudgedAbsorbingRadius K θTilde) θTilde < μ)
    (hx_cont : Continuous xObs) (hx_bd : ∀ t : ℝ, |xObs t| ≤ K) (N : ℕ) :
    UniformCauchySeqOn (fun n : ℕ ↦ fun t ↦ nudgedLorenzGlobalSol xObs (-(n : ℝ)) 0 θTilde μ t)
      atTop (Ici (-(N : ℝ))) := by
  set R := nudgedAbsorbingRadius K θTilde; set γ := lorenzSyncRate R θTilde μ
  have hR_pos : 0 < R := nudgedAbsorbingRadius_pos hβ
  have hγ : 0 < γ := lorenzSyncRate_pos hβ hμ
  rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_order.mp
    (Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hγ
      (R * Real.exp (γ * (N : ℝ))))).2 ε hε)
  refine ⟨max N ⌈M₀⌉₊, fun m hm n hn t ht ↦ ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]; exact this n hn m hm (Nat.le_of_not_le hmn)
  have hNm : -(m : ℝ) ≤ -(N : ℝ) := by
    have : (N : ℝ) ≤ m := Nat.cast_le.mpr ((le_max_left N ⌈M₀⌉₊).trans hm); linarith
  have hmn_le : -(n : ℝ) ≤ -(m : ℝ) := by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith
  have htr_m := isNudgedLorenzTrajectory_nudgedLorenzGlobalSol hσ hβ hμ₀ hx_cont.continuousOn
    (t₀ := -(m : ℝ)) (xTilde₀ := 0)
  have htr_n := isNudgedLorenzTrajectory_nudgedLorenzGlobalSol hσ hβ hμ₀ hx_cont.continuousOn
    (t₀ := -(n : ℝ)) (xTilde₀ := 0)
  have hsub := norm_sub_nudged_le_exp_add_sup (t₀ := -(m : ℝ)) (I := univ) (K₁ := R) hβ hμ
    (subset_univ _) htr_m (fun r hr ↦ (htr_n r (hmn_le.trans hr)).mono (Ici_subset_Ici.mpr hmn_le))
    (fun r hr ↦ norm_nudgedLorenzGlobalSol_pullback_le hσ hβ hμ₀ hx_cont hx_bd m hr)
    ⟨0, by rintro _ ⟨s, _, rfl⟩; simp⟩ (hNm.trans ht)
  rw [show sSup ((fun s ↦ |xObs s - xObs s|) '' (univ : Set ℝ)) = 0 by simp [sub_self],
    mul_zero, add_zero, nudgedLorenzGlobalSol_init, zero_sub, norm_neg] at hsub
  have hn_bd := norm_nudgedLorenzGlobalSol_pullback_le hσ hβ hμ₀ hx_cont hx_bd n hmn_le
  have hexp_le : Real.exp (-γ * (t - -(m : ℝ))) ≤
      Real.exp (γ * (N : ℝ)) * Real.exp (-γ * (m : ℝ)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp ht])
  calc dist (nudgedLorenzGlobalSol xObs (-(m : ℝ)) 0 θTilde μ t)
        (nudgedLorenzGlobalSol xObs (-(n : ℝ)) 0 θTilde μ t)
    _ ≤ Real.exp (-γ * (t - -(m : ℝ))) * R :=
        hsub.trans (mul_le_mul_of_nonneg_left hn_bd (Real.exp_pos _).le)
    _ ≤ (R * Real.exp (γ * (N : ℝ))) * Real.exp (-γ * (m : ℝ)) :=
        (mul_le_mul_of_nonneg_right hexp_le hR_pos.le).trans_eq (by ring)
    _ < ε := hM₀ (m : ℝ)
        ((Nat.le_ceil M₀).trans (Nat.cast_le.mpr ((le_max_right N ⌈M₀⌉₊).trans hm)))

/-- The entire-line determining-map trajectory stays inside
`closedBall 0 (nudgedAbsorbingRadius K θ̃)` for all `t : ℝ`. -/
theorem norm_nudgedDeterminingTrajectory_le {K μ : ℝ} {θTilde : ℝ³} {xObs : ℝ → ℝ}
    (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ₀ : 0 ≤ μ)
    (hμ : lorenzMuThreshold (nudgedAbsorbingRadius K θTilde) θTilde < μ)
    (hx_cont : Continuous xObs) (hx_bd : ∀ t : ℝ, |xObs t| ≤ K) (t : ℝ) :
    ‖nudgedDeterminingTrajectory xObs θTilde μ t‖ ≤ nudgedAbsorbingRadius K θTilde := by
  let N := ⌈-t⌉₊
  have ht_mem : t ∈ Ici (-(N : ℝ)) := mem_Ici.mpr (by linarith [Nat.le_ceil (-t)])
  have hlim := ((pullback_uniformCauchySeqOn hσ hβ hμ₀ hμ hx_cont hx_bd N).cauchySeq
    ht_mem).tendsto_limUnder
  refine mem_closedBall_zero_iff.mp (isClosed_closedBall.mem_of_tendsto hlim ?_)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  exact mem_closedBall_zero_iff.mpr (norm_nudgedLorenzGlobalSol_pullback_le hσ hβ hμ₀ hx_cont hx_bd
    n (by linarith [mem_Ici.mp ht_mem]))

/-- The entire-line determining-map trajectory is an exact global `C¹` solution on `ℝ` of the
`x`-nudged Lorenz-63 ODE driven by `xObs`. -/
theorem hasDerivAt_nudgedDeterminingTrajectory {K μ : ℝ} {θTilde : ℝ³} {xObs : ℝ → ℝ}
    (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ₀ : 0 ≤ μ)
    (hμ : lorenzMuThreshold (nudgedAbsorbingRadius K θTilde) θTilde < μ)
    (hx_cont : Continuous xObs) (hx_bd : ∀ t : ℝ, |xObs t| ≤ K) (t : ℝ) :
    HasDerivAt (nudgedDeterminingTrajectory xObs θTilde μ)
      (nudgedLorenzField θTilde μ xObs t (nudgedDeterminingTrajectory xObs θTilde μ t)) t := by
  set Y := nudgedDeterminingTrajectory xObs θTilde μ
  let N : ℕ := ⌈-t⌉₊ + 1
  have ht_open : t ∈ Ioi (-(N : ℝ)) :=
    mem_Ioi.mpr (by dsimp only [N]; push_cast; linarith [Nat.le_ceil (-t)])
  let Xseq : ℕ → ℝ → ℝ³ := fun n s ↦ nudgedLorenzGlobalSol xObs (-(n : ℝ)) 0 θTilde μ s
  have hcau := pullback_uniformCauchySeqOn hσ hβ hμ₀ hμ hx_cont hx_bd N
  have hpt : ∀ s ∈ Ici (-(N : ℝ)), Tendsto (fun n ↦ Xseq n s) atTop (𝓝 (Y s)) :=
    fun s hs ↦ (hcau.cauchySeq hs).tendsto_limUnder
  have hunif := hcau.tendstoUniformlyOn_of_tendsto hpt
  set R := nudgedAbsorbingRadius K θTilde
  obtain ⟨L, hLip⟩ := ((contDiff_nudgedAutPart θTilde μ).contDiffOn
    (s := closedBall 0 R)).exists_lipschitzOnWith (by simp) (convex_closedBall 0 R)
    (isCompact_closedBall 0 R)
  have hunif_deriv : TendstoUniformlyOn (fun n s ↦ nudgedLorenzField θTilde μ xObs s (Xseq n s))
      (fun s ↦ nudgedLorenzField θTilde μ xObs s (Y s)) atTop (Ioi (-(N : ℝ))) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    let L₀ : ℝ := max (L : ℝ) 1; have hL₀ : 0 < L₀ := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    refine ((hunif (ε / L₀) (div_pos hε hL₀)).and (eventually_ge_atTop N)).mono ?_
    intro n ⟨hn_unif, hnN⟩ s (hs : -(N : ℝ) < s)
    have hsn : -(n : ℝ) ≤ s := by have : (N : ℝ) ≤ n := Nat.cast_le.mpr hnN; linarith
    have h1 : Xseq n s ∈ closedBall 0 R := mem_closedBall_zero_iff.mpr
      (norm_nudgedLorenzGlobalSol_pullback_le hσ hβ hμ₀ hx_cont hx_bd n hsn)
    have h2 : Y s ∈ closedBall 0 R :=
      mem_closedBall_zero_iff.mpr (norm_nudgedDeterminingTrajectory_le hσ hβ hμ₀ hμ hx_cont hx_bd s)
    have hdiff : nudgedLorenzField θTilde μ xObs s (Y s) -
        nudgedLorenzField θTilde μ xObs s (Xseq n s) =
        (lorenzField θTilde (Y s) + vec3 (-μ * Y s 0) 0 0) -
        (lorenzField θTilde (Xseq n s) + vec3 (-μ * Xseq n s 0) 0 0) := by
      rw [← nudgedAutPart_add_forcing, ← nudgedAutPart_add_forcing]; abel
    have hdist_le : dist (nudgedLorenzField θTilde μ xObs s (Y s))
          (nudgedLorenzField θTilde μ xObs s (Xseq n s)) ≤ L₀ * dist (Y s) (Xseq n s) := by
      rw [dist_eq_norm, hdiff, ← dist_eq_norm]
      exact (hLip.dist_le_mul _ h2 _ h1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    calc _ ≤ L₀ * dist (Y s) (Xseq n s) := hdist_le
      _ < L₀ * (ε / L₀) := mul_lt_mul_of_pos_left (hn_unif s hs.le) hL₀
      _ = ε := mul_div_cancel₀ _ hL₀.ne'
  have hderiv_ev : ∀ᶠ n in atTop, ∀ s ∈ Ioi (-(N : ℝ)),
      HasDerivAt (Xseq n) (nudgedLorenzField θTilde μ xObs s (Xseq n s)) s := by
    filter_upwards [eventually_ge_atTop N] with n hn s (hs : -(N : ℝ) < s)
    have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    exact hasDerivAt_nudgedLorenzGlobalSol hσ hβ hμ₀ hx_cont.continuousOn (by linarith)
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioi hunif_deriv hderiv_ev
    (fun s hs ↦ hpt s hs.le) ht_open

/-- Uniqueness of `nudgedDeterminingTrajectory` among bounded entire-line nudged solutions. -/
theorem eq_nudgedDeterminingTrajectory_of_bounded {K K₂ μ : ℝ} {θTilde : ℝ³} {xObs : ℝ → ℝ}
    {Y : ℝ → ℝ³} (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ₀ : 0 ≤ μ)
    (hμ : lorenzMuThreshold (nudgedAbsorbingRadius K θTilde) θTilde < μ)
    (hx_cont : Continuous xObs) (hx_bd : ∀ t : ℝ, |xObs t| ≤ K)
    (hY : ∀ t : ℝ, HasDerivAt Y (nudgedLorenzField θTilde μ xObs t (Y t)) t)
    (hY_bd : ∀ t : ℝ, ‖Y t‖ ≤ K₂) (t : ℝ) :
    Y t = nudgedDeterminingTrajectory xObs θTilde μ t := by
  have hle := norm_sub_nudged_le_sup_of_bounded_entire hβ hμ
    (fun s ↦ hasDerivAt_nudgedDeterminingTrajectory hσ hβ hμ₀ hμ hx_cont hx_bd s) hY
    (fun s ↦ norm_nudgedDeterminingTrajectory_le hσ hβ hμ₀ hμ hx_cont hx_bd s) hY_bd
    ⟨0, by rintro _ ⟨s, rfl⟩; simp⟩ t
  rw [show sSup (range (fun s ↦ |xObs s - xObs s|)) = 0 by simp [sub_self], mul_zero] at hle
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm

/-- On any bounded complete Lorenz trajectory `X` (`∀ t : ℝ, ‖X t‖ ≤ K`), evaluating
`nudgedDeterminingTrajectory` at `θ̃ = θ` and `xObs = (X · 0)` recovers `X` identically on `ℝ`. -/
theorem nudgedDeterminingTrajectory_eq_of_isCompleteLorenzTrajectory {K μ : ℝ} {θ : ℝ³}
    {X : ℝ → ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) (hμ₀ : 0 ≤ μ)
    (hμ : lorenzMuThreshold (nudgedAbsorbingRadius K θ) θ < μ)
    (hX : IsCompleteLorenzTrajectory θ X) (hX_bd : ∀ t : ℝ, ‖X t‖ ≤ K) :
    nudgedDeterminingTrajectory (fun t ↦ X t 0) θ μ = X := by
  ext t i
  have hx_cont : Continuous (fun s ↦ X s 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
      (continuous_iff_continuousAt.mpr fun s ↦ (hX s).continuousAt)
  have hX_nudged : ∀ s : ℝ, HasDerivAt X (nudgedLorenzField θ μ (fun r ↦ X r 0) s (X s)) s :=
    fun s ↦ by
      rw [show nudgedLorenzField θ μ (fun r ↦ X r 0) s (X s) = lorenzField θ (X s) by
        rw [nudgedLorenzField_eq_lorenzField_add]; exact ext_coords (by simp) (by simp) (by simp)]
      exact hX s
  exact congrArg (· i) (eq_nudgedDeterminingTrajectory_of_bounded hσ hβ hμ₀ hμ hx_cont
    (fun s ↦ (coord_abs_le_norm (X s) 0).trans (hX_bd s)) hX_nudged hX_bd t).symm

end Papers.arxiv_2606_29291

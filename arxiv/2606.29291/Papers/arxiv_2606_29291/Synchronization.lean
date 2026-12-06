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

public import PaperLib.Dynamics.InfiniteDimensional.DeterminingModes
public import Papers.arxiv_2606_29291.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Exponential Synchronization, Determining Observer, and Partial-Observation Limits

Exponential synchronization under parameter mismatch, exact synchronization on the global
attractor, the determining-observer property of `x`-component observation, and `y`-only versus
`z`-only observation regimes for the nudged Lorenz-63 system of `arXiv:2606.29291v1`
(Muhammad Jalil Ahmad, Animikh Biswas, and Kathleen Hoffman) under standard Lean axioms.

## Main declarations

- `lorenz_nonlinear_cancel`, `norm_sq_sub_le_exp_add_mismatch`,
  `limsup_norm_sq_sub_le_mismatch`, `tendsto_norm_sub_zero_of_attractor`: Theorem 1(i)–(ii)
  synchronization under parameter mismatch and exact synchronization on `lorenzGlobalAttractor`.
- `isDeterminingObserver_lorenzObsX`, `isDeterminingObserver_lorenzObsX_attractor`: determining
  observer property of `lorenzObsX` via the decoupled `(y, z)` error subsystem.
- `nudgedYLorenzField`, `IsYNudgedLorenzTrajectory`, `lorenzYMuThreshold`,
  `norm_sub_yNudged_le_exp`, `tendsto_norm_sub_zero_yNudged`: Remark 1 exponential
  synchronization under `y`-component nudging.
- `lorenzObsZ`, `nudgedZLorenzField`, `IsZNudgedLorenzTrajectory`,
  `isZNudged_equilNeg_driven_by_equilPos`, `not_isDeterminingObserver_lorenzObsZ`: failure of
  synchronization and state determination under `z`-only observation.

## Source correspondence

- `arXiv:2606.29291v1`, `main.tex` Section 4.1 (`\label{thm2}` (i)–(ii), Remark 1) and Section 5.2
  (`z`-only non-synchronization).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2606_29291

open Bornology Filter Metric Set Topology
open scoped NNReal RealInnerProductSpace
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Theorem 1(i)–(ii): Mismatch Synchronization & Determining Observer -/

private lemma coord_abs_le_norm (u : ℝ³) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i

/-- Exact nonlinear cancellation identity for pairs of Lorenz-63 trajectories. -/
theorem lorenz_nonlinear_cancel (x y z xTilde yTilde zTilde : ℝ) :
    (xTilde * zTilde - x * z) * (y - yTilde) + (x * y - xTilde * yTilde) * (z - zTilde) =
      y * (x - xTilde) * (z - zTilde) - z * (x - xTilde) * (y - yTilde) := by ring

private lemma mul_abs_le_young (c a b M r : ℝ) (hr : 0 < r) (hc : |c| ≤ M) :
    c * a * b ≤ M ^ 2 / (2 * r) * a ^ 2 + r / 2 * b ^ 2 := by
  have h1 : c * a * b ≤ M * |a| * |b| :=
    (le_abs_self _).trans <| by rw [abs_mul, abs_mul]; gcongr
  have h2 : M * |a| * |b| ≤ M ^ 2 / (2 * r) * a ^ 2 + r / 2 * b ^ 2 := by
    rw [← sq_abs a, ← sq_abs b, ← sub_nonneg]
    have hid : M ^ 2 / (2 * r) * |a| ^ 2 + r / 2 * |b| ^ 2 - M * |a| * |b| =
        (M * |a| - r * |b|) ^ 2 / (2 * r) := by field_simp [hr.ne']; ring
    rw [hid]; exact div_nonneg (sq_nonneg _) (by positivity)
  exact h1.trans h2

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

private lemma nudged_mismatch_lyapunov_deriv_le {K μ : ℝ} {θ θTilde : ℝ³}
    (hβ : 0 < θTilde 2) {u v : ℝ³} (hu : ‖u‖ ≤ K) :
    2 * ⟪u - v, lorenzField θ u - nudgedLorenzField θTilde μ (fun _ ↦ u 0) 0 v⟫ ≤
      -2 * lorenzSyncRate K θTilde μ * ‖u - v‖ ^ 2 +
        2 * lorenzMismatchConst K (θTilde 2) * ‖θ - θTilde‖ ^ 2 := by
  set γ := lorenzSyncRate K θTilde μ
  set C_K := lorenzMismatchConst K (θTilde 2)
  have hux : |u 0| ≤ K := (coord_abs_le_norm u 0).trans hu
  have huy : |u 1| ≤ K := (coord_abs_le_norm u 1).trans hu
  have huz : |u 2| ≤ K := (coord_abs_le_norm u 2).trans hu
  obtain ⟨hγ1, hγ2, hγ3⟩ := lorenzSyncRate_le K θTilde μ
  have hinner : ⟪u - v, lorenzField θ u - nudgedLorenzField θTilde μ (fun _ ↦ u 0) 0 v⟫ =
      -(θTilde 0 + μ) * (u 0 - v 0) ^ 2 - (u 1 - v 1) ^ 2 - θTilde 2 * (u 2 - v 2) ^ 2 +
        (θTilde 0 + θTilde 1 - u 2) * (u 0 - v 0) * (u 1 - v 1) +
        u 1 * (u 0 - v 0) * (u 2 - v 2) + (u 1 - u 0) * (θ 0 - θTilde 0) * (u 0 - v 0) +
        u 0 * (θ 1 - θTilde 1) * (u 1 - v 1) + (-u 2) * (θ 2 - θTilde 2) * (u 2 - v 2) := by
    have hcancel := lorenz_nonlinear_cancel (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
    rw [inner_eq_sum_coords]
    simp only [PiLp.sub_apply, lorenzField_apply_zero, lorenzField_apply_one,
      lorenzField_apply_two, nudgedLorenzField_apply_zero, nudgedLorenzField_apply_one,
      nudgedLorenzField_apply_two]
    linarith
  have hxy := mul_abs_le_sq_half (θTilde 0 + θTilde 1 - u 2) (u 0 - v 0) (u 1 - v 1)
    (|θTilde 0 + θTilde 1| + K) ((abs_sub _ _).trans (add_le_add le_rfl huz))
  have hxz := mul_abs_le_young (u 1) (u 0 - v 0) (u 2 - v 2) K (θTilde 2 / 2) (half_pos hβ) huy
  have hσ := mul_abs_le_sq_half (u 1 - u 0) (θ 0 - θTilde 0) (u 0 - v 0) (2 * K)
    ((abs_sub _ _).trans (by linarith))
  have hρ := mul_abs_le_sq_half (u 0) (θ 1 - θTilde 1) (u 1 - v 1) K hux
  have hβt := mul_abs_le_young (-u 2) (θ 2 - θTilde 2) (u 2 - v 2) K (θTilde 2 / 2) (half_pos hβ)
    (by simpa only [abs_neg] using huz)
  have hC_eq : C_K = K ^ 2 * max 4 (max 1 (1 / θTilde 2)) := lorenzMismatchConst_def K (θTilde 2)
  have hm0 : (2 * K) ^ 2 ≤ C_K := by
    rw [hC_eq, show (2 * K) ^ 2 = K ^ 2 * 4 by ring]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg K)
  have hm1 : K ^ 2 ≤ C_K := by
    rw [hC_eq]; exact le_mul_of_one_le_right (sq_nonneg K)
      ((le_max_left 1 _).trans (le_max_right 4 _))
  have hm2 : K ^ 2 / θTilde 2 ≤ C_K := by
    rw [hC_eq, div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left ((le_max_right 1 _).trans (le_max_right 4 _)) (sq_nonneg K)
  have hnorm_uv : γ * ‖u - v‖ ^ 2 =
      γ * (u 0 - v 0) ^ 2 + γ * (u 1 - v 1) ^ 2 + γ * (u 2 - v 2) ^ 2 := by
    rw [norm_sq_eq_sum_coords]; simp only [PiLp.sub_apply]; ring
  have hnorm_θ : C_K * ‖θ - θTilde‖ ^ 2 =
      C_K * (θ 0 - θTilde 0) ^ 2 + C_K * (θ 1 - θTilde 1) ^ 2 + C_K * (θ 2 - θTilde 2) ^ 2 := by
    rw [norm_sq_eq_sum_coords]; simp only [PiLp.sub_apply]; ring
  rw [show 2 * (θTilde 2 / 2) = θTilde 2 by ring,
    show θTilde 2 / 2 / 2 = θTilde 2 / 4 by ring] at hxz hβt
  have hg0 : γ * (u 0 - v 0) ^ 2 ≤
      (θTilde 0 + μ - (|θTilde 0 + θTilde 1| + K) ^ 2 - K ^ 2 / θTilde 2 - 1 / 4) *
        (u 0 - v 0) ^ 2 := mul_le_mul_of_nonneg_right hγ1 (sq_nonneg _)
  have hg1 : γ * (u 1 - v 1) ^ 2 ≤ (1 / 2) * (u 1 - v 1) ^ 2 :=
    mul_le_mul_of_nonneg_right hγ2 (sq_nonneg _)
  have hg2 : γ * (u 2 - v 2) ^ 2 ≤ (θTilde 2 / 2) * (u 2 - v 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hγ3 (sq_nonneg _)
  have hc0 : (2 * K) ^ 2 * (θ 0 - θTilde 0) ^ 2 ≤ C_K * (θ 0 - θTilde 0) ^ 2 :=
    mul_le_mul_of_nonneg_right hm0 (sq_nonneg _)
  have hc1 : K ^ 2 * (θ 1 - θTilde 1) ^ 2 ≤ C_K * (θ 1 - θTilde 1) ^ 2 :=
    mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)
  have hc2 : (K ^ 2 / θTilde 2) * (θ 2 - θTilde 2) ^ 2 ≤ C_K * (θ 2 - θTilde 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)
  linarith

/-- Exponential synchronization estimate with parameter mismatch for the `x`-nudged Lorenz-63
system on `[t₀, ∞)`. -/
theorem norm_sq_sub_le_exp_add_mismatch {K μ t₀ : ℝ} {θ θTilde : ℝ³} {X XTilde : ℝ → ℝ³}
    (hβ : 0 < θTilde 2) (hμ : lorenzMuThreshold K θTilde < μ)
    (hX : IsLorenzTrajectory θ (Ici t₀) X)
    (hXTilde : IsNudgedLorenzTrajectory θTilde μ (fun s ↦ X s 0) (Ici t₀) XTilde)
    (hX_bd : ∀ t ∈ Ici t₀, ‖X t‖ ≤ K) {t : ℝ} (ht : t₀ ≤ t) :
    ‖X t - XTilde t‖ ^ 2 ≤
      ‖X t₀ - XTilde t₀‖ ^ 2 * Real.exp (-2 * lorenzSyncRate K θTilde μ * (t - t₀)) +
        (lorenzMismatchConst K (θTilde 2) / lorenzSyncRate K θTilde μ) * ‖θ - θTilde‖ ^ 2 := by
  set γ := lorenzSyncRate K θTilde μ
  set C_K := lorenzMismatchConst K (θTilde 2)
  have hγ : 0 < γ := lorenzSyncRate_pos hβ hμ
  have hineq : ∀ s ∈ Ici t₀, 2 * ⟪X s - XTilde s,
      lorenzField θ (X s) - nudgedLorenzField θTilde μ (fun r ↦ X r 0) s (XTilde s)⟫ ≤
        -(2 * γ) * ‖X s - XTilde s‖ ^ 2 + 2 * C_K * ‖θ - θTilde‖ ^ 2 := fun s hs ↦ by
    have heq : nudgedLorenzField θTilde μ (fun r ↦ X r 0) s (XTilde s) =
        nudgedLorenzField θTilde μ (fun _ ↦ X s 0) 0 (XTilde s) := ext_coords rfl rfl rfl
    have h0 := nudged_mismatch_lyapunov_deriv_le (μ := μ) (θ := θ) hβ
      (u := X s) (v := XTilde s) (hX_bd s hs)
    rw [← heq] at h0; simpa only [neg_mul] using h0
  have hgr := norm_sq_sub_le_affine_exp (F₁ := fun _ ↦ lorenzField θ) (by positivity : 0 < 2 * γ)
    hX hXTilde hineq ht
  have hC_nn : 0 ≤ C_K := lorenzMismatchConst_nonneg K (θTilde 2)
  have hdiv : 2 * C_K * ‖θ - θTilde‖ ^ 2 / (2 * γ) = C_K / γ * ‖θ - θTilde‖ ^ 2 := by
    field_simp [hγ.ne']
  rw [hdiv, show -(2 * γ) * (t - t₀) = -2 * γ * (t - t₀) by ring] at hgr
  have hprod : C_K / γ * ‖θ - θTilde‖ ^ 2 * (1 - Real.exp (-2 * γ * (t - t₀))) ≤
      C_K / γ * ‖θ - θTilde‖ ^ 2 :=
    mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-2 * γ * (t - t₀))])
  exact hgr.trans (by linarith)

/-- Asymptotic `limsup` synchronization bound under parameter mismatch on `[t₀, ∞)`. -/
theorem limsup_norm_sq_sub_le_mismatch {K μ t₀ : ℝ} {θ θTilde : ℝ³} {X XTilde : ℝ → ℝ³}
    (hβ : 0 < θTilde 2) (hμ : lorenzMuThreshold K θTilde < μ)
    (hX : IsLorenzTrajectory θ (Ici t₀) X)
    (hXTilde : IsNudgedLorenzTrajectory θTilde μ (fun s ↦ X s 0) (Ici t₀) XTilde)
    (hX_bd : ∀ t ∈ Ici t₀, ‖X t‖ ≤ K) :
    Filter.limsup (fun t ↦ ‖X t - XTilde t‖ ^ 2) atTop ≤
      (lorenzMismatchConst K (θTilde 2) / lorenzSyncRate K θTilde μ) * ‖θ - θTilde‖ ^ 2 := by
  set γ := lorenzSyncRate K θTilde μ
  set R := (lorenzMismatchConst K (θTilde 2) / γ) * ‖θ - θTilde‖ ^ 2
  have hγ : 0 < γ := lorenzSyncRate_pos hβ hμ
  let U : ℝ → ℝ := fun t ↦ (‖X t₀ - XTilde t₀‖ ^ 2 * Real.exp (2 * γ * t₀)) *
    Real.exp (-(2 * γ) * t) + R
  have hU_lim : Tendsto U atTop (𝓝 R) := by
    simpa only [zero_add] using (Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero
      (by positivity : 0 < 2 * γ) (‖X t₀ - XTilde t₀‖ ^ 2 * Real.exp (2 * γ * t₀))).add
      tendsto_const_nhds
  have h_ev : ∀ᶠ t in atTop, ‖X t - XTilde t‖ ^ 2 ≤ U t :=
    eventually_atTop.mpr ⟨t₀, fun t ht ↦ by
      refine (norm_sq_sub_le_exp_add_mismatch hβ hμ hX hXTilde hX_bd ht).trans_eq ?_
      dsimp only [U]
      rw [show -2 * γ * (t - t₀) = 2 * γ * t₀ + -(2 * γ) * t by ring, Real.exp_add]; ring⟩
  exact (Filter.limsup_le_limsup h_ev
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ sq_nonneg _))
    hU_lim.isBoundedUnder_le).trans_eq hU_lim.limsup_eq

/-- Exact asymptotic synchronization `‖X̃ t - X t‖ → 0` on `lorenzGlobalAttractor θStar` when
`θ̃ = θStar`. -/
theorem tendsto_norm_sub_zero_of_attractor {μ t₀ : ℝ} {θStar : ℝ³} {X XTilde : ℝ → ℝ³}
    (hσ : 0 < θStar 0) (hβ : 0 < θStar 2)
    (hμ : lorenzMuThreshold (lorenzAbsorbingRadius θStar) θStar < μ)
    (hX : IsLorenzTrajectory θStar (Ici t₀) X)
    (hX_attr : ∀ t ∈ Ici t₀, X t ∈ lorenzGlobalAttractor θStar)
    (hXTilde : IsNudgedLorenzTrajectory θStar μ (fun s ↦ X s 0) (Ici t₀) XTilde) :
    Tendsto (fun t ↦ ‖XTilde t - X t‖) atTop (𝓝 0) := by
  set K := lorenzAbsorbingRadius θStar
  set γ := lorenzSyncRate K θStar μ
  have hγ : 0 < γ := lorenzSyncRate_pos hβ hμ
  have hX_bd : ∀ t ∈ Ici t₀, ‖X t‖ ≤ K := fun t ht ↦
    norm_le_lorenzAbsorbingRadius_of_mem_lorenzGlobalAttractor hσ hβ (hX_attr t ht)
  have hsq : ∀ t ∈ Ici t₀, ‖XTilde t - X t‖ ^ 2 ≤
      (‖X t₀ - XTilde t₀‖ ^ 2 * Real.exp (2 * γ * t₀)) * Real.exp (-(2 * γ) * t) := fun t ht ↦ by
    have h1 := norm_sq_sub_le_exp_add_mismatch hβ hμ hX hXTilde hX_bd ht
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h1
    rw [norm_sub_rev]
    refine h1.trans_eq ?_
    rw [show -2 * γ * (t - t₀) = 2 * γ * t₀ + -(2 * γ) * t by ring, Real.exp_add]; ring
  have hlim_sq : Tendsto (fun t ↦ ‖XTilde t - X t‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (eventually_atTop.mpr ⟨t₀, fun t ht ↦ hsq t ht⟩)
      (Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero (by positivity) _)
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hlim_sq

/-- `lorenzObsX` (`u ↦ u 0`) is a determining observer on any bounded forward-invariant set `B`
for `lorenzSemigroup θStar` (`0 < σ*, 0 < β*`). -/
theorem isDeterminingObserver_lorenzObsX {θStar : ℝ³} {B : Set ℝ³} (hσ : 0 < θStar 0)
    (hβ : 0 < θStar 2) (hB_bdd : IsBounded B)
    (hB_inv : IsForwardInvariant (lorenzSemigroup θStar) B) :
    Dynamics.Semigroup.IsDeterminingObserver (lorenzSemigroup θStar) B lorenzObsX := by
  intro u₀ v₀ _ hv₀ hobs
  obtain ⟨K₀, hK₀⟩ := hB_bdd.subset_closedBall 0
  let K := max K₀ 0
  have hv_bd : ∀ t ≥ (0 : ℝ), ‖lorenzSemigroup θStar t v₀‖ ≤ K := fun t ht ↦
    (mem_closedBall_zero_iff.mp (hK₀ (hB_inv.mem_of_mem ht hv₀))).trans (le_max_left _ _)
  let U : ℝ → ℝ := fun t ↦
    (lorenzSemigroup θStar t u₀ 1 - lorenzSemigroup θStar t v₀ 1) ^ 2 +
      (lorenzSemigroup θStar t u₀ 2 - lorenzSemigroup θStar t v₀ 2) ^ 2
  let δ : ℝ := min 1 (θStar 2)
  have hδ : 0 < δ := lt_min zero_lt_one hβ
  let M : ℝ := 2 * ((|θStar 1| + K) ^ 2 + K ^ 2 / θStar 2)
  let e : ℝ → ℝ := fun t ↦ M * |lorenzSemigroup θStar t u₀ 0 - lorenzSemigroup θStar t v₀ 0| ^ 2
  let U' : ℝ → ℝ := fun t ↦ 2 *
    ((lorenzSemigroup θStar t u₀ 1 - lorenzSemigroup θStar t v₀ 1) *
      (lorenzField θStar (lorenzSemigroup θStar t u₀) 1 -
        lorenzField θStar (lorenzSemigroup θStar t v₀) 1) +
     (lorenzSemigroup θStar t u₀ 2 - lorenzSemigroup θStar t v₀ 2) *
      (lorenzField θStar (lorenzSemigroup θStar t u₀) 2 -
        lorenzField θStar (lorenzSemigroup θStar t v₀) 2))
  have hU_der : ∀ t ≥ (0 : ℝ), HasDerivWithinAt U (U' t) (Ici t) t := fun t ht ↦ by
    have hdu := (hasDerivWithinAt_lorenzSemigroup hσ hβ u₀ ht).mono (Ici_subset_Ici.mpr ht)
    have hdv := (hasDerivWithinAt_lorenzSemigroup hσ hβ v₀ ht).mono (Ici_subset_Ici.mpr ht)
    rcases hasDerivWithinAt_iff_coords.mp hdu with ⟨_, hdu1, hdu2⟩
    rcases hasDerivWithinAt_iff_coords.mp hdv with ⟨_, hdv1, hdv2⟩
    exact (((hdu1.sub hdv1).pow 2).add ((hdu2.sub hdv2).pow 2)).congr_deriv
      (by dsimp only [U']; simp only [Pi.sub_apply]; ring)
  have hU_ineq : ∀ t ≥ (0 : ℝ), U' t ≤ -δ * U t + e t := fun t ht ↦ by
    set u := lorenzSemigroup θStar t u₀
    set v := lorenzSemigroup θStar t v₀
    have hU'_eq : U' t = 2 * (-((u 1 - v 1) ^ 2) - θStar 2 * (u 2 - v 2) ^ 2 +
        (θStar 1 - v 2) * (u 0 - v 0) * (u 1 - v 1) + v 1 * (u 0 - v 0) * (u 2 - v 2)) := by
      dsimp only [U']; simp only [lorenzField_apply_one, lorenzField_apply_two]; ring
    have h1 := mul_abs_le_sq_half (θStar 1 - v 2) (u 0 - v 0) (u 1 - v 1) (|θStar 1| + K)
      ((abs_sub _ _).trans (add_le_add le_rfl ((coord_abs_le_norm v 2).trans (hv_bd t ht))))
    have h2 := mul_abs_le_young (v 1) (u 0 - v 0) (u 2 - v 2) K (θStar 2 / 2) (half_pos hβ)
      ((coord_abs_le_norm v 1).trans (hv_bd t ht))
    rw [show 2 * (θStar 2 / 2) = θStar 2 by ring,
      show θStar 2 / 2 / 2 = θStar 2 / 4 by ring] at h2
    have h11 : δ * (u 1 - v 1) ^ 2 ≤ 1 * (u 1 - v 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h22 : δ * (u 2 - v 2) ^ 2 ≤ θStar 2 * (u 2 - v 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have hδU : δ * U t = δ * (u 1 - v 1) ^ 2 + δ * (u 2 - v 2) ^ 2 := by dsimp only [U]; ring
    have he_eq : e t = M * (u 0 - v 0) ^ 2 := by dsimp only [e, u, v]; rw [sq_abs]
    rw [hU'_eq, he_eq]; dsimp only [M]
    linarith [sq_nonneg (u 1 - v 1), mul_nonneg hβ.le (sq_nonneg (u 2 - v 2))]
  have hx_lim : Tendsto (fun t ↦ |lorenzSemigroup θStar t u₀ 0 - lorenzSemigroup θStar t v₀ 0|)
      atTop (𝓝 0) := by simpa [Real.dist_eq, lorenzObsX_apply] using hobs
  have he_lim : Tendsto e atTop (𝓝 0) := by simpa [e] using (hx_lim.pow 2).const_mul M
  have hc (i : Fin 3) : ContinuousOn
      (fun t ↦ lorenzSemigroup θStar t u₀ i - lorenzSemigroup θStar t v₀ i) (Ici 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn <| ContinuousOn.sub
      (fun t ht ↦ (hasDerivWithinAt_lorenzSemigroup hσ hβ u₀ ht).continuousWithinAt)
      (fun t ht ↦ (hasDerivWithinAt_lorenzSemigroup hσ hβ v₀ ht).continuousWithinAt)
  have hUc : ContinuousOn U (Ici 0) := ((hc 1).pow 2).add ((hc 2).pow 2)
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨T₁', hT₁'⟩ := Metric.tendsto_atTop.mp he_lim (δ * (ε / 2)) (mul_pos hδ (half_pos hε))
    let T₁ := max (0 : ℝ) T₁'
    have hT₁ : 0 ≤ T₁ := le_max_left _ _
    have hstep : ∀ s ∈ Ici T₁, U' s ≤ -δ * U s + δ * (ε / 2) := fun s hs ↦ by
      have h1 := hT₁' s ((le_max_right (0 : ℝ) T₁').trans hs)
      rw [Real.dist_eq, sub_zero] at h1
      exact (hU_ineq s (hT₁.trans hs)).trans (by linarith [(le_abs_self (e s)).trans h1.le])
    have hexp_lim : Tendsto (fun t ↦ (U T₁ * Real.exp (δ * T₁)) * Real.exp (-δ * t)) atTop (𝓝 0) :=
      Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hδ _
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hexp_lim (ε / 2) (half_pos hε)
    refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
    have hgr := ODE.le_affine_exp_of_hasDerivWithinAt_le hδ (hUc.mono (Ici_subset_Ici.mpr hT₁))
      (fun s hs ↦ hU_der s (hT₁.trans hs)) hstep ((le_max_left T₁ T₂).trans ht)
    rw [mul_div_cancel_left₀ _ hδ.ne'] at hgr
    have h2 := hT₂ t ((le_max_right T₁ T₂).trans ht)
    rw [Real.dist_eq, sub_zero] at h2
    have hexp_lt : U T₁ * Real.exp (-δ * (t - T₁)) < ε / 2 := by
      have hid : U T₁ * Real.exp (-δ * (t - T₁)) =
          (U T₁ * Real.exp (δ * T₁)) * Real.exp (-δ * t) := by
        rw [show -δ * (t - T₁) = δ * T₁ + -δ * t by ring, Real.exp_add]; ring
      rw [hid]; exact (le_abs_self _).trans_lt h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    nlinarith [Real.exp_pos (-δ * (t - T₁))]
  have heq : (fun t ↦ dist (lorenzSemigroup θStar t u₀) (lorenzSemigroup θStar t v₀) ^ 2) =
      fun t ↦ |lorenzSemigroup θStar t u₀ 0 - lorenzSemigroup θStar t v₀ 0| ^ 2 + U t := by
    ext t; rw [dist_eq_norm, norm_sq_eq_sum_coords, sq_abs]; simp only [U, PiLp.sub_apply]; ring
  have hnorm_sq : Tendsto (fun t ↦ dist (lorenzSemigroup θStar t u₀)
      (lorenzSemigroup θStar t v₀) ^ 2) atTop (𝓝 0) := by
    rw [heq]; simpa only [zero_pow two_ne_zero, add_zero] using (hx_lim.pow 2).add hU_lim
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq dist_nonneg] using
    (Real.continuous_sqrt.tendsto 0).comp hnorm_sq

/-- `lorenzObsX` is a determining observer on `lorenzGlobalAttractor θStar` for
`lorenzSemigroup θStar`. -/
theorem isDeterminingObserver_lorenzObsX_attractor {θStar : ℝ³} (hσ : 0 < θStar 0)
    (hβ : 0 < θStar 2) :
    Dynamics.Semigroup.IsDeterminingObserver (lorenzSemigroup θStar)
      (lorenzGlobalAttractor θStar) lorenzObsX :=
  have hA := isCompactGlobalAttractor_lorenzGlobalAttractor hσ hβ
  isDeterminingObserver_lorenzObsX hσ hβ hA.isCompact.isBounded
    hA.isStrictlyInvariant.isForwardInvariant

/-! ### 2. Remark 1 (`y`-Only Nudging) & `z`-Only Non-Synchronization -/

/-- The `y`-nudged Lorenz-63 vector field on `ℝ³`. -/
def nudgedYLorenzField (θTilde : ℝ³) (μ : ℝ) (yObs : ℝ → ℝ) (t : ℝ) (u : ℝ³) : ℝ³ :=
  vec3 (θTilde 0 * (u 1 - u 0)) (u 0 * (θTilde 1 - u 2) - u 1 + μ * (yObs t - u 1))
    (u 0 * u 1 - θTilde 2 * u 2)

lemma nudgedYLorenzField_def (θTilde : ℝ³) (μ : ℝ) (yObs : ℝ → ℝ) (t : ℝ) (u : ℝ³) :
    nudgedYLorenzField θTilde μ yObs t u =
      vec3 (θTilde 0 * (u 1 - u 0)) (u 0 * (θTilde 1 - u 2) - u 1 + μ * (yObs t - u 1))
        (u 0 * u 1 - θTilde 2 * u 2) := by rfl
@[simp, grind =] lemma nudgedYLorenzField_apply_zero (θTilde : ℝ³) (μ : ℝ) (yObs : ℝ → ℝ) (t : ℝ)
    (u : ℝ³) : nudgedYLorenzField θTilde μ yObs t u 0 = θTilde 0 * (u 1 - u 0) := by rfl
@[simp, grind =] lemma nudgedYLorenzField_apply_one (θTilde : ℝ³) (μ : ℝ) (yObs : ℝ → ℝ) (t : ℝ)
    (u : ℝ³) : nudgedYLorenzField θTilde μ yObs t u 1 =
      u 0 * (θTilde 1 - u 2) - u 1 + μ * (yObs t - u 1) := by rfl
@[simp, grind =] lemma nudgedYLorenzField_apply_two (θTilde : ℝ³) (μ : ℝ) (yObs : ℝ → ℝ) (t : ℝ)
    (u : ℝ³) : nudgedYLorenzField θTilde μ yObs t u 2 = u 0 * u 1 - θTilde 2 * u 2 := by rfl

/-- `X` is a trajectory of the `y`-nudged Lorenz-63 system on `I ⊆ ℝ`. -/
def IsYNudgedLorenzTrajectory (θTilde : ℝ³) (μ : ℝ) (yObs : ℝ → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ³) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt X (nudgedYLorenzField θTilde μ yObs t (X t)) I t

@[simp, grind =] lemma isYNudgedLorenzTrajectory_iff {θTilde : ℝ³} {μ : ℝ} {yObs : ℝ → ℝ}
    {I : Set ℝ} {X : ℝ → ℝ³} :
    IsYNudgedLorenzTrajectory θTilde μ yObs I X ↔
      ∀ t ∈ I, HasDerivWithinAt X (nudgedYLorenzField θTilde μ yObs t (X t)) I t := by rfl

/-- Explicit nudging threshold for exponential synchronization under `y`-only observation. -/
noncomputable def lorenzYMuThreshold (K : ℝ) (θStar : ℝ³) : ℝ :=
  (K ^ 2 / θStar 2 + θStar 0 + |θStar 1| + K) ^ 2 / (2 * θStar 0) - 1

lemma lorenzYMuThreshold_def (K : ℝ) (θStar : ℝ³) :
    lorenzYMuThreshold K θStar =
      (K ^ 2 / θStar 2 + θStar 0 + |θStar 1| + K) ^ 2 / (2 * θStar 0) - 1 := by rfl

/-- Exponential synchronization under `y`-component observation with a weighted Lyapunov
functional `w e_x² + e_y² + e_z²` (`w = K² / (σ β) + 1`). -/
theorem norm_sub_yNudged_le_exp {K μ t₀ : ℝ} {θStar : ℝ³} {X XTilde : ℝ → ℝ³}
    (hσ : 0 < θStar 0) (hβ : 0 < θStar 2) (hμ : lorenzYMuThreshold K θStar < μ)
    (hX : IsLorenzTrajectory θStar (Ici t₀) X)
    (hXTilde : IsYNudgedLorenzTrajectory θStar μ (fun s ↦ X s 1) (Ici t₀) XTilde)
    (hX_bd : ∀ t ∈ Ici t₀, ‖X t‖ ≤ K) :
    let w := K ^ 2 / (θStar 0 * θStar 2) + 1
    let c₃ := min (θStar 0)
      (min (2 * (1 + μ) - (K ^ 2 / θStar 2 + θStar 0 + |θStar 1| + K) ^ 2 / θStar 0) (θStar 2))
    0 < w ∧ 0 < c₃ ∧ ∀ t ≥ t₀, ‖X t - XTilde t‖ ≤
      Real.sqrt w * ‖X t₀ - XTilde t₀‖ * Real.exp (-(c₃ / (2 * w)) * (t - t₀)) := by
  intro w c₃
  have hw : 1 ≤ w := by
    dsimp only [w]; linarith [show 0 ≤ K ^ 2 / (θStar 0 * θStar 2) by positivity]
  have hw_pos : 0 < w := by linarith
  have hc₂ : 0 < 2 * (1 + μ) - (K ^ 2 / θStar 2 + θStar 0 + |θStar 1| + K) ^ 2 / θStar 0 := by
    rw [lorenzYMuThreshold_def] at hμ
    have h2 : (K ^ 2 / θStar 2 + θStar 0 + |θStar 1| + K) ^ 2 / θStar 0 =
        2 * ((K ^ 2 / θStar 2 + θStar 0 + |θStar 1| + K) ^ 2 / (2 * θStar 0)) := by
      field_simp [hσ.ne']
    linarith
  have hc₃ : 0 < c₃ := lt_min hσ (lt_min hc₂ hβ)
  refine ⟨hw_pos, hc₃, fun t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ w * (X s 0 - XTilde s 0) ^ 2 + (X s 1 - XTilde s 1) ^ 2 +
    (X s 2 - XTilde s 2) ^ 2
  let V' : ℝ → ℝ := fun s ↦ 2 * (w * (X s 0 - XTilde s 0) *
      (lorenzField θStar (X s) 0 - nudgedYLorenzField θStar μ (fun r ↦ X r 1) s (XTilde s) 0) +
    (X s 1 - XTilde s 1) *
      (lorenzField θStar (X s) 1 - nudgedYLorenzField θStar μ (fun r ↦ X r 1) s (XTilde s) 1) +
    (X s 2 - XTilde s 2) *
      (lorenzField θStar (X s) 2 - nudgedYLorenzField θStar μ (fun r ↦ X r 1) s (XTilde s) 2))
  have hc (i : Fin 3) : ContinuousOn (fun s ↦ X s i - XTilde s i) (Ici t₀) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn <|
      ContinuousOn.sub (fun s hs ↦ (hX s hs).continuousWithinAt)
        (fun s hs ↦ (hXTilde s hs).continuousWithinAt)
  have hVc : ContinuousOn V (Ici t₀) :=
    ((continuousOn_const.mul ((hc 0).pow 2)).add ((hc 1).pow 2)).add ((hc 2).pow 2)
  have hVd : ∀ s ∈ Ici t₀, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
    obtain ⟨hx0, hx1, hx2⟩ :=
      hasDerivWithinAt_iff_coords.mp ((hX s hs).mono (Ici_subset_Ici.mpr hs))
    obtain ⟨hy0, hy1, hy2⟩ :=
      hasDerivWithinAt_iff_coords.mp ((hXTilde s hs).mono (Ici_subset_Ici.mpr hs))
    exact (((((hx0.sub hy0).pow 2).const_mul w).add ((hx1.sub hy1).pow 2)).add
      ((hx2.sub hy2).pow 2)).congr_deriv (by dsimp only [V']; simp only [Pi.sub_apply]; ring)
  have hdec : ∀ s ∈ Ici t₀, V' s ≤ -c₃ * ‖X s - XTilde s‖ ^ 2 := fun s hs ↦ by
    set u := X s; set v := XTilde s
    have hV'_eq : V' s = 2 * (-w * θStar 0 * (u 0 - v 0) ^ 2 - (1 + μ) * (u 1 - v 1) ^ 2 -
        θStar 2 * (u 2 - v 2) ^ 2 + (w * θStar 0 + θStar 1 - u 2) * (u 1 - v 1) * (u 0 - v 0) +
        u 1 * (u 0 - v 0) * (u 2 - v 2)) := by
      have hcancel := lorenz_nonlinear_cancel (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
      dsimp only [V']
      simp only [lorenzField_apply_zero, lorenzField_apply_one, lorenzField_apply_two,
        nudgedYLorenzField_apply_zero, nudgedYLorenzField_apply_one, nudgedYLorenzField_apply_two]
      linarith
    have hwσ : w * θStar 0 = K ^ 2 / θStar 2 + θStar 0 := by
      dsimp only [w]; field_simp [hσ.ne', hβ.ne']
    rw [show -w * θStar 0 * (u 0 - v 0) ^ 2 = -(w * θStar 0) * (u 0 - v 0) ^ 2 by ring] at hV'_eq
    simp only [hwσ] at hV'_eq
    have hcoeff_xy : |K ^ 2 / θStar 2 + θStar 0 + θStar 1 - u 2| ≤
        K ^ 2 / θStar 2 + θStar 0 + |θStar 1| + K := by
      have huz : |u 2| ≤ K := (coord_abs_le_norm u 2).trans (hX_bd s hs)
      calc |K ^ 2 / θStar 2 + θStar 0 + θStar 1 - u 2|
        _ ≤ |K ^ 2 / θStar 2 + θStar 0 + θStar 1| + |u 2| := abs_sub _ _
        _ ≤ |K ^ 2 / θStar 2 + θStar 0| + |θStar 1| + K := add_le_add (abs_add_le _ _) huz
        _ = K ^ 2 / θStar 2 + θStar 0 + |θStar 1| + K := by rw [abs_of_pos (by positivity)]
    set M_xy := K ^ 2 / θStar 2 + θStar 0 + |θStar 1| + K
    have hxy := mul_abs_le_young (K ^ 2 / θStar 2 + θStar 0 + θStar 1 - u 2)
      (u 1 - v 1) (u 0 - v 0) M_xy (θStar 0) hσ hcoeff_xy
    have hxz := mul_abs_le_young (u 1) (u 0 - v 0) (u 2 - v 2) K (θStar 2) hβ
      ((coord_abs_le_norm u 1).trans (hX_bd s hs))
    have hxy2 : 2 * ((K ^ 2 / θStar 2 + θStar 0 + θStar 1 - u 2) * (u 1 - v 1) * (u 0 - v 0)) ≤
        M_xy ^ 2 / θStar 0 * (u 1 - v 1) ^ 2 + θStar 0 * (u 0 - v 0) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hxy zero_le_two
      have heq1 :
          2 * (M_xy ^ 2 / (2 * θStar 0) * (u 1 - v 1) ^ 2 + θStar 0 / 2 * (u 0 - v 0) ^ 2) =
          M_xy ^ 2 / θStar 0 * (u 1 - v 1) ^ 2 + θStar 0 * (u 0 - v 0) ^ 2 := by
        field_simp [hσ.ne']
      linarith
    have hxz2 : 2 * (u 1 * (u 0 - v 0) * (u 2 - v 2)) ≤
        K ^ 2 / θStar 2 * (u 0 - v 0) ^ 2 + θStar 2 * (u 2 - v 2) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hxz zero_le_two
      have heq2 : 2 * (K ^ 2 / (2 * θStar 2) * (u 0 - v 0) ^ 2 + θStar 2 / 2 * (u 2 - v 2) ^ 2) =
          K ^ 2 / θStar 2 * (u 0 - v 0) ^ 2 + θStar 2 * (u 2 - v 2) ^ 2 := by field_simp [hβ.ne']
      linarith
    have hc3_uv : c₃ * ‖u - v‖ ^ 2 =
        c₃ * (u 0 - v 0) ^ 2 + c₃ * (u 1 - v 1) ^ 2 + c₃ * (u 2 - v 2) ^ 2 := by
      rw [norm_sq_eq_sum_coords]; simp only [PiLp.sub_apply]; ring
    have hm0 := mul_le_mul_of_nonneg_right (min_le_left _ _ : c₃ ≤ θStar 0) (sq_nonneg (u 0 - v 0))
    have hm1 := mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _) : c₃ ≤ 2 * (1 + μ) - M_xy ^ 2 / θStar 0)
      (sq_nonneg (u 1 - v 1))
    have hm2 := mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _) : c₃ ≤ θStar 2) (sq_nonneg (u 2 - v 2))
    linarith [show 0 ≤ K ^ 2 / θStar 2 * (u 0 - v 0) ^ 2 by positivity]
  have hlow : ∀ s ∈ Ici t₀, 1 * ‖X s - XTilde s‖ ^ 2 ≤ V s := fun s _ ↦ by
    rw [one_mul, norm_sq_eq_sum_coords]; dsimp only [V]; simp only [PiLp.sub_apply]
    nlinarith [sq_nonneg (X s 0 - XTilde s 0)]
  have hup : ∀ s ∈ Ici t₀, V s ≤ w * ‖X s - XTilde s‖ ^ 2 := fun s _ ↦ by
    rw [norm_sq_eq_sum_coords]; dsimp only [V]; simp only [PiLp.sub_apply]
    nlinarith [sq_nonneg (X s 1 - XTilde s 1), sq_nonneg (X s 2 - XTilde s 2)]
  simpa only [div_one] using
    (ODE.quadraticLyapunov_exp_decay zero_lt_one hw_pos hc₃.le hVc hVd hlow hup hdec ht).2

/-- Exponential convergence `‖X̃ t - X t‖ → 0` under `y`-only nudging. -/
theorem tendsto_norm_sub_zero_yNudged {K μ t₀ : ℝ} {θStar : ℝ³} {X XTilde : ℝ → ℝ³}
    (hσ : 0 < θStar 0) (hβ : 0 < θStar 2) (hμ : lorenzYMuThreshold K θStar < μ)
    (hX : IsLorenzTrajectory θStar (Ici t₀) X)
    (hXTilde : IsYNudgedLorenzTrajectory θStar μ (fun s ↦ X s 1) (Ici t₀) XTilde)
    (hX_bd : ∀ t ∈ Ici t₀, ‖X t‖ ≤ K) :
    Tendsto (fun t ↦ ‖XTilde t - X t‖) atTop (𝓝 0) := by
  obtain ⟨hw_pos, hc₃, hbound⟩ := norm_sub_yNudged_le_exp hσ hβ hμ hX hXTilde hX_bd
  set w := K ^ 2 / (θStar 0 * θStar 2) + 1
  set c₃ := min (θStar 0)
    (min (2 * (1 + μ) - (K ^ 2 / θStar 2 + θStar 0 + |θStar 1| + K) ^ 2 / θStar 0) (θStar 2))
  set r := c₃ / (2 * w)
  have hr : 0 < r := by positivity
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩)
    (Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hr
      (Real.sqrt w * ‖X t₀ - XTilde t₀‖ * Real.exp (r * t₀)))
  rw [norm_sub_rev]
  refine (hbound t ht).trans_eq ?_
  rw [show -r * (t - t₀) = r * t₀ + -r * t by ring, Real.exp_add]; ring

/-- Continuous linear observation operator `H_z(x, y, z) = z` on `ℝ³`. -/
noncomputable def lorenzObsZ : ℝ³ →L[ℝ] ℝ := EuclideanSpace.proj 2

lemma lorenzObsZ_def : lorenzObsZ = EuclideanSpace.proj (𝕜 := ℝ) 2 := by rfl
@[simp, grind =] lemma lorenzObsZ_apply (u : ℝ³) : lorenzObsZ u = u 2 := by rfl

/-- The `z`-nudged Lorenz-63 vector field on `ℝ³`. -/
def nudgedZLorenzField (θTilde : ℝ³) (μ : ℝ) (zObs : ℝ → ℝ) (t : ℝ) (u : ℝ³) : ℝ³ :=
  vec3 (θTilde 0 * (u 1 - u 0)) (u 0 * (θTilde 1 - u 2) - u 1)
    (u 0 * u 1 - θTilde 2 * u 2 + μ * (zObs t - u 2))

lemma nudgedZLorenzField_def (θTilde : ℝ³) (μ : ℝ) (zObs : ℝ → ℝ) (t : ℝ) (u : ℝ³) :
    nudgedZLorenzField θTilde μ zObs t u =
      vec3 (θTilde 0 * (u 1 - u 0)) (u 0 * (θTilde 1 - u 2) - u 1)
        (u 0 * u 1 - θTilde 2 * u 2 + μ * (zObs t - u 2)) := by rfl
@[simp, grind =] lemma nudgedZLorenzField_apply_zero (θTilde : ℝ³) (μ : ℝ) (zObs : ℝ → ℝ) (t : ℝ)
    (u : ℝ³) : nudgedZLorenzField θTilde μ zObs t u 0 = θTilde 0 * (u 1 - u 0) := by rfl
@[simp, grind =] lemma nudgedZLorenzField_apply_one (θTilde : ℝ³) (μ : ℝ) (zObs : ℝ → ℝ) (t : ℝ)
    (u : ℝ³) : nudgedZLorenzField θTilde μ zObs t u 1 = u 0 * (θTilde 1 - u 2) - u 1 := by rfl
@[simp, grind =] lemma nudgedZLorenzField_apply_two (θTilde : ℝ³) (μ : ℝ) (zObs : ℝ → ℝ) (t : ℝ)
    (u : ℝ³) : nudgedZLorenzField θTilde μ zObs t u 2 =
      u 0 * u 1 - θTilde 2 * u 2 + μ * (zObs t - u 2) := by rfl

/-- `X` is a trajectory of the `z`-nudged Lorenz-63 system on `I ⊆ ℝ`. -/
def IsZNudgedLorenzTrajectory (θTilde : ℝ³) (μ : ℝ) (zObs : ℝ → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ³) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt X (nudgedZLorenzField θTilde μ zObs t (X t)) I t

@[simp, grind =] lemma isZNudgedLorenzTrajectory_iff {θTilde : ℝ³} {μ : ℝ} {zObs : ℝ → ℝ}
    {I : Set ℝ} {X : ℝ → ℝ³} :
    IsZNudgedLorenzTrajectory θTilde μ zObs I X ↔
      ∀ t ∈ I, HasDerivWithinAt X (nudgedZLorenzField θTilde μ zObs t (X t)) I t := by rfl

/-- Failure of `z`-only nudging synchronization: for every `μ : ℝ`, `lorenzEquilNeg θ` solves the
`z`-nudged Lorenz system driven by `lorenzEquilPos θ 2` identically, yet stays at positive constant
distance `‖lorenzEquilNeg θ - lorenzEquilPos θ‖ > 0` from `lorenzEquilPos θ`. -/
theorem isZNudged_equilNeg_driven_by_equilPos {θ : ℝ³} (hβ : 0 < θ 2) (hρ : 1 < θ 1) (μ : ℝ) :
    IsZNudgedLorenzTrajectory θ μ (fun _ ↦ lorenzEquilPos θ 2) univ (fun _ ↦ lorenzEquilNeg θ) ∧
      0 < ‖lorenzEquilNeg θ - lorenzEquilPos θ‖ := by
  refine ⟨fun t _ ↦ ?_, norm_pos_iff.mpr fun h0 ↦ ?_⟩
  · have hvec : nudgedZLorenzField θ μ (fun _ ↦ lorenzEquilPos θ 2) t (lorenzEquilNeg θ) =
        lorenzField θ (lorenzEquilNeg θ) := ext_coords rfl rfl (by simp)
    rw [hvec, isLorenzEquilibrium_iff.mp (isLorenzEquilibrium_neg hβ.le hρ.le)]
    exact hasDerivWithinAt_const t univ (lorenzEquilNeg θ)
  · have hpos : 0 < Real.sqrt (θ 2 * (θ 1 - 1)) := Real.sqrt_pos.mpr (mul_pos hβ (by linarith))
    have hzero : (lorenzEquilNeg θ - lorenzEquilPos θ) 0 = 0 := by rw [h0]; simp
    simp only [PiLp.sub_apply, lorenzEquilNeg_apply_zero, lorenzEquilPos_apply_zero] at hzero
    linarith

/-- `lorenzObsZ` (`u ↦ u 2`) is not a determining observer on `lorenzGlobalAttractor θ` whenever
`0 < σ`, `0 < β`, `1 < ρ` (`lorenzEquilPos θ` and `lorenzEquilNeg θ` have identical
`z`-observations yet distinct orbits). -/
theorem not_isDeterminingObserver_lorenzObsZ {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2) (hρ : 1 < θ 1) :
    ¬ Dynamics.Semigroup.IsDeterminingObserver (lorenzSemigroup θ)
      (lorenzGlobalAttractor θ) lorenzObsZ := by
  intro hdet
  have hpos_mem := mem_lorenzGlobalAttractor_of_isLorenzEquilibrium hσ hβ
    (isLorenzEquilibrium_pos hβ.le hρ.le)
  have hneg_mem := mem_lorenzGlobalAttractor_of_isLorenzEquilibrium hσ hβ
    (isLorenzEquilibrium_neg hβ.le hρ.le)
  have hobs : Tendsto (fun t ↦ dist (lorenzObsZ (lorenzSemigroup θ t (lorenzEquilPos θ)))
      (lorenzObsZ (lorenzSemigroup θ t (lorenzEquilNeg θ)))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [lorenzSemigroup_eq_of_isLorenzEquilibrium hσ hβ (isLorenzEquilibrium_pos hβ.le hρ.le) ht,
      lorenzSemigroup_eq_of_isLorenzEquilibrium hσ hβ (isLorenzEquilibrium_neg hβ.le hρ.le) ht]
    simp
  have hstate := hdet.tendsto_dist_zero hpos_mem hneg_mem hobs
  have hne : 0 < dist (lorenzEquilPos θ) (lorenzEquilNeg θ) := by
    rw [dist_comm, dist_eq_norm]; exact (isZNudged_equilNeg_driven_by_equilPos hβ hρ 0).2
  have hconst : Tendsto (fun _ : ℝ ↦ dist (lorenzEquilPos θ) (lorenzEquilNeg θ)) atTop (𝓝 0) := by
    refine hstate.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [lorenzSemigroup_eq_of_isLorenzEquilibrium hσ hβ (isLorenzEquilibrium_pos hβ.le hρ.le) ht,
      lorenzSemigroup_eq_of_isLorenzEquilibrium hσ hβ (isLorenzEquilibrium_neg hβ.le hρ.le) ht]
  linarith [tendsto_nhds_unique hconst tendsto_const_nhds]

end Papers.arxiv_2606_29291

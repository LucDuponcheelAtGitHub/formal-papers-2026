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
public import Papers.arxiv_2606_29291.Synchronization

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.Gronwall

/-!
# Global Forward Flow, Unconditional Synchronization, and Determining Observer for `y`-Nudging

Global forward existence and uniqueness (`yNudgedLorenzGlobalSol`), unconditional exponential
synchronization, the determining-observer property of `y`-component observation (`lorenzObsY`),
and a non-equilibrium chaotic witness for the `y`-nudged Lorenz-63 system of `arXiv:2606.29291v1`
(Muhammad Jalil Ahmad, Animikh Biswas, and Kathleen Hoffman) under standard Lean axioms.

## Main declarations

- `eqOn_Icc_of_isYNudgedLorenzTrajectory`, `eqOn_Ici_of_isYNudgedLorenzTrajectory`,
  `yNudgedLorenzGlobalSol`, `yNudgedLorenzGlobalSol_def`, `yNudgedLorenzGlobalSol_init`,
  `isYNudgedLorenzTrajectory_yNudgedLorenzGlobalSol`, `hasDerivAt_yNudgedLorenzGlobalSol`,
  `eq_yNudgedLorenzGlobalSol_of_isYNudged`: uniqueness and global forward flow on `[t₀, ∞)`.
- `neg_one_lt_of_lorenzYMuThreshold_lt`, `norm_sub_yNudgedLorenzGlobalSol_le_exp`,
  `tendsto_norm_sub_zero_yNudgedLorenzGlobalSol`,
  `tendsto_norm_sub_zero_yNudgedLorenzGlobalSol_of_attractor`,
  `tendsto_norm_sub_zero_yNudgedLorenzGlobalSol_semigroup_attractor`: unconditional exponential
  synchronization of `yNudgedLorenzGlobalSol`.
- `lorenzObsY`, `lorenzObsY_def`, `lorenzObsY_apply`, `isDeterminingObserver_lorenzObsY`,
  `isDeterminingObserver_lorenzObsY_attractor`, `exists_chaotic_yNudged_sync_witness`:
  determining-observer property of `y`-observation and non-equilibrium chaotic witness.

## Source correspondence

- `arXiv:2606.29291v1`, `main.tex` Section 4.1 (Remark 1, `y`-only nudging and determining
  property of the `y`-component).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2606_29291

open Bornology Filter Metric Set Topology
open scoped ContDiff NNReal RealInnerProductSpace
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Uniqueness and Global Forward Solution `yNudgedLorenzGlobalSol` on `[t₀, ∞)` -/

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

private lemma coord_sq_add_coord_sq_le_of_shifted {y z ρ B : ℝ} (hB : 0 ≤ B)
    (hyz : y ^ 2 + (z - ρ) ^ 2 ≤ B) : y ^ 2 + z ^ 2 ≤ (Real.sqrt B + |ρ|) ^ 2 := by
  have hdiff : |z - ρ| ≤ Real.sqrt B := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
  have hz2 : z ^ 2 ≤ (|z - ρ| + |ρ|) ^ 2 := by
    rw [← sq_abs z]; exact sq_le_sq' (by linarith [abs_nonneg z, abs_sub_abs_le_abs_sub z ρ])
      (by linarith [abs_sub_abs_le_abs_sub z ρ])
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff zero_le_two)
    (abs_nonneg ρ), Real.sq_sqrt hB, sq_abs (z - ρ), sq_abs ρ]

private lemma contDiff_yNudgedAutPart (θTilde : ℝ³) (μ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ³ ↦ lorenzField θTilde u + vec3 0 (-μ * u 1) 0) := by
  have heq : (fun u : ℝ³ ↦ vec3 0 (-μ * u 1) 0) =
      fun u ↦ (-μ * u 1) • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 3) 1 := by
    ext u i; fin_cases i <;> simp
  exact (contDiff_lorenzField_right θTilde).add <| by
    rw [heq]; exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).smul
      contDiff_const

private lemma yNudgedAutPart_add_forcing (θTilde : ℝ³) (μ : ℝ) (yObs : ℝ → ℝ) (t : ℝ) (u : ℝ³) :
    (lorenzField θTilde u + vec3 0 (-μ * u 1) 0) + vec3 0 (μ * yObs t) 0 =
      nudgedYLorenzField θTilde μ yObs t u :=
  ext_coords (by simp) (by simp; ring) (by simp)

/-- Uniqueness of `y`-nudged Lorenz-63 trajectories on `[a, b]` with identical initial state at
`a`. -/
theorem eqOn_Icc_of_isYNudgedLorenzTrajectory (θTilde : ℝ³) (μ : ℝ) (yObs : ℝ → ℝ) {a b : ℝ}
    {X₁ X₂ : ℝ → ℝ³} (h₁ : IsYNudgedLorenzTrajectory θTilde μ yObs (Icc a b) X₁)
    (h₂ : IsYNudgedLorenzTrajectory θTilde μ yObs (Icc a b) X₂) (h0 : X₁ a = X₂ a) :
    EqOn X₁ X₂ (Icc a b) := by
  intro t ht
  have hc₁ : ContinuousOn X₁ (Icc a t) := fun s hs ↦
    ((isYNudgedLorenzTrajectory_iff.mp h₁ s ⟨hs.1, hs.2.trans ht.2⟩).mono
      (Icc_subset_Icc_right ht.2)).continuousWithinAt
  have hc₂ : ContinuousOn X₂ (Icc a t) := fun s hs ↦
    ((isYNudgedLorenzTrajectory_iff.mp h₂ s ⟨hs.1, hs.2.trans ht.2⟩).mono
      (Icc_subset_Icc_right ht.2)).continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂
  let B : Set ℝ³ := closedBall 0 (max 0 (max R₁ R₂))
  obtain ⟨L, hLip⟩ := ((contDiff_yNudgedAutPart θTilde μ).contDiffOn (s :=
    B)).exists_lipschitzOnWith
    (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hLip_t (s : ℝ) : LipschitzOnWith L (nudgedYLorenzField θTilde μ yObs s) B := by
    have heq : nudgedYLorenzField θTilde μ yObs s =
        fun u ↦ (lorenzField θTilde u + vec3 0 (-μ * u 1) 0) + vec3 0 (μ * yObs s) 0 := by
      ext u i; exact (congrArg (· i) (yNudgedAutPart_add_forcing θTilde μ yObs s u)).symm
    rw [heq]; intro u hu v hv; simpa [edist_add_right] using hLip hu hv
  have hder {X : ℝ → ℝ³} (hX : IsYNudgedLorenzTrajectory θTilde μ yObs (Icc a b) X) :
      ∀ s ∈ Ico a t, HasDerivWithinAt X (nudgedYLorenzField θTilde μ yObs s (X s)) (Ici s) s :=
    fun s hs ↦ (isYNudgedLorenzTrajectory_iff.mp hX s ⟨hs.1,
      hs.2.le.trans ht.2⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE (hs.2.trans_le ht.2)) (Icc_subset_Icc_left hs.1))
  exact dist_le_zero.mp <| by
    simpa using dist_le_of_trajectories_ODE_of_mem (v := nudgedYLorenzField θTilde μ yObs)
      (s := fun _ ↦ B) (K := L) (a := a) (b := t) (δ := 0) (fun s _ ↦ hLip_t s) hc₁ (hder h₁)
      (fun s hs ↦ mem_closedBall_zero_iff.mpr <|
        (hR₁ s (Ico_subset_Icc_self hs)).trans ((le_max_left _ _).trans (le_max_right _ _)))
      hc₂ (hder h₂) (fun s hs ↦ mem_closedBall_zero_iff.mpr <|
        (hR₂ s (Ico_subset_Icc_self hs)).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (by simp [h0]) t ⟨ht.1, le_rfl⟩

/-- Forward uniqueness of `y`-nudged Lorenz-63 trajectories on `[t₀, ∞)`. -/
theorem eqOn_Ici_of_isYNudgedLorenzTrajectory (θTilde : ℝ³) (μ : ℝ) (yObs : ℝ → ℝ) {t₀ : ℝ}
    {X₁ X₂ : ℝ → ℝ³} (h₁ : IsYNudgedLorenzTrajectory θTilde μ yObs (Ici t₀) X₁)
    (h₂ : IsYNudgedLorenzTrajectory θTilde μ yObs (Ici t₀) X₂) (h0 : X₁ t₀ = X₂ t₀) :
    EqOn X₁ X₂ (Ici t₀) := fun _ ht ↦
  eqOn_Icc_of_isYNudgedLorenzTrajectory θTilde μ yObs
    (isYNudgedLorenzTrajectory_iff.mpr fun s hs ↦
      (isYNudgedLorenzTrajectory_iff.mp h₁ s hs.1).mono Icc_subset_Ici_self)
    (isYNudgedLorenzTrajectory_iff.mpr fun s hs ↦
      (isYNudgedLorenzTrajectory_iff.mp h₂ s hs.1).mono Icc_subset_Ici_self) h0 ⟨ht, le_rfl⟩

private lemma yNudgedYZ_bound_Ico {θTilde : ℝ³} {μ K a b : ℝ} {yObs : ℝ → ℝ} {X : ℝ → ℝ³}
    (hβ : 0 < θTilde 2) (hμ : -1 < μ) (hObs : ∀ s ∈ Ico a b, |yObs s| ≤ K)
    (hXc : ContinuousOn X (Ico a b))
    (hX : ∀ t ∈ Ico a b, HasDerivWithinAt X (nudgedYLorenzField θTilde μ yObs t (X t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Ico a b) :
    let m := min ((1 + μ) / 2) (θTilde 2 / 2)
    let c := θTilde 2 * (θTilde 1) ^ 2 + μ ^ 2 / (1 + μ) * K ^ 2
    (X t 1) ^ 2 + (X t 2 - θTilde 1) ^ 2 ≤
      ((X a 1) ^ 2 + (X a 2 - θTilde 1) ^ 2) * Real.exp (-(2 * m) * (t - a)) +
        (c / (2 * m)) * (1 - Real.exp (-(2 * m) * (t - a))) := by
  intro m c
  have h1μ : 0 < 1 + μ := by linarith
  have hm : 0 < m := lt_min (half_pos h1μ) (half_pos hβ)
  let U : ℝ → ℝ := fun s ↦ (X s 1) ^ 2 + (X s 2 - θTilde 1) ^ 2
  let U' : ℝ → ℝ := fun s ↦ 2 * (X s 1 * nudgedYLorenzField θTilde μ yObs s (X s) 1 +
    (X s 2 - θTilde 1) * nudgedYLorenzField θTilde μ yObs s (X s) 2)
  have hUc : ContinuousOn U (Ico a b) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hXc |>.pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_continuousOn hXc |>.sub
        continuousOn_const).pow 2)
  have hUd : ∀ s ∈ Ico a b, HasDerivWithinAt U (U' s) (Ici s) s := fun s hs ↦ by
    obtain ⟨_, hd1, hd2⟩ := hasDerivWithinAt_iff_coords.mp (hX s hs)
    exact ((hd1.pow 2).add ((hd2.sub_const _).pow 2)).congr_deriv (by dsimp only [U']; ring)
  have hUle : ∀ s ∈ Ico a b, U' s ≤ -(2 * m) * U s + c := fun s hs ↦ by
    have hid : U' s = -(1 + μ) * (X s 1) ^ 2 - (1 + μ) * (X s 1 - μ / (1 + μ) * yObs s) ^ 2 +
        μ ^ 2 / (1 + μ) * (yObs s) ^ 2 - θTilde 2 * (X s 2 - θTilde 1) ^ 2 -
        θTilde 2 * (X s 2) ^ 2 + θTilde 2 * (θTilde 1) ^ 2 := by
      dsimp only [U']; simp only [nudgedYLorenzField_apply_one, nudgedYLorenzField_apply_two]
      field_simp [h1μ.ne']; ring
    have hysq : (yObs s) ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs (yObs s)]
      exact sq_le_sq' (by linarith [abs_nonneg (yObs s), hObs s hs]) (hObs s hs)
    have hμ_term : μ ^ 2 / (1 + μ) * (yObs s) ^ 2 ≤ μ ^ 2 / (1 + μ) * K ^ 2 :=
      mul_le_mul_of_nonneg_left hysq (by positivity)
    have hm1 := mul_le_mul_of_nonneg_right (min_le_left ((1 + μ) / 2) (θTilde 2 / 2))
      (sq_nonneg (X s 1))
    have hm2 := mul_le_mul_of_nonneg_right (min_le_right ((1 + μ) / 2) (θTilde 2 / 2))
      (sq_nonneg (X s 2 - θTilde 1))
    dsimp only [U, m, c] at hm1 hm2 ⊢; rw [hid]
    nlinarith [sq_nonneg (X s 1 - μ / (1 + μ) * yObs s), sq_nonneg (X s 2), h1μ, hβ]
  exact ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico (by positivity : 0 < 2 * m) hUc hUd hUle ht

private lemma yNudged_apriori_Ico {K μ a b : ℝ} {θTilde : ℝ³} {yObs : ℝ → ℝ} {X : ℝ → ℝ³}
    (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ : -1 < μ) (hObs : ∀ t ∈ Ico a b, |yObs t| ≤ K)
    (hXc : ContinuousOn X (Ico a b))
    (hX : ∀ t ∈ Ico a b, HasDerivWithinAt X (nudgedYLorenzField θTilde μ yObs t (X t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Ico a b) :
    let m := min ((1 + μ) / 2) (θTilde 2 / 2)
    let B_yz := max ((X a 1) ^ 2 + (X a 2 - θTilde 1) ^ 2)
      ((θTilde 2 * (θTilde 1) ^ 2 + μ ^ 2 / (1 + μ) * K ^ 2) / (2 * m))
    (X t 1) ^ 2 + (X t 2 - θTilde 1) ^ 2 ≤ B_yz ∧ (X t 0) ^ 2 ≤ max ((X a 0) ^ 2) B_yz := by
  intro m B_yz
  have h1μ : 0 < 1 + μ := by linarith
  have hm : 0 < m := lt_min (half_pos h1μ) (half_pos hβ)
  have hYZ : ∀ s ∈ Ico a b, (X s 1) ^ 2 + (X s 2 - θTilde 1) ^ 2 ≤ B_yz := fun s hs ↦ by
    have hexp_le := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity : 0 ≤ 2 * m)) (sub_nonneg.mpr hs.1))
    nlinarith [yNudgedYZ_bound_Ico hβ hμ hObs hXc hX hs, Real.exp_pos (-(2 * m) * (s - a)),
      le_max_left ((X a 1) ^ 2 + (X a 2 - θTilde 1) ^ 2)
        ((θTilde 2 * (θTilde 1) ^ 2 + μ ^ 2 / (1 + μ) * K ^ 2) / (2 * m)),
      le_max_right ((X a 1) ^ 2 + (X a 2 - θTilde 1) ^ 2)
        ((θTilde 2 * (θTilde 1) ^ 2 + μ ^ 2 / (1 + μ) * K ^ 2) / (2 * m))]
  let W : ℝ → ℝ := fun s ↦ (X s 0) ^ 2
  let W' : ℝ → ℝ := fun s ↦ 2 * X s 0 * nudgedYLorenzField θTilde μ yObs s (X s) 0
  have hWc : ContinuousOn W (Ico a b) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hXc).pow 2
  have hWd : ∀ s ∈ Ico a b, HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦ by
    obtain ⟨hd0, _, _⟩ := hasDerivWithinAt_iff_coords.mp (hX s hs)
    exact (hd0.pow 2).congr_deriv (by dsimp only [W']; ring)
  have hWle : ∀ s ∈ Ico a b, W' s ≤ -θTilde 0 * W s + θTilde 0 * B_yz := fun s hs ↦ by
    have hid : W' s = -θTilde 0 * (X s 0) ^ 2 - θTilde 0 * (X s 0 - X s 1) ^ 2 +
        θTilde 0 * (X s 1) ^ 2 := by
      dsimp only [W']; rw [nudgedYLorenzField_apply_zero]; ring
    have hy2 : (X s 1) ^ 2 ≤ B_yz := by linarith [hYZ s hs, sq_nonneg (X s 2 - θTilde 1)]
    dsimp only [W]; rw [hid]
    nlinarith [sq_nonneg (X s 0 - X s 1), hσ]
  have hx0 := ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico hσ hWc hWd hWle ht
  rw [mul_div_cancel_left₀ _ hσ.ne'] at hx0
  have hexp_le := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) (sub_nonneg.mpr ht.1))
  exact ⟨hYZ t ht, by
    nlinarith [Real.exp_pos (-θTilde 0 * (t - a)),
      le_max_left ((X a 0) ^ 2) B_yz, le_max_right ((X a 0) ^ 2) B_yz]⟩

private lemma exists_yNudged_Icc {θTilde : ℝ³} {μ t₀ b : ℝ} {yObs : ℝ → ℝ} (ht₀b : t₀ ≤ b)
    (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ : -1 < μ) (hObs_cont : ContinuousOn yObs (Icc t₀ b))
    (xTilde₀ : ℝ³) :
    ∃ X : ℝ → ℝ³, X t₀ = xTilde₀ ∧ IsYNudgedLorenzTrajectory θTilde μ yObs (Icc t₀ b) X := by
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hObs_cont
  let K := max K₀ 0
  have hObs_bd : ∀ s ∈ Icc t₀ b, |yObs s| ≤ K := fun s hs ↦
    (Real.norm_eq_abs (yObs s) ▸ hK₀ s hs).trans (le_max_left _ _)
  set m := min ((1 + μ) / 2) (θTilde 2 / 2)
  set B_yz := max ((xTilde₀ 1) ^ 2 + (xTilde₀ 2 - θTilde 1) ^ 2)
    ((θTilde 2 * (θTilde 1) ^ 2 + μ ^ 2 / (1 + μ) * K ^ 2) / (2 * m))
  set B_x := max ((xTilde₀ 0) ^ 2) B_yz
  have hByz_nn : 0 ≤ B_yz := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (le_max_left _ _)
  have hBx_nn : 0 ≤ B_x := (sq_nonneg _).trans (le_max_left _ _)
  let R₀ : ℝ := Real.sqrt (B_x + (Real.sqrt B_yz + |θTilde 1|) ^ 2)
  let R : ℝ := R₀ + 1
  let bump : ContDiffBump (0 : ℝ³) := ⟨R, R + 1, by positivity, lt_add_one R⟩
  let G : ℝ³ → ℝ³ := fun u ↦ lorenzField θTilde u + vec3 0 (-μ * u 1) 0
  let g : ℝ³ → ℝ³ := fun u ↦ bump u • G u
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := bump.contDiff.smul (contDiff_yNudgedAutPart θTilde μ)
  let F_cut : ℝ → ℝ³ → ℝ³ := fun t u ↦ g u + vec3 0 (μ * yObs t) 0
  have hw_cont : ContinuousOn (fun t ↦ vec3 0 (μ * yObs t) 0) (Icc t₀ b) := by
    rw [show (fun t ↦ vec3 0 (μ * yObs t) 0) =
        fun t ↦ (μ * yObs t) • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 3) 1 by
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
      rw [norm_sq_eq_sum_coords]; linarith [le_max_left ((xTilde₀ 0) ^ 2) B_yz])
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
        HasDerivWithinAt γ (nudgedYLorenzField θTilde μ yObs r (γ r)) (Ici r) r := fun r hr ↦ by
      have hbump : bump (γ r) = 1 := bump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr <|
        (hbefore r hr).le.trans (by change R₀ + 1 / 2 ≤ R₀ + 1; linarith))
      have hd : HasDerivWithinAt γ (nudgedYLorenzField θTilde μ yObs r (γ r)) (Icc t₀ b) r := by
        simpa only [F_cut, g, hbump, one_smul, G, yNudgedAutPart_add_forcing] using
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
      simpa only [hγ_init] using (yNudged_apriori_Ico hσ hβ hμ
        (fun u hu ↦ hObs_bd u (hsub_ico hu)) hγ_ico hode_Ico hr).1
    have hlim_x : (γ tStar 0) ^ 2 ≤ B_x := by
      have hcont : ContinuousWithinAt (fun r ↦ (γ r 0) ^ 2) (Ico t₀ tStar) tStar :=
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt.comp_continuousWithinAt
          hγ_tStar).pow 2
      refine le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
      simpa only [hγ_init] using (yNudged_apriori_Ico hσ hβ hμ
        (fun u hu ↦ hObs_bd u (hsub_ico hu)) hγ_ico hode_Ico hr).2
    have h12 := coord_sq_add_coord_sq_le_of_shifted hByz_nn hlim_yz
    have hnorm_tStar : ‖γ tStar‖ ≤ R₀ := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by rw [norm_sq_eq_sum_coords]; linarith)
    linarith [htStar.2]
  refine ⟨γ, hγ_init, isYNudgedLorenzTrajectory_iff.mpr fun s hs ↦ ?_⟩
  have hbump : bump (γ s) = 1 := bump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr <|
    (hγ_ball s hs).trans (by change R₀ + 1 / 2 ≤ R₀ + 1; linarith))
  simpa only [F_cut, g, hbump, one_smul, G, yNudgedAutPart_add_forcing] using hγ_deriv s hs

private lemma exists_yNudged_Ici {θTilde : ℝ³} {μ t₀ : ℝ} {yObs : ℝ → ℝ}
    (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ : -1 < μ) (hObs : ContinuousOn yObs (Ici t₀))
    (xTilde₀ : ℝ³) :
    ∃ X : ℝ → ℝ³, X t₀ = xTilde₀ ∧ IsYNudgedLorenzTrajectory θTilde μ yObs (Ici t₀) X := by
  let Xn (n : ℕ) := (exists_yNudged_Icc (le_add_of_nonneg_right (Nat.cast_nonneg n) :
    t₀ ≤ t₀ + n) hσ hβ hμ (hObs.mono Icc_subset_Ici_self) xTilde₀).choose
  have hXn (n : ℕ) : Xn n t₀ = xTilde₀ ∧
      IsYNudgedLorenzTrajectory θTilde μ yObs (Icc t₀ (t₀ + n)) (Xn n) :=
    (exists_yNudged_Icc (le_add_of_nonneg_right (Nat.cast_nonneg n) : t₀ ≤ t₀ + n) hσ hβ hμ
      (hObs.mono Icc_subset_Ici_self) xTilde₀).choose_spec
  let X (t : ℝ) : ℝ³ := Xn (⌈max (t - t₀) 0⌉₊ + 1) t
  refine ⟨X, by simp [X, (hXn _).1], isYNudgedLorenzTrajectory_iff.mpr fun s hs ↦ ?_⟩
  let M : ℕ := ⌈s - t₀⌉₊ + 1
  have hbM_gt : s < t₀ + M := by dsimp only [M]; push_cast; linarith [Nat.le_ceil (s - t₀)]
  have heq_sub : ∀ r ∈ Ici t₀ ∩ Iio (t₀ + M), X r = Xn M r := fun r hr ↦ by
    let Nr : ℕ := ⌈max (r - t₀) 0⌉₊ + 1
    have hbr_gt : r < t₀ + Nr := by
      dsimp only [Nr]; push_cast; linarith [Nat.le_ceil (max (r - t₀) 0), le_max_left (r - t₀) 0]
    exact eqOn_Icc_of_isYNudgedLorenzTrajectory θTilde μ yObs
      (isYNudgedLorenzTrajectory_iff.mpr fun u hu ↦
        (isYNudgedLorenzTrajectory_iff.mp (hXn Nr).2 u ⟨hu.1, hu.2.trans hbr_gt.le⟩).mono
          (Icc_subset_Icc_right hbr_gt.le))
      (isYNudgedLorenzTrajectory_iff.mpr fun u hu ↦
        (isYNudgedLorenzTrajectory_iff.mp (hXn M).2 u ⟨hu.1, hu.2.trans hr.2.le⟩).mono
          (Icc_subset_Icc_right hr.2.le))
      ((hXn Nr).1.trans (hXn M).1.symm) ⟨hr.1, le_rfl⟩
  have hev : X =ᶠ[𝓝[Ici t₀] s] Xn M := Filter.mem_of_superset
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hbM_gt))) heq_sub
  have hd_M : HasDerivWithinAt (Xn M) (nudgedYLorenzField θTilde μ yObs s (Xn M s)) (Ici t₀) s :=
    (isYNudgedLorenzTrajectory_iff.mp (hXn M).2 s ⟨hs, hbM_gt.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds hbM_gt))) fun r hr ↦ ⟨hr.1, hr.2.le⟩)
  have hs_eq : X s = Xn M s := heq_sub s ⟨hs, hbM_gt⟩
  exact (hd_M.congr_of_eventuallyEq hev hs_eq).congr_deriv (by rw [hs_eq])

/-- Global forward solution of the `y`-nudged Lorenz-63 system initialized at `X(t₀) = x̃₀`. -/
noncomputable def yNudgedLorenzGlobalSol (yObs : ℝ → ℝ) (t₀ : ℝ) (xTilde₀ θTilde : ℝ³)
    (μ t : ℝ) : ℝ³ :=
  @dite _ (∃ X : ℝ → ℝ³, X t₀ = xTilde₀ ∧ IsYNudgedLorenzTrajectory θTilde μ yObs (Ici t₀) X)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h t) (fun _ ↦ xTilde₀)

lemma yNudgedLorenzGlobalSol_def (yObs : ℝ → ℝ) (t₀ : ℝ) (xTilde₀ θTilde : ℝ³) (μ t : ℝ) :
    yNudgedLorenzGlobalSol yObs t₀ xTilde₀ θTilde μ t =
      @dite _ (∃ X : ℝ → ℝ³, X t₀ = xTilde₀ ∧ IsYNudgedLorenzTrajectory θTilde μ yObs (Ici t₀) X)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h t) (fun _ ↦ xTilde₀) := by rfl

@[simp, grind =] lemma yNudgedLorenzGlobalSol_init (yObs : ℝ → ℝ) (t₀ : ℝ) (xTilde₀ θTilde : ℝ³)
    (μ : ℝ) : yNudgedLorenzGlobalSol yObs t₀ xTilde₀ θTilde μ t₀ = xTilde₀ := by
  rw [yNudgedLorenzGlobalSol_def]; split_ifs with h
  · exact (Classical.choose_spec h).1
  · rfl

/-- `yNudgedLorenzGlobalSol yObs t₀ xTilde₀ θTilde μ` solves `nudgedYLorenzField` on `[t₀, ∞)`. -/
theorem isYNudgedLorenzTrajectory_yNudgedLorenzGlobalSol {yObs : ℝ → ℝ} {t₀ : ℝ}
    {xTilde₀ θTilde : ℝ³} {μ : ℝ} (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ : -1 < μ)
    (hObs : ContinuousOn yObs (Ici t₀)) :
    IsYNudgedLorenzTrajectory θTilde μ yObs (Ici t₀)
      (yNudgedLorenzGlobalSol yObs t₀ xTilde₀ θTilde μ) := by
  have hex := exists_yNudged_Ici hσ hβ hμ hObs xTilde₀
  have hspec := (Classical.choose_spec hex).2
  rwa [show Classical.choose hex = yNudgedLorenzGlobalSol yObs t₀ xTilde₀ θTilde μ from
    funext fun t ↦ (by rw [yNudgedLorenzGlobalSol_def, dite_eq_left hex])] at hspec

/-- Two-sided derivative of `yNudgedLorenzGlobalSol` at times `t > t₀`. -/
theorem hasDerivAt_yNudgedLorenzGlobalSol {yObs : ℝ → ℝ} {t₀ t : ℝ} {xTilde₀ θTilde : ℝ³} {μ : ℝ}
    (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ : -1 < μ) (hObs : ContinuousOn yObs (Ici t₀))
    (ht : t₀ < t) :
    HasDerivAt (yNudgedLorenzGlobalSol yObs t₀ xTilde₀ θTilde μ)
      (nudgedYLorenzField θTilde μ yObs t (yNudgedLorenzGlobalSol yObs t₀ xTilde₀ θTilde μ t)) t :=
  (isYNudgedLorenzTrajectory_iff.mp
    (isYNudgedLorenzTrajectory_yNudgedLorenzGlobalSol hσ hβ hμ hObs) t ht.le).hasDerivAt
    (Ici_mem_nhds ht)

/-- Uniqueness characterizing `yNudgedLorenzGlobalSol` on `[t₀, ∞)`. -/
theorem eq_yNudgedLorenzGlobalSol_of_isYNudged {yObs : ℝ → ℝ} {t₀ t : ℝ} {xTilde₀ θTilde : ℝ³}
    {μ : ℝ} {X : ℝ → ℝ³} (hσ : 0 < θTilde 0) (hβ : 0 < θTilde 2) (hμ : -1 < μ)
    (hObs : ContinuousOn yObs (Ici t₀)) (hX₀ : X t₀ = xTilde₀)
    (hX : IsYNudgedLorenzTrajectory θTilde μ yObs (Ici t₀) X) (ht : t₀ ≤ t) :
    X t = yNudgedLorenzGlobalSol yObs t₀ xTilde₀ θTilde μ t :=
  eqOn_Ici_of_isYNudgedLorenzTrajectory θTilde μ yObs hX
    (isYNudgedLorenzTrajectory_yNudgedLorenzGlobalSol hσ hβ hμ hObs)
    (hX₀.trans (yNudgedLorenzGlobalSol_init yObs t₀ xTilde₀ θTilde μ).symm) ht

/-! ### 2. Unconditional `y`-Nudged Synchronization & `y`-Determining Observer -/

/-- Any nudging parameter above `lorenzYMuThreshold K θStar` satisfies `-1 < μ`. -/
lemma neg_one_lt_of_lorenzYMuThreshold_lt {K μ : ℝ} {θStar : ℝ³} (hσ : 0 < θStar 0)
    (hμ : lorenzYMuThreshold K θStar < μ) : -1 < μ := by
  rw [lorenzYMuThreshold_def] at hμ
  have hnn : 0 ≤ (K ^ 2 / θStar 2 + θStar 0 + |θStar 1| + K) ^ 2 / (2 * θStar 0) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- Unconditional exponential synchronization estimate for `yNudgedLorenzGlobalSol` driven by
the `y`-component of any bounded forward Lorenz trajectory `X`. -/
theorem norm_sub_yNudgedLorenzGlobalSol_le_exp {K μ t₀ : ℝ} {θStar xTilde₀ : ℝ³} {X : ℝ → ℝ³}
    (hσ : 0 < θStar 0) (hβ : 0 < θStar 2) (hμ : lorenzYMuThreshold K θStar < μ)
    (hX : IsLorenzTrajectory θStar (Ici t₀) X) (hX_bd : ∀ t ∈ Ici t₀, ‖X t‖ ≤ K) :
    let w := K ^ 2 / (θStar 0 * θStar 2) + 1
    let c₃ := min (θStar 0)
      (min (2 * (1 + μ) - (K ^ 2 / θStar 2 + θStar 0 + |θStar 1| + K) ^ 2 / θStar 0) (θStar 2))
    0 < w ∧ 0 < c₃ ∧ ∀ t ≥ t₀,
      ‖X t - yNudgedLorenzGlobalSol (fun s ↦ X s 1) t₀ xTilde₀ θStar μ t‖ ≤
        Real.sqrt w * ‖X t₀ - xTilde₀‖ * Real.exp (-(c₃ / (2 * w)) * (t - t₀)) := by
  have hObs : ContinuousOn (fun s ↦ X s 1) (Ici t₀) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn
      (fun s hs ↦ (hX s hs).continuousWithinAt)
  have hXTilde := isYNudgedLorenzTrajectory_yNudgedLorenzGlobalSol (xTilde₀ := xTilde₀) hσ hβ
    (neg_one_lt_of_lorenzYMuThreshold_lt hσ hμ) hObs
  simpa only [yNudgedLorenzGlobalSol_init] using
    norm_sub_yNudged_le_exp hσ hβ hμ hX hXTilde hX_bd

/-- Unconditional asymptotic synchronization `‖X̃ t - X t‖ → 0` for `yNudgedLorenzGlobalSol`. -/
theorem tendsto_norm_sub_zero_yNudgedLorenzGlobalSol {K μ t₀ : ℝ} {θStar xTilde₀ : ℝ³}
    {X : ℝ → ℝ³} (hσ : 0 < θStar 0) (hβ : 0 < θStar 2) (hμ : lorenzYMuThreshold K θStar < μ)
    (hX : IsLorenzTrajectory θStar (Ici t₀) X) (hX_bd : ∀ t ∈ Ici t₀, ‖X t‖ ≤ K) :
    Tendsto (fun t ↦ ‖yNudgedLorenzGlobalSol (fun s ↦ X s 1) t₀ xTilde₀ θStar μ t - X t‖)
      atTop (𝓝 0) := by
  have hObs : ContinuousOn (fun s ↦ X s 1) (Ici t₀) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn
      (fun s hs ↦ (hX s hs).continuousWithinAt)
  exact tendsto_norm_sub_zero_yNudged hσ hβ hμ hX
    (isYNudgedLorenzTrajectory_yNudgedLorenzGlobalSol hσ hβ
      (neg_one_lt_of_lorenzYMuThreshold_lt hσ hμ) hObs) hX_bd

/-- Unconditional asymptotic synchronization of `yNudgedLorenzGlobalSol` along any Lorenz
trajectory on `lorenzGlobalAttractor θStar`. -/
theorem tendsto_norm_sub_zero_yNudgedLorenzGlobalSol_of_attractor {μ t₀ : ℝ}
    {θStar xTilde₀ : ℝ³} {X : ℝ → ℝ³} (hσ : 0 < θStar 0) (hβ : 0 < θStar 2)
    (hμ : lorenzYMuThreshold (lorenzAbsorbingRadius θStar) θStar < μ)
    (hX : IsLorenzTrajectory θStar (Ici t₀) X)
    (hX_attr : ∀ t ∈ Ici t₀, X t ∈ lorenzGlobalAttractor θStar) :
    Tendsto (fun t ↦ ‖yNudgedLorenzGlobalSol (fun s ↦ X s 1) t₀ xTilde₀ θStar μ t - X t‖)
      atTop (𝓝 0) :=
  tendsto_norm_sub_zero_yNudgedLorenzGlobalSol hσ hβ hμ hX fun t ht ↦
    norm_le_lorenzAbsorbingRadius_of_mem_lorenzGlobalAttractor hσ hβ (hX_attr t ht)

/-- Unconditional asymptotic synchronization of `yNudgedLorenzGlobalSol` driven by the
`y`-component of `lorenzSemigroup θStar` from any attractor point `x₀` and any `x̃₀ : ℝ³`. -/
theorem tendsto_norm_sub_zero_yNudgedLorenzGlobalSol_semigroup_attractor {μ : ℝ}
    {θStar x₀ xTilde₀ : ℝ³} (hσ : 0 < θStar 0) (hβ : 0 < θStar 2)
    (hμ : lorenzYMuThreshold (lorenzAbsorbingRadius θStar) θStar < μ)
    (hx₀ : x₀ ∈ lorenzGlobalAttractor θStar) :
    Tendsto (fun t ↦ ‖yNudgedLorenzGlobalSol (fun s ↦ lorenzSemigroup θStar s x₀ 1) 0
      xTilde₀ θStar μ t - lorenzSemigroup θStar t x₀‖) atTop (𝓝 0) :=
  have hA := isCompactGlobalAttractor_lorenzGlobalAttractor hσ hβ
  tendsto_norm_sub_zero_yNudgedLorenzGlobalSol_of_attractor hσ hβ hμ
    (isLorenzTrajectory_lorenzSemigroup hσ hβ x₀)
    (fun _ ht ↦ hA.isStrictlyInvariant.isForwardInvariant.mem_of_mem ht hx₀)

/-- Continuous linear observation operator `H_y(x, y, z) = y` on `ℝ³`. -/
noncomputable def lorenzObsY : ℝ³ →L[ℝ] ℝ := EuclideanSpace.proj 1

lemma lorenzObsY_def : lorenzObsY = EuclideanSpace.proj (𝕜 := ℝ) 1 := by rfl
@[simp, grind =] lemma lorenzObsY_apply (u : ℝ³) : lorenzObsY u = u 1 := by rfl

/-- `lorenzObsY` (`u ↦ u 1`) is a determining observer on any bounded forward-invariant set `B`
for `lorenzSemigroup θStar` (`0 < σ*, 0 < β*`). -/
theorem isDeterminingObserver_lorenzObsY {θStar : ℝ³} {B : Set ℝ³} (hσ : 0 < θStar 0)
    (hβ : 0 < θStar 2) (hB_bdd : IsBounded B)
    (hB_inv : IsForwardInvariant (lorenzSemigroup θStar) B) :
    Dynamics.Semigroup.IsDeterminingObserver (lorenzSemigroup θStar) B lorenzObsY := by
  intro u₀ v₀ hu₀ hv₀ hobs
  obtain ⟨K₀, hK₀⟩ := hB_bdd.subset_closedBall 0
  let K := max K₀ 0
  have hu_bd : ∀ t ≥ (0 : ℝ), ‖lorenzSemigroup θStar t u₀‖ ≤ K := fun t ht ↦
    (mem_closedBall_zero_iff.mp (hK₀ (hB_inv.mem_of_mem ht hu₀))).trans (le_max_left _ _)
  have hv_bd : ∀ t ≥ (0 : ℝ), ‖lorenzSemigroup θStar t v₀‖ ≤ K := fun t ht ↦
    (mem_closedBall_zero_iff.mp (hK₀ (hB_inv.mem_of_mem ht hv₀))).trans (le_max_left _ _)
  let w : ℝ := K ^ 2 / (θStar 0 * θStar 2) + 1
  have hw_ge : 1 ≤ w := by
    dsimp only [w]; linarith [show 0 ≤ K ^ 2 / (θStar 0 * θStar 2) by positivity]
  have hw_pos : 0 < w := by linarith
  have hwσ_pos : 0 < w * θStar 0 := mul_pos hw_pos hσ
  have hwσ_eq : w * θStar 0 = K ^ 2 / θStar 2 + θStar 0 := by
    dsimp only [w]; field_simp [hσ.ne', hβ.ne']
  let U : ℝ → ℝ := fun t ↦
    w * (lorenzSemigroup θStar t u₀ 0 - lorenzSemigroup θStar t v₀ 0) ^ 2 +
      (lorenzSemigroup θStar t u₀ 2 - lorenzSemigroup θStar t v₀ 2) ^ 2
  let δ : ℝ := min (θStar 0 / w) (θStar 2)
  have hδ : 0 < δ := lt_min (div_pos hσ hw_pos) hβ
  let M : ℝ := (w * θStar 0) ^ 2 / θStar 0 + 2 * (K ^ 2 / θStar 2)
  let e : ℝ → ℝ := fun t ↦ M * |lorenzSemigroup θStar t u₀ 1 - lorenzSemigroup θStar t v₀ 1| ^ 2
  let U' : ℝ → ℝ := fun t ↦ 2 *
    (w * (lorenzSemigroup θStar t u₀ 0 - lorenzSemigroup θStar t v₀ 0) *
      (lorenzField θStar (lorenzSemigroup θStar t u₀) 0 -
        lorenzField θStar (lorenzSemigroup θStar t v₀) 0) +
     (lorenzSemigroup θStar t u₀ 2 - lorenzSemigroup θStar t v₀ 2) *
      (lorenzField θStar (lorenzSemigroup θStar t u₀) 2 -
        lorenzField θStar (lorenzSemigroup θStar t v₀) 2))
  have hU_der : ∀ t ≥ (0 : ℝ), HasDerivWithinAt U (U' t) (Ici t) t := fun t ht ↦ by
    have hdu := (hasDerivWithinAt_lorenzSemigroup hσ hβ u₀ ht).mono (Ici_subset_Ici.mpr ht)
    have hdv := (hasDerivWithinAt_lorenzSemigroup hσ hβ v₀ ht).mono (Ici_subset_Ici.mpr ht)
    rcases hasDerivWithinAt_iff_coords.mp hdu with ⟨hdu0, _, hdu2⟩
    rcases hasDerivWithinAt_iff_coords.mp hdv with ⟨hdv0, _, hdv2⟩
    exact ((((hdu0.sub hdv0).pow 2).const_mul w).add ((hdu2.sub hdv2).pow 2)).congr_deriv
      (by dsimp only [U']; simp only [Pi.sub_apply]; ring)
  have hU_ineq : ∀ t ≥ (0 : ℝ), U' t ≤ -δ * U t + e t := fun t ht ↦ by
    set u := lorenzSemigroup θStar t u₀
    set v := lorenzSemigroup θStar t v₀
    have hU'_eq : U' t = -2 * (w * θStar 0) * (u 0 - v 0) ^ 2 - 2 * θStar 2 * (u 2 - v 2) ^ 2 +
        2 * ((w * θStar 0) * (u 1 - v 1) * (u 0 - v 0)) +
        2 * (v 1 * (u 0 - v 0) * (u 2 - v 2)) + 2 * (u 0 * (u 1 - v 1) * (u 2 - v 2)) := by
      dsimp only [U']; simp only [lorenzField_apply_zero, lorenzField_apply_two]; ring
    have hxy := mul_abs_le_young (w * θStar 0) (u 1 - v 1) (u 0 - v 0) (w * θStar 0) (θStar 0) hσ
      (by rw [abs_of_pos hwσ_pos])
    have hxz := mul_abs_le_young (v 1) (u 0 - v 0) (u 2 - v 2) K (θStar 2 / 2) (half_pos hβ)
      ((coord_abs_le_norm v 1).trans (hv_bd t ht))
    have hyz := mul_abs_le_young (u 0) (u 1 - v 1) (u 2 - v 2) K (θStar 2 / 2) (half_pos hβ)
      ((coord_abs_le_norm u 0).trans (hu_bd t ht))
    have hxy2 : 2 * ((w * θStar 0) * (u 1 - v 1) * (u 0 - v 0)) ≤
        (w * θStar 0) ^ 2 / θStar 0 * (u 1 - v 1) ^ 2 + θStar 0 * (u 0 - v 0) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hxy zero_le_two
      have hid : 2 * ((w * θStar 0) ^ 2 / (2 * θStar 0) * (u 1 - v 1) ^ 2 +
          θStar 0 / 2 * (u 0 - v 0) ^ 2) =
          (w * θStar 0) ^ 2 / θStar 0 * (u 1 - v 1) ^ 2 + θStar 0 * (u 0 - v 0) ^ 2 := by
        field_simp [hσ.ne']
      linarith
    have hxz2 : 2 * (v 1 * (u 0 - v 0) * (u 2 - v 2)) ≤
        2 * (K ^ 2 / θStar 2) * (u 0 - v 0) ^ 2 + θStar 2 / 2 * (u 2 - v 2) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hxz zero_le_two
      have hid : 2 * (K ^ 2 / (2 * (θStar 2 / 2)) * (u 0 - v 0) ^ 2 +
          θStar 2 / 2 / 2 * (u 2 - v 2) ^ 2) =
          2 * (K ^ 2 / θStar 2) * (u 0 - v 0) ^ 2 + θStar 2 / 2 * (u 2 - v 2) ^ 2 := by
        field_simp [hβ.ne']
      linarith
    have hyz2 : 2 * (u 0 * (u 1 - v 1) * (u 2 - v 2)) ≤
        2 * (K ^ 2 / θStar 2) * (u 1 - v 1) ^ 2 + θStar 2 / 2 * (u 2 - v 2) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hyz zero_le_two
      have hid : 2 * (K ^ 2 / (2 * (θStar 2 / 2)) * (u 1 - v 1) ^ 2 +
          θStar 2 / 2 / 2 * (u 2 - v 2) ^ 2) =
          2 * (K ^ 2 / θStar 2) * (u 1 - v 1) ^ 2 + θStar 2 / 2 * (u 2 - v 2) ^ 2 := by
        field_simp [hβ.ne']
      linarith
    have hδw : δ * w ≤ θStar 0 := by
      have hle : δ * w ≤ (θStar 0 / w) * w :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hw_pos.le
      rwa [div_mul_cancel₀ _ hw_pos.ne'] at hle
    have h11 : δ * (w * (u 0 - v 0) ^ 2) ≤ θStar 0 * (u 0 - v 0) ^ 2 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hδw (sq_nonneg _)
    have h22 : δ * (u 2 - v 2) ^ 2 ≤ θStar 2 * (u 2 - v 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have hδU : δ * U t = δ * (w * (u 0 - v 0) ^ 2) + δ * (u 2 - v 2) ^ 2 := by dsimp only [U]; ring
    have he_eq : e t = M * (u 1 - v 1) ^ 2 := by dsimp only [e, u, v]; rw [sq_abs]
    rw [hU'_eq, he_eq]; dsimp only [M]
    rw [hwσ_eq] at hxy2 ⊢
    linarith
  have hy_lim : Tendsto (fun t ↦ |lorenzSemigroup θStar t u₀ 1 - lorenzSemigroup θStar t v₀ 1|)
      atTop (𝓝 0) := by simpa [Real.dist_eq, lorenzObsY_apply] using hobs
  have he_lim : Tendsto e atTop (𝓝 0) := by simpa [e] using (hy_lim.pow 2).const_mul M
  have hc (i : Fin 3) : ContinuousOn
      (fun t ↦ lorenzSemigroup θStar t u₀ i - lorenzSemigroup θStar t v₀ i) (Ici 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn <| ContinuousOn.sub
      (fun t ht ↦ (hasDerivWithinAt_lorenzSemigroup hσ hβ u₀ ht).continuousWithinAt)
      (fun t ht ↦ (hasDerivWithinAt_lorenzSemigroup hσ hβ v₀ ht).continuousWithinAt)
  have hUc : ContinuousOn U (Ici 0) :=
    (continuousOn_const.mul ((hc 0).pow 2)).add ((hc 2).pow 2)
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
    have hU_nn : 0 ≤ U t := add_nonneg (mul_nonneg hw_pos.le (sq_nonneg _)) (sq_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hU_nn]
    nlinarith [Real.exp_pos (-δ * (t - T₁))]
  have hnorm_sq : Tendsto (fun t ↦ dist (lorenzSemigroup θStar t u₀)
      (lorenzSemigroup θStar t v₀) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun t ↦ ?_)
      (by simpa only [zero_pow two_ne_zero, add_zero] using (hy_lim.pow 2).add hU_lim)
    rw [dist_eq_norm, norm_sq_eq_sum_coords, sq_abs]
    simp only [U, PiLp.sub_apply]
    nlinarith [sq_nonneg (lorenzSemigroup θStar t u₀ 0 - lorenzSemigroup θStar t v₀ 0)]
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq dist_nonneg] using
    (Real.continuous_sqrt.tendsto 0).comp hnorm_sq

/-- `lorenzObsY` is a determining observer on `lorenzGlobalAttractor θStar` for
`lorenzSemigroup θStar`. -/
theorem isDeterminingObserver_lorenzObsY_attractor {θStar : ℝ³} (hσ : 0 < θStar 0)
    (hβ : 0 < θStar 2) :
    Dynamics.Semigroup.IsDeterminingObserver (lorenzSemigroup θStar)
      (lorenzGlobalAttractor θStar) lorenzObsY :=
  have hA := isCompactGlobalAttractor_lorenzGlobalAttractor hσ hβ
  isDeterminingObserver_lorenzObsY hσ hβ hA.isCompact.isBounded
    hA.isStrictlyInvariant.isForwardInvariant

/-- Non-degenerate chaotic witness at `lorenzChaoticParam = (10, 30, 8/3)`: a non-equilibrium
complete attractor trajectory `X` and displaced initial state `x̃₀` with `‖X 0 - x̃₀‖ = 1` such that
`yNudgedLorenzGlobalSol` solves the `y`-nudged Lorenz-63 system on `[0, ∞)` and synchronizes
asymptotically to `X`. -/
theorem exists_chaotic_yNudged_sync_witness :
    let θ := lorenzChaoticParam
    let μ := lorenzYMuThreshold (lorenzAbsorbingRadius θ) θ + 1
    ∃ (X : ℝ → ℝ³) (xTilde₀ : ℝ³),
      IsCompleteLorenzTrajectory θ X ∧
      (∀ t : ℝ, X t ∈ lorenzGlobalAttractor θ) ∧
      ¬ IsLorenzEquilibrium θ (X 0) ∧
      ‖X 0 - xTilde₀‖ = 1 ∧
      IsYNudgedLorenzTrajectory θ μ (fun s ↦ X s 1) (Ici 0)
        (yNudgedLorenzGlobalSol (fun s ↦ X s 1) 0 xTilde₀ θ μ) ∧
      Tendsto (fun t ↦ ‖yNudgedLorenzGlobalSol (fun s ↦ X s 1) 0 xTilde₀ θ μ t - X t‖)
        atTop (𝓝 0) := by
  intro θ μ
  have hσ : 0 < θ 0 := by simp only [θ, lorenzChaoticParam_def, vec3_zero_idx]; norm_num
  have hβ : 0 < θ 2 := by simp only [θ, lorenzChaoticParam_def, vec3_two_idx]; norm_num
  have hρ : 1 < θ 1 := by simp only [θ, lorenzChaoticParam_def, vec3_one_idx]; norm_num
  have hμ : lorenzYMuThreshold (lorenzAbsorbingRadius θ) θ < μ := lt_add_one _
  obtain ⟨X, hX_comp, hX_attr, hX0_not_eq, _⟩ :=
    exists_nonEquilibrium_completeTrajectory_mem_attractor hσ hβ hρ
  let xTilde₀ : ℝ³ := X 0 + vec3 1 0 0
  have hdiff : ‖X 0 - xTilde₀‖ = 1 := by
    have hsq : ‖X 0 - xTilde₀‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_eq_sum_coords]; simp [xTilde₀]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hX_traj : IsLorenzTrajectory θ (Ici 0) X := hX_comp.isLorenzTrajectory (Ici 0)
  have hObs : ContinuousOn (fun s ↦ X s 1) (Ici 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn
      (fun s hs ↦ (hX_traj s hs).continuousWithinAt)
  exact ⟨X, xTilde₀, hX_comp, hX_attr, hX0_not_eq, hdiff,
    isYNudgedLorenzTrajectory_yNudgedLorenzGlobalSol hσ hβ
      (neg_one_lt_of_lorenzYMuThreshold_lt hσ hμ) hObs,
    tendsto_norm_sub_zero_yNudgedLorenzGlobalSol_of_attractor hσ hβ hμ hX_traj
      (fun t _ ↦ hX_attr t)⟩

end Papers.arxiv_2606_29291

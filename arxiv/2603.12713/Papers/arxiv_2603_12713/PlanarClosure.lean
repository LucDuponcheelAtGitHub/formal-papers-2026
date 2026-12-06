module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, Shihan Ban,
   "From Microscopic Damage to Macroscopic Games: A Dimensionality Reduction of Stem Cell
   Homeostasis", arXiv:2603.12713, https://arxiv.org/abs/2603.12713. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Papers.arxiv_2603_12713.BendixsonNoCycles

import PaperLib.Analysis.ODE.Compartmental
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Planar ODE Closure: Invariance, Global Well-Posedness, and Monotone Comparison

Formalization of the planar ODE closure under uniform terminally differentiated mortality
(`cor:uniform-death-closure`, `eq:reduced_balance`, `eq:M_balance`) together with cooperativity,
Kamke--Müller order comparison, and monotone subsolution/supersolution convergence on `[0, ∞)²`
for `arXiv:2603.12713`, inside `namespace Papers.arxiv_2603_12713`.

## Main declarations

* `reducedField_fst_add_snd`, `reducedField_boundary_inward`: exact total-mass balance identity
  $\dot M = \lambda_P(\bar W)\bar P - \delta\bar W$ and inward boundary signs on `[0, ∞)²`.
* `reducedField_totalMass_le_exp`, `reducedField_totalMass_le_exp_zero`,
  `reducedField_globalSol_totalMass_le_exp`: a priori exponential total-mass Grönwall bounds
  $M(t) \le M(0) e^{M_P t}$ and $M(t) \le M(0) e^{\hat\lambda_P t}$.
* `lipschitzOnWith_reducedField_box`, `locallyLipschitzOn_reducedField_nonnegQuad`,
  `continuousOn_reducedField_nonnegQuad`, `locallyLipschitz_reducedFieldOriginExt`: Lipschitz and
  continuity bounds on compact boxes, `[0, ∞)²`, and for the reflection extension.
* `reducedField_quadrant_nonneg_of_sol`, `reducedFieldOriginExt_quadrant_nonneg_of_sol`,
  `reducedField_openQuadrant_pos_of_sol`, `existsUnique_globalForwardODESol_reducedField`,
  `isGlobalForwardODESol_const_of_eq_zero`, `isGlobalForwardODESol_reducedFieldOriginExt`:
  forward invariance of `[0, ∞)²` and `(0, ∞)²` and global existence and uniqueness on `[0, ∞)`.
* `reducedField_fst_mono_snd`, `reducedField_snd_mono_fst`, `reducedField_comparison_Icc`,
  `reducedField_comparison`: quasimonotonicity (cooperativity) and Kamke--Müller comparison on
  `[0, ∞)²`.
* `tendsto_eq_of_monotone_reducedField`, `monotone_of_reducedField_pos`,
  `antitone_of_reducedField_neg`, `tendsto_of_monotone_bddAbove_reducedField`,
  `tendsto_of_antitone_reducedField`: equilibrium limits and monotone subsolution/supersolution
  convergence.
* `refHillCoeffs_globalForwardODESol`, `refHillCoeffs_comparison`: concrete non-vacuous
  instantiations for `(refHillCoeffs, refDelta)`.

## Source correspondence

* `subsec:closure_uniform_delta` (`cor:uniform-death-closure`, `eq:reduced_balance`,
  `eq:M_balance`, `arXiv:2603.12713`): `reducedField_fst_add_snd`, `reducedField_boundary_inward`,
  `reducedField_totalMass_le_exp`, `reducedField_totalMass_le_exp_zero`,
  `lipschitzOnWith_reducedField_box`, `reducedField_quadrant_nonneg_of_sol`,
  `reducedField_openQuadrant_pos_of_sol`, `existsUnique_globalForwardODESol_reducedField`.
* Cooperative comparison and monotone convergence infrastructure supporting
  `subsec:comp_feedback_global`: `reducedField_fst_mono_snd`, `reducedField_snd_mono_fst`,
  `reducedField_comparison`, `tendsto_eq_of_monotone_reducedField`,
  `monotone_of_reducedField_pos`, `antitone_of_reducedField_neg`.
-/

public section

namespace Papers.arxiv_2603_12713

open Filter Metric Set Topology
open scoped NNReal

/-! ### Private Clamping, Orthant-Invariance, Lipschitz, and Calculus Helpers -/

section PrivateHelpers

private noncomputable def clampBox {a b : ℝ} (hab : a ≤ b) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((Set.projIcc a b hab z.1 : ℝ), (Set.projIcc a b hab z.2 : ℝ))

private lemma clampBox_mem {a b : ℝ} (hab : a ≤ b) (z : ℝ × ℝ) :
    clampBox hab z ∈ Icc a b ×ˢ Icc a b :=
  ⟨(Set.projIcc a b hab z.1).2, (Set.projIcc a b hab z.2).2⟩

private lemma clampBox_eq_self {a b : ℝ} (hab : a ≤ b) {z : ℝ × ℝ}
    (hz : z ∈ Icc a b ×ˢ Icc a b) : clampBox hab z = z := by
  simp [clampBox, Set.projIcc_of_mem hab hz.1, Set.projIcc_of_mem hab hz.2]

private lemma lipschitzWith_one_clampBox {a b : ℝ} (hab : a ≤ b) :
    LipschitzWith 1 (clampBox hab) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Prod.dist_eq, clampBox]
  have h1 : dist (Set.projIcc a b hab x.1 : ℝ) (Set.projIcc a b hab y.1 : ℝ) ≤ dist x.1 y.1 := by
    simpa only [Subtype.dist_eq, NNReal.coe_one, one_mul] using
      (LipschitzWith.projIcc hab).dist_le_mul x.1 y.1
  have h2 : dist (Set.projIcc a b hab x.2 : ℝ) (Set.projIcc a b hab y.2 : ℝ) ≤ dist x.2 y.2 := by
    simpa only [Subtype.dist_eq, NNReal.coe_one, one_mul] using
      (LipschitzWith.projIcc hab).dist_le_mul x.2 y.2
  exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))

private noncomputable def prodToEucl : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then z.1 else z.2)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private lemma norm_prodToEucl_le (z : ℝ × ℝ) : ‖prodToEucl z‖ ≤ 2 * ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h1 : |z.1| ≤ ‖z‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have h2 : |z.2| ≤ ‖z‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have hsq1 : z.1 ^ 2 ≤ ‖z‖ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z.1]
  have hsq2 : z.2 ^ 2 ≤ ‖z‖ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z.2]
  change z.1 ^ 2 + z.2 ^ 2 ≤ (2 * ‖z‖) ^ 2
  nlinarith [sq_nonneg ‖z‖]

private lemma prod_nonneg_of_inward {v : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {L a b : ℝ} (hL : 0 ≤ L)
    {z : ℝ → ℝ × ℝ} (hz_cont : ContinuousOn z (Icc a b))
    (hz_deriv : ∀ t ∈ Ioo a b, HasDerivAt z (v t (z t)) t) (hza : 0 ≤ (z a).1 ∧ 0 ≤ (z a).2)
    (hv_lip : ∀ t ∈ Ioo a b, ∀ u w, ‖v t u - v t w‖ ≤ L * ‖u - w‖)
    (hv_inward : ∀ t ∈ Ioo a b, ∀ u : ℝ × ℝ, 0 ≤ u.1 → 0 ≤ u.2 →
      (u.1 = 0 → 0 ≤ (v t u).1) ∧ (u.2 = 0 → 0 ≤ (v t u).2)) :
    ∀ t ∈ Icc a b, 0 ≤ (z t).1 ∧ 0 ≤ (z t).2 := by
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ prodToEucl (z t)
  let vE : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t y ↦ prodToEucl (v t (y 0, y 1))
  have hx_nn : ∀ t ∈ Icc a b, x t ∈ ODE.nonnegOrthant (Fin 2) := by
    refine ODE.mem_nonnegOrthant_of_inward (v := vE) (L := 2 * L)
      (prodToEucl.continuous.comp_continuousOn hz_cont) (fun t ht ↦ ?_) (fun i ↦ ?_)
      (fun t ht y w ↦ ?_) (fun t ht y hy i hi ↦ ?_)
    · change HasDerivAt (prodToEucl ∘ z) (prodToEucl (v t (z t))) t
      exact prodToEucl.hasFDerivAt.comp_hasDerivAt t (hz_deriv t ht)
    · fin_cases i <;> [exact hza.1; exact hza.2]
    · rw [show vE t y - vE t w = prodToEucl (v t (y 0, y 1) - v t (w 0, w 1)) by
        simp [vE, map_sub]]
      have hpr : ‖((y 0, y 1) : ℝ × ℝ) - (w 0, w 1)‖ ≤ ‖y - w‖ := by
        rw [Prod.norm_def]
        exact max_le (PiLp.norm_apply_le (y - w) 0) (PiLp.norm_apply_le (y - w) 1)
      calc ‖prodToEucl (v t (y 0, y 1) - v t (w 0, w 1))‖
        _ ≤ 2 * ‖v t (y 0, y 1) - v t (w 0, w 1)‖ := norm_prodToEucl_le _
        _ ≤ 2 * (L * ‖((y 0, y 1) : ℝ × ℝ) - (w 0, w 1)‖) :=
            mul_le_mul_of_nonneg_left (hv_lip t ht _ _) zero_le_two
        _ ≤ (2 * L) * ‖y - w‖ := by nlinarith [hL, hpr]
    · have hin := hv_inward t ht (y 0, y 1) (hy 0) (hy 1)
      fin_cases i <;> [exact hin.1 hi; exact hin.2 hi]
  exact fun t ht ↦ ⟨hx_nn t ht 0, hx_nn t ht 1⟩

private lemma exp_weighted_antitoneOn {f : ℝ → ℝ} {c T : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_deriv : ∀ t ∈ Ioo 0 T, ∃ d : ℝ, HasDerivAt f d t ∧ d ≤ c * f t) :
    ∀ t ∈ Icc 0 T, f t ≤ f 0 * Real.exp (c * t) := by
  let φ : ℝ → ℝ := fun t ↦ f t * Real.exp (-c * t)
  have hφ_deriv : ∀ t ∈ Ioo 0 T, ∃ d : ℝ,
      HasDerivAt φ ((d - c * f t) * Real.exp (-c * t)) t ∧ d ≤ c * f t := fun t ht ↦ by
    obtain ⟨d, hd, hle⟩ := hf_deriv t ht
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s)) (-c * Real.exp (-c * t)) t := by
      simpa only [mul_one, mul_comm] using ((hasDerivAt_id' t).const_mul (-c)).exp
    exact ⟨d, (hd.fun_mul hexp).congr_deriv (by ring), hle⟩
  have hφ_anti : AntitoneOn φ (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (hf_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        obtain ⟨_, hd, _⟩ := hφ_deriv t ht
        exact hd.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        obtain ⟨_, hd, hle⟩ := hφ_deriv t ht
        rw [hd.deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (Real.exp_pos _).le)
  intro t ht
  have hle : f t * Real.exp (-c * t) ≤ f 0 := by
    simpa only [φ, mul_zero, Real.exp_zero, mul_one] using hφ_anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  calc f t = (f t * Real.exp (-c * t)) * Real.exp (c * t) := by
        rw [mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ f 0 * Real.exp (c * t) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

private lemma hasDerivAt_fst {z : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (hz : HasDerivAt z v t) :
    HasDerivAt (fun s ↦ (z s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hz

private lemma hasDerivAt_snd {z : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (hz : HasDerivAt z v t) :
    HasDerivAt (fun s ↦ (z s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hz

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ La Lb Ba Bb d : ℝ}
    (hLa : |a₁ - a₂| ≤ La * d) (hLb : |b₁ - b₂| ≤ Lb * d) (hBa : |a₂| ≤ Ba) (hBb : |b₁| ≤ Bb)
    (hLa_nn : 0 ≤ La * d) (hBa_nn : 0 ≤ Ba) : |a₁ * b₁ - a₂ * b₂| ≤ (La * Bb + Ba * Lb) * d := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  calc |(a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)|
    _ ≤ |(a₁ - a₂) * b₁| + |a₂ * (b₁ - b₂)| := abs_add_le _ _
    _ = |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| := by rw [abs_mul, abs_mul]
    _ ≤ (La * d) * Bb + Ba * (Lb * d) := add_le_add
        (mul_le_mul hLa hBb (abs_nonneg _) hLa_nn) (mul_le_mul hBa hLb (abs_nonneg _) hBa_nn)
    _ = (La * Bb + Ba * Lb) * d := by ring

private lemma lipschitzOnWith_reducedField_of_bounds {F : LineageFeedback} {δ R B₁ B₂ M_P M_R : ℝ}
    {L₁ L₂ L_P L_R : ℝ≥0} {s : Set ℝ} (hR : 0 ≤ R) (hs : ∀ a ∈ s, |a| ≤ R)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hMP : 0 ≤ M_P) (hMR : 0 ≤ M_R)
    (hp₁ : ∀ w ∈ s, |F.p₁ w| ≤ B₁) (hp₂ : ∀ w ∈ s, |F.p₂ w| ≤ B₂)
    (hlamP : ∀ w ∈ s, |F.«λP» w| ≤ M_P) (hlamR : ∀ p ∈ s, |F.«λR» p| ≤ M_R)
    (hL₁ : LipschitzOnWith L₁ F.p₁ s) (hL₂ : LipschitzOnWith L₂ F.p₂ s)
    (hLP : LipschitzOnWith L_P F.«λP» s) (hLR : LipschitzOnWith L_R F.«λR» s) :
    ∃ K : ℝ≥0, LipschitzOnWith K (reducedField F δ) (s ×ˢ s) := by
  let B : ℝ := 1 + B₁ + B₂
  let Kval : ℝ := (((L₁ : ℝ) + (L₂ : ℝ)) * M_P + B * (L_P : ℝ)) * R +
    B * M_P + (L_R : ℝ) * R + |δ| + M_R
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨⟨Kval, by positivity⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  set d : ℝ := dist x y
  have hd_nn : 0 ≤ d := dist_nonneg
  have hdx1 : |x.1 - y.1| ≤ 1 * d := by simp [d, Prod.dist_eq, Real.dist_eq]
  have hdx2 : |x.2 - y.2| ≤ 1 * d := by simp [d, Prod.dist_eq, Real.dist_eq]
  have h1l : |F.p₁ x.2 - F.p₁ y.2| ≤ (L₁ : ℝ) * d := by
    have h := hL₁.dist_le_mul x.2 hx.2 y.2 hy.2
    simp only [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hdx2]) L₁.2)
  have h2l : |F.p₂ x.2 - F.p₂ y.2| ≤ (L₂ : ℝ) * d := by
    have h := hL₂.dist_le_mul x.2 hx.2 y.2 hy.2
    simp only [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hdx2]) L₂.2)
  have hPl : |F.«λP» x.2 - F.«λP» y.2| ≤ (L_P : ℝ) * d := by
    have h := hLP.dist_le_mul x.2 hx.2 y.2 hy.2
    simp only [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hdx2]) L_P.2)
  have hRl : |F.«λR» x.1 - F.«λR» y.1| ≤ (L_R : ℝ) * d := by
    have h := hLR.dist_le_mul x.1 hx.1 y.1 hy.1
    simp only [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hdx1]) L_R.2)
  have hdiff_p : |(F.p₁ x.2 - F.p₂ x.2) - (F.p₁ y.2 - F.p₂ y.2)| ≤ ((L₁ : ℝ) + (L₂ : ℝ)) * d := by
    rw [show (F.p₁ x.2 - F.p₂ x.2) - (F.p₁ y.2 - F.p₂ y.2) =
      (F.p₁ x.2 - F.p₁ y.2) - (F.p₂ x.2 - F.p₂ y.2) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hRterm : |F.«λR» x.1 * x.2 - F.«λR» y.1 * y.2| ≤ ((L_R : ℝ) * R + M_R * 1) * d :=
    abs_mul_sub_mul_le hRl hdx2 (hlamR y.1 hy.1) (hs x.2 hx.2) (by positivity) hMR
  have hterm : ∀ (c : ℝ), |c| ≤ 1 →
      |(c + (F.p₁ x.2 - F.p₂ x.2)) * F.«λP» x.2 * x.1 -
        (c + (F.p₁ y.2 - F.p₂ y.2)) * F.«λP» y.2 * y.1| ≤
      ((((L₁ : ℝ) + (L₂ : ℝ)) * M_P + B * (L_P : ℝ)) * R + B * M_P * 1) * d := fun c hc ↦ by
    have ha_bd : |c + (F.p₁ y.2 - F.p₂ y.2)| ≤ B := by
      have h12 : |F.p₁ y.2 - F.p₂ y.2| ≤ B₁ + B₂ :=
        (abs_sub _ _).trans (add_le_add (hp₁ y.2 hy.2) (hp₂ y.2 hy.2))
      exact (abs_add_le _ _).trans (by dsimp only [B]; linarith)
    have ha_lip : |(c + (F.p₁ x.2 - F.p₂ x.2)) - (c + (F.p₁ y.2 - F.p₂ y.2))| ≤
        ((L₁ : ℝ) + (L₂ : ℝ)) * d := by simpa only [add_sub_add_left_eq_sub] using hdiff_p
    have hab := abs_mul_sub_mul_le ha_lip hPl ha_bd (hlamP x.2 hx.2) (by positivity) hB_nn
    have hab_bd : |(c + (F.p₁ y.2 - F.p₂ y.2)) * F.«λP» y.2| ≤ B * M_P := by
      rw [abs_mul]; exact mul_le_mul ha_bd (hlamP y.2 hy.2) (abs_nonneg _) hB_nn
    exact abs_mul_sub_mul_le hab hdx1 hab_bd (hs x.1 hx.1) (by positivity) (by positivity)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_le ?_ ?_
  · rw [reducedField_fst, reducedField_fst]
    have h0 := hterm 0 (by norm_num)
    simp only [zero_add, mul_one] at h0
    rw [show ((F.p₁ x.2 - F.p₂ x.2) * F.«λP» x.2 * x.1 + F.«λR» x.1 * x.2) -
        ((F.p₁ y.2 - F.p₂ y.2) * F.«λP» y.2 * y.1 + F.«λR» y.1 * y.2) =
        ((F.p₁ x.2 - F.p₂ x.2) * F.«λP» x.2 * x.1 - (F.p₁ y.2 - F.p₂ y.2) * F.«λP» y.2 * y.1) +
        (F.«λR» x.1 * x.2 - F.«λR» y.1 * y.2) by ring]
    exact (abs_add_le _ _).trans (by
      have hle := add_le_add h0 hRterm
      change _ ≤ Kval * d
      dsimp only [Kval]
      nlinarith [abs_nonneg δ, hd_nn])
  · rw [reducedField_snd, reducedField_snd]
    have h1 := hterm (-1) (by norm_num)
    have heq1 : ∀ w p, (1 - F.p₁ w + F.p₂ w) * F.«λP» w * p =
        -((-1 + (F.p₁ w - F.p₂ w)) * F.«λP» w * p) := fun _ _ ↦ by ring
    rw [heq1, heq1, show (-((-1 + (F.p₁ x.2 - F.p₂ x.2)) * F.«λP» x.2 * x.1) -
        (δ + F.«λR» x.1) * x.2) - (-((-1 + (F.p₁ y.2 - F.p₂ y.2)) * F.«λP» y.2 * y.1) -
        (δ + F.«λR» y.1) * y.2) = -(((-1 + (F.p₁ x.2 - F.p₂ x.2)) * F.«λP» x.2 * x.1 -
        (-1 + (F.p₁ y.2 - F.p₂ y.2)) * F.«λP» y.2 * y.1) +
        (δ * (x.2 - y.2) + (F.«λR» x.1 * x.2 - F.«λR» y.1 * y.2))) by ring, abs_neg]
    have hδt : |δ * (x.2 - y.2) + (F.«λR» x.1 * x.2 - F.«λR» y.1 * y.2)| ≤
        ((L_R : ℝ) * R + |δ| + M_R) * d := by
      have : |δ * (x.2 - y.2)| ≤ |δ| * d := by rw [abs_mul]; nlinarith [abs_nonneg δ, hdx2]
      exact (abs_add_le _ _).trans (by linarith)
    exact (abs_add_le _ _).trans (by
      have hle := add_le_add h1 hδt
      change _ ≤ Kval * d
      dsimp only [Kval]
      linarith)

private lemma lipschitzWith_reflNonnegExtend {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Ici 0)) : LipschitzWith L (reflNonnegExtend f) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  wlog hle : x ≤ y generalizing x y
  · simpa only [dist_comm] using this y x (le_of_not_ge hle)
  rcases le_or_gt 0 x with hx | hx
  · rw [reflNonnegExtend_of_nonneg f hx, reflNonnegExtend_of_nonneg f (hx.trans hle)]
    exact hf.dist_le_mul x hx y (hx.trans hle)
  · rcases le_or_gt 0 y with hy | hy
    · rw [reflNonnegExtend_of_neg f hx, reflNonnegExtend_of_nonneg f hy, Real.dist_eq, Real.dist_eq]
      have h1 := hf.dist_le_mul 0 le_rfl (-x) (neg_nonneg.mpr hx.le)
      have h2 := hf.dist_le_mul 0 le_rfl y hy
      simp only [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (neg_pos.mpr hx),
        abs_of_nonneg hy] at h1 h2
      rw [show 2 * f 0 - f (-x) - f y = (f 0 - f (-x)) + (f 0 - f y) by ring,
        abs_of_nonpos (sub_nonpos.mpr hle)]
      exact (abs_add_le _ _).trans (by linarith)
    · rw [reflNonnegExtend_of_neg f hx, reflNonnegExtend_of_neg f hy, Real.dist_eq, Real.dist_eq]
      have h1 := hf.dist_le_mul (-y) (neg_nonneg.mpr hy.le) (-x) (neg_nonneg.mpr hx.le)
      simp only [Real.dist_eq] at h1
      simpa only [show 2 * f 0 - f (-x) - (2 * f 0 - f (-y)) = f (-y) - f (-x) by ring,
        show -y - -x = x - y by ring] using h1

private lemma abs_reflNonnegExtend_le {f : ℝ → ℝ} {M : ℝ} (hM : ∀ t ≥ (0 : ℝ), |f t| ≤ M)
    (x : ℝ) : |reflNonnegExtend f x| ≤ 3 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl)
  rcases le_or_gt 0 x with hx | hx
  · rw [reflNonnegExtend_of_nonneg f hx]; linarith [hM x hx]
  · rw [reflNonnegExtend_of_neg f hx]
    have h1 := hM 0 le_rfl
    have h2 := hM (-x) (neg_nonneg.mpr hx.le)
    calc |2 * f 0 - f (-x)| ≤ |2 * f 0| + |f (-x)| := abs_sub _ _
      _ = 2 * |f 0| + |f (-x)| := by rw [abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 3 * M := by linarith

private lemma monotoneOn_Ici_of_small_step {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hstep : ∀ t ≥ (0 : ℝ), ∀ h ∈ Ico 0 ε, f t ≤ f (t + h)) : MonotoneOn f (Ici 0) := by
  have hnat : ∀ n : ℕ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t - s ≤ (n : ℝ) * (ε / 2) → f s ≤ f t := by
    intro n
    induction n with
    | zero => intro s t _ hst hle; rw [le_antisymm hst (by simpa using hle)]
    | succ n ih =>
      intro s t hs hst hle
      by_cases hsmall : t - s ≤ ε / 2
      · simpa only [add_sub_cancel] using hstep s hs (t - s) ⟨sub_nonneg.mpr hst, by linarith⟩
      · push Not at hsmall
        exact (hstep s hs (ε / 2) ⟨by linarith, by linarith⟩).trans
          (ih (s + ε / 2) t (by linarith) (by linarith) (by push_cast at hle; linarith))
  intro s hs t _ hst
  obtain ⟨n, hn⟩ := exists_nat_ge ((t - s) / (ε / 2))
  exact hnat n s t hs hst ((div_le_iff₀ (half_pos hε)).mp hn)

private lemma eventually_le_of_hasDerivWithinAt_pos {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivWithinAt f d (Ici 0) 0) (hd : 0 < d) :
    ∃ ε > (0 : ℝ), ∀ h ∈ Ico 0 ε, f 0 ≤ f h := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hf
  have hev := hf.eventually (Ioi_mem_nhds hd)
  rw [show (Ici (0 : ℝ) \ {0}) = Ioi 0 by ext x; simp [lt_iff_le_and_ne, ne_comm]] at hev
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨ε, hε, fun h hh ↦ ?_⟩
  rcases hh.1.eq_or_lt with rfl | hh_pos
  · exact le_rfl
  · have hsl : 0 < slope f 0 h := hsub
      ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh_pos]; exact hh.2, hh_pos⟩
    rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right hh_pos] at hsl; linarith

end PrivateHelpers

/-! ### Section 3.2: Planar ODE Total-Mass Bound, Quadrant Invariance, and Global Existence -/

section PlanarClosure

/-- Exact total-mass balance identity (`eq:M_balance`):
`(reducedField F δ z).1 + (reducedField F δ z).2 = λ_P(W̄) * P̄ - δ * W̄`. -/
theorem reducedField_fst_add_snd (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    (reducedField F δ z).1 + (reducedField F δ z).2 = F.«λP» z.2 * z.1 - δ * z.2 := by
  rw [reducedField_fst, reducedField_snd]; ring

/-- Inward-pointing boundary sign condition of `reducedField F δ` on the axes of `[0, ∞)²`
(`cor:uniform-death-closure`). -/
theorem reducedField_boundary_inward {F : LineageFeedback} [IsStandingFeedback F] (δ : ℝ)
    {z : ℝ × ℝ} (hz₁ : 0 ≤ z.1) (hz₂ : 0 ≤ z.2) :
    (z.1 = 0 → 0 ≤ (reducedField F δ z).1) ∧ (z.2 = 0 → 0 ≤ (reducedField F δ z).2) := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [reducedField_fst, h1, mul_zero, zero_add]
    exact mul_nonneg (IsStandingFeedback.«λR_nonneg» (F := F) 0 le_rfl) hz₂
  · rw [reducedField_snd, h2, mul_zero, sub_zero]
    have h12 : 0 ≤ 1 - F.p₁ 0 + F.p₂ 0 := by
      linarith [IsStandingFeedback.p₁_le_one (F := F) 0 le_rfl,
        IsStandingFeedback.p₂_nonneg (F := F) 0 le_rfl]
    exact mul_nonneg (mul_nonneg h12 (IsStandingFeedback.«λP_nonneg» (F := F) 0 le_rfl)) hz₁

/-- **A priori exponential total-mass bound (`eq:M_balance`)**: for any `0 ≤ δ`, uniform upper
bound `M_P ≥ 0` on `λ_P` over `[0, ∞)`, and continuous solution `z` of `reducedField F δ` on
`[0, T]` staying in `[0, ∞)²` on `(0, T)`, the total mass satisfies
`P̄(t) + W̄(t) ≤ (P̄(0) + W̄(0)) * exp (M_P * t)` for all `t ∈ [0, T]`. -/
theorem reducedField_totalMass_le_exp {F : LineageFeedback} {δ M_P T : ℝ} {z : ℝ → ℝ × ℝ}
    (hδ : 0 ≤ δ) (hM_nn : 0 ≤ M_P) (hM : ∀ w ≥ (0 : ℝ), F.«λP» w ≤ M_P)
    (hz_cont : ContinuousOn z (Icc 0 T)) (hz_quad : ∀ t ∈ Ioo 0 T, 0 ≤ (z t).1 ∧ 0 ≤ (z t).2)
    (hz_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt z (reducedField F δ (z t)) t) :
    ∀ t ∈ Icc 0 T, (z t).1 + (z t).2 ≤ ((z 0).1 + (z 0).2) * Real.exp (M_P * t) := by
  refine exp_weighted_antitoneOn (f := fun t ↦ (z t).1 + (z t).2)
    ((continuous_fst.comp_continuousOn hz_cont).add (continuous_snd.comp_continuousOn hz_cont))
    fun t ht ↦ ⟨(reducedField F δ (z t)).1 + (reducedField F δ (z t)).2,
      (hasDerivAt_fst (hz_deriv t ht)).add (hasDerivAt_snd (hz_deriv t ht)), ?_⟩
  rw [reducedField_fst_add_snd]
  have h1 := (hz_quad t ht).1
  have h2 := (hz_quad t ht).2
  nlinarith [mul_le_mul_of_nonneg_right (hM (z t).2 h2) h1]

/-- Specialization of `reducedField_totalMass_le_exp` when `λ_P(W̄) ≤ λ_P(0)` on `[0, ∞)`,
yielding `M(t) ≤ M(0) * exp (λ_P(0) * t)` as in `eq:M_balance`. -/
theorem reducedField_totalMass_le_exp_zero {F : LineageFeedback} [IsStandingFeedback F]
    {δ T : ℝ} {z : ℝ → ℝ × ℝ} (hδ : 0 ≤ δ) (hM : ∀ w ≥ (0 : ℝ), F.«λP» w ≤ F.«λP» 0)
    (hz_cont : ContinuousOn z (Icc 0 T)) (hz_quad : ∀ t ∈ Ioo 0 T, 0 ≤ (z t).1 ∧ 0 ≤ (z t).2)
    (hz_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt z (reducedField F δ (z t)) t) :
    ∀ t ∈ Icc 0 T, (z t).1 + (z t).2 ≤ ((z 0).1 + (z 0).2) * Real.exp (F.«λP» 0 * t) :=
  reducedField_totalMass_le_exp hδ (IsStandingFeedback.«λP_nonneg» (F := F) 0 le_rfl) hM
    hz_cont hz_quad hz_deriv

/-- Global-solution form of the a priori exponential total-mass bound on `[0, ∞)`. -/
theorem reducedField_globalSol_totalMass_le_exp {F : LineageFeedback} {δ M_P : ℝ}
    {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ} (hδ : 0 ≤ δ) (hM_nn : 0 ≤ M_P)
    (hM : ∀ w ≥ (0 : ℝ), F.«λP» w ≤ M_P)
    (hz : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z) :
    ∀ t ≥ (0 : ℝ), (z t).1 + (z t).2 ≤ (z₀.1 + z₀.2) * Real.exp (M_P * t) := fun t ht ↦ by
  have hloc := hz.restrict_Icc ht
  simpa only [hz.apply_zero] using reducedField_totalMass_le_exp hδ hM_nn hM hloc.continuousOn
    (fun s hs ↦ hz.mem_domain hs.1.le) (fun s hs ↦ hloc.hasDerivAt hs) t ⟨ht, le_rfl⟩

/-- Under `IsStandingFeedback F`, `reducedField F δ` is Lipschitz on every closed box
`[0, R] × [0, R]` (`0 ≤ R`). -/
theorem lipschitzOnWith_reducedField_box (F : LineageFeedback) [IsStandingFeedback F]
    (δ R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (reducedField F δ) (Icc 0 R ×ˢ Icc 0 R) := by
  obtain ⟨M_P, hM_P⟩ := IsStandingFeedback.«bdd_λP» (F := F)
  obtain ⟨M_R, hM_R⟩ := IsStandingFeedback.«bdd_λR» (F := F)
  obtain ⟨L₁, hL₁⟩ := IsStandingFeedback.lip_p₁ (F := F)
  obtain ⟨L₂, hL₂⟩ := IsStandingFeedback.lip_p₂ (F := F)
  obtain ⟨L_P, hL_P⟩ := IsStandingFeedback.«lip_λP» (F := F)
  obtain ⟨L_R, hL_R⟩ := IsStandingFeedback.«lip_λR» (F := F)
  exact lipschitzOnWith_reducedField_of_bounds hR
    (fun a ha ↦ by rw [abs_of_nonneg ha.1]; exact ha.2)
    zero_le_one zero_le_one
    ((IsStandingFeedback.«λP_nonneg» (F := F) 0 le_rfl).trans (hM_P 0 le_rfl))
    ((IsStandingFeedback.«λR_nonneg» (F := F) 0 le_rfl).trans (hM_R 0 le_rfl))
    (fun w hw ↦ by rw [abs_of_nonneg (IsStandingFeedback.p₁_nonneg (F := F) w hw.1)]
                   exact IsStandingFeedback.p₁_le_one (F := F) w hw.1)
    (fun w hw ↦ by rw [abs_of_nonneg (IsStandingFeedback.p₂_nonneg (F := F) w hw.1)]
                   exact IsStandingFeedback.p₂_le_one (F := F) w hw.1)
    (fun w hw ↦ by rw [abs_of_nonneg (IsStandingFeedback.«λP_nonneg» (F := F) w hw.1)]
                   exact hM_P w hw.1)
    (fun p hp ↦ by rw [abs_of_nonneg (IsStandingFeedback.«λR_nonneg» (F := F) p hp.1)]
                   exact hM_R p hp.1)
    (hL₁.mono Icc_subset_Ici_self) (hL₂.mono Icc_subset_Ici_self)
    (hL_P.mono Icc_subset_Ici_self) (hL_R.mono Icc_subset_Ici_self)

/-- Under `IsStandingFeedback F`, `reducedField F δ` is locally Lipschitz on the closed nonnegative
quadrant `[0, ∞)²`. -/
theorem locallyLipschitzOn_reducedField_nonnegQuad (F : LineageFeedback) [IsStandingFeedback F]
    (δ : ℝ) : LocallyLipschitzOn (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (reducedField F δ) := by
  intro z hz
  have hz1 : 0 ≤ z.1 := hz.1
  let R : ℝ := max z.1 z.2 + 1
  obtain ⟨K, hK⟩ := lipschitzOnWith_reducedField_box F δ R (by linarith [le_max_left z.1 z.2])
  refine ⟨K, Icc 0 R ×ˢ Icc 0 R, ?_, hK⟩
  have hz_mem : z ∈ Iio R ×ˢ Iio R :=
    ⟨by change z.1 < max z.1 z.2 + 1; linarith [le_max_left z.1 z.2],
     by change z.2 < max z.1 z.2 + 1; linarith [le_max_right z.1 z.2]⟩
  exact mem_of_superset (inter_mem_nhdsWithin _ ((isOpen_Iio.prod isOpen_Iio).mem_nhds hz_mem))
    fun _ hu ↦ ⟨⟨hu.1.1, (mem_Iio.mp hu.2.1).le⟩, ⟨hu.1.2, (mem_Iio.mp hu.2.2).le⟩⟩

/-- Continuity of `reducedField F δ` on `[0, ∞)²` under `IsStandingFeedback F`. -/
theorem continuousOn_reducedField_nonnegQuad (F : LineageFeedback) [IsStandingFeedback F]
    (δ : ℝ) : ContinuousOn (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
  have h1 : ContinuousOn (fun z : ℝ × ℝ ↦ z.1) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    continuous_fst.continuousOn
  have h2 : ContinuousOn (fun z : ℝ × ℝ ↦ z.2) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    continuous_snd.continuousOn
  have hp₁ := (IsStandingFeedback.continuousOn_p₁ (F := F)).comp h2 fun _ hz ↦ hz.2
  have hp₂ := (IsStandingFeedback.continuousOn_p₂ (F := F)).comp h2 fun _ hz ↦ hz.2
  have hlamP := (IsStandingFeedback.«continuousOn_λP» (F := F)).comp h2 fun _ hz ↦ hz.2
  have hlamR := (IsStandingFeedback.«continuousOn_λR» (F := F)).comp h1 fun _ hz ↦ hz.1
  exact (((((hp₁.sub hp₂).mul hlamP).mul h1).add (hlamR.mul h2)).prodMk
    ((((((continuousOn_const.sub hp₁).add hp₂).mul hlamP).mul h1).sub
      ((continuousOn_const.add hlamR).mul h2)))).congr fun z _ ↦ (reducedField_apply F δ z).symm

/-- Under `IsStandingFeedback F`, the reflection extension `reducedFieldOriginExt F δ` is locally
Lipschitz on all of `ℝ × ℝ`. -/
theorem locallyLipschitz_reducedFieldOriginExt (F : LineageFeedback) [IsStandingFeedback F]
    (δ : ℝ) : LocallyLipschitz (reducedFieldOriginExt F δ) := by
  obtain ⟨M_P, hM_P⟩ := IsStandingFeedback.«bdd_λP» (F := F)
  obtain ⟨M_R, hM_R⟩ := IsStandingFeedback.«bdd_λR» (F := F)
  obtain ⟨L₁, hL₁⟩ := IsStandingFeedback.lip_p₁ (F := F)
  obtain ⟨L₂, hL₂⟩ := IsStandingFeedback.lip_p₂ (F := F)
  obtain ⟨L_P, hL_P⟩ := IsStandingFeedback.«lip_λP» (F := F)
  obtain ⟨L_R, hL_R⟩ := IsStandingFeedback.«lip_λR» (F := F)
  let Fext : LineageFeedback := ⟨reflNonnegExtend F.p₁, reflNonnegExtend F.p₂,
    reflNonnegExtend F.«λP», reflNonnegExtend F.«λR»⟩
  have hMP_nn : 0 ≤ M_P := (IsStandingFeedback.«λP_nonneg» (F := F) 0 le_rfl).trans (hM_P 0 le_rfl)
  have hMR_nn : 0 ≤ M_R := (IsStandingFeedback.«λR_nonneg» (F := F) 0 le_rfl).trans (hM_R 0 le_rfl)
  intro z
  let R : ℝ := max |z.1| |z.2| + 1
  have hR : 0 ≤ R := by linarith [abs_nonneg z.1, le_max_left |z.1| |z.2|]
  obtain ⟨K, hK⟩ := lipschitzOnWith_reducedField_of_bounds (F := Fext) (δ := δ) (s := Icc (-R) R)
    hR (fun a ha ↦ abs_le.mpr ha) (by norm_num : (0 : ℝ) ≤ 3 * 1) (by norm_num : (0 : ℝ) ≤ 3 * 1)
    (by positivity : (0 : ℝ) ≤ 3 * M_P) (by positivity : (0 : ℝ) ≤ 3 * M_R)
    (fun w _ ↦ abs_reflNonnegExtend_le (fun t ht ↦ by
      rw [abs_of_nonneg (IsStandingFeedback.p₁_nonneg (F := F) t ht)]
      exact IsStandingFeedback.p₁_le_one (F := F) t ht) w)
    (fun w _ ↦ abs_reflNonnegExtend_le (fun t ht ↦ by
      rw [abs_of_nonneg (IsStandingFeedback.p₂_nonneg (F := F) t ht)]
      exact IsStandingFeedback.p₂_le_one (F := F) t ht) w)
    (fun w _ ↦ abs_reflNonnegExtend_le (fun t ht ↦ by
      rw [abs_of_nonneg (IsStandingFeedback.«λP_nonneg» (F := F) t ht)]; exact hM_P t ht) w)
    (fun p _ ↦ abs_reflNonnegExtend_le (fun t ht ↦ by
      rw [abs_of_nonneg (IsStandingFeedback.«λR_nonneg» (F := F) t ht)]; exact hM_R t ht) p)
    (lipschitzWith_reflNonnegExtend hL₁).lipschitzOnWith
    (lipschitzWith_reflNonnegExtend hL₂).lipschitzOnWith
    (lipschitzWith_reflNonnegExtend hL_P).lipschitzOnWith
    (lipschitzWith_reflNonnegExtend hL_R).lipschitzOnWith
  have hz_mem : z ∈ Ioo (-R) R ×ˢ Ioo (-R) R :=
    ⟨⟨by linarith [neg_abs_le z.1, le_max_left |z.1| |z.2|],
      by linarith [le_abs_self z.1, le_max_left |z.1| |z.2|]⟩,
     ⟨by linarith [neg_abs_le z.2, le_max_right |z.1| |z.2|],
      by linarith [le_abs_self z.2, le_max_right |z.1| |z.2|]⟩⟩
  exact ⟨K, Icc (-R) R ×ˢ Icc (-R) R, mem_of_superset
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz_mem)
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self), hK⟩

/-- **Forward invariance of `[0, ∞)²` (`cor:uniform-death-closure`)**: for any locally Lipschitz
extension `v` agreeing with `reducedField F δ` on `[0, ∞)²`, every continuous solution `z` of
`z' = v (z t)` on `[0, T]` with `z 0 ∈ [0, ∞)²` remains in `[0, ∞)²` for all `t ∈ [0, T]`. -/
theorem reducedField_quadrant_nonneg_of_sol {F : LineageFeedback} [IsStandingFeedback F]
    {δ T : ℝ} {v : ℝ × ℝ → ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hv_eq : ∀ u : ℝ × ℝ, 0 ≤ u.1 → 0 ≤ u.2 → v u = reducedField F δ u)
    (hv_lip : LocallyLipschitz v) (hz_cont : ContinuousOn z (Icc 0 T))
    (hz_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt z (v (z t)) t) (hz₀ : 0 ≤ (z 0).1 ∧ 0 ≤ (z 0).2) :
    ∀ t ∈ Icc 0 T, 0 ≤ (z t).1 ∧ 0 ≤ (z t).2 := by
  by_cases hT : 0 ≤ T
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
    let R : ℝ := max C 0
    have hR : 0 ≤ R := le_max_right C 0
    have hnegR : -R ≤ R := by linarith
    obtain ⟨K, hK⟩ := hv_lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-R) R ×ˢ Icc (-R) R))
    let vR : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ u ↦ v (clampBox hnegR u)
    have hz_box : ∀ t ∈ Icc 0 T, z t ∈ Icc (-R) R ×ˢ Icc (-R) R := fun t ht ↦ by
      have hbd : ‖z t‖ ≤ R := (hC t ht).trans (le_max_left C 0)
      have h1 : |(z t).1| ≤ ‖z t‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
      have h2 : |(z t).2| ≤ ‖z t‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
      exact ⟨abs_le.mp (h1.trans hbd), abs_le.mp (h2.trans hbd)⟩
    refine prod_nonneg_of_inward (v := vR) (L := K) K.2 hz_cont (fun t ht ↦ ?_) hz₀
      (fun _ _ u w ↦ ?_) (fun t _ u hu₁ hu₂ ↦ ?_)
    · simpa only [vR, clampBox_eq_self hnegR (hz_box t (Ioo_subset_Icc_self ht))] using
        hz_deriv t ht
    · rw [← dist_eq_norm, ← dist_eq_norm]
      have h1 := hK.dist_le_mul _ (clampBox_mem hnegR u) _ (clampBox_mem hnegR w)
      have h2 := (lipschitzWith_one_clampBox hnegR).dist_le_mul u w
      simp only [NNReal.coe_one, one_mul] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
    · have h0m : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR⟩
      have hcl₁ : 0 ≤ (clampBox hnegR u).1 := by
        have h : (Set.projIcc (-R) R hnegR 0 : ℝ) ≤ (Set.projIcc (-R) R hnegR u.1 : ℝ) :=
          Set.monotone_projIcc hnegR hu₁
        simpa only [clampBox, Set.projIcc_of_mem hnegR h0m] using h
      have hcl₂ : 0 ≤ (clampBox hnegR u).2 := by
        have h : (Set.projIcc (-R) R hnegR 0 : ℝ) ≤ (Set.projIcc (-R) R hnegR u.2 : ℝ) :=
          Set.monotone_projIcc hnegR hu₂
        simpa only [clampBox, Set.projIcc_of_mem hnegR h0m] using h
      have hin := reducedField_boundary_inward (F := F) δ hcl₁ hcl₂
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · rw [show vR t u = reducedField F δ (clampBox hnegR u) from hv_eq _ hcl₁ hcl₂]
        exact hin.1 (by simp [clampBox, h1, Set.projIcc_of_mem hnegR h0m])
      · rw [show vR t u = reducedField F δ (clampBox hnegR u) from hv_eq _ hcl₁ hcl₂]
        exact hin.2 (by simp [clampBox, h2, Set.projIcc_of_mem hnegR h0m])
  · exact fun _ ht ↦ False.elim (hT (ht.1.trans ht.2))

/-- Forward invariance of `[0, ∞)²` specialized to `reducedFieldOriginExt F δ`. -/
theorem reducedFieldOriginExt_quadrant_nonneg_of_sol {F : LineageFeedback} [IsStandingFeedback F]
    {δ T : ℝ} {z : ℝ → ℝ × ℝ} (hz_cont : ContinuousOn z (Icc 0 T))
    (hz_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt z (reducedFieldOriginExt F δ (z t)) t)
    (hz₀ : 0 ≤ (z 0).1 ∧ 0 ≤ (z 0).2) : ∀ t ∈ Icc 0 T, 0 ≤ (z t).1 ∧ 0 ≤ (z t).2 :=
  reducedField_quadrant_nonneg_of_sol
    (fun _ h1 h2 ↦ reducedFieldOriginExt_eq_reducedField F δ h1 h2)
    (locallyLipschitz_reducedFieldOriginExt F δ) hz_cont hz_deriv hz₀

/-- **Strict forward invariance of the open quadrant `(0, ∞)²`**: under `IsStandingFeedback F`,
any global forward ODE solution of `reducedField F δ` in `[0, ∞)²` starting in `(0, ∞)²` remains
strictly in `(0, ∞)²` for all `t ≥ 0`. -/
theorem reducedField_openQuadrant_pos_of_sol {F : LineageFeedback} [IsStandingFeedback F]
    {δ : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z)
    (hz₁ : 0 < z₀.1) (hz₂ : 0 < z₀.2) : ∀ t ≥ (0 : ℝ), 0 < (z t).1 ∧ 0 < (z t).2 := by
  obtain ⟨M_P, hM_P⟩ := IsStandingFeedback.«bdd_λP» (F := F)
  obtain ⟨M_R, hM_R⟩ := IsStandingFeedback.«bdd_λR» (F := F)
  intro t ht
  have hloc := hz.restrict_Icc ht
  refine ⟨?_, ?_⟩
  · have h1 := exp_weighted_antitoneOn (f := fun s ↦ -(z s).1) (c := -M_P) (T := t)
      (continuous_fst.comp_continuousOn hloc.continuousOn).neg (fun s hs ↦ by
        refine ⟨-(reducedField F δ (z s)).1, (hasDerivAt_fst (hloc.hasDerivAt hs)).neg, ?_⟩
        rw [reducedField_fst, neg_mul_neg]
        have hs1 : 0 ≤ (z s).1 := (hz.mem_domain hs.1.le).1
        have hs2 : 0 ≤ (z s).2 := (hz.mem_domain hs.1.le).2
        have hp := (abs_le.mp (IsStandingFeedback.abs_p₁_sub_p₂_le_one (F := F) (z s).2 hs2)).1
        have hlamP := IsStandingFeedback.«λP_nonneg» (F := F) (z s).2 hs2
        have hlamR := IsStandingFeedback.«λR_nonneg» (F := F) (z s).1 hs1
        have hcoef : -M_P ≤ (F.p₁ (z s).2 - F.p₂ (z s).2) * F.«λP» (z s).2 := by
          have h1 : -F.«λP» (z s).2 ≤ (F.p₁ (z s).2 - F.p₂ (z s).2) * F.«λP» (z s).2 := by nlinarith
          linarith [hM_P (z s).2 hs2]
        have hmul := mul_le_mul_of_nonneg_right hcoef hs1
        rw [neg_mul] at hmul
        linarith [hmul, mul_nonneg hlamR hs2]) t ⟨ht, le_rfl⟩
    rw [hz.apply_zero] at h1
    linarith [mul_pos hz₁ (Real.exp_pos (-M_P * t))]
  · have h2 := exp_weighted_antitoneOn (f := fun s ↦ -(z s).2) (c := -(δ + M_R)) (T := t)
      (continuous_snd.comp_continuousOn hloc.continuousOn).neg (fun s hs ↦ by
        refine ⟨-(reducedField F δ (z s)).2, (hasDerivAt_snd (hloc.hasDerivAt hs)).neg, ?_⟩
        rw [reducedField_snd, neg_mul_neg]
        have hs1 : 0 ≤ (z s).1 := (hz.mem_domain hs.1.le).1
        have hs2 : 0 ≤ (z s).2 := (hz.mem_domain hs.1.le).2
        have hterm : 0 ≤ (1 - F.p₁ (z s).2 + F.p₂ (z s).2) * F.«λP» (z s).2 * (z s).1 :=
          mul_nonneg (mul_nonneg (by linarith [IsStandingFeedback.p₁_le_one (F := F) (z s).2 hs2,
            IsStandingFeedback.p₂_nonneg (F := F) (z s).2 hs2])
            (IsStandingFeedback.«λP_nonneg» (F := F) (z s).2 hs2)) hs1
        have hmul := mul_le_mul_of_nonneg_right (hM_R (z s).1 hs1) hs2
        linarith [hterm, hmul]) t ⟨ht, le_rfl⟩
    rw [hz.apply_zero] at h2
    linarith [mul_pos hz₂ (Real.exp_pos (-(δ + M_R) * t))]

private lemma exists_localForwardODESol_reducedField {F : LineageFeedback} [IsStandingFeedback F]
    {δ T : ℝ} (hδ : 0 ≤ δ) (hT : 0 ≤ T) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :
    ∃ z : ℝ → ℝ × ℝ, ODE.IsLocalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
      z₀ T z := by
  obtain ⟨M_P, hM_P⟩ := IsStandingFeedback.«bdd_λP» (F := F)
  have hMP_nn : 0 ≤ M_P := (IsStandingFeedback.«λP_nonneg» (F := F) 0 le_rfl).trans (hM_P 0 le_rfl)
  have hz₀1 : 0 ≤ z₀.1 := hz₀.1; have hz₀2 : 0 ≤ z₀.2 := hz₀.2
  let R : ℝ := (z₀.1 + z₀.2 + 1) * Real.exp (M_P * T)
  have hR_pos : 0 < R := mul_pos (by linarith) (Real.exp_pos _)
  obtain ⟨K, hK⟩ := lipschitzOnWith_reducedField_box F δ R hR_pos.le
  let vC : ℝ × ℝ → ℝ × ℝ := fun u ↦ reducedField F δ (clampBox hR_pos.le u)
  have hvC_lip : LipschitzWith K vC := LipschitzWith.of_dist_le_mul fun u w ↦
    (hK.dist_le_mul _ (clampBox_mem hR_pos.le u) _ (clampBox_mem hR_pos.le w)).trans <|
      mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one, one_mul] using
        (lipschitzWith_one_clampBox hR_pos.le).dist_le_mul u w) K.2
  obtain ⟨z, hz_cont, hz_0, hz_dIcc, hz_dIoo, -, -⟩ := ODE.existsUnique_sol_on_Icc_of_lipschitz
    (v := fun _ ↦ vC) hT (fun _ ↦ continuousOn_const) (fun _ _ ↦ hvC_lip) z₀
  have hz_quad : ∀ t ∈ Icc 0 T, 0 ≤ (z t).1 ∧ 0 ≤ (z t).2 := by
    refine prod_nonneg_of_inward (v := fun _ ↦ vC) (L := K) K.2 hz_cont hz_dIoo (hz_0 ▸ hz₀)
      (fun _ _ u w ↦ hvC_lip.norm_sub_le u w) fun _ _ u _ _ ↦ ?_
    have hcl := clampBox_mem hR_pos.le u
    have hin := reducedField_boundary_inward (F := F) δ hcl.1.1 hcl.2.1
    exact ⟨fun h1 ↦ hin.1 (by simp [clampBox, h1, Set.projIcc_left]),
      fun h2 ↦ hin.2 (by simp [clampBox, h2, Set.projIcc_left])⟩
  have hz_mass : ∀ t ∈ Icc 0 T, (z t).1 + (z t).2 ≤ (z₀.1 + z₀.2) * Real.exp (M_P * t) := fun t ht ↦
    hz_0 ▸ exp_weighted_antitoneOn (f := fun s ↦ (z s).1 + (z s).2) (c := M_P) (T := T)
      ((continuous_fst.comp_continuousOn hz_cont).add (continuous_snd.comp_continuousOn hz_cont))
      (fun s hs ↦ by
        refine ⟨(vC (z s)).1 + (vC (z s)).2,
          (hasDerivAt_fst (hz_dIoo s hs)).add (hasDerivAt_snd (hz_dIoo s hs)), ?_⟩
        dsimp only [vC]; rw [reducedField_fst_add_snd]
        have hq := hz_quad s (Ioo_subset_Icc_self hs)
        have hcl := clampBox_mem hR_pos.le (z s)
        have hu1_le : (clampBox hR_pos.le (z s)).1 ≤ (z s).1 := by
          change max 0 (min R (z s).1) ≤ (z s).1; exact max_le hq.1 (min_le_right R (z s).1)
        nlinarith [mul_le_mul_of_nonneg_right (hM_P _ hcl.2.1) hcl.1.1,
          mul_nonneg hδ hcl.2.1, mul_nonneg hMP_nn hq.2]) t ht
  have hz_box : ∀ t ∈ Icc 0 T, z t ∈ Icc 0 R ×ˢ Icc 0 R := fun t ht ↦ by
    have hq := hz_quad t ht
    have hexp : Real.exp (M_P * t) ≤ Real.exp (M_P * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hMP_nn)
    have hleR : (z t).1 + (z t).2 ≤ R := by
      calc (z t).1 + (z t).2 ≤ (z₀.1 + z₀.2) * Real.exp (M_P * t) := hz_mass t ht
        _ ≤ (z₀.1 + z₀.2) * Real.exp (M_P * T) := mul_le_mul_of_nonneg_left hexp (by linarith)
        _ ≤ R := by dsimp only [R]; linarith [Real.exp_pos (M_P * T)]
    exact ⟨⟨hq.1, by linarith⟩, ⟨hq.2, by linarith⟩⟩
  exact ⟨z, hT, hz_0, fun t ht ↦ hz_quad t ht, fun t ht ↦ by
    have hveq : vC (z t) = reducedField F δ (z t) := by
      dsimp only [vC]; rw [clampBox_eq_self hR_pos.le (hz_box t ht)]
    exact hveq ▸ hz_dIcc t ht⟩

/-- **Global existence, uniqueness, and forward invariance (`cor:uniform-death-closure`)**:
for any `IsStandingFeedback F`, `0 ≤ δ`, and initial state `z₀ ∈ [0, ∞)²`, there exists a unique
global forward ODE solution `z : ℝ → ℝ × ℝ` of `reducedField F δ` on `[0, ∞)` staying in
`[0, ∞)²`, differentiable for all `t > 0`, and staying strictly in `(0, ∞)²` whenever
`z₀ ∈ (0, ∞)²`. -/
theorem existsUnique_globalForwardODESol_reducedField {F : LineageFeedback}
    [IsStandingFeedback F] {δ : ℝ} (hδ : 0 ≤ δ) {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :
    ∃ z : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z ∧
      (∀ t > (0 : ℝ), HasDerivAt z (reducedField F δ (z t)) t) ∧
      (0 < z₀.1 → 0 < z₀.2 → ∀ t ≥ (0 : ℝ), 0 < (z t).1 ∧ 0 < (z t).2) ∧
      ∀ y : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ y →
        EqOn y z (Ici 0) := by
  classical
  let Ω : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0
  have hlip : LocallyLipschitzOn Ω (reducedField F δ) :=
    locallyLipschitzOn_reducedField_nonnegQuad F δ
  choose zN hzN using fun n : ℕ ↦
    exists_localForwardODESol_reducedField (F := F) hδ (Nat.cast_nonneg n) hz₀
  have hagree : ∀ {m n : ℕ}, m ≤ n → EqOn (zN m) (zN n) (Icc 0 (m : ℝ)) := fun {m n} hmn ↦
    ODE.eqOn_Icc_of_locallyLipschitzOn hlip (hzN m)
      ((hzN n).restrict_Icc (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn))
  let z : ℝ → ℝ × ℝ := fun t ↦ zN (⌈max t 0⌉₊ + 1) t
  have hz_eq : ∀ (n : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) n → z t = zN n t := fun n t ht ↦ by
    let m : ℕ := ⌈max t 0⌉₊ + 1
    have htm : t ∈ Icc (0 : ℝ) m :=
      ⟨ht.1, (le_max_left t 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))⟩
    exact (le_total m n).elim (fun h ↦ hagree h htm) (fun h ↦ (hagree h ht).symm)
  have hlt : ∀ t : ℝ, t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := fun t ↦
    (Nat.le_ceil t).trans_lt (by exact_mod_cast Nat.lt_succ_self ⌈t⌉₊)
  have hz_global : ODE.IsGlobalForwardODESol (reducedField F δ) Ω z₀ z := by
    refine ⟨by rw [hz_eq 0 ⟨le_rfl, Nat.cast_nonneg 0⟩, (hzN 0).apply_zero],
      fun t ht ↦ by
        rw [hz_eq (⌈t⌉₊ + 1) ⟨ht, (hlt t).le⟩]; exact (hzN _).mem_domain ⟨ht, (hlt t).le⟩,
      fun t ht ↦ ?_⟩
    let n : ℕ := ⌈t⌉₊ + 1
    have hxt : z t = zN n t := hz_eq n ⟨ht, (hlt t).le⟩
    rw [hxt]
    exact ((hzN n).hasDerivWithinAt ⟨ht, (hlt t).le⟩ |>.congr (fun _ hs ↦ hz_eq n hs)
      hxt).mono_of_mem_nhdsWithin (mem_of_superset
        (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (hlt t))) fun _ hs ↦ ⟨hs.1, hs.2.le⟩)
  exact ⟨z, hz_global, fun t ht ↦ hz_global.hasDerivAt ht,
    fun h1 h2 ↦ reducedField_openQuadrant_pos_of_sol hz_global h1 h2,
    fun y hy ↦ ODE.eqOn_Ici_of_locallyLipschitzOn hlip hy hz_global⟩

/-- Any equilibrium `z₀ ∈ [0, ∞)²` of `reducedField F δ` yields a constant global forward ODE
solution. -/
theorem isGlobalForwardODESol_const_of_eq_zero {F : LineageFeedback} {δ : ℝ} {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (heq : reducedField F δ z₀ = 0) :
    ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ (fun _ ↦ z₀) :=
  ⟨rfl, fun _ _ ↦ hz₀, fun t _ ↦ by rw [heq]; exact (hasDerivAt_const t z₀).hasDerivWithinAt⟩

/-- Every global forward ODE solution of `reducedField F δ` in `[0, ∞)²` is also a global forward
ODE solution of `reducedFieldOriginExt F δ` on `Set.univ`. -/
theorem isGlobalForwardODESol_reducedFieldOriginExt {F : LineageFeedback} {δ : ℝ}
    {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z) :
    ODE.IsGlobalForwardODESol (reducedFieldOriginExt F δ) univ z₀ z :=
  ⟨hz.apply_zero, fun _ _ ↦ mem_univ _, fun t ht ↦ by
    have hq := hz.mem_domain ht
    rw [reducedFieldOriginExt_eq_reducedField F δ hq.1 hq.2]; exact hz.hasDerivWithinAt ht⟩

end PlanarClosure

/-! ### Cooperativity and Kamke--Müller Comparison on `[0, ∞)²` -/

section CooperativeComparison

private lemma diffGap_antitoneOn_Ici {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] : AntitoneOn F.diffGap (Ici 0) := by
  have hcont : ContinuousOn F.diffGap (Ici 0) :=
    ((IsStandingFeedback.continuousOn_p₂ (F := F)).sub
      (IsStandingFeedback.continuousOn_p₁ (F := F))).congr
      fun w _ ↦ (LineageFeedback.diffGap_apply F w).symm
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont (fun w hw ↦ ?_)
    (fun w hw ↦ by
      rw [interior_Ici] at hw
      exact (IsCompensatoryFeedback.deriv_diffGap_neg' (F := F) w hw).le)
  rw [interior_Ici] at hw
  have hp₁ := (IsCompensatoryFeedback.differentiableOn_p₁ (F := F) w hw).differentiableAt
    (Ioi_mem_nhds hw)
  have hp₂ := (IsCompensatoryFeedback.differentiableOn_p₂ (F := F) w hw).differentiableAt
    (Ioi_mem_nhds hw)
  rw [show F.diffGap = fun t ↦ F.p₂ t - F.p₁ t from funext (LineageFeedback.diffGap_apply F)]
  exact (hp₂.sub hp₁).differentiableWithinAt

/-- **Off-diagonal cooperativity (first coordinate)**: under `IsStandingFeedback F`,
`IsCompensatoryFeedback F`, and antitone `λ_P` on `[0, ∞)`, `W̄ ↦ (reducedField F δ (P̄, W̄)).1` is
monotone nondecreasing on `[0, ∞)` for every `P̄ ≥ 0`. -/
theorem reducedField_fst_mono_snd {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] (hlamP : AntitoneOn F.«λP» (Ici 0)) (δ : ℝ)
    {p w₁ w₂ : ℝ} (hp : 0 ≤ p) (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) :
    (reducedField F δ (p, w₁)).1 ≤ (reducedField F δ (p, w₂)).1 := by
  have hw₂ : 0 ≤ w₂ := hw₁.trans hw
  rw [reducedField_fst, reducedField_fst]
  have hΔ_le : F.diffGap w₂ ≤ F.diffGap w₁ := diffGap_antitoneOn_Ici (F := F) hw₁ hw₂ hw
  have hΔ₂_nn : 0 ≤ F.diffGap w₂ := hw₂.eq_or_lt.elim
    (fun h0 ↦ h0 ▸ (IsCompensatoryFeedback.diffGap_pos' (F := F) 1 zero_lt_one).le.trans
      (diffGap_antitoneOn_Ici (F := F) le_rfl zero_le_one zero_le_one))
    (fun hpos ↦ (IsCompensatoryFeedback.diffGap_pos' (F := F) w₂ hpos).le)
  have hprod : F.diffGap w₂ * F.«λP» w₂ ≤ F.diffGap w₁ * F.«λP» w₁ :=
    mul_le_mul hΔ_le (hlamP hw₁ hw₂ hw) (IsStandingFeedback.«λP_nonneg» (F := F) w₂ hw₂)
      (hΔ₂_nn.trans hΔ_le)
  have h1 : F.p₁ w₁ - F.p₂ w₁ = -F.diffGap w₁ := by rw [LineageFeedback.diffGap_apply]; ring
  have h2 : F.p₁ w₂ - F.p₂ w₂ = -F.diffGap w₂ := by rw [LineageFeedback.diffGap_apply]; ring
  rw [h1, h2]
  nlinarith [mul_le_mul_of_nonneg_left hw (IsStandingFeedback.«λR_nonneg» (F := F) p hp)]

/-- **Off-diagonal cooperativity (second coordinate)**: under `IsStandingFeedback F` and antitone
`λ_R` on `[0, ∞)`, `P̄ ↦ (reducedField F δ (P̄, W̄)).2` is monotone nondecreasing on `[0, ∞)` for
every `W̄ ≥ 0`. -/
theorem reducedField_snd_mono_fst {F : LineageFeedback} [IsStandingFeedback F]
    (hlamR : AntitoneOn F.«λR» (Ici 0)) (δ : ℝ)
    {w p₁ p₂ : ℝ} (hw : 0 ≤ w) (hp₁ : 0 ≤ p₁) (hp : p₁ ≤ p₂) :
    (reducedField F δ (p₁, w)).2 ≤ (reducedField F δ (p₂, w)).2 := by
  rw [reducedField_snd, reducedField_snd]
  have hcoef : 0 ≤ (1 - F.p₁ w + F.p₂ w) * F.«λP» w :=
    mul_nonneg (by linarith [IsStandingFeedback.p₁_le_one (F := F) w hw,
      IsStandingFeedback.p₂_nonneg (F := F) w hw]) (IsStandingFeedback.«λP_nonneg» (F := F) w hw)
  nlinarith [mul_le_mul_of_nonneg_left hp hcoef, hlamR hp₁ (hp₁.trans hp) hp]

/-- **Kamke--Müller comparison on `[0, T]`**: under `IsStandingFeedback F`,
`IsCompensatoryFeedback F`, and antitone `λ_P, λ_R` on `[0, ∞)`, solutions of `reducedField F δ`
in `[0, ∞)²` preserve the componentwise order on `[0, T]`. -/
theorem reducedField_comparison_Icc {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] (hlamP : AntitoneOn F.«λP» (Ici 0))
    (hlamR : AntitoneOn F.«λR» (Ici 0)) {δ T : ℝ} {z₁ z₂ : ℝ → ℝ × ℝ}
    (hz₁_cont : ContinuousOn z₁ (Icc 0 T)) (hz₂_cont : ContinuousOn z₂ (Icc 0 T))
    (hz₁_quad : ∀ t ∈ Icc 0 T, 0 ≤ (z₁ t).1 ∧ 0 ≤ (z₁ t).2)
    (hz₂_quad : ∀ t ∈ Icc 0 T, 0 ≤ (z₂ t).1 ∧ 0 ≤ (z₂ t).2)
    (hz₁_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt z₁ (reducedField F δ (z₁ t)) t)
    (hz₂_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt z₂ (reducedField F δ (z₂ t)) t)
    (hinit : (z₁ 0).1 ≤ (z₂ 0).1 ∧ (z₁ 0).2 ≤ (z₂ 0).2) :
    ∀ t ∈ Icc 0 T, (z₁ t).1 ≤ (z₂ t).1 ∧ (z₁ t).2 ≤ (z₂ t).2 := by
  by_cases hT : 0 ≤ T
  · obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hz₁_cont
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hz₂_cont
    let R : ℝ := max (max C₁ C₂) 0
    have hR : 0 ≤ R := le_max_right _ 0
    obtain ⟨K, hK⟩ := lipschitzOnWith_reducedField_box F δ R hR
    have hbox : ∀ (z : ℝ → ℝ × ℝ) (C : ℝ), (∀ t ∈ Icc 0 T, ‖z t‖ ≤ C) → C ≤ R →
        (∀ t ∈ Icc 0 T, 0 ≤ (z t).1 ∧ 0 ≤ (z t).2) →
        ∀ t ∈ Icc 0 T, z t ∈ Icc 0 R ×ˢ Icc 0 R := fun z C hC hCR hq t ht ↦ by
      have h1 : |(z t).1| ≤ ‖z t‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
      have h2 : |(z t).2| ≤ ‖z t‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
      exact ⟨⟨(hq t ht).1, (le_abs_self _).trans (h1.trans ((hC t ht).trans hCR))⟩,
        ⟨(hq t ht).2, (le_abs_self _).trans (h2.trans ((hC t ht).trans hCR))⟩⟩
    have hbox₁ := hbox z₁ C₁ hC₁ ((le_max_left C₁ C₂).trans (le_max_left _ 0)) hz₁_quad
    have hbox₂ := hbox z₂ C₂ hC₂ ((le_max_right C₁ C₂).trans (le_max_left _ 0)) hz₂_quad
    let v : ℝ → (ℝ × ℝ) → (ℝ × ℝ) :=
      fun t u ↦ reducedField F δ (clampBox hR (z₁ t + u)) - reducedField F δ (z₁ t)
    have hd_nn : ∀ t ∈ Icc 0 T, 0 ≤ (z₂ t - z₁ t).1 ∧ 0 ≤ (z₂ t - z₁ t).2 := by
      refine prod_nonneg_of_inward (v := v) (L := K) K.2 (hz₂_cont.sub hz₁_cont)
        (fun t ht ↦ ?_) ⟨sub_nonneg.mpr hinit.1, sub_nonneg.mpr hinit.2⟩
        (fun t _ u w ↦ ?_) (fun t ht u hu₁ hu₂ ↦ ?_)
      · have hveq : v t (z₂ t - z₁ t) = reducedField F δ (z₂ t) - reducedField F δ (z₁ t) := by
          dsimp only [v]
          rw [add_sub_cancel, clampBox_eq_self hR (hbox₂ t (Ioo_subset_Icc_self ht))]
        exact hveq ▸ (hz₂_deriv t ht).sub (hz₁_deriv t ht)
      · dsimp only [v]; rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm]
        have h1 := hK.dist_le_mul _ (clampBox_mem hR (z₁ t + u)) _ (clampBox_mem hR (z₁ t + w))
        have h2 := (lipschitzWith_one_clampBox hR).dist_le_mul (z₁ t + u) (z₁ t + w)
        simp only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_add_left_eq_sub] at h2
        rw [← dist_eq_norm] at h2
        exact h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
      · have h1m := hbox₁ t (Ioo_subset_Icc_self ht)
        set q := clampBox hR (z₁ t + u)
        have hq₁ : (z₁ t).1 ≤ q.1 := by
          have h : (Set.projIcc 0 R hR (z₁ t).1 : ℝ) ≤ (Set.projIcc 0 R hR ((z₁ t).1 + u.1) : ℝ) :=
            Set.monotone_projIcc hR (le_add_of_nonneg_right hu₁)
          simpa only [q, clampBox, Prod.fst_add, Set.projIcc_of_mem hR h1m.1] using h
        have hq₂ : (z₁ t).2 ≤ q.2 := by
          have h : (Set.projIcc 0 R hR (z₁ t).2 : ℝ) ≤ (Set.projIcc 0 R hR ((z₁ t).2 + u.2) : ℝ) :=
            Set.monotone_projIcc hR (le_add_of_nonneg_right hu₂)
          simpa only [q, clampBox, Prod.snd_add, Set.projIcc_of_mem hR h1m.2] using h
        refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
        · have hq1_eq : q.1 = (z₁ t).1 := by simp [q, clampBox, h1, Set.projIcc_of_mem hR h1m.1]
          rw [show (v t u).1 = (reducedField F δ q).1 - (reducedField F δ (z₁ t)).1 from rfl,
            show q = ((z₁ t).1, q.2) from Prod.ext hq1_eq rfl]
          exact sub_nonneg.mpr (reducedField_fst_mono_snd hlamP δ h1m.1.1 h1m.2.1 hq₂)
        · have hq2_eq : q.2 = (z₁ t).2 := by simp [q, clampBox, h2, Set.projIcc_of_mem hR h1m.2]
          rw [show (v t u).2 = (reducedField F δ q).2 - (reducedField F δ (z₁ t)).2 from rfl,
            show q = (q.1, (z₁ t).2) from Prod.ext rfl hq2_eq]
          exact sub_nonneg.mpr (reducedField_snd_mono_fst hlamR δ h1m.2.1 h1m.1.1 hq₁)
    exact fun t ht ↦ ⟨sub_nonneg.mp (hd_nn t ht).1, sub_nonneg.mp (hd_nn t ht).2⟩
  · exact fun _ ht ↦ False.elim (hT (ht.1.trans ht.2))

/-- **Global Kamke--Müller comparison on `[0, ∞)²`**: if two global forward ODE solutions `z₁, z₂`
of `reducedField F δ` in `[0, ∞)²` satisfy `z₀₁.1 ≤ z₀₂.1` and `z₀₁.2 ≤ z₀₂.2`, then
`(z₁ t).1 ≤ (z₂ t).1` and `(z₁ t).2 ≤ (z₂ t).2` for all `t ≥ 0`. -/
theorem reducedField_comparison {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] (hlamP : AntitoneOn F.«λP» (Ici 0))
    (hlamR : AntitoneOn F.«λR» (Ici 0)) {δ : ℝ} {z₀₁ z₀₂ : ℝ × ℝ} {z₁ z₂ : ℝ → ℝ × ℝ}
    (hz₁ : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀₁ z₁)
    (hz₂ : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀₂ z₂)
    (hinit₁ : z₀₁.1 ≤ z₀₂.1) (hinit₂ : z₀₁.2 ≤ z₀₂.2) :
    ∀ t ≥ (0 : ℝ), (z₁ t).1 ≤ (z₂ t).1 ∧ (z₁ t).2 ≤ (z₂ t).2 := fun t ht ↦
  reducedField_comparison_Icc hlamP hlamR (hz₁.restrict_Icc ht).continuousOn
    (hz₂.restrict_Icc ht).continuousOn (fun s hs ↦ hz₁.mem_domain hs.1)
    (fun s hs ↦ hz₂.mem_domain hs.1) (fun s hs ↦ (hz₁.restrict_Icc ht).hasDerivAt hs)
    (fun s hs ↦ (hz₂.restrict_Icc ht).hasDerivAt hs)
    (by rw [hz₁.apply_zero, hz₂.apply_zero]; exact ⟨hinit₁, hinit₂⟩) t ⟨ht, le_rfl⟩

end CooperativeComparison

/-! ### Monotone Subsolution / Supersolution Convergence -/

section MonotoneConvergence

/-- **Equilibrium limit theorem**: if a global forward ODE solution `z` of `reducedField F δ` in
`[0, ∞)²` converges to `z_inf` as `t → ∞`, then `reducedField F δ z_inf = 0`. -/
theorem tendsto_eq_of_monotone_reducedField {F : LineageFeedback} [IsStandingFeedback F]
    {δ : ℝ} {z₀ z_inf : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z)
    (hlim : Tendsto z atTop (𝓝 z_inf)) : reducedField F δ z_inf = 0 := by
  have hz_inf_mem : z_inf ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) :=
    (isClosed_Ici.prod isClosed_Ici).mem_of_tendsto hlim <|
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hz.mem_domain ht
  have hcont := continuousOn_reducedField_nonnegQuad F δ
  have hcoord : ∀ (π : ℝ × ℝ → ℝ), Continuous π →
      (∀ t > (0 : ℝ), HasDerivAt (π ∘ z) (π (reducedField F δ (z t))) t) →
      π (reducedField F δ z_inf) = 0 := fun π hπ hd ↦ by
    have hex : ∀ n : ℕ, ∃ ξ ∈ Ioo (n : ℝ) ((n : ℝ) + 1),
        π (reducedField F δ (z ξ)) = π (z ((n : ℝ) + 1)) - π (z (n : ℝ)) := fun n ↦ by
      obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope (π ∘ z)
        (fun t ↦ π (reducedField F δ (z t))) (by linarith : (n : ℝ) < (n : ℝ) + 1)
        (hπ.comp_continuousOn (hz.continuousOn.mono fun t ht ↦ (Nat.cast_nonneg n).trans ht.1))
        (fun t ht ↦ hd t (lt_of_le_of_lt (Nat.cast_nonneg n) ht.1))
      exact ⟨ξ, hξ, by simpa only [Function.comp_apply, add_sub_cancel_left, div_one] using heq⟩
    choose ξ hξ_mem hξ_eq using hex
    have hzξ_lim : Tendsto (fun n : ℕ ↦ z (ξ n)) atTop (𝓝 z_inf) :=
      hlim.comp (tendsto_atTop_mono (fun n ↦ (hξ_mem n).1.le) tendsto_natCast_atTop_atTop)
    have hlim_G : Tendsto (fun n : ℕ ↦ π (reducedField F δ (z (ξ n)))) atTop
        (𝓝 (π (reducedField F δ z_inf))) :=
      hπ.continuousAt.tendsto.comp ((hcont z_inf hz_inf_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzξ_lim
          (Eventually.of_forall fun n ↦ hz.mem_domain ((Nat.cast_nonneg n).trans
            (hξ_mem n).1.le))))
    have hlim_zero : Tendsto (fun n : ℕ ↦ π (z ((n : ℝ) + 1)) - π (z (n : ℝ))) atTop (𝓝 0) := by
      have h1 := hπ.continuousAt.tendsto.comp (hlim.comp (tendsto_atTop_add_const_right atTop 1
        tendsto_natCast_atTop_atTop))
      have h2 := hπ.continuousAt.tendsto.comp (hlim.comp tendsto_natCast_atTop_atTop)
      simpa only [Function.comp_apply, sub_self] using h1.sub h2
    exact tendsto_nhds_unique hlim_G (by simpa only [hξ_eq] using hlim_zero)
  exact Prod.ext
    (hcoord Prod.fst continuous_fst fun t ht ↦ hasDerivAt_fst (hz.hasDerivAt ht))
    (hcoord Prod.snd continuous_snd fun t ht ↦ hasDerivAt_snd (hz.hasDerivAt ht))

/-- **Monotone subsolution property (nonstrict)**: under cooperativity, if
`0 ≤ (reducedField F δ z₀).1` and `0 ≤ (reducedField F δ z₀).2`, then both components of the global
forward ODE solution starting at `z₀` are monotone nondecreasing on `[0, ∞)`. -/
theorem monotone_of_reducedField_nonneg {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] (hlamP : AntitoneOn F.«λP» (Ici 0))
    (hlamR : AntitoneOn F.«λR» (Ici 0)) {δ : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z)
    (hnn₁ : 0 ≤ (reducedField F δ z₀).1) (hnn₂ : 0 ≤ (reducedField F δ z₀).2) :
    MonotoneOn (fun t ↦ (z t).1) (Ici 0) ∧ MonotoneOn (fun t ↦ (z t).2) (Ici 0) := by
  have hge_init : ∀ T ≥ (0 : ℝ), z₀.1 ≤ (z T).1 ∧ z₀.2 ≤ (z T).2 := fun T hT ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hz.restrict_Icc hT).continuousOn
    let R : ℝ := max C 0
    have hR : 0 ≤ R := le_max_right C 0
    obtain ⟨K, hK⟩ := lipschitzOnWith_reducedField_box F δ R hR
    have hbox : ∀ t ∈ Icc 0 T, z t ∈ Icc 0 R ×ˢ Icc 0 R := fun t ht ↦ by
      have h1 : |(z t).1| ≤ ‖z t‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
      have h2 : |(z t).2| ≤ ‖z t‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
      have hq := hz.mem_domain ht.1
      exact ⟨⟨hq.1, (le_abs_self _).trans (h1.trans ((hC t ht).trans (le_max_left _ _)))⟩,
        ⟨hq.2, (le_abs_self _).trans (h2.trans ((hC t ht).trans (le_max_left _ _)))⟩⟩
    have hz₀_box : z₀ ∈ Icc 0 R ×ˢ Icc 0 R := by
      simpa only [hz.apply_zero] using hbox 0 ⟨le_rfl, hT⟩
    let v : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ u ↦ reducedField F δ (clampBox hR (z₀ + u))
    have hd_nn : ∀ t ∈ Icc 0 T, 0 ≤ (z t - z₀).1 ∧ 0 ≤ (z t - z₀).2 := by
      refine prod_nonneg_of_inward (v := v) (L := K) K.2
        ((hz.restrict_Icc hT).continuousOn.sub continuousOn_const) (fun t ht ↦ ?_)
        (by simp [hz.apply_zero]) (fun _ _ u w ↦ ?_) (fun _ _ u hu₁ hu₂ ↦ ?_)
      · have hveq : v t (z t - z₀) = reducedField F δ (z t) := by
          dsimp only [v]; rw [add_sub_cancel, clampBox_eq_self hR (hbox t (Ioo_subset_Icc_self ht))]
        exact hveq ▸ ((hz.restrict_Icc hT).hasDerivAt ht).sub_const z₀
      · dsimp only [v]; rw [← dist_eq_norm, ← dist_eq_norm]
        have h1 := hK.dist_le_mul _ (clampBox_mem hR (z₀ + u)) _ (clampBox_mem hR (z₀ + w))
        have h2 := (lipschitzWith_one_clampBox hR).dist_le_mul (z₀ + u) (z₀ + w)
        simp only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_add_left_eq_sub] at h2
        rw [← dist_eq_norm] at h2
        exact h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
      · set q := clampBox hR (z₀ + u)
        have hq₁ : z₀.1 ≤ q.1 := by
          have h : (Set.projIcc 0 R hR z₀.1 : ℝ) ≤
              (Set.projIcc 0 R hR (z₀.1 + u.1) : ℝ) :=
            Subtype.coe_le_coe.mpr
              (Set.monotone_projIcc hR (le_add_of_nonneg_right hu₁))
          simpa only [q, clampBox, Prod.fst_add, Set.projIcc_of_mem hR hz₀_box.1] using h
        have hq₂ : z₀.2 ≤ q.2 := by
          have h : (Set.projIcc 0 R hR z₀.2 : ℝ) ≤
              (Set.projIcc 0 R hR (z₀.2 + u.2) : ℝ) :=
            Subtype.coe_le_coe.mpr
              (Set.monotone_projIcc hR (le_add_of_nonneg_right hu₂))
          simpa only [q, clampBox, Prod.snd_add, Set.projIcc_of_mem hR hz₀_box.2] using h
        refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
        · have hq1_eq : q.1 = z₀.1 := by
            simp [q, clampBox, h1, Set.projIcc_of_mem hR hz₀_box.1]
          rw [show (v 0 u).1 = (reducedField F δ q).1 from rfl,
            show q = (z₀.1, q.2) from Prod.ext hq1_eq rfl]
          exact hnn₁.trans (reducedField_fst_mono_snd hlamP δ hz₀_box.1.1 hz₀_box.2.1 hq₂)
        · have hq2_eq : q.2 = z₀.2 := by
            simp [q, clampBox, h2, Set.projIcc_of_mem hR hz₀_box.2]
          rw [show (v 0 u).2 = (reducedField F δ q).2 from rfl,
            show q = (q.1, z₀.2) from Prod.ext rfl hq2_eq]
          exact hnn₂.trans (reducedField_snd_mono_fst hlamR δ hz₀_box.2.1 hz₀_box.1.1 hq₁)
    exact ⟨sub_nonneg.mp (hd_nn T ⟨hT, le_rfl⟩).1, sub_nonneg.mp (hd_nn T ⟨hT, le_rfl⟩).2⟩
  have hstep : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), s ≤ t →
      (z s).1 ≤ (z t).1 ∧ (z s).2 ≤ (z t).2 := fun s hs t _ hst ↦ by
    have hge := hge_init (t - s) (sub_nonneg.mpr hst)
    simpa only [add_sub_cancel] using
      reducedField_comparison hlamP hlamR hz (hz.shift (sub_nonneg.mpr hst)) hge.1 hge.2 s hs
  exact ⟨fun s hs t ht hst ↦ (hstep s hs t ht hst).1,
    fun s hs t ht hst ↦ (hstep s hs t ht hst).2⟩

/-- **Monotone subsolution property**: under cooperativity, if `0 < (reducedField F δ z₀).1` and
`0 < (reducedField F δ z₀).2`, then both components of the global forward ODE solution starting at
`z₀` are monotone nondecreasing on `[0, ∞)`. -/
theorem monotone_of_reducedField_pos {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] (hlamP : AntitoneOn F.«λP» (Ici 0))
    (hlamR : AntitoneOn F.«λR» (Ici 0)) {δ : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z)
    (hpos₁ : 0 < (reducedField F δ z₀).1) (hpos₂ : 0 < (reducedField F δ z₀).2) :
    MonotoneOn (fun t ↦ (z t).1) (Ici 0) ∧ MonotoneOn (fun t ↦ (z t).2) (Ici 0) :=
  monotone_of_reducedField_nonneg hlamP hlamR hz hpos₁.le hpos₂.le

/-- **Monotone supersolution property (nonstrict)**: under cooperativity, if
`(reducedField F δ z₀).1 ≤ 0` and `(reducedField F δ z₀).2 ≤ 0`, then both components of the global
forward ODE solution starting at `z₀` are monotone nonincreasing on `[0, ∞)`. -/
theorem antitone_of_reducedField_nonpos {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] (hlamP : AntitoneOn F.«λP» (Ici 0))
    (hlamR : AntitoneOn F.«λR» (Ici 0)) {δ : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z)
    (hnp₁ : (reducedField F δ z₀).1 ≤ 0) (hnp₂ : (reducedField F δ z₀).2 ≤ 0) :
    AntitoneOn (fun t ↦ (z t).1) (Ici 0) ∧ AntitoneOn (fun t ↦ (z t).2) (Ici 0) := by
  have hle_init : ∀ T ≥ (0 : ℝ), (z T).1 ≤ z₀.1 ∧ (z T).2 ≤ z₀.2 := fun T hT ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hz.restrict_Icc hT).continuousOn
    let R : ℝ := max C 0
    have hR : 0 ≤ R := le_max_right C 0
    obtain ⟨K, hK⟩ := lipschitzOnWith_reducedField_box F δ R hR
    have hbox : ∀ t ∈ Icc 0 T, z t ∈ Icc 0 R ×ˢ Icc 0 R := fun t ht ↦ by
      have h1 : |(z t).1| ≤ ‖z t‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
      have h2 : |(z t).2| ≤ ‖z t‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
      have hq := hz.mem_domain ht.1
      exact ⟨⟨hq.1, (le_abs_self _).trans (h1.trans ((hC t ht).trans (le_max_left _ _)))⟩,
        ⟨hq.2, (le_abs_self _).trans (h2.trans ((hC t ht).trans (le_max_left _ _)))⟩⟩
    have hz₀_box : z₀ ∈ Icc 0 R ×ˢ Icc 0 R := by
      simpa only [hz.apply_zero] using hbox 0 ⟨le_rfl, hT⟩
    let v : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ u ↦ -reducedField F δ (clampBox hR (z₀ - u))
    have hd_nn : ∀ t ∈ Icc 0 T, 0 ≤ (z₀ - z t).1 ∧ 0 ≤ (z₀ - z t).2 := by
      refine prod_nonneg_of_inward (v := v) (L := K) K.2
        (continuousOn_const.sub (hz.restrict_Icc hT).continuousOn) (fun t ht ↦ ?_)
        (by simp [hz.apply_zero]) (fun _ _ u w ↦ ?_) (fun _ _ u hu₁ hu₂ ↦ ?_)
      · have hveq : v t (z₀ - z t) = -reducedField F δ (z t) := by
          dsimp only [v]; rw [sub_sub_cancel, clampBox_eq_self hR (hbox t (Ioo_subset_Icc_self ht))]
        exact hveq ▸ ((hz.restrict_Icc hT).hasDerivAt ht).const_sub z₀
      · dsimp only [v]; rw [← dist_eq_norm, ← dist_eq_norm, dist_neg_neg]
        have h1 := hK.dist_le_mul _ (clampBox_mem hR (z₀ - u)) _ (clampBox_mem hR (z₀ - w))
        have h2 := (lipschitzWith_one_clampBox hR).dist_le_mul (z₀ - u) (z₀ - w)
        simp only [NNReal.coe_one, one_mul, dist_eq_norm, sub_sub_sub_cancel_left] at h2
        rw [← dist_eq_norm w u, dist_comm] at h2
        exact h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
      · set q := clampBox hR (z₀ - u)
        have hq_nn := clampBox_mem hR (z₀ - u)
        have hq₁ : q.1 ≤ z₀.1 := by
          have h : (Set.projIcc 0 R hR (z₀.1 - u.1) : ℝ) ≤ (Set.projIcc 0 R hR z₀.1 : ℝ) :=
            Subtype.coe_le_coe.mpr (Set.monotone_projIcc hR (sub_le_self _ hu₁))
          simpa only [q, clampBox, Prod.fst_sub, Set.projIcc_of_mem hR hz₀_box.1] using h
        have hq₂ : q.2 ≤ z₀.2 := by
          have h : (Set.projIcc 0 R hR (z₀.2 - u.2) : ℝ) ≤ (Set.projIcc 0 R hR z₀.2 : ℝ) :=
            Subtype.coe_le_coe.mpr (Set.monotone_projIcc hR (sub_le_self _ hu₂))
          simpa only [q, clampBox, Prod.snd_sub, Set.projIcc_of_mem hR hz₀_box.2] using h
        refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
        · have hq1_eq : q.1 = z₀.1 := by
            simp [q, clampBox, h1, Set.projIcc_of_mem hR hz₀_box.1]
          rw [show (v 0 u).1 = -(reducedField F δ q).1 from rfl,
            show q = (z₀.1, q.2) from Prod.ext hq1_eq rfl, neg_nonneg]
          exact (reducedField_fst_mono_snd hlamP δ hz₀_box.1.1 hq_nn.2.1 hq₂).trans hnp₁
        · have hq2_eq : q.2 = z₀.2 := by
            simp [q, clampBox, h2, Set.projIcc_of_mem hR hz₀_box.2]
          rw [show (v 0 u).2 = -(reducedField F δ q).2 from rfl,
            show q = (q.1, z₀.2) from Prod.ext rfl hq2_eq, neg_nonneg]
          exact (reducedField_snd_mono_fst hlamR δ hz₀_box.2.1 hq_nn.1.1 hq₁).trans hnp₂
    exact ⟨sub_nonneg.mp (hd_nn T ⟨hT, le_rfl⟩).1, sub_nonneg.mp (hd_nn T ⟨hT, le_rfl⟩).2⟩
  have hstep : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), s ≤ t →
      (z t).1 ≤ (z s).1 ∧ (z t).2 ≤ (z s).2 := fun s hs t _ hst ↦ by
    have hle := hle_init (t - s) (sub_nonneg.mpr hst)
    simpa only [add_sub_cancel] using
      reducedField_comparison hlamP hlamR (hz.shift (sub_nonneg.mpr hst)) hz hle.1 hle.2 s hs
  exact ⟨fun s hs t ht hst ↦ (hstep s hs t ht hst).1,
    fun s hs t ht hst ↦ (hstep s hs t ht hst).2⟩

/-- **Monotone supersolution property**: under cooperativity, if `(reducedField F δ z₀).1 < 0` and
`(reducedField F δ z₀).2 < 0`, then both components of the global forward ODE solution starting at
`z₀` are monotone nonincreasing on `[0, ∞)`. -/
theorem antitone_of_reducedField_neg {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] (hlamP : AntitoneOn F.«λP» (Ici 0))
    (hlamR : AntitoneOn F.«λR» (Ici 0)) {δ : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z)
    (hneg₁ : (reducedField F δ z₀).1 < 0) (hneg₂ : (reducedField F δ z₀).2 < 0) :
    AntitoneOn (fun t ↦ (z t).1) (Ici 0) ∧ AntitoneOn (fun t ↦ (z t).2) (Ici 0) :=
  antitone_of_reducedField_nonpos hlamP hlamR hz hneg₁.le hneg₂.le

/-- **Subsolution convergence (nonstrict)**: any coordinatewise bounded-above global forward ODE
solution starting at `z₀` with `0 ≤ (reducedField F δ z₀).1` and `0 ≤ (reducedField F δ z₀).2`
converges to an equilibrium `z_inf ∈ [0, ∞)²` with `z₀.1 ≤ z_inf.1` and `z₀.2 ≤ z_inf.2`. -/
theorem tendsto_of_monotone_bddAbove_reducedField_nonneg {F : LineageFeedback}
    [IsStandingFeedback F] [IsCompensatoryFeedback F] (hlamP : AntitoneOn F.«λP» (Ici 0))
    (hlamR : AntitoneOn F.«λR» (Ici 0)) {δ B₁ B₂ : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z)
    (hnn₁ : 0 ≤ (reducedField F δ z₀).1) (hnn₂ : 0 ≤ (reducedField F δ z₀).2)
    (hbdd : ∀ t ≥ (0 : ℝ), (z t).1 ≤ B₁ ∧ (z t).2 ≤ B₂) :
    ∃ z_inf : ℝ × ℝ, z_inf ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) ∧ z₀.1 ≤ z_inf.1 ∧ z₀.2 ≤ z_inf.2 ∧
      Tendsto z atTop (𝓝 z_inf) ∧ reducedField F δ z_inf = 0 := by
  obtain ⟨hm₁, hm₂⟩ := monotone_of_reducedField_nonneg hlamP hlamR hz hnn₁ hnn₂
  have h1 : Monotone (fun t : ℝ ↦ (z (max t 0)).1) :=
    fun _ _ hst ↦ hm₁ (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hst)
  have h2 : Monotone (fun t : ℝ ↦ (z (max t 0)).2) :=
    fun _ _ hst ↦ hm₂ (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hst)
  have hbd₁ : BddAbove (range fun t : ℝ ↦ (z (max t 0)).1) :=
    ⟨B₁, by rintro _ ⟨t, rfl⟩; exact (hbdd _ (le_max_right t 0)).1⟩
  have hbd₂ : BddAbove (range fun t : ℝ ↦ (z (max t 0)).2) :=
    ⟨B₂, by rintro _ ⟨t, rfl⟩; exact (hbdd _ (le_max_right t 0)).2⟩
  let z_inf : ℝ × ℝ := (⨆ t : ℝ, (z (max t 0)).1, ⨆ t : ℝ, (z (max t 0)).2)
  have hlim : Tendsto z atTop (𝓝 z_inf) :=
    ((tendsto_atTop_ciSup h1 hbd₁).congr' <|
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by rw [max_eq_left ht]).prodMk_nhds
    ((tendsto_atTop_ciSup h2 hbd₂).congr' <|
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by rw [max_eq_left ht])
  have hge₁ : z₀.1 ≤ z_inf.1 := by simpa only [max_self, hz.apply_zero] using le_ciSup hbd₁ (0 : ℝ)
  have hge₂ : z₀.2 ≤ z_inf.2 := by simpa only [max_self, hz.apply_zero] using le_ciSup hbd₂ (0 : ℝ)
  exact ⟨z_inf, ⟨(hz.mem_domain le_rfl).1.trans (hz.apply_zero ▸ hge₁),
    (hz.mem_domain le_rfl).2.trans (hz.apply_zero ▸ hge₂)⟩,
    hge₁, hge₂, hlim, tendsto_eq_of_monotone_reducedField hz hlim⟩

/-- **Subsolution convergence**: any coordinatewise bounded-above monotone subsolution converges to
an equilibrium `z_inf ∈ [0, ∞)²` with `z₀.1 ≤ z_inf.1` and `z₀.2 ≤ z_inf.2`. -/
theorem tendsto_of_monotone_bddAbove_reducedField {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] (hlamP : AntitoneOn F.«λP» (Ici 0))
    (hlamR : AntitoneOn F.«λR» (Ici 0)) {δ B₁ B₂ : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z)
    (hpos₁ : 0 < (reducedField F δ z₀).1) (hpos₂ : 0 < (reducedField F δ z₀).2)
    (hbdd : ∀ t ≥ (0 : ℝ), (z t).1 ≤ B₁ ∧ (z t).2 ≤ B₂) :
    ∃ z_inf : ℝ × ℝ, z_inf ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) ∧ z₀.1 ≤ z_inf.1 ∧ z₀.2 ≤ z_inf.2 ∧
      Tendsto z atTop (𝓝 z_inf) ∧ reducedField F δ z_inf = 0 :=
  tendsto_of_monotone_bddAbove_reducedField_nonneg hlamP hlamR hz hpos₁.le hpos₂.le hbdd

/-- **Supersolution convergence (nonstrict)**: any global forward ODE solution in `[0, ∞)²`
starting at `z₀` with `(reducedField F δ z₀).1 ≤ 0` and `(reducedField F δ z₀).2 ≤ 0` converges
to an equilibrium `z_inf ∈ [0, ∞)²` with `z_inf.1 ≤ z₀.1` and `z_inf.2 ≤ z₀.2`. -/
theorem tendsto_of_antitone_reducedField_nonpos {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] (hlamP : AntitoneOn F.«λP» (Ici 0))
    (hlamR : AntitoneOn F.«λR» (Ici 0)) {δ : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z)
    (hnp₁ : (reducedField F δ z₀).1 ≤ 0) (hnp₂ : (reducedField F δ z₀).2 ≤ 0) :
    ∃ z_inf : ℝ × ℝ, z_inf ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) ∧ z_inf.1 ≤ z₀.1 ∧ z_inf.2 ≤ z₀.2 ∧
      Tendsto z atTop (𝓝 z_inf) ∧ reducedField F δ z_inf = 0 := by
  obtain ⟨ha₁, ha₂⟩ := antitone_of_reducedField_nonpos hlamP hlamR hz hnp₁ hnp₂
  have h1 : Antitone (fun t : ℝ ↦ (z (max t 0)).1) :=
    fun _ _ hst ↦ ha₁ (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hst)
  have h2 : Antitone (fun t : ℝ ↦ (z (max t 0)).2) :=
    fun _ _ hst ↦ ha₂ (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hst)
  have hbd₁ : BddBelow (range fun t : ℝ ↦ (z (max t 0)).1) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (hz.mem_domain (le_max_right t 0)).1⟩
  have hbd₂ : BddBelow (range fun t : ℝ ↦ (z (max t 0)).2) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (hz.mem_domain (le_max_right t 0)).2⟩
  let z_inf : ℝ × ℝ := (⨅ t : ℝ, (z (max t 0)).1, ⨅ t : ℝ, (z (max t 0)).2)
  have hlim : Tendsto z atTop (𝓝 z_inf) :=
    ((tendsto_atTop_ciInf h1 hbd₁).congr' <|
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by rw [max_eq_left ht]).prodMk_nhds
    ((tendsto_atTop_ciInf h2 hbd₂).congr' <|
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by rw [max_eq_left ht])
  have hle₁ : z_inf.1 ≤ z₀.1 := by simpa only [max_self, hz.apply_zero] using ciInf_le hbd₁ (0 : ℝ)
  have hle₂ : z_inf.2 ≤ z₀.2 := by simpa only [max_self, hz.apply_zero] using ciInf_le hbd₂ (0 : ℝ)
  have hmem : z_inf ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) :=
    (isClosed_Ici.prod isClosed_Ici).mem_of_tendsto hlim <|
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hz.mem_domain ht
  exact ⟨z_inf, hmem, hle₁, hle₂, hlim, tendsto_eq_of_monotone_reducedField hz hlim⟩

/-- **Supersolution convergence**: any monotone supersolution in `[0, ∞)²` converges to an
equilibrium `z_inf ∈ [0, ∞)²` with `z_inf.1 ≤ z₀.1` and `z_inf.2 ≤ z₀.2`. -/
theorem tendsto_of_antitone_reducedField {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] (hlamP : AntitoneOn F.«λP» (Ici 0))
    (hlamR : AntitoneOn F.«λR» (Ici 0)) {δ : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsGlobalForwardODESol (reducedField F δ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z)
    (hneg₁ : (reducedField F δ z₀).1 < 0) (hneg₂ : (reducedField F δ z₀).2 < 0) :
    ∃ z_inf : ℝ × ℝ, z_inf ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) ∧ z_inf.1 ≤ z₀.1 ∧ z_inf.2 ≤ z₀.2 ∧
      Tendsto z atTop (𝓝 z_inf) ∧ reducedField F δ z_inf = 0 :=
  tendsto_of_antitone_reducedField_nonpos hlamP hlamR hz hneg₁.le hneg₂.le

end MonotoneConvergence

/-! ### Non-Vacuous Reference Parameter Instantiations -/

section ReferenceWitnesses

/-- Non-vacuous global well-posedness and exponential mass bound for the reference Hill system
`(refHillCoeffs.toFeedback, refDelta)` starting from any interior state `z₀ ∈ (0, ∞)²`. -/
theorem refHillCoeffs_globalForwardODESol {z₀ : ℝ × ℝ} (hz₁ : 0 < z₀.1) (hz₂ : 0 < z₀.2) :
    ∃ z : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (reducedField refHillCoeffs.toFeedback refDelta)
        (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀ z ∧
      (∀ t ≥ (0 : ℝ), 0 < (z t).1 ∧ 0 < (z t).2) ∧
      (∀ t ≥ (0 : ℝ), (z t).1 + (z t).2 ≤ (z₀.1 + z₀.2) * Real.exp t) := by
  obtain ⟨z, hz, -, hpos, -⟩ := existsUnique_globalForwardODESol_reducedField
    (F := refHillCoeffs.toFeedback) refDelta_pos.le ⟨hz₁.le, hz₂.le⟩
  have hlamP_le : ∀ w ≥ (0 : ℝ), refHillCoeffs.toFeedback.«λP» w ≤ 1 := fun w hw ↦ by
    rw [HillCoeffs.«toFeedback_λP»]
    exact hillMap_le (by change (0 : ℝ) ≤ 1; norm_num) (by change (0 : ℝ) ≤ 1 / 2; norm_num) hw
  exact ⟨z, hz, hpos hz₁ hz₂, fun t ht ↦ by
    simpa only [one_mul] using
      reducedField_globalSol_totalMass_le_exp refDelta_pos.le zero_le_one hlamP_le hz t ht⟩

/-- Concrete Kamke--Müller order comparison instantiation for
`(refHillCoeffs.toFeedback, refDelta)`. -/
theorem refHillCoeffs_comparison {z₀₁ z₀₂ : ℝ × ℝ} {z₁ z₂ : ℝ → ℝ × ℝ}
    (hz₁ : ODE.IsGlobalForwardODESol (reducedField refHillCoeffs.toFeedback refDelta)
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀₁ z₁)
    (hz₂ : ODE.IsGlobalForwardODESol (reducedField refHillCoeffs.toFeedback refDelta)
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) z₀₂ z₂)
    (hinit₁ : z₀₁.1 ≤ z₀₂.1) (hinit₂ : z₀₁.2 ≤ z₀₂.2) :
    ∀ t ≥ (0 : ℝ), (z₁ t).1 ≤ (z₂ t).1 ∧ (z₁ t).2 ≤ (z₂ t).2 := by
  have hlamP : AntitoneOn refHillCoeffs.toFeedback.«λP» (Ici 0) := by
    rw [HillCoeffs.«toFeedback_λP»]
    exact hillMap_antitoneOn (by change (0 : ℝ) ≤ 1; norm_num)
      (by change (0 : ℝ) ≤ 1 / 2; norm_num) (by change (0 : ℝ) ≤ 2; norm_num)
  have hlamR : AntitoneOn refHillCoeffs.toFeedback.«λR» (Ici 0) := by
    rw [HillCoeffs.«toFeedback_λR»]
    exact hillMap_antitoneOn (by change (0 : ℝ) ≤ 3 / 10; norm_num)
      (by change (0 : ℝ) ≤ 1 / 2; norm_num) (by change (0 : ℝ) ≤ 2; norm_num)
  exact reducedField_comparison hlamP hlamR hz₁ hz₂ hinit₁ hinit₂

end ReferenceWitnesses

end Papers.arxiv_2603_12713
end

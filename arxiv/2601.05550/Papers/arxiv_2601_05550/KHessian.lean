/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang, Neil S. Trudinger, Qiao-Qiao
   Xu, "On a class of Cauchy problems with applications in nonlinear partial differential
   equations", arXiv:2601.05550, https://arxiv.org/abs/2601.05550, DOI:
   https://doi.org/10.1016/j.jde.2026.114525. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05550.ComparisonBarrier
public import Papers.arxiv_2601_05550.EntireExistence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Applications to $p$-$k$-Hessian Type Equations (`arXiv:2601.05550`)

Formalizes Section 4 of `arXiv:2601.05550`: radial Cauchy-problem parameters for eq. (4.20),
$C^1(B_R)$ regularity of $|Dw|^{p-2} Dw$ across the origin (eqs. (4.23)–(4.30)), construction of
entire radial admissible solutions from entire Cauchy solutions, Lemma 4.1, Lemma 4.2,
Theorem 4.1, Theorem 4.2, and the Section 4.1–4.2 special cases (eqs. (4.7), (4.10), (4.16)).
All results are proved under standard Lean axioms.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2601_05550

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Parameters for the Radial $p$-$k$-Hessian Cauchy Problem (4.20) -/

/-- Constant `C` in the radial $p$-$k$-Hessian Cauchy problem (4.20). -/
def kHessianC (n k : ℕ) (p β : ℝ) : ℝ :=
  ((k : ℝ) * (p - β - 1) /
    ((Nat.choose (n - 1) (k - 1) : ℝ) * (p - 1))) ^ (1 / ((k : ℝ) * (p - β - 1)))

/-- Definitional unfolding of `kHessianC`. -/
theorem kHessianC_def (n k : ℕ) (p β : ℝ) : kHessianC n k p β =
    ((k : ℝ) * (p - β - 1) / ((Nat.choose (n - 1) (k - 1) : ℝ) * (p - 1))) ^
      (1 / ((k : ℝ) * (p - β - 1))) := by rw [kHessianC]

/-- Exponent `q` in the radial $p$-$k$-Hessian Cauchy problem (4.20). -/
def kHessianQ (n k : ℕ) (p : ℝ) : ℝ := ((n : ℝ) - k) / ((k : ℝ) * (p - 1))

/-- Definitional unfolding of `kHessianQ`. -/
theorem kHessianQ_def (n k : ℕ) (p : ℝ) :
    kHessianQ n k p = ((n : ℝ) - k) / ((k : ℝ) * (p - 1)) := by rw [kHessianQ]

/-- Exponent `τ` in the radial $p$-$k$-Hessian Cauchy problem (4.20). -/
def kHessianTau (n k : ℕ) (p α β : ℝ) : ℝ := (k : ℝ) * α + ((k : ℝ) - n) / (p - 1) * β + n

/-- Definitional unfolding of `kHessianTau`. -/
theorem kHessianTau_def (n k : ℕ) (p α β : ℝ) :
    kHessianTau n k p α β = (k : ℝ) * α + ((k : ℝ) - n) / (p - 1) * β + n := by rw [kHessianTau]

/-- Exponent `θ` in the radial $p$-$k$-Hessian Cauchy problem (4.20). -/
def kHessianTheta (k : ℕ) (p β : ℝ) : ℝ := (k : ℝ) * (p - β - 1)

/-- Definitional unfolding of `kHessianTheta`. -/
theorem kHessianTheta_def (k : ℕ) (p β : ℝ) :
    kHessianTheta k p β = (k : ℝ) * (p - β - 1) := by rw [kHessianTheta]

private lemma kHessian_tau_sub_theta_q {n k : ℕ} (hk1 : 1 ≤ k) {p α β : ℝ} (hp : 1 < p) :
    kHessianTau n k p α β - kHessianTheta k p β * kHessianQ n k p = (k : ℝ) * (α + 1) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  rw [kHessianTau_def, kHessianTheta_def, kHessianQ_def]; field_simp [hk, hp1]; ring

private lemma kHessian_tau_sub_theta_q_add_one {n k : ℕ} (hk1 : 1 ≤ k) {p α β : ℝ} (hp : 1 < p) :
    kHessianTau n k p α β - kHessianTheta k p β * (kHessianQ n k p + 1) =
      (k : ℝ) * (α + β + 2 - p) := by
  have h1 := kHessian_tau_sub_theta_q (n := n) (α := α) (β := β) hk1 hp
  rw [kHessianTheta_def] at h1 ⊢; linarith

private lemma kHessian_tau_sub_theta_q_p {n k : ℕ} (hk1 : 1 ≤ k) {p α β : ℝ} (hp : 1 < p) :
    kHessianTau n k p α β - kHessianTheta k p β * (kHessianQ n k p + 1 / (p - 1)) =
      (k : ℝ) * ((p - 1) * α + β) / (p - 1) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  rw [kHessianTau_def, kHessianTheta_def, kHessianQ_def]; field_simp [hk, hp1]; ring

private lemma pow_k_props {k : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    Continuous (fun t ↦ (f t) ^ k) ∧ Monotone (fun t ↦ (f t) ^ k) ∧
      ∀ t, 0 < (f t) ^ k :=
  ⟨hf_cont.pow k, fun s _ hst ↦ pow_le_pow_left₀ (hf_pos s).le (hf_mono hst) k,
    fun t ↦ pow_pos (hf_pos t) k⟩

/-- Basic sign and order properties of the $p$-$k$-Hessian Cauchy-problem parameters (4.20). -/
theorem kHessian_params_basic {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) :
    0 < kHessianC n k p β ∧ 0 ≤ kHessianQ n k p ∧ 0 < kHessianTheta k p β ∧
      kHessianQ n k p * kHessianTheta k p β < kHessianTau n k p α β := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hp1 : 0 < p - 1 := by linarith
  have hpβ1 : 0 < p - β - 1 := by linarith
  have hch_pos : (0 : ℝ) < Nat.choose (n - 1) (k - 1) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
  have hsub := kHessian_tau_sub_theta_q (n := n) (α := α) (β := β) hk1 hp
  refine ⟨?_, ?_, ?_, by linarith [mul_pos hk_pos (by linarith : 0 < α + 1)]⟩
  · rw [kHessianC_def]; exact Real.rpow_pos_of_pos (by positivity) _
  · rw [kHessianQ_def]; exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hkn)) (by positivity)
  · rw [kHessianTheta_def]; exact mul_pos hk_pos hpβ1

/-- Parameter regime equivalences between the $p$-$k$-Hessian PDE (1.5) and the Cauchy problem
(4.20). -/
theorem kHessian_param_equivalences {n k : ℕ} (hk1 : 1 ≤ k) {p α β : ℝ} (hp : 1 < p) :
    (p ≤ α + β + 2 ↔
      kHessianTheta k p β * (kHessianQ n k p + 1) ≤ kHessianTau n k p α β) ∧
    (α + β + 2 < p ↔
      kHessianTau n k p α β < kHessianTheta k p β * (kHessianQ n k p + 1)) ∧
    (α + β + 2 < p →
      kHessianTheta k p β /
          (kHessianTheta k p β * (kHessianQ n k p + 1) - kHessianTau n k p α β) =
        (p - β - 1) / (p - α - β - 2)) ∧
    (1 / (k : ℝ) - 1 ≤ α ↔
      kHessianTheta k p β * kHessianQ n k p + 1 ≤ kHessianTau n k p α β) ∧
    ((-1 < α ∧ α < 1 / (k : ℝ) - 1) ↔
      (kHessianTheta k p β * kHessianQ n k p < kHessianTau n k p α β ∧
        kHessianTau n k p α β < kHessianQ n k p * kHessianTheta k p β + 1)) ∧
    ((p - 1) * α + β = 0 ↔
      kHessianTau n k p α β = kHessianTheta k p β * (kHessianQ n k p + 1 / (p - 1))) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hp1 : 0 < p - 1 := by linarith
  have hsub1 := kHessian_tau_sub_theta_q (n := n) (α := α) (β := β) hk1 hp
  have hsub2 := kHessian_tau_sub_theta_q_add_one (n := n) (α := α) (β := β) hk1 hp
  have hsub3 := kHessian_tau_sub_theta_q_p (n := n) (α := α) (β := β) hk1 hp
  refine ⟨⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩, fun hgt ↦ ?_,
    ⟨fun h ↦ by
      have := mul_le_mul_of_nonneg_left (show 1 / (k : ℝ) ≤ α + 1 by linarith) hk_pos.le
      rw [mul_one_div_cancel hk_pos.ne'] at this; linarith,
     fun h ↦ by linarith [(div_le_iff₀' hk_pos).mpr (by linarith : 1 ≤ (k : ℝ) * (α + 1))]⟩,
    ⟨fun ⟨h1, h2⟩ ↦ by
      have := mul_lt_mul_of_pos_left (show α + 1 < 1 / (k : ℝ) by linarith) hk_pos
      rw [mul_one_div_cancel hk_pos.ne'] at this
      exact ⟨by linarith [mul_pos hk_pos (by linarith : 0 < α + 1)], by linarith⟩,
     fun ⟨h1, h2⟩ ↦ by
      have ha1 := pos_of_mul_pos_right (by linarith : 0 < (k : ℝ) * (α + 1)) hk_pos.le
      have ha2 := (lt_div_iff₀' hk_pos).mpr (by linarith : (k : ℝ) * (α + 1) < 1)
      exact ⟨by linarith, by linarith⟩⟩,
    ⟨fun h ↦ by rw [h, mul_zero, zero_div] at hsub3; linarith, fun h ↦ by
      have h0 : (k : ℝ) * ((p - 1) * α + β) / (p - 1) = 0 := by linarith
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hp1.ne')).resolve_left
        hk_pos.ne'⟩⟩
  have hden : kHessianTheta k p β * (kHessianQ n k p + 1) - kHessianTau n k p α β =
      (k : ℝ) * (p - α - β - 2) := by linarith
  rw [hden, kHessianTheta_def]; field_simp [hk_pos.ne', (show p - α - β - 2 ≠ 0 by linarith)]

/-! ### 2. $C^1(B_R)$ Regularity of $|Dw|^{p-2} Dw$ and Forward Radial Solutions -/

/-- For any local solution `v` of (4.20) on `[0, R)` with `(p - 1) * α + β ≥ 0`, the $p$-gradient
`|Dw|^{p-2} Dw` of `w(x) = v(|x|)` is `C^1` on `B_R(0)` (equations (4.23)–(4.30)). -/
theorem contDiffOn_pGrad_kHessian_radial {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β a R : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1)
    (hαβ : 0 ≤ (p - 1) * α + β) {f v : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_pos : ∀ t, 0 < f t)
    (hsol : IsCauchySolOn (kHessianC n k p β) (kHessianQ n k p)
      (kHessianTau n k p α β) (kHessianTheta k p β) a (fun t ↦ (f t) ^ k) v R) :
    ContDiffOn ℝ 1 (pGrad p (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖)) (Metric.ball 0 R) := by
  set C := kHessianC n k p β; set q := kHessianQ n k p
  set τ := kHessianTau n k p α β; set θ := kHessianTheta k p β
  obtain ⟨hC, hq, hθ, hτ⟩ := kHessian_params_basic hk1 hkn hp hα hβ
  have hsol' := hsol; rw [isCauchySolOn_def] at hsol'
  obtain ⟨hR, hc1, hc2, _, hd0, hpt⟩ := hsol'
  have hg_cont : Continuous (fun t ↦ (f t) ^ k) := hf_cont.pow k
  have hg_pos : ∀ t, 0 < (f t) ^ k := fun t ↦ pow_pos (hf_pos t) k
  refine contDiffOn_pGrad_radial hR hp hc1 hc2 hd0 (fun r hr ↦ (hpt r hr).2.1) ?_
  rcases eq_or_lt_of_le hαβ with heq | hgt
  · have hτp := (kHessian_param_equivalences (n := n) (α := α) hk1 hp).2.2.2.2.2.mp heq.symm
    have h22 := lemma_2_2 hg_cont hg_pos hq hθ hC hτ hsol hp hτp
    exact ⟨C ^ (p - 1) * ((f a) ^ k / τ) ^ ((p - 1) / θ), h22.2, h22.1⟩
  · have hτ_pos : 0 < τ := by nlinarith
    have hL1_pos : 0 < C * ((f a) ^ k / τ) ^ (1 / θ) := by have := hg_pos a; positivity
    set γ₁ : ℝ := (τ - θ * q) / θ; set γ₂ : ℝ := (τ - θ * (q + 1)) / θ
    set e : ℝ := ((p - 1) * α + β) / (p - β - 1)
    have he_pos : 0 < e := div_pos hgt (by linarith)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpβ_ne : p - β - 1 ≠ 0 := by linarith
    have hexp1 : γ₁ * (p - 1) - 1 = e := by
      have hsub := kHessian_tau_sub_theta_q (n := n) (α := α) (β := β) hk1 hp
      dsimp only [γ₁, e, τ, q, θ]; rw [hsub, kHessianTheta_def]; field_simp [hk_ne, hpβ_ne]; ring
    have hexp2 : γ₁ * (p - 2) + γ₂ = e := by
      have hsub := kHessian_tau_sub_theta_q (n := n) (α := α) (β := β) hk1 hp
      have hsub2 := kHessian_tau_sub_theta_q_add_one (n := n) (α := α) (β := β) hk1 hp
      dsimp only [γ₁, γ₂, e, τ, q, θ]
      rw [hsub, hsub2, kHessianTheta_def]; field_simp [hk_ne, hpβ_ne]; ring
    have h1 := cauchy_deriv_asymp hg_cont hg_pos hq hθ hτ hsol
    have h2 := cauchy_second_deriv_asymp hg_cont hg_pos hq hθ hτ hsol
    have hre : Tendsto (fun r : ℝ ↦ r ^ e) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow he_pos.ne'] using
        ((Real.continuous_rpow_const he_pos.le).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
    refine ⟨0, ?_, ?_⟩
    · have hprod := ((Real.continuousAt_rpow_const _ (p - 1)
          (Or.inl hL1_pos.ne')).tendsto.comp h1).mul hre
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with r hr
      simp only [Function.comp_apply]
      rw [Real.div_rpow (hpt r hr).2.1.le (Real.rpow_nonneg hr.1.le _), ← Real.rpow_mul hr.1.le]
      have hcomb : r ^ e / r ^ (γ₁ * (p - 1)) = r⁻¹ := by
        rw [← Real.rpow_sub hr.1, show e - γ₁ * (p - 1) = -1 by linarith, Real.rpow_neg_one]
      calc (deriv v r) ^ (p - 1) / r ^ (γ₁ * (p - 1)) * r ^ e
          = (deriv v r) ^ (p - 1) * (r ^ e / r ^ (γ₁ * (p - 1))) := by ring
        _ = (deriv v r) ^ (p - 1) / r := by rw [hcomb, div_eq_mul_inv]
    · have hprod := ((((Real.continuousAt_rpow_const _ (p - 2)
          (Or.inl hL1_pos.ne')).tendsto.comp h1).const_mul (p - 1)).mul h2).mul hre
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with r hr
      have hdv_pos : 0 < deriv v r := (hpt r hr).2.1
      have hdv_deriv : HasDerivAt (deriv v) (deriv (deriv v) r) r :=
        (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp r
          ((hc2.contDiffAt (isOpen_Ioo.mem_nhds hr)).fderiv_right (m := 1)
            (by norm_num))).differentiableAt (by norm_num)).hasDerivAt
      have hchain : deriv (fun t ↦ (deriv v t) ^ (p - 1)) r =
          (p - 1) * (deriv v r) ^ (p - 2) * deriv (deriv v) r := by
        have h := (hdv_deriv.rpow_const (p := p - 1) (Or.inl hdv_pos.ne')).deriv
        rw [show p - 1 - 1 = p - 2 by ring] at h; linarith
      rw [hchain]; simp only [Function.comp_apply]
      rw [Real.div_rpow hdv_pos.le (Real.rpow_nonneg hr.1.le _), ← Real.rpow_mul hr.1.le]
      have hcomb : r ^ (γ₁ * (p - 2)) * r ^ γ₂ = r ^ e := by rw [← Real.rpow_add hr.1, hexp2]
      have hr1 : r ^ (γ₁ * (p - 2)) ≠ 0 := (Real.rpow_pos_of_pos hr.1 _).ne'
      have hr2 : r ^ γ₂ ≠ 0 := (Real.rpow_pos_of_pos hr.1 _).ne'
      calc (p - 1) * ((deriv v r) ^ (p - 2) / r ^ (γ₁ * (p - 2))) *
              (deriv (deriv v) r / r ^ γ₂) * r ^ e
          = (p - 1) * (deriv v r) ^ (p - 2) * deriv (deriv v) r *
              (r ^ e / (r ^ (γ₁ * (p - 2)) * r ^ γ₂)) := by field_simp [hr1, hr2]
        _ = (p - 1) * (deriv v r) ^ (p - 2) * deriv (deriv v) r := by
            rw [hcomb, div_self (Real.rpow_pos_of_pos hr.1 _).ne', mul_one]

private lemma perturbedBarrier_one_eq_of_entire {C q τ θ a : ℝ} {g v : ℝ → ℝ}
    (hθ : 0 < θ) (hsol : IsEntireCauchySol C q τ θ a g v) (r : ℝ) (hr : 0 ≤ r) :
    perturbedBarrier C q τ θ (fun _ ↦ 1) g v r = v r := by
  rw [isEntireCauchySol_def] at hsol; obtain ⟨hc1, hc2, _, hd0, hpt⟩ := hsol
  rw [perturbedBarrier_def]
  have hcongr : (∫ s in (0 : ℝ)..r,
      C * s ^ (-q) * (∫ t in (0 : ℝ)..s, t ^ (τ - 1) * (1 : ℝ) * g (v t)) ^ (1 / θ)) =
      ∫ s in (0 : ℝ)..r, cauchyRHS C q τ θ g v s :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp only [mul_one, cauchyRHS_def]
  rw [hcongr]
  have heq : EqOn (derivWithin v (Ici 0)) (cauchyRHS C q τ θ g v) (Ici 0) := fun s hs ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs_pos
    · rw [hd0, cauchyRHS_def, intervalIntegral.integral_same,
        Real.zero_rpow (one_div_ne_zero hθ.ne'), mul_zero]
    · rw [derivWithin_of_mem_nhds
        (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hs_pos) Ioi_subset_Ici_self)]
      exact (hpt s hs_pos).1
  have hG_cont : ContinuousOn (cauchyRHS C q τ θ g v) (Icc 0 r) :=
    ((hc1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).congr heq.symm).mono fun _ h ↦ h.1
  have hftc : ∫ s in (0 : ℝ)..r, cauchyRHS C q τ θ g v s = v r - v 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr
      (hc1.continuousOn.mono fun _ h ↦ h.1)
      (fun s hs ↦ by
        have hd := ((hc2.contDiffAt (isOpen_Ioi.mem_nhds hs.1)).differentiableAt
          (by norm_num)).hasDerivAt
        rwa [(hpt s hs.1).1] at hd)
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hr]))
  linarith

private lemma radial_entire_pGrad_diff_and_admissible {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β a : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1)
    {f v : ℝ → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ t, 0 < f t)
    (hsol : IsEntireCauchySol (kHessianC n k p β) (kHessianQ n k p)
      (kHessianTau n k p α β) (kHessianTheta k p β) a (fun t ↦ (f t) ^ k) v) :
    let u : Euc n → ℝ := fun x ↦ v ‖x‖
    (∃ x y : Euc n, u x ≠ u y) ∧
    ∀ x : Euc n, x ≠ 0 →
      DifferentiableAt ℝ (pGrad p u) x ∧
      (∃ lam : Fin n → ℝ,
        HasRealEigenvalues (pHessianMatrix p u x) lam ∧ lam ∈ GardingVecCone n k) ∧
      normalizedSK k (pHessianMatrix p u x) = ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) := by
  intro u; have hn : 1 ≤ n := hk1.trans hkn
  obtain ⟨_, _, hθ, _⟩ := kHessian_params_basic hk1 hkn hp hα hβ
  have hsol' := hsol; rw [isEntireCauchySol_def] at hsol'; obtain ⟨hc1, hc2, _, _, hpt⟩ := hsol'
  refine ⟨?_, fun x hx0 ↦ ?_⟩
  · have hv_mono : StrictMonoOn v (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0) hc1.continuousOn fun r hr ↦ by
        rw [interior_Ici] at hr; exact (hpt r hr).2.1
    have he0 : ‖(EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) : Euc n)‖ = 1 := by simp
    refine ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, ?_⟩
    simp only [u, norm_zero, he0]
    exact (hv_mono self_mem_Ici zero_le_one one_pos).ne
  · have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hv_at : ContDiffAt ℝ 2 v ‖x‖ := hc2.contDiffAt (isOpen_Ioi.mem_nhds hr_pos)
    have hdv_pos : 0 < deriv v ‖x‖ := (hpt ‖x‖ hr_pos).2.1
    have hdv_c1 : ContDiffAt ℝ 1 (deriv v) ‖x‖ := by
      have heq : deriv v = fun t ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ v t) :=
        funext fun _ ↦ rfl
      rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp ‖x‖
        (hv_at.fderiv_right (by norm_num))
    have hψ_deriv : HasDerivAt (fun t ↦ (deriv v t) ^ (p - 1))
        ((p - 1) * (deriv v ‖x‖) ^ (p - 2) * deriv (deriv v) ‖x‖) ‖x‖ := by
      have h1 := ((hdv_c1.differentiableAt (by norm_num)).hasDerivAt).rpow_const (p := p - 1)
        (Or.inl hdv_pos.ne')
      convert h1 using 1; rw [show p - 1 - 1 = p - 2 by ring]; ring
    have hpGrad_diff : DifferentiableAt ℝ (pGrad p u) x := by
      have hev : pGrad p u =ᶠ[𝓝 x] fun y ↦ ((deriv v ‖y‖) ^ (p - 1) / ‖y‖) • y := by
        filter_upwards [continuousAt_id.eventually_ne hx0,
          continuous_norm.continuousAt.eventually
            (hdv_c1.continuousAt.eventually (lt_mem_nhds hdv_pos)),
          continuous_norm.continuousAt.eventually
            ((hv_at.eventually (by norm_num)).mono fun _ ht ↦ ht.differentiableAt (by norm_num))]
          with y hy hpos hdiff
        exact pGrad_radial_of_pos hy hdiff hpos
      exact (hasFDerivAt_radial_vec_of_ne_zero hx0
        hψ_deriv).differentiableAt.congr_of_eventuallyEq hev
    have hEig := (pHessianMatrix_radial_eigenvalues hn hp hx0 hv_at hdv_pos).2
    have hlam1_pos : 0 < deriv (fun t ↦ (deriv v t) ^ (p - 1)) ‖x‖ := by
      rw [hψ_deriv.deriv]
      exact mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hdv_pos _)) (hpt ‖x‖ hr_pos).2.2
    have hcone := (radial_admissible_of_pos hk1 hkn hlam1_pos
      (div_pos (Real.rpow_pos_of_pos hdv_pos (p - 1)) hr_pos)).1
    have hpde : normalizedSK k (pHessianMatrix p u x) =
        ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) := by
      have hsolR := isCauchySolOn_of_isEntireCauchySol hsol (by positivity : 0 < ‖x‖ + 2)
      rw [kHessianC_def, kHessianQ_def, kHessianTau_def, kHessianTheta_def] at hsolR
      have hp := normalizedSK_pHessian_perturbedBarrier hn hk1 hkn hp hα hβ
        (by positivity : 0 < ‖x‖ + 1) (by linarith : ‖x‖ + 1 < ‖x‖ + 2) hf_cont hf_pos
        continuous_const (fun _ _ ↦ zero_lt_one) hsolR
        (by rw [Metric.mem_ball, dist_zero_right]; linarith) hx0
      dsimp only at hp
      have hw_eq : (fun y : Euc n ↦ perturbedBarrier (kHessianC n k p β) (kHessianQ n k p)
          (kHessianTau n k p α β) (kHessianTheta k p β) (fun _ ↦ 1) (fun t ↦ (f t) ^ k) v ‖y‖) =
          u := funext fun y ↦ perturbedBarrier_one_eq_of_entire hθ hsol ‖y‖ (norm_nonneg y)
      rw [kHessianC_def, kHessianQ_def, kHessianTau_def, kHessianTheta_def] at hw_eq
      rwa [hw_eq, Real.one_rpow, one_mul] at hp
    exact ⟨hpGrad_diff, ⟨_, hEig, hcone⟩, hpde⟩

/-- Forward radial construction: any entire solution `v` of (4.20) yields a nontrivial entire
radial admissible solution `u(x) = v(|x|)` of (1.5) in `C^1(ℝⁿ) ∩ C^2(ℝⁿ \ {0})`, upgrading to
`C^2(ℝⁿ)` when `p ≤ α + β + 2` and to `W^{2, δ}_{loc}(ℝⁿ)` for
`1 < δ < (p - β - 1) / (p - α - β - 2)` when `p > α + β + 2`. -/
theorem radial_entire_kHessian_solution {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β a : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1)
    {f v : ℝ → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ t, 0 < f t)
    (hsol : IsEntireCauchySol (kHessianC n k p β) (kHessianQ n k p)
      (kHessianTau n k p α β) (kHessianTheta k p β) a (fun t ↦ (f t) ^ k) v) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ v ‖x‖
    ContDiff ℝ 1 u ∧ ContDiffOn ℝ 2 u ({0}ᶜ) ∧ (∃ x y, u x ≠ u y) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      DifferentiableAt ℝ (pGrad p u) x ∧
      (∃ lam : Fin n → ℝ,
        HasRealEigenvalues (pHessianMatrix p u x) lam ∧ lam ∈ GardingVecCone n k) ∧
      normalizedSK k (pHessianMatrix p u x) = ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x)) ∧
    (p ≤ α + β + 2 → IsEntireKHessianSubsolC2 k p α β f u) ∧
    (α + β + 2 < p → ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
      IsEntireKHessianSubsolW2 k p α β δ hδ1.le f u) := by
  intro u; have hn : 1 ≤ n := hk1.trans hkn
  obtain ⟨_, hq, hθ, hτ⟩ := kHessian_params_basic hk1 hkn hp hα hβ
  have hsol' := hsol; rw [isEntireCauchySol_def] at hsol'; obtain ⟨hc1, hc2, _, hd0, _⟩ := hsol'
  have hg_cont : Continuous (fun t ↦ (f t) ^ k) := hf_cont.pow k
  have hg_pos : ∀ t, 0 < (f t) ^ k := fun t ↦ pow_pos (hf_pos t) k
  have hu1 : ContDiff ℝ 1 u := contDiff_radial_one hc1 hd0
  have hu2 : ContDiffOn ℝ 2 u ({0}ᶜ) := contDiffOn_radial_two_compl_zero hc2
  obtain ⟨hnt, hpde⟩ := radial_entire_pGrad_diff_and_admissible hk1 hkn hp hα hβ hf_cont hf_pos hsol
  refine ⟨hu1, hu2, hnt, hpde, fun hp_le ↦ ?_, fun hp_gt δ hδ1 hδ2 ↦ ?_⟩
  · have hτ_ge := (kHessian_param_equivalences (n := n) (α := α) hk1 hp).1.mp hp_le
    have hreg := entire_cauchy_regularity hg_cont hg_pos hq hθ hτ hsol
    have hv_c2 : ContDiffOn ℝ 2 v (Ici 0) :=
      (eq_or_lt_of_le hτ_ge).elim (fun h ↦ (hreg.2.2.1 h.symm).1) fun h ↦ (hreg.2.1 h).1
    rw [isEntireKHessianSubsolC2_def]
    exact ⟨contDiff_radial_two hv_c2 hd0, hnt, fun x hx ↦
      ⟨(hpde x hx).1, (hpde x hx).2.1, (hpde x hx).2.2.ge⟩⟩
  · set θ := kHessianTheta k p β; set q := kHessianQ n k p; set τ := kHessianTau n k p α β
    set γ : ℝ := (τ - θ * (q + 1)) / θ
    have hτ_lt := (kHessian_param_equivalences (n := n) (α := α) hk1 hp).2.1.mp hp_gt
    have hδ_lt : δ < θ / (θ * (q + 1) - τ) := by
      rw [(kHessian_param_equivalences (n := n) (α := α) hk1 hp).2.2.1 hp_gt]; exact hδ2
    have hγ_int : -1 < δ * γ := by
      have h1 : δ * (θ * (q + 1) - τ) < θ := (lt_div_iff₀ (by linarith)).mp hδ_lt
      rw [show δ * γ = -(δ * (θ * (q + 1) - τ)) / θ by dsimp only [γ]; ring, lt_div_iff₀ hθ]
      linarith
    have hsol1 := isCauchySolOn_of_isEntireCauchySol hsol one_pos
    set L₁ := kHessianC n k p β * ((f a) ^ k / τ) ^ (1 / θ)
    set L₂ := kHessianC n k p β * (1 / θ - q / τ) * τ ^ (1 - 1 / θ) * ((f a) ^ k) ^ (1 / θ)
    obtain ⟨r₁, hr₁, hr₁p⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      (Metric.tendsto_nhds.mp (cauchy_deriv_asymp hg_cont hg_pos hq hθ hτ hsol1) 1 one_pos))
    obtain ⟨r₂, hr₂, hr₂p⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      (Metric.tendsto_nhds.mp (cauchy_second_deriv_asymp hg_cont hg_pos hq hθ hτ hsol1) 1 one_pos))
    set C₀ : ℝ := max (|L₁| + 1) (|L₂| + 1); set r₀ : ℝ := min r₁ r₂
    have hbd : ∀ r ∈ Ioo 0 r₀, |deriv (deriv v) r| ≤ C₀ * r ^ γ ∧ |deriv v r / r| ≤ C₀ * r ^ γ := by
      intro r hr; have hrγ : 0 < r ^ γ := Real.rpow_pos_of_pos hr.1 γ
      have hdist : dist r 0 = r := by rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      have h1 := hr₁p (hdist.trans_lt (lt_of_lt_of_le hr.2 (min_le_left _ _))) hr.1
      have h2 := hr₂p (hdist.trans_lt (lt_of_lt_of_le hr.2 (min_le_right _ _))) hr.1
      rw [Real.dist_eq] at h1 h2
      have hdd : |deriv (deriv v) r| ≤ C₀ * r ^ γ := by
        have hle : |deriv (deriv v) r / r ^ γ| ≤ |L₂| + 1 := by
          linarith [abs_sub_abs_le_abs_sub (deriv (deriv v) r / r ^ γ) L₂]
        rw [abs_div, abs_of_pos hrγ, div_le_iff₀ hrγ] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hrγ.le)
      have hd : |deriv v r / r| ≤ C₀ * r ^ γ := by
        have hpow : r ^ ((τ - θ * q) / θ) = r ^ γ * r := by
          rw [show (τ - θ * q) / θ = γ + 1 by dsimp only [γ]; field_simp [hθ.ne']; ring,
            Real.rpow_add hr.1, Real.rpow_one]
        have hle : |deriv v r / r ^ ((τ - θ * q) / θ)| ≤ |L₁| + 1 := by
          linarith [abs_sub_abs_le_abs_sub (deriv v r / r ^ ((τ - θ * q) / θ)) L₁]
        rw [hpow, ← div_div, div_right_comm, abs_div, abs_of_pos hrγ, div_le_iff₀ hrγ] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrγ.le)
      exact ⟨hdd, hd⟩
    rw [isEntireKHessianSubsolW2_def]
    exact ⟨hu1, hu2, memW2pLocRn_radial hn hδ1 hc1 hc2 hd0 hγ_int
      (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (lt_min hr₁ hr₂) hbd, hnt,
      fun x hx ↦ ⟨(hpde x hx).1, (hpde x hx).2.1, (hpde x hx).2.2.ge⟩⟩

/-! ### 3. Lemma 4.1 (Comparison Principle) -/

/-- Lemma 4.1 (i): when `p ≤ α + β + 2`, any blow-up radial solution `v` of (4.20) on `[0, R)`
defines a `C^2(B_R)` barrier dominating every entire `C^2(ℝⁿ)` admissible subsolution `u` of
(1.5) on `B_R(0)`. -/
theorem lemma_4_1_i {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) (hp_le : p ≤ α + β + 2)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t)
    {a R : ℝ} {v : ℝ → ℝ}
    (hsol : IsCauchySolOn (kHessianC n k p β) (kHessianQ n k p)
      (kHessianTau n k p α β) (kHessianTheta k p β) a (fun t ↦ (f t) ^ k) v R)
    (hblow : Tendsto v (𝓝[<] R) atTop)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireKHessianSubsolC2 k p α β f u) :
    ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) (Metric.ball 0 R) ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, u x ≤ v ‖x‖ := by
  have hn : 1 ≤ n := hk1.trans hkn
  obtain ⟨_, hq, hθ, hτ⟩ := kHessian_params_basic hk1 hkn hp hα hβ
  have hτ_ge := (kHessian_param_equivalences (n := n) (α := α) hk1 hp).1.mp hp_le
  have hsol' := hsol; rw [isCauchySolOn_def] at hsol'
  have hv_c2 : ContDiffOn ℝ 2 v (Ico 0 R) :=
    (eq_or_lt_of_le hτ_ge).elim
      (fun h ↦ (cauchy_reg_eq (hf_cont.pow k) (fun t ↦ pow_pos (hf_pos t) k) hq hθ hτ hsol
        h.symm).1)
      fun h ↦ (cauchy_reg_gt (hf_cont.pow k) (fun t ↦ pow_pos (hf_pos t) k) hq hθ hτ hsol h).1
  rw [isEntireKHessianSubsolC2_def] at hu
  rw [kHessianC_def, kHessianQ_def, kHessianTau_def, kHessianTheta_def] at hsol
  exact ⟨contDiffOn_radial_two hsol'.1 hv_c2 hsol'.2.2.2.2.1,
    kHessian_radial_comparison_contDiff2 hn hk1 hkn hp hα hβ hf_cont hf_mono hf_pos hsol hblow
      hu.1 hu.2.2⟩

/-- Lemma 4.1 (ii): when `p > α + β + 2` and `(p - 1) * α + β ≥ 0`, any blow-up radial solution
`v` of (4.20) on `[0, R)` satisfies `|Dw|^{p-2} Dw ∈ C^1(B_R)`, `v ∈ W^{2, δ}(0, R')`, and
dominates every entire `W^{2, δ}_{loc}(ℝⁿ)` admissible subsolution `u` of (1.5) on `B_R(0)`. -/
theorem lemma_4_1_ii {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β δ : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1)
    (hp_gt : α + β + 2 < p) (hαβ : 0 ≤ (p - 1) * α + β)
    (hδ1 : 1 < δ) (hδ2 : δ < (p - β - 1) / (p - α - β - 2))
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t)
    {a R : ℝ} {v : ℝ → ℝ}
    (hsol : IsCauchySolOn (kHessianC n k p β) (kHessianQ n k p)
      (kHessianTau n k p α β) (kHessianTheta k p β) a (fun t ↦ (f t) ^ k) v R)
    (hblow : Tendsto v (𝓝[<] R) atTop)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireKHessianSubsolW2 k p α β δ hδ1.le f u) :
    ContDiffOn ℝ 1 (pGrad p (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖)) (Metric.ball 0 R) ∧
      (∀ R' ∈ Ioo 0 R, MemW2pIoo R' δ hδ1.le v) ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, u x ≤ v ‖x‖ := by
  have hn : 1 ≤ n := hk1.trans hkn
  obtain ⟨_, hq, hθ, hτ⟩ := kHessian_params_basic hk1 hkn hp hα hβ
  have heq := kHessian_param_equivalences (n := n) (α := α) (β := β) hk1 hp
  have hδ_lt : δ < kHessianTheta k p β /
      (kHessianTheta k p β * (kHessianQ n k p + 1) - kHessianTau n k p α β) := by
    rw [heq.2.2.1 hp_gt]; exact hδ2
  have hpGrad := contDiffOn_pGrad_kHessian_radial hk1 hkn hp hα hβ hαβ hf_cont hf_pos hsol
  have hw2p : ∀ R' ∈ Ioo 0 R, MemW2pIoo R' δ hδ1.le v := fun R' hR' ↦
    cauchy_reg_lt (hf_cont.pow k) (fun t ↦ pow_pos (hf_pos t) k) hq hθ hτ hsol hR'
      (heq.2.1.mp hp_gt) hδ1 hδ_lt
  rw [isEntireKHessianSubsolW2_def] at hu
  rw [kHessianC_def, kHessianQ_def, kHessianTau_def, kHessianTheta_def] at hsol
  exact ⟨hpGrad, hw2p, kHessian_radial_comparison hn hk1 hkn hp hα hβ hf_cont hf_mono hf_pos hsol
    hblow hu.1 hu.2.1 hu.2.2.2.2⟩

/-- Any `C^1(0, R)` function blowing up to `+∞` as `r → R⁻` cannot belong to `W^{2, δ}(0, R)`
for `δ ≥ 1` (`MemW2pIoo R δ hδ v`), because `v' ∈ L^δ(0, R) ⊆ L^1(0, R)` forces `v` to remain
bounded near `R`. In particular, the literal `W^{2, δ}(0, R)` hypothesis in Lemma 4.1(ii)
(`JTX-Cauchy-2026.01.04.tex:907`) is mutually incompatible with blow-up at `R`, so `lemma_4_1_ii`
establishes `∀ R' ∈ Ioo 0 R, MemW2pIoo R' δ hδ1.le v` instead. -/
theorem not_memW2pIoo_of_tendsto_atTop {R δ : ℝ} (hR : 0 < R) (hδ : 1 ≤ δ) {v : ℝ → ℝ}
    (hv1 : ContDiffOn ℝ 1 v (Ioo 0 R)) (hblow : Tendsto v (𝓝[<] R) atTop) :
    ¬ MemW2pIoo R δ hδ v := by
  rw [memW2pIoo_def]; dsimp only
  rintro ⟨u, hu⟩
  have h1_le : (1 : ENNReal) ≤ ENNReal.ofReal δ := by simpa using ENNReal.ofReal_le_ofReal hδ
  have : Fact ((1 : ENNReal) ≤ ENNReal.ofReal δ) := ⟨h1_le⟩
  have hu1 : (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 R)] v := by
    rw [TauCeti.Wkp.value_firstOrder]; exact hu
  have hfderiv_memLp : MemLp (fderiv ℝ v) (ENNReal.ofReal δ) (volume.restrict (Ioo 0 R)) :=
    TauCeti.W1p.memLp_fderiv_of_contDiffOn (TauCeti.Wkp.firstOrder 1 u) hv1 hu1
  have : IsFiniteMeasure (volume.restrict (Ioo 0 R)) := ⟨by simp [Real.volume_Ioo]⟩
  have hfderiv_int : IntegrableOn (fderiv ℝ v) (Ioo 0 R) volume :=
    hfderiv_memLp.integrable h1_le
  have hderiv_int : IntegrableOn (deriv v) (Ioo 0 R) volume := by
    refine hfderiv_int.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_aestronglyMeasurable
        hfderiv_int.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    · change ‖fderiv ℝ v x 1‖ ≤ ‖fderiv ℝ v x‖
      simpa using ContinuousLinearMap.le_opNorm (fderiv ℝ v x) (1 : ℝ)
  have hbound : ∀ r ∈ Ico (R / 2) R, v r ≤ v (R / 2) + ∫ s in Ioo 0 R, ‖deriv v s‖ := fun r hr ↦ by
    have hsub : Icc (R / 2) r ⊆ Ioo 0 R := fun s hs ↦
      ⟨lt_of_lt_of_le (half_pos hR) hs.1, lt_of_le_of_lt hs.2 hr.2⟩
    have hdiff : ∀ s ∈ uIcc (R / 2) r, HasDerivAt v (deriv v s) s := fun s hs ↦ by
      rw [uIcc_of_le hr.1] at hs
      exact ((hv1.contDiffAt (isOpen_Ioo.mem_nhds (hsub hs))).differentiableAt
        (by norm_num)).hasDerivAt
    have hint_iv : IntervalIntegrable (deriv v) volume (R / 2) r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr
        (hderiv_int.mono_set (Ioc_subset_Icc_self.trans hsub))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint_iv
    have hle1 : ∫ s in (R / 2)..r, deriv v s ≤ ∫ s in Ioc (R / 2) r, ‖deriv v s‖ := by
      rw [intervalIntegral.integral_of_le hr.1]
      exact (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (deriv v))
    have hle2 : ∫ s in Ioc (R / 2) r, ‖deriv v s‖ ≤ ∫ s in Ioo 0 R, ‖deriv v s‖ :=
      setIntegral_mono_set hderiv_int.norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall (Ioc_subset_Icc_self.trans hsub))
    linarith
  have hev_gt : ∀ᶠ r in 𝓝[<] R, v (R / 2) + ∫ s in Ioo 0 R, ‖deriv v s‖ < v r :=
    hblow.eventually (eventually_gt_atTop _)
  have hev_mem : ∀ᶠ r in 𝓝[<] R, r ∈ Ico (R / 2) R := by
    have hnhds : Ioi (R / 2) ∈ 𝓝 R := isOpen_Ioi.mem_nhds (half_lt_self hR)
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with r hr1 hr2
    exact ⟨le_of_lt hr1, hr2⟩
  obtain ⟨r, hr_gt, hr_mem⟩ := (hev_gt.and hev_mem).exists
  exact not_le_of_gt hr_gt (hbound r hr_mem)

/-! ### 4. Lemma 4.2 (Equivalence with Entire Solutions of Cauchy Problem (4.20)) -/

/-- Lemma 4.2 (i): when `p ≤ α + β + 2`, equation (1.5) admits an entire nontrivial `C^2(ℝⁿ)`
admissible subsolution iff (4.20) admits an entire `C^2[0, +∞)` solution for some `a`. -/
theorem lemma_4_2_i {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) (hp_le : p ≤ α + β + 2)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntireKHessianSubsolC2 k p α β f u) ↔
      ∃ a : ℝ, ∃ v : ℝ → ℝ,
        IsEntireCauchySol (kHessianC n k p β) (kHessianQ n k p)
          (kHessianTau n k p α β) (kHessianTheta k p β) a (fun t ↦ (f t) ^ k) v ∧
        ContDiffOn ℝ 2 v (Ici 0) := by
  obtain ⟨hC, hq, hθ, hτ⟩ := kHessian_params_basic hk1 hkn hp hα hβ
  obtain ⟨hg_cont, hg_mono, hg_pos⟩ := pow_k_props (k := k) hf_cont hf_mono hf_pos
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨_, v, hsol, _⟩ ↦ ⟨fun x ↦ v ‖x‖,
    (radial_entire_kHessian_solution hk1 hkn hp hα hβ hf_cont hf_pos hsol).2.2.2.2.1 hp_le⟩⟩
  rcases exists_maximal_cauchy_solution hg_cont hg_mono hg_pos hq hθ hC hτ (u 0 - 1) with
    ⟨v, hsol⟩ | ⟨R, v, hsol, hblow⟩
  · have hτ_ge := (kHessian_param_equivalences (n := n) (α := α) (β := β) hk1 hp).1.mp hp_le
    have hreg := entire_cauchy_regularity hg_cont hg_pos hq hθ hτ hsol
    exact ⟨u 0 - 1, v, hsol,
      (eq_or_lt_of_le hτ_ge).elim (fun h ↦ (hreg.2.2.1 h.symm).1) fun h ↦ (hreg.2.1 h).1⟩
  · exfalso
    have hsol' := hsol; rw [isCauchySolOn_def] at hsol'
    have hcomp := (lemma_4_1_i hk1 hkn hp hα hβ hp_le hf_cont hf_mono hf_pos hsol hblow hu).2
      0 (Metric.mem_ball_self hsol'.1)
    rw [norm_zero, hsol'.2.2.2.1] at hcomp; linarith

/-- Corollary of Lemma 4.2 (i) dropping the redundant `C^2[0, +∞)` regularity conjunct. -/
theorem lemma_4_2_i_iff_entire {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1) (hp_le : p ≤ α + β + 2)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntireKHessianSubsolC2 k p α β f u) ↔
      ∃ a : ℝ, ∃ v : ℝ → ℝ,
        IsEntireCauchySol (kHessianC n k p β) (kHessianQ n k p)
          (kHessianTau n k p α β) (kHessianTheta k p β) a (fun t ↦ (f t) ^ k) v :=
  ⟨fun h ↦ let ⟨a, v, hsol, _⟩ := (lemma_4_2_i hk1 hkn hp hα hβ hp_le hf_cont hf_mono hf_pos).mp h
      ⟨a, v, hsol⟩,
   fun ⟨_, v, hsol⟩ ↦ ⟨fun x ↦ v ‖x‖,
    (radial_entire_kHessian_solution hk1 hkn hp hα hβ hf_cont hf_pos hsol).2.2.2.2.1 hp_le⟩⟩

/-- Lemma 4.2 (ii): when `p > α + β + 2`, `(p - 1) * α + β ≥ 0`, and
`1 < δ < (p - β - 1) / (p - α - β - 2)`, equation (1.5) admits an entire nontrivial
`W^{2, δ}_{loc}(ℝⁿ)` admissible subsolution iff (4.20) admits an entire `W^{2, δ}_{loc}(0, +∞)`
solution for some `a`. -/
theorem lemma_4_2_ii {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β δ : ℝ} (hp : 1 < p) (hα : -1 < α) (hβ : β < p - 1)
    (hp_gt : α + β + 2 < p) (hαβ : 0 ≤ (p - 1) * α + β)
    (hδ1 : 1 < δ) (hδ2 : δ < (p - β - 1) / (p - α - β - 2))
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntireKHessianSubsolW2 k p α β δ hδ1.le f u) ↔
      ∃ a : ℝ, ∃ v : ℝ → ℝ,
        IsEntireCauchySol (kHessianC n k p β) (kHessianQ n k p)
          (kHessianTau n k p α β) (kHessianTheta k p β) a (fun t ↦ (f t) ^ k) v ∧
        MemW2pLocPos δ hδ1.le v := by
  obtain ⟨hC, hq, hθ, hτ⟩ := kHessian_params_basic hk1 hkn hp hα hβ
  obtain ⟨hg_cont, hg_mono, hg_pos⟩ := pow_k_props (k := k) hf_cont hf_mono hf_pos
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨_, v, hsol, _⟩ ↦ ⟨fun x ↦ v ‖x‖,
    (radial_entire_kHessian_solution hk1 hkn hp hα hβ hf_cont hf_pos hsol).2.2.2.2.2
      hp_gt δ hδ1 hδ2⟩⟩
  rcases exists_maximal_cauchy_solution hg_cont hg_mono hg_pos hq hθ hC hτ (u 0 - 1) with
    ⟨v, hsol⟩ | ⟨R, v, hsol, hblow⟩
  · have heq := kHessian_param_equivalences (n := n) (α := α) (β := β) hk1 hp
    have hδ_lt : δ < kHessianTheta k p β /
        (kHessianTheta k p β * (kHessianQ n k p + 1) - kHessianTau n k p α β) := by
      rw [heq.2.2.1 hp_gt]; exact hδ2
    exact ⟨u 0 - 1, v, hsol,
      (entire_cauchy_regularity hg_cont hg_pos hq hθ hτ hsol).2.2.2 (heq.2.1.mp hp_gt) δ hδ1 hδ_lt⟩
  · exfalso
    have hsol' := hsol; rw [isCauchySolOn_def] at hsol'
    have hcomp := (lemma_4_1_ii hk1 hkn hp hα hβ hp_gt hαβ hδ1 hδ2
      hf_cont hf_mono hf_pos hsol hblow hu).2.2 0 (Metric.mem_ball_self hsol'.1)
    rw [norm_zero, hsol'.2.2.2.1] at hcomp; linarith

/-! ### 5. Theorem 4.1 (Keller–Osserman Theorem for $p$-$k$-Hessian Equations) -/

/-- Theorem 4.1 (i): Keller–Osserman characterization of entire `C^2(ℝⁿ)` admissible subsolutions
of (1.5) when `α ≥ 1 / k - 1` and `p ≤ α + β + 2`. -/
theorem theorem_4_1_i {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : 1 / (k : ℝ) - 1 ≤ α) (hβ : β < p - 1)
    (hp_le : p ≤ α + β + 2)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntireKHessianSubsolC2 k p α β f u) ↔
      SatisfiesKO ((k : ℝ) * (p - β - 1)) (fun t ↦ (f t) ^ k) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hα_gt : -1 < α := by linarith [one_div_pos.mpr hk_pos]
  obtain ⟨hC, hq, hθ, _⟩ := kHessian_params_basic hk1 hkn hp hα_gt hβ
  have hτ_ge := (kHessian_param_equivalences (n := n) (α := α) (β := β) hk1 hp).2.2.2.1.mp hα
  obtain ⟨hg_cont, hg_mono, hg_pos⟩ := pow_k_props (k := k) hf_cont hf_mono hf_pos
  rw [lemma_4_2_i_iff_entire hk1 hkn hp hα_gt hβ hp_le hf_cont hf_mono hf_pos, ← kHessianTheta_def]
  exact ⟨fun hex ↦ theorem_1_2_necessity hg_cont hg_mono hg_pos hq hθ hC hτ_ge hex,
    fun hKO ↦ ⟨0, theorem_1_2_sufficiency hg_cont hg_mono hg_pos hq hθ hC hτ_ge hKO 0⟩⟩

/-- Theorem 4.1 (ii): Keller–Osserman characterization of entire `W^{2, δ}_{loc}(ℝⁿ)` admissible
subsolutions of (1.5) when `α ≥ 1 / k - 1`, `p > α + β + 2`, `(p - 1) * α + β ≥ 0`, and
`1 < δ < (p - β - 1) / (p - α - β - 2)`. -/
theorem theorem_4_1_ii {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β δ : ℝ} (hp : 1 < p) (hα : 1 / (k : ℝ) - 1 ≤ α) (hβ : β < p - 1)
    (hp_gt : α + β + 2 < p) (hαβ : 0 ≤ (p - 1) * α + β)
    (hδ1 : 1 < δ) (hδ2 : δ < (p - β - 1) / (p - α - β - 2))
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntireKHessianSubsolW2 k p α β δ hδ1.le f u) ↔
      SatisfiesKO ((k : ℝ) * (p - β - 1)) (fun t ↦ (f t) ^ k) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hα_gt : -1 < α := by linarith [one_div_pos.mpr hk_pos]
  obtain ⟨hC, hq, hθ, _⟩ := kHessian_params_basic hk1 hkn hp hα_gt hβ
  have heq := kHessian_param_equivalences (n := n) (α := α) (β := β) hk1 hp
  have hτ_ge := heq.2.2.2.1.mp hα
  obtain ⟨hg_cont, hg_mono, hg_pos⟩ := pow_k_props (k := k) hf_cont hf_mono hf_pos
  rw [lemma_4_2_ii hk1 hkn hp hα_gt hβ hp_gt hαβ hδ1 hδ2 hf_cont hf_mono hf_pos,
    ← kHessianTheta_def]
  refine ⟨fun ⟨a, v, hsol, _⟩ ↦ theorem_1_2_necessity hg_cont hg_mono hg_pos hq hθ hC hτ_ge
      ⟨a, v, hsol⟩, fun hKO ↦ ?_⟩
  obtain ⟨v, hsol⟩ := theorem_1_2_sufficiency hg_cont hg_mono hg_pos hq hθ hC hτ_ge hKO 0
  have hδ_lt : δ < kHessianTheta k p β /
      (kHessianTheta k p β * (kHessianQ n k p + 1) - kHessianTau n k p α β) := by
    rw [heq.2.2.1 hp_gt]; exact hδ2
  exact ⟨0, v, hsol,
    (entire_cauchy_regularity hg_cont hg_pos hq hθ (by linarith) hsol).2.2.2
      (heq.2.1.mp hp_gt) δ hδ1 hδ_lt⟩

/-- Theorem 4.1: combined Keller–Osserman theorem for the $p$-$k$-Hessian equation (1.5). -/
theorem theorem_4_1 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα : 1 / (k : ℝ) - 1 ≤ α) (hβ : β < p - 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    (p ≤ α + β + 2 →
      ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntireKHessianSubsolC2 k p α β f u) ↔
        SatisfiesKO ((k : ℝ) * (p - β - 1)) (fun t ↦ (f t) ^ k))) ∧
    (α + β + 2 < p → 0 ≤ (p - 1) * α + β →
      ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
        ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntireKHessianSubsolW2 k p α β δ hδ1.le f u) ↔
          SatisfiesKO ((k : ℝ) * (p - β - 1)) (fun t ↦ (f t) ^ k))) :=
  ⟨fun hp_le ↦ theorem_4_1_i hk1 hkn hp hα hβ hp_le hf_cont hf_mono hf_pos,
   fun hp_gt hαβ _ hδ1 hδ2 ↦
     theorem_4_1_ii hk1 hkn hp hα hβ hp_gt hαβ hδ1 hδ2 hf_cont hf_mono hf_pos⟩

/-! ### 6. Theorem 4.2 (Subcritical Weight Range `-1 < α < 1 / k - 1`) -/

/-- Theorem 4.2 (a): when `-1 < α < 1 / k - 1`, the weighted Keller–Osserman condition (4.32)
implies existence of an entire nontrivial radial admissible solution `u ∈ C^1(ℝⁿ) ∩ C^2(ℝⁿ \ {0})`
of (1.5), with `C^2(ℝⁿ)` or `W^{2, δ}_{loc}(ℝⁿ)` regularity in regimes (i) and (ii). -/
theorem theorem_4_2_a {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα_lo : -1 < α) (hα_hi : α < 1 / (k : ℝ) - 1) (hβ : β < p - 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t)
    (hKOw : ∃ ε ∈ Ioo 0 ((k : ℝ) * (α + 1)),
      SatisfiesKOWeighted ((k : ℝ) * (p - β - 1)) ((1 - ε) / ((k : ℝ) * (α + 1) - ε))
        (fun t ↦ (f t) ^ k)) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ ContDiffOn ℝ 2 u ({0}ᶜ) ∧ (∃ x y, u x ≠ u y) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        DifferentiableAt ℝ (pGrad p u) x ∧
        (∃ lam : Fin n → ℝ,
          HasRealEigenvalues (pHessianMatrix p u x) lam ∧ lam ∈ GardingVecCone n k) ∧
        ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedSK k (pHessianMatrix p u x)) ∧
      (p ≤ α + β + 2 → IsEntireKHessianSubsolC2 k p α β f u) ∧
      (α + β + 2 < p → 0 ≤ (p - 1) * α + β →
        ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
          IsEntireKHessianSubsolW2 k p α β δ hδ1.le f u) := by
  obtain ⟨hC, hq, hθ, _⟩ := kHessian_params_basic hk1 hkn hp hα_lo hβ
  obtain ⟨hτ_lo, hτ_hi⟩ :=
    (kHessian_param_equivalences (n := n) (α := α) (β := β) hk1 hp).2.2.2.2.1.mp ⟨hα_lo, hα_hi⟩
  obtain ⟨hg_cont, hg_mono, hg_pos⟩ := pow_k_props (k := k) hf_cont hf_mono hf_pos
  have hKOw' : ∃ ε ∈ Ioo 0 (kHessianTau n k p α β - kHessianTheta k p β * kHessianQ n k p),
      SatisfiesKOWeighted (kHessianTheta k p β)
        ((1 - ε) / (kHessianTau n k p α β - kHessianTheta k p β * kHessianQ n k p - ε))
        (fun t ↦ (f t) ^ k) := by
    rw [kHessian_tau_sub_theta_q (n := n) (α := α) (β := β) hk1 hp, kHessianTheta_def]; exact hKOw
  obtain ⟨v, hsol, _⟩ := theorem_1_3_a hg_cont hg_mono hg_pos hq hθ hC hτ_lo hτ_hi hKOw' 0
  have hrad := radial_entire_kHessian_solution hk1 hkn hp hα_lo hβ hf_cont hf_pos hsol
  exact ⟨fun x ↦ v ‖x‖, hrad.1, hrad.2.1, hrad.2.2.1,
    fun x hx ↦ ⟨(hrad.2.2.2.1 x hx).1, (hrad.2.2.2.1 x hx).2.1, (hrad.2.2.2.1 x hx).2.2.ge⟩,
    hrad.2.2.2.2.1, fun hp_gt _ δ hδ1 hδ2 ↦ hrad.2.2.2.2.2 hp_gt δ hδ1 hδ2⟩

/-- Theorem 4.2 (b): when `-1 < α < 1 / k - 1`, existence of an entire nontrivial admissible
subsolution of (1.5) in regime (i) or (ii) implies the Keller–Osserman condition (4.31). -/
theorem theorem_4_2_b {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα_lo : -1 < α) (hα_hi : α < 1 / (k : ℝ) - 1) (hβ : β < p - 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t)
    (hex : (p ≤ α + β + 2 ∧
        ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntireKHessianSubsolC2 k p α β f u) ∨
      (α + β + 2 < p ∧ 0 ≤ (p - 1) * α + β ∧
        ∃ δ : ℝ, ∃ hδ1 : 1 < δ, δ < (p - β - 1) / (p - α - β - 2) ∧
          ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntireKHessianSubsolW2 k p α β δ hδ1.le f u)) :
    SatisfiesKO ((k : ℝ) * (p - β - 1)) (fun t ↦ (f t) ^ k) := by
  obtain ⟨hC, hq, hθ, _⟩ := kHessian_params_basic hk1 hkn hp hα_lo hβ
  obtain ⟨hτ_lo, hτ_hi⟩ :=
    (kHessian_param_equivalences (n := n) (α := α) (β := β) hk1 hp).2.2.2.2.1.mp ⟨hα_lo, hα_hi⟩
  obtain ⟨hg_cont, hg_mono, hg_pos⟩ := pow_k_props (k := k) hf_cont hf_mono hf_pos
  rw [← kHessianTheta_def]
  rcases hex with ⟨hp_le, hex_u⟩ | ⟨hp_gt, hαβ, δ, hδ1, hδ2, hex_u⟩
  · obtain ⟨a, v, hsol⟩ :=
      (lemma_4_2_i_iff_entire hk1 hkn hp hα_lo hβ hp_le hf_cont hf_mono hf_pos).mp hex_u
    exact theorem_1_3_b hg_cont hg_mono hg_pos hq hθ hC hτ_lo hτ_hi ⟨a, v, hsol⟩
  · obtain ⟨a, v, hsol, _⟩ :=
      (lemma_4_2_ii hk1 hkn hp hα_lo hβ hp_gt hαβ hδ1 hδ2 hf_cont hf_mono hf_pos).mp hex_u
    exact theorem_1_3_b hg_cont hg_mono hg_pos hq hθ hC hτ_lo hτ_hi ⟨a, v, hsol⟩

/-- Theorem 4.2: combined sufficiency (a) and necessity (b) for (1.5) in `-1 < α < 1 / k - 1`. -/
theorem theorem_4_2 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p α β : ℝ} (hp : 1 < p) (hα_lo : -1 < α) (hα_hi : α < 1 / (k : ℝ) - 1) (hβ : β < p - 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    ((∃ ε ∈ Ioo 0 ((k : ℝ) * (α + 1)),
        SatisfiesKOWeighted ((k : ℝ) * (p - β - 1)) ((1 - ε) / ((k : ℝ) * (α + 1) - ε))
          (fun t ↦ (f t) ^ k)) →
      ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 1 u ∧ ContDiffOn ℝ 2 u ({0}ᶜ) ∧ (∃ x y, u x ≠ u y) ∧
        (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
          DifferentiableAt ℝ (pGrad p u) x ∧
          (∃ lam : Fin n → ℝ,
            HasRealEigenvalues (pHessianMatrix p u x) lam ∧ lam ∈ GardingVecCone n k) ∧
          ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedSK k (pHessianMatrix p u x)) ∧
        (p ≤ α + β + 2 → IsEntireKHessianSubsolC2 k p α β f u) ∧
        (α + β + 2 < p → 0 ≤ (p - 1) * α + β →
          ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - β - 1) / (p - α - β - 2) →
            IsEntireKHessianSubsolW2 k p α β δ hδ1.le f u)) ∧
    (((p ≤ α + β + 2 ∧
          ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntireKHessianSubsolC2 k p α β f u) ∨
        (α + β + 2 < p ∧ 0 ≤ (p - 1) * α + β ∧
          ∃ δ : ℝ, ∃ hδ1 : 1 < δ, δ < (p - β - 1) / (p - α - β - 2) ∧
            ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntireKHessianSubsolW2 k p α β δ hδ1.le f u)) →
      SatisfiesKO ((k : ℝ) * (p - β - 1)) (fun t ↦ (f t) ^ k)) :=
  ⟨fun hKOw ↦ theorem_4_2_a hk1 hkn hp hα_lo hα_hi hβ hf_cont hf_mono hf_pos hKOw,
   fun hex ↦ theorem_4_2_b hk1 hkn hp hα_lo hα_hi hβ hf_cont hf_mono hf_pos hex⟩

/-! ### 7. Special Cases from Sections 4.1–4.2 (Equations (4.7), (4.10), and (4.16)) -/

/-- Section 4.1 special case (eq. (4.7), `p = 2, α = 0, β = 0`): standard $k$-Hessian equation
`S_k^{1/k}(D^2 u) = f(u)`. -/
theorem standard_kHessian_keller_osserman {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntireKHessianSubsolC2 k 2 0 0 f u) ↔
      SatisfiesKO (k : ℝ) (fun t ↦ (f t) ^ k) := by
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hα : 1 / (k : ℝ) - 1 ≤ 0 := by linarith [div_le_one_of_le₀ hk_ge1 (by positivity)]
  have h := theorem_4_1_i hk1 hkn (p := 2) (α := 0) (β := 0) (by norm_num) hα (by norm_num)
    (by norm_num) hf_cont hf_mono hf_pos
  rwa [show (k : ℝ) * (2 - 0 - 1) = (k : ℝ) by ring] at h

/-- Section 4.1 special case (eq. (4.10), `p = 2`): degenerate/singular $k$-Hessian equation
`S_k^{1/k}(D^2 u) = |x|^α |Du|^β f(u)` with `α ≥ 1 / k - 1`, `β < 1`, and `0 ≤ α + β`. -/
theorem weighted_kHessian_keller_osserman {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β : ℝ} (hα : 1 / (k : ℝ) - 1 ≤ α) (hβ : β < 1) (hαβ : 0 ≤ α + β)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntireKHessianSubsolC2 k 2 α β f u) ↔
      SatisfiesKO ((k : ℝ) * (1 - β)) (fun t ↦ (f t) ^ k) := by
  have h := theorem_4_1_i hk1 hkn (p := 2) (by norm_num) hα (by linarith) (by linarith)
    hf_cont hf_mono hf_pos
  rwa [show (2 : ℝ) - β - 1 = 1 - β by ring] at h

/-- Section 4.2 special case (eq. (4.16), `α = 0, β = 0`): unweighted $p$-$k$-Hessian equation
`S_k^{1/k}(D(|Du|^{p-2} Du)) = f(u)` in both the `C^2(ℝⁿ)` and `W^{2, δ}_{loc}(ℝⁿ)` regimes. -/
theorem unweighted_pKHessian_keller_osserman {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p : ℝ} (hp : 1 < p)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) (hf_pos : ∀ t, 0 < f t) :
    (p ≤ 2 → ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntireKHessianSubsolC2 k p 0 0 f u) ↔
      SatisfiesKO ((k : ℝ) * (p - 1)) (fun t ↦ (f t) ^ k))) ∧
    (2 < p → ∀ δ : ℝ, (hδ1 : 1 < δ) → δ < (p - 1) / (p - 2) →
      ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsEntireKHessianSubsolW2 k p 0 0 δ hδ1.le f u) ↔
        SatisfiesKO ((k : ℝ) * (p - 1)) (fun t ↦ (f t) ^ k))) := by
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hα : 1 / (k : ℝ) - 1 ≤ 0 := by linarith [div_le_one_of_le₀ hk_ge1 (by positivity)]
  have h41 := theorem_4_1 hk1 hkn hp hα (show (0 : ℝ) < p - 1 by linarith) hf_cont hf_mono hf_pos
  exact ⟨fun hp2 ↦ by simpa using h41.1 (by linarith),
    fun hp2 δ hδ1 hδ2 ↦ by simpa using h41.2 (by linarith) (by norm_num) δ hδ1 (by simpa using hδ2)⟩

end Papers.arxiv_2601_05550

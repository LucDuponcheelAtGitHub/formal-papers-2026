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

public import Papers.arxiv_2601_05550.RadialSobolev

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Explicit Entire $\Pi_k$-Hessian Subsolutions (`arXiv:2601.05550`)

Formalizes the six explicit entire admissible subsolution examples of Section 6 of
`arXiv:2601.05550` on `IsEntirePiKHessianSubsolC2` and `IsEntirePiKHessianSubsolW2`, together
with Case-1 counterexamples and sharp repairs for the exponent/constant slips in the fourth and
fifth examples.
-/

public section

noncomputable section

open Filter Finset Matrix Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2601_05550

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Shared Algebraic and Radial Calculus Helpers -/

private lemma choose_ratios {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.choose (n - 1) (k - 1) : ℝ) / (Nat.choose n k : ℝ) = (k : ℝ) / (n : ℝ) ∧
      (Nat.choose (n - 1) k : ℝ) / (Nat.choose n k : ℝ) = ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC : 0 < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hright : (Nat.choose (n - 1) k : ℝ) / (Nat.choose n k : ℝ) =
      ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
    have hnat : Nat.choose (n - 1) k * n = Nat.choose n k * (n - k) := by
      have h := Nat.choose_mul_succ_eq (n - 1) k; rwa [Nat.sub_add_cancel (by omega)] at h
    have hreal : (Nat.choose (n - 1) k : ℝ) * (n : ℝ) = (Nat.choose n k : ℝ) * ((n : ℝ) - k) := by
      simpa [Nat.cast_sub hkn] using congrArg (Nat.cast (R := ℝ)) hnat
    rw [div_eq_div_iff hC.ne' hn.ne']; linarith
  have hpas : Nat.choose (n - 1) (k - 1) + Nat.choose (n - 1) k = Nat.choose n k := by
    have h := Nat.choose_succ_succ' (n - 1) (k - 1)
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hk1] at h; exact h.symm
  have hsum : (Nat.choose (n - 1) (k - 1) : ℝ) / (Nat.choose n k : ℝ) +
      (Nat.choose (n - 1) k : ℝ) / (Nat.choose n k : ℝ) = 1 := by
    rw [← add_div, show (Nat.choose (n - 1) (k - 1) : ℝ) + (Nat.choose (n - 1) k : ℝ) =
      (Nat.choose n k : ℝ) by exact_mod_cast hpas, div_self hC.ne']
  have hrhs : (k : ℝ) / (n : ℝ) + ((n : ℝ) - (k : ℝ)) / (n : ℝ) = 1 := by
    rw [← add_div, add_sub_cancel, div_self hn.ne']
  exact ⟨by linarith, hright⟩

private lemma normalizedPiKVec_radial {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {lam₁ μ : ℝ} (h1 : 0 < lam₁) (hμ : 0 < μ) :
    normalizedPiKVec k (fun i : Fin n ↦ if i.1 = 0 then lam₁ else μ) =
      (lam₁ + ((k : ℝ) - 1) * μ) ^ ((k : ℝ) / (n : ℝ)) *
        ((k : ℝ) * μ) ^ (((n : ℝ) - (k : ℝ)) / (n : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hA_pos : 0 < lam₁ + ((k : ℝ) - 1) * μ :=
    add_pos_of_pos_of_nonneg h1 (mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hk1)) hμ.le)
  have hB_pos : 0 < (k : ℝ) * μ := mul_pos hk_pos hμ
  obtain ⟨hr1, hr2⟩ := choose_ratios hk1 hkn
  rw [normalizedPiKVec_def, radial_piK_formula (hk1.trans hkn) hk1, Nat.cast_sub hk1, Nat.cast_one,
    Real.mul_rpow (pow_nonneg hA_pos.le _) (pow_nonneg hB_pos.le _),
    ← Real.rpow_natCast (lam₁ + ((k : ℝ) - 1) * μ), ← Real.rpow_natCast ((k : ℝ) * μ),
    ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hB_pos.le, mul_one_div, mul_one_div, hr1, hr2]

private lemma normalizedPiKVec_radial_mul {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {c₀ μ : ℝ} (hc₀ : 0 < c₀) (hμ : 0 < μ) :
    normalizedPiKVec k (fun i : Fin n ↦ if i.1 = 0 then c₀ * μ else μ) =
      (((k : ℝ) + (c₀ - 1)) ^ ((k : ℝ) / (n : ℝ)) *
        (k : ℝ) ^ (((n : ℝ) - (k : ℝ)) / (n : ℝ))) * μ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hc_pos : 0 < (k : ℝ) + (c₀ - 1) := by have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1; linarith
  rw [normalizedPiKVec_radial hk1 hkn (mul_pos hc₀ hμ) hμ,
    show c₀ * μ + ((k : ℝ) - 1) * μ = ((k : ℝ) + (c₀ - 1)) * μ by ring,
    Real.mul_rpow hc_pos.le hμ.le, Real.mul_rpow hk_pos.le hμ.le]
  have hμ_split : μ ^ ((k : ℝ) / (n : ℝ)) * μ ^ (((n : ℝ) - (k : ℝ)) / (n : ℝ)) = μ := by
    rw [← Real.rpow_add hμ, show (k : ℝ) / (n : ℝ) + ((n : ℝ) - (k : ℝ)) / (n : ℝ) = 1 by
      rw [← add_div, add_sub_cancel, div_self hn_pos.ne'], Real.rpow_one]
  linear_combination ((k : ℝ) + (c₀ - 1)) ^ ((k : ℝ) / (n : ℝ)) *
    (k : ℝ) ^ (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * hμ_split

private lemma normalizedPiKVec_const {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {a : ℝ} (ha : 0 < a) :
    normalizedPiKVec k (fun _ : Fin n ↦ a) = (k : ℝ) * a := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  rw [show (fun _ : Fin n ↦ a) = fun i : Fin n ↦ if i.1 = 0 then (1 : ℝ) * a else a from
      funext fun _ ↦ by simp, normalizedPiKVec_radial_mul hk1 hkn one_pos ha, sub_self, add_zero,
    ← Real.rpow_add hk_pos, show (k : ℝ) / (n : ℝ) + ((n : ℝ) - (k : ℝ)) / (n : ℝ) = 1 by
      rw [← add_div, add_sub_cancel, div_self hn_pos.ne'], Real.rpow_one]

private lemma piKVecCone_const {n k : ℕ} (hk1 : 1 ≤ k) {a : ℝ} (ha : 0 < a) :
    (fun _ : Fin n ↦ a) ∈ PiKVecCone n k := by
  rw [mem_piKVecCone_iff]; intro s hs
  rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hs).2]
  exact mul_pos (Nat.cast_pos.mpr hk1) ha

private lemma rpow_threshold_le {K a p q s : ℝ} (hK : 0 < K) (hp : 0 < p) (hs : 0 ≤ s)
    (ha : K ^ (-p) ≤ a) : a ^ q * s ≤ K * a ^ (q + 1 / p) * s := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.rpow_pos_of_pos hK _) ha
  have h1 : K ^ (-1 : ℝ) ≤ a ^ (1 / p) := by
    have hpow : (K ^ (-p)) ^ (1 / p) = K ^ (-1 : ℝ) := by
      rw [← Real.rpow_mul hK.le, neg_mul, mul_one_div_cancel hp.ne']
    exact hpow ▸ Real.rpow_le_rpow (Real.rpow_nonneg hK.le _) ha (by positivity)
  have hKa : 1 ≤ K * a ^ (1 / p) := by
    have h2 := mul_le_mul_of_nonneg_left h1 hK.le
    rwa [show K * K ^ (-1 : ℝ) = 1 by rw [Real.rpow_neg_one, mul_inv_cancel₀ hK.ne']] at h2
  have hmul : K * a ^ (1 / p) * (a ^ q * s) = K * a ^ (q + 1 / p) * s := by
    rw [Real.rpow_add ha_pos]; ring
  exact (one_mul _).symm.trans_le ((mul_le_mul_of_nonneg_right hKa
    (mul_nonneg (Real.rpow_nonneg ha_pos.le _) hs)).trans_eq hmul)

private lemma not_forall_rpow_le_rpow {A B p₁ p₂ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hp : p₁ < p₂) (h : ∀ r : ℝ, 0 < r → A * r ^ p₁ ≤ B * r ^ p₂) : False := by
  let ε : ℝ := p₂ - p₁; have hε : 0 < ε := sub_pos.mpr hp
  let r : ℝ := (A / (2 * B)) ^ (1 / ε); have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have h1 := h r hr
  have hrε : r ^ ε = A / (2 * B) := by
    dsimp only [r]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one]
  have hsplit : r ^ p₂ = r ^ p₁ * r ^ ε := by rw [← Real.rpow_add hr]; congr 1; dsimp only [ε]; ring
  have h2 : B * r ^ p₂ = (1 / 2 : ℝ) * (A * r ^ p₁) := by rw [hsplit, hrε]; field_simp [hB.ne']
  have hpos : 0 < A * r ^ p₁ := mul_pos hA (Real.rpow_pos_of_pos hr _)
  linarith

private lemma contDiff_norm_sq_euc {n : ℕ} : ContDiff ℝ 2 (fun x : Euc n ↦ ‖x‖ ^ 2) := by
  have heq : (fun x : Euc n ↦ ‖x‖ ^ 2) = fun x ↦ inner ℝ x x :=
    funext fun x ↦ (real_inner_self_eq_norm_sq x).symm
  rw [heq]; exact (contDiff_id.inner ℝ contDiff_id).of_le le_top

private lemma hasGradientAt_quad {n : ℕ} (a : ℝ) (b : Euc n) (j : ℝ) (x : Euc n) :
    HasGradientAt (fun y : Euc n ↦ (1 / 2 : ℝ) * a * ‖y‖ ^ 2 + inner ℝ b y + j)
      (a • x + b) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq : HasFDerivAt (fun y : Euc n ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    convert (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x) using 1
    · funext y; exact (real_inner_self_eq_norm_sq y).symm
    · ext z; simp [two_smul, real_inner_comm]
  have h3 := ((hsq.const_mul ((1 / 2 : ℝ) * a)).add (innerSL ℝ b).hasFDerivAt).add_const j
  have heq : ((1 / 2 : ℝ) * a) • ((2 : ℝ) • innerSL ℝ x) + innerSL ℝ b =
      (InnerProductSpace.toDual ℝ (Euc n)) (a • x + b) := by
    ext z
    simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, innerSL_apply_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    ring
  exact heq ▸ h3

private lemma pHessianMatrix_quad_two {n : ℕ} (a : ℝ) (b : Euc n) (j : ℝ) (x : Euc n) :
    let u : Euc n → ℝ := fun y ↦ (1 / 2 : ℝ) * a * ‖y‖ ^ 2 + inner ℝ b y + j
    DifferentiableAt ℝ (pGrad 2 u) x ∧
      pHessianMatrix 2 u x = Matrix.diagonal (fun _ : Fin n ↦ a) := by
  intro u
  have hpg : pGrad 2 u = fun y : Euc n ↦ a • y + b := by
    funext y; rw [pGrad_two, (hasGradientAt_quad a b j y).gradient]
  have hfd : HasFDerivAt (pGrad 2 u) (a • ContinuousLinearMap.id ℝ (Euc n)) x := by
    rw [hpg]; exact ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul a).add_const b
  refine ⟨hfd.differentiableAt, ?_⟩
  ext i j'
  rw [pHessianMatrix_apply, hfd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply]
  change a * (Pi.single (M := fun _ : Fin n ↦ ℝ) j' (1 : ℝ) i) = _
  by_cases hij : i = j'
  · subst hij; simp
  · simp [hij]

private lemma differentiableAt_pGrad_radial {n : ℕ} {p : ℝ} {v : ℝ → ℝ} {x : Euc n} (hx : x ≠ 0)
    (hv : ContDiffAt ℝ 2 v ‖x‖) (hv' : 0 < deriv v ‖x‖) :
    DifferentiableAt ℝ (pGrad p (fun y ↦ v ‖y‖)) x := by
  let ψ : ℝ → ℝ := fun t ↦ (deriv v t) ^ (p - 1)
  have hdv_c1 : ContDiffAt ℝ 1 (deriv v) ‖x‖ := by
    have heq : deriv v = fun t ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ v t) :=
      funext fun _ ↦ rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp ‖x‖
      (hv.fderiv_right (by norm_num))
  have hpGrad_ev : pGrad p (fun y ↦ v ‖y‖) =ᶠ[𝓝 x] fun y ↦ (ψ ‖y‖ / ‖y‖) • y := by
    filter_upwards [continuousAt_id.eventually_ne hx,
      continuous_norm.continuousAt.eventually (hdv_c1.continuousAt.eventually (lt_mem_nhds hv')),
      continuous_norm.continuousAt.eventually
        ((hv.eventually (by norm_num)).mono fun t ht ↦ ht.differentiableAt (by norm_num))]
      with y hy hpos hdiff
    exact pGrad_radial_of_pos hy hdiff hpos
  have hψ_diff : DifferentiableAt ℝ ψ ‖x‖ :=
    ((Real.hasDerivAt_rpow_const (Or.inl hv'.ne')).comp ‖x‖
      (hdv_c1.differentiableAt (by norm_num)).hasDerivAt).differentiableAt
  exact (hasFDerivAt_radial_vec_of_ne_zero hx
    hψ_diff.hasDerivAt).differentiableAt.congr_of_eventuallyEq hpGrad_ev

/-! ### 2. Examples 6.1, 6.2, and 6.3 -/

/-- A quadratic function `u(x) = (1 / 2) a ‖x‖² + ⟨b, x⟩ + j` with `a ≥ 1 / k` is an entire
`C^2` `𝒫_k`-admissible subsolution of the standard `Π_k`-Hessian equation (`p = 2, α = β = 0`,
`f(t) = e^{0 · t} = 1`). -/
theorem example_6_1 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {a : ℝ} (ha : 1 / (k : ℝ) ≤ a)
    (b : EuclideanSpace ℝ (Fin n)) (j : ℝ) :
    IsEntirePiKHessianSubsolC2 k 2 0 0 (fun t ↦ Real.exp (0 * t))
      (fun x ↦ (1 / 2 : ℝ) * a * ‖x‖ ^ 2 + inner ℝ b x + j) := by
  let u : Euc n → ℝ := fun x ↦ (1 / 2 : ℝ) * a * ‖x‖ ^ 2 + inner ℝ b x + j
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have ha_pos : 0 < a := lt_of_lt_of_le (div_pos one_pos hk_pos) ha
  rw [isEntirePiKHessianSubsolC2_def]
  refine ⟨((contDiff_const.mul contDiff_norm_sq_euc).add
      ((innerSL ℝ b).contDiff.of_le le_top)).add contDiff_const, ?_, ?_⟩
  · let e0 : Euc n := EuclideanSpace.single ⟨0, by omega⟩ 1
    by_cases h1 : u e0 = u 0
    · refine ⟨-e0, 0, fun h2 ↦ ?_⟩
      change u (-e0) = u 0 at h2
      have hne0 : ‖e0‖ = 1 := by simp [e0]
      have hsum : u e0 + u (-e0) - 2 * u 0 = a := by
        simp only [u, norm_neg, hne0, norm_zero, inner_neg_right, inner_zero_right]; ring
      linarith
    · exact ⟨e0, 0, h1⟩
  · intro x _
    obtain ⟨hdiff, hmat⟩ := pHessianMatrix_quad_two a b j x
    refine ⟨hdiff, fun _ ↦ a, ?_, piKVecCone_const hk1 ha_pos, ?_⟩
    · rw [hasRealEigenvalues_def, hmat, Matrix.charpoly_diagonal]
    · rw [normalizedPiKVec_const hk1 hkn ha_pos]
      simp only [Real.rpow_zero, zero_mul, Real.exp_zero, mul_one]
      have := mul_le_mul_of_nonneg_left ha hk_pos.le
      rwa [mul_one_div_cancel hk_pos.ne'] at this

private lemma example_6_2_of_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {A d : ℝ}
    (hA : 1 / (k : ℝ) ≤ A) (hd : d ∈ Icc (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 1 ≤ t → f t = t ^ d) :
    IsEntirePiKHessianSubsolC2 k 2 0 0 f
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp ((1 / 2 : ℝ) * A * ‖x‖ ^ 2)) := by
  let v : ℝ → ℝ := fun r ↦ Real.exp ((1 / 2 : ℝ) * A * r ^ 2)
  let u : Euc n → ℝ := fun x ↦ v ‖x‖
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hA_pos : 0 < A := lt_of_lt_of_le (div_pos one_pos hk_pos) hA
  have hv_c2 : ContDiff ℝ 2 v := Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2))
  have hdv : ∀ r : ℝ, deriv v r = A * r * v r := fun r ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * A * t ^ 2) (A * r) r := by
      convert (hasDerivAt_pow 2 r).const_mul ((1 / 2 : ℝ) * A) using 1; ring
    rw [h1.exp.deriv]; dsimp only [v]; ring
  have hddv : ∀ r : ℝ, deriv (deriv v) r = (A + A ^ 2 * r ^ 2) * v r := fun r ↦ by
    rw [show deriv v = fun t ↦ A * t * v t from funext hdv]
    have h1 : HasDerivAt (fun t : ℝ ↦ A * t) A r := by
      simpa using (hasDerivAt_id r).const_mul A
    have h2 : HasDerivAt v (A * r * v r) r := by
      rw [← hdv r]; exact (hv_c2.differentiable (by norm_num) r).hasDerivAt
    have h3 : HasDerivAt (fun t ↦ A * t * v t) (A * v r + A * r * (A * r * v r)) r := h1.mul h2
    rw [h3.deriv]; ring
  rw [isEntirePiKHessianSubsolC2_def]
  refine ⟨Real.contDiff_exp.comp (contDiff_const.mul contDiff_norm_sq_euc), ?_, ?_⟩
  · let e0 : Euc n := EuclideanSpace.single ⟨0, by omega⟩ 1
    refine ⟨e0, 0, ne_of_gt ?_⟩
    simp only [show ‖e0‖ = 1 by simp [e0], norm_zero]
    exact Real.exp_lt_exp.mpr (by ring_nf; positivity)
  · intro x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hv_pos : 0 < v ‖x‖ := Real.exp_pos _
    have hdv_pos : 0 < deriv v ‖x‖ := by rw [hdv]; positivity
    have heig := (pHessianMatrix_radial_eigenvalues (by omega) one_lt_two hx
      hv_c2.contDiffAt hdv_pos).2
    have hlam_eq : (fun i : Fin n ↦
          if i.1 = 0 then deriv (fun t ↦ (deriv v t) ^ ((2 : ℝ) - 1)) ‖x‖
          else (deriv v ‖x‖) ^ ((2 : ℝ) - 1) / ‖x‖) =
        (fun i : Fin n ↦ if i.1 = 0 then (A + A ^ 2 * ‖x‖ ^ 2) * v ‖x‖ else A * v ‖x‖) := by
      funext i
      rw [show (fun t ↦ (deriv v t) ^ ((2 : ℝ) - 1)) = deriv v from funext fun _ ↦ by norm_num,
        hddv ‖x‖]
      split_ifs
      · rfl
      · norm_num [hdv ‖x‖]; field_simp [hr.ne']
    rw [hlam_eq] at heig
    have hlam1_pos : 0 < (A + A ^ 2 * ‖x‖ ^ 2) * v ‖x‖ := by positivity
    have hμ_pos : 0 < A * v ‖x‖ := by positivity
    refine ⟨differentiableAt_pGrad_radial hx hv_c2.contDiffAt hdv_pos, _, heig,
      (radial_admissible_of_pos hk1 hkn hlam1_pos hμ_pos).2, ?_⟩
    have hu_ge1 : 1 ≤ u x := by
      simpa only [u, v, Real.exp_zero] using
        Real.exp_le_exp.mpr (show (0 : ℝ) ≤ (1 / 2) * A * ‖x‖ ^ 2 by positivity)
    rw [hf (u x) hu_ge1, Real.rpow_zero, Real.rpow_zero, one_mul, one_mul,
      normalizedPiKVec_radial hk1 hkn hlam1_pos hμ_pos]
    have hge_term : (k : ℝ) * (A * v ‖x‖) ≤
        (A + A ^ 2 * ‖x‖ ^ 2) * v ‖x‖ + ((k : ℝ) - 1) * (A * v ‖x‖) := by
      have hnn : 0 ≤ A ^ 2 * ‖x‖ ^ 2 * v ‖x‖ := by positivity
      linarith
    have hprod_ge : (k : ℝ) * (A * v ‖x‖) ≤
        ((A + A ^ 2 * ‖x‖ ^ 2) * v ‖x‖ + ((k : ℝ) - 1) * (A * v ‖x‖)) ^ ((k : ℝ) / (n : ℝ)) *
          ((k : ℝ) * (A * v ‖x‖)) ^ (((n : ℝ) - (k : ℝ)) / (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (k : ℝ) * (A * v ‖x‖) =
          ((k : ℝ) * (A * v ‖x‖)) ^ ((k : ℝ) / (n : ℝ)) *
            ((k : ℝ) * (A * v ‖x‖)) ^ (((n : ℝ) - (k : ℝ)) / (n : ℝ)) := by
        rw [← Real.rpow_add (mul_pos hk_pos hμ_pos),
          show (k : ℝ) / (n : ℝ) + ((n : ℝ) - (k : ℝ)) / (n : ℝ) = 1 by
            rw [← add_div, add_sub_cancel, div_self hn_pos.ne'], Real.rpow_one]
      exact h1.trans_le (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) hge_term (by positivity))
        (Real.rpow_nonneg (by positivity) _))
    have hkA : 1 ≤ (k : ℝ) * A := by
      have hmul := mul_le_mul_of_nonneg_left hA hk_pos.le
      rwa [mul_one_div_cancel hk_pos.ne'] at hmul
    have hud_le : (u x) ^ d ≤ u x :=
      (Real.rpow_le_rpow_of_exponent_le hu_ge1 hd.2).trans_eq (Real.rpow_one _)
    have hux_le : u x ≤ (k : ℝ) * (A * v ‖x‖) := by
      change v ‖x‖ ≤ (k : ℝ) * (A * v ‖x‖)
      rw [← mul_assoc]
      exact le_mul_of_one_le_left hv_pos.le hkA
    exact (hud_le.trans hux_le).trans hprod_ge

/-- The Gaussian `u(x) = exp((1 / 2) A ‖x‖²)` with `A ≥ 1 / k` is an entire `C^2`
`𝒫_k`-admissible subsolution of the standard `Π_k`-Hessian equation with power nonlinearity
`f(t) = t^d` on `t > 0` (`d ∈ [0, 1]`). -/
theorem example_6_2 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {A d : ℝ}
    (hA : 1 / (k : ℝ) ≤ A) (hd : d ∈ Icc (0 : ℝ) 1) :
    IsEntirePiKHessianSubsolC2 k 2 0 0 (fun t ↦ if 0 < t then t ^ d else 0)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp ((1 / 2 : ℝ) * A * ‖x‖ ^ 2)) :=
  example_6_2_of_eq hk1 hkn hA hd fun t ht ↦ by simp [show 0 < t by linarith]

/-- The Gaussian `u(x) = exp((1 / 2) A ‖x‖²)` with `A ≥ 1 / k` also satisfies the same
`Π_k`-Hessian subsolution inequality for `f(t) = (max t 0)^d` (`d ∈ [0, 1]`). -/
theorem example_6_2_max {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {A d : ℝ}
    (hA : 1 / (k : ℝ) ≤ A) (hd : d ∈ Icc (0 : ℝ) 1) :
    IsEntirePiKHessianSubsolC2 k 2 0 0 (fun t ↦ (max t 0) ^ d)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp ((1 / 2 : ℝ) * A * ‖x‖ ^ 2)) :=
  example_6_2_of_eq hk1 hkn hA hd fun t ht ↦ by rw [max_eq_left (by linarith)]

/-- The radial quadratic `u(x) = (1 / 2) a ‖x‖² + j` with `a ≥ (1 / k)^(1 / 3)` is an entire
`C^2` `𝒫_k`-admissible subsolution for `p = 2, α = 2, β = -2`, `f(t) = e^{0 · t}`. -/
theorem example_6_3 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {a : ℝ}
    (ha : (1 / (k : ℝ)) ^ ((1 : ℝ) / 3) ≤ a) (j : ℝ) :
    IsEntirePiKHessianSubsolC2 k 2 2 (-2) (fun t ↦ Real.exp (0 * t))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * a * ‖x‖ ^ 2 + j) := by
  let u : Euc n → ℝ := fun x ↦ (1 / 2 : ℝ) * a * ‖x‖ ^ 2 + j
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have ha_pow : (k : ℝ) ^ (-((1 : ℝ) / 3)) ≤ a := by
    rwa [Real.rpow_neg hk_pos.le, ← Real.inv_rpow hk_pos.le, ← one_div]
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.rpow_pos_of_pos hk_pos _) ha_pow
  have hu_eq : u = fun x : Euc n ↦ (1 / 2 : ℝ) * a * ‖x‖ ^ 2 + inner ℝ (0 : Euc n) x + j :=
    funext fun x ↦ by simp [u]
  rw [isEntirePiKHessianSubsolC2_def]
  refine ⟨(contDiff_const.mul contDiff_norm_sq_euc).add contDiff_const, ?_, ?_⟩
  · let e0 : Euc n := EuclideanSpace.single ⟨0, by omega⟩ 1
    refine ⟨e0, 0, ne_of_gt ?_⟩
    simp only [show ‖e0‖ = 1 by simp [e0], norm_zero]; linarith
  · intro x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hngrad : ‖gradient u x‖ = a * ‖x‖ := by
      rw [hu_eq, (hasGradientAt_quad a 0 j x).gradient, add_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos ha_pos]
    obtain ⟨hdiff, hmat⟩ := pHessianMatrix_quad_two a 0 j x
    rw [← hu_eq] at hdiff hmat
    refine ⟨hdiff, fun _ ↦ a, by rw [hasRealEigenvalues_def, hmat, Matrix.charpoly_diagonal],
      piKVecCone_const hk1 ha_pos, ?_⟩
    rw [normalizedPiKVec_const hk1 hkn ha_pos, hngrad, zero_mul, Real.exp_zero, mul_one,
      Real.mul_rpow ha_pos.le hr.le,
      show ‖x‖ ^ (2 : ℝ) * (a ^ (-2 : ℝ) * ‖x‖ ^ (-2 : ℝ)) = a ^ (-2 : ℝ) * 1 by
        rw [mul_one, show ‖x‖ ^ (2 : ℝ) * (a ^ (-2 : ℝ) * ‖x‖ ^ (-2 : ℝ)) =
          a ^ (-2 : ℝ) * (‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (-2 : ℝ)) by ring, ← Real.rpow_add hr]; norm_num]
    simpa only [show (-2 : ℝ) + 1 / ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one, mul_one] using
      rpow_threshold_le hk_pos (by norm_num : (0 : ℝ) < 1 / 3) zero_le_one ha_pow (q := -2)

/-! ### 3. Radial Quartic Spectrum (`p = 3 / 2`) for Examples 6.4 and 6.6 -/

private lemma radial_pGrad_power_spec {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {p c q : ℝ}
    (hp : 1 < p) (hc : 0 < c) (hq : 0 < q) {v : ℝ → ℝ} {x : Euc n} (hx : x ≠ 0)
    (hv : ContDiffAt ℝ 2 v ‖x‖) (hdv : 0 < deriv v ‖x‖)
    (hψ : (fun t : ℝ ↦ (deriv v t) ^ (p - 1)) =ᶠ[𝓝 ‖x‖] fun t : ℝ ↦ c * t ^ q) :
    DifferentiableAt ℝ (pGrad p (fun y ↦ v ‖y‖)) x ∧
      ∃ lam : Fin n → ℝ, HasRealEigenvalues (pHessianMatrix p (fun y ↦ v ‖y‖) x) lam ∧
        lam ∈ PiKVecCone n k ∧
        normalizedPiKVec k lam =
          (((k : ℝ) + (q - 1)) ^ ((k : ℝ) / (n : ℝ)) *
            (k : ℝ) ^ (((n : ℝ) - (k : ℝ)) / (n : ℝ))) * c * ‖x‖ ^ (q - 1) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let μ : ℝ := c * ‖x‖ ^ (q - 1)
  have hμ_pos : 0 < μ := mul_pos hc (Real.rpow_pos_of_pos hr _)
  have heig := (pHessianMatrix_radial_eigenvalues (by omega) hp hx hv hdv).2
  have hψ_deriv : deriv (fun t : ℝ ↦ (deriv v t) ^ (p - 1)) ‖x‖ = q * μ := by
    rw [hψ.deriv_eq, ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hr.ne')).const_mul c).deriv]
    simp only [μ]; ring
  have hψ_div : (deriv v ‖x‖) ^ (p - 1) / ‖x‖ = μ := by
    have hself : (deriv v ‖x‖) ^ (p - 1) = c * ‖x‖ ^ q := hψ.self_of_nhds
    rw [hself, mul_div_assoc, ← Real.rpow_sub_one hr.ne']
  have hlam_eq : (fun i : Fin n ↦
        if i.1 = 0 then deriv (fun t ↦ (deriv v t) ^ (p - 1)) ‖x‖
        else (deriv v ‖x‖) ^ (p - 1) / ‖x‖) =
      (fun i : Fin n ↦ if i.1 = 0 then q * μ else μ) := by funext i; rw [hψ_deriv, hψ_div]
  rw [hlam_eq] at heig
  refine ⟨differentiableAt_pGrad_radial hx hv hdv, _, heig,
    (radial_admissible_of_pos hk1 hkn (mul_pos hq hμ_pos) hμ_pos).2, ?_⟩
  rw [normalizedPiKVec_radial_mul hk1 hkn hq hμ_pos]; simp only [μ]; ring

private lemma quartic_radial_data {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {a : ℝ} (ha : 0 < a)
    (j : ℝ) :
    let u : Euc n → ℝ := fun x ↦ (1 / 4 : ℝ) * a * ‖x‖ ^ 4 + j
    ContDiff ℝ 2 u ∧ (∃ x y, u x ≠ u y) ∧
      ∀ x : Euc n, x ≠ 0 →
        ‖gradient u x‖ = a * ‖x‖ ^ 3 ∧ DifferentiableAt ℝ (pGrad (3 / 2) u) x ∧
        ∃ lam : Fin n → ℝ, HasRealEigenvalues (pHessianMatrix (3 / 2) u x) lam ∧
          lam ∈ PiKVecCone n k ∧
          normalizedPiKVec k lam =
            (((k : ℝ) + 1 / 2) ^ ((k : ℝ) / (n : ℝ)) *
              (k : ℝ) ^ (((n : ℝ) - (k : ℝ)) / (n : ℝ))) *
              a ^ ((1 : ℝ) / 2) * ‖x‖ ^ ((1 : ℝ) / 2) := by
  let v : ℝ → ℝ := fun r ↦ (1 / 4 : ℝ) * a * r ^ 4 + j
  let u : Euc n → ℝ := fun x ↦ (1 / 4 : ℝ) * a * ‖x‖ ^ 4 + j
  have hv_c2 : ContDiff ℝ 2 v := (contDiff_const.mul (contDiff_id.pow 4)).add contDiff_const
  have hdv : ∀ r : ℝ, deriv v r = a * r ^ 3 := fun r ↦ by
    have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * r ^ 3) r := by simpa using hasDerivAt_pow 4 r
    rw [((h4.const_mul ((1 / 4 : ℝ) * a)).add_const j).deriv]; ring
  have hu_c2 : ContDiff ℝ 2 u := by
    rw [show u = fun x : Euc n ↦ (1 / 4 : ℝ) * a * (‖x‖ ^ 2) ^ 2 + j from
      funext fun x ↦ by dsimp only [u]; ring]
    exact (contDiff_const.mul (contDiff_norm_sq_euc.pow 2)).add contDiff_const
  refine ⟨hu_c2, ?_, ?_⟩
  · let e0 : Euc n := EuclideanSpace.single ⟨0, by omega⟩ 1
    refine ⟨e0, 0, ne_of_gt ?_⟩
    simp only [show ‖e0‖ = 1 by simp [e0], norm_zero]; linarith
  · intro x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hdv_pos : 0 < deriv v ‖x‖ := by rw [hdv]; positivity
    have hngrad : ‖gradient u x‖ = a * ‖x‖ ^ 3 := by
      change ‖gradient (fun y : Euc n ↦ v ‖y‖) x‖ = _
      rw [gradient_radial_of_ne_zero hx ((hv_c2.differentiable (by norm_num) ‖x‖).hasDerivAt),
        hdv ‖x‖, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_mul_cancel₀ _ hr.ne']
    have hψ : (fun t : ℝ ↦ (deriv v t) ^ ((3 / 2 : ℝ) - 1)) =ᶠ[𝓝 ‖x‖]
        fun t : ℝ ↦ a ^ ((1 : ℝ) / 2) * t ^ ((3 : ℝ) / 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
      rw [hdv t, show (3 / 2 : ℝ) - 1 = (1 : ℝ) / 2 by norm_num,
        Real.mul_rpow ha.le (pow_nonneg ht.le 3), ← Real.rpow_natCast t 3,
        ← Real.rpow_mul ht.le]; norm_num
    obtain ⟨hdiff, lam, heig, hadm, hnorm⟩ := radial_pGrad_power_spec hk1 hkn
      (by norm_num : (1 : ℝ) < 3 / 2) (Real.rpow_pos_of_pos ha _) (by norm_num : (0 : ℝ) < 3 / 2)
      hx hv_c2.contDiffAt hdv_pos hψ
    rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num] at hnorm
    exact ⟨hngrad, hdiff, lam, heig, hadm, hnorm⟩

/-! ### 4. Example 6.4: Counterexample and Sharp Repair -/

/-- Counterexample refuting the unadjusted `β = 1 / (6 C_n^k)` exponent whenever `C_n^k > 1`:
for every `a > 0` and `j ∈ ℝ`, `u(x) = (1 / 4) a ‖x‖⁴ + j` fails the `p = 3 / 2` `Π_k`-Hessian
subsolution inequality near the origin because `1 / (2 C_n^k) < 1 / 2`. -/
theorem example_6_4_counterexample {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hC : 1 < Nat.choose n k) {a : ℝ} (ha : 0 < a) (j : ℝ) :
    ¬ IsEntirePiKHessianSubsolC2 k (3 / 2) 0 (1 / (6 * (Nat.choose n k : ℝ)))
      (fun t ↦ Real.exp (0 * t))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 4 : ℝ) * a * ‖x‖ ^ 4 + j) := by
  intro hsub; rw [isEntirePiKHessianSubsolC2_def] at hsub
  obtain ⟨_, _, hcalc⟩ := quartic_radial_data (n := n) hk1 hkn ha j
  set C : ℝ := (Nat.choose n k : ℝ)
  have hC1 : 1 < C := by simpa only [C] using (Nat.one_lt_cast (α := ℝ)).mpr hC
  have hC_pos : 0 < C := by linarith
  set K : ℝ := ((k : ℝ) + 1 / 2) ^ ((k : ℝ) / (n : ℝ)) *
    (k : ℝ) ^ (((n : ℝ) - (k : ℝ)) / (n : ℝ))
  have hK_pos : 0 < K := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk1) _)
  refine not_forall_rpow_le_rpow (A := a ^ (1 / (6 * C))) (B := K * a ^ ((1 : ℝ) / 2))
    (p₁ := 1 / (2 * C)) (p₂ := 1 / 2)
    (Real.rpow_pos_of_pos ha _) (mul_pos hK_pos (Real.rpow_pos_of_pos ha _))
    (by rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith) fun r hr ↦ ?_
  let e0 : Euc n := EuclideanSpace.single ⟨0, by omega⟩ 1; let x : Euc n := r • e0
  have hnx : ‖x‖ = r := by
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos hr, show ‖e0‖ = 1 by simp [e0], mul_one]
  have hx0 : x ≠ 0 := by rw [← norm_ne_zero_iff, hnx]; exact hr.ne'
  obtain ⟨_, lam', heig', _, hineq⟩ := hsub.2.2 x hx0
  obtain ⟨hngrad, _, lam, heig, _, hnorm⟩ := hcalc x hx0
  rw [normalizedPiKVec_eq_of_hasRealEigenvalues k heig' heig, hnorm, hngrad, hnx] at hineq
  simp only [Real.rpow_zero, one_mul, zero_mul, Real.exp_zero, mul_one] at hineq
  rwa [Real.mul_rpow ha.le (pow_nonneg hr.le 3), ← Real.rpow_natCast r 3, ← Real.rpow_mul hr.le,
    Nat.cast_ofNat, show (3 : ℝ) * (1 / (6 * C)) = 1 / (2 * C) by field_simp [hC_pos.ne']; ring]
    at hineq

/-- Concrete non-vacuity instance (`n = 2, k = 1, j = 0`) of `example_6_4_counterexample` at the
exact threshold coefficient from the fourth example. -/
theorem example_6_4_counterexample_concrete :
    ¬ IsEntirePiKHessianSubsolC2 (n := 2) 1 (3 / 2) 0 (1 / (6 * (Nat.choose 2 1 : ℝ)))
      (fun t ↦ Real.exp (0 * t))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 4 : ℝ) * (((1 : ℝ) + 1 / 2) * (Nat.choose 1 0 : ℝ) +
          (1 : ℝ) * (Nat.choose 1 1 : ℝ)) ^ (-3 : ℝ) * ‖x‖ ^ 4 + 0) :=
  example_6_4_counterexample (n := 2) (k := 1) le_rfl (by omega) (by decide)
    (Real.rpow_pos_of_pos (by norm_num) _) 0

/-- Sharp repair of the fourth example: with `β = 1 / 6` and
`a ≥ ((k + 1 / 2)^(k / n) · k^((n - k) / n))⁻³`, the radial quartic
`u(x) = (1 / 4) a ‖x‖⁴ + j` is an entire `C^2` `𝒫_k`-admissible subsolution for
`p = 3 / 2, α = 0, β = 1 / 6, f(t) = e^{0 · t}`. -/
theorem example_6_4_repaired {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {a : ℝ}
    (ha : (((k : ℝ) + 1 / 2) ^ ((k : ℝ) / (n : ℝ)) *
      (k : ℝ) ^ (((n : ℝ) - (k : ℝ)) / (n : ℝ))) ^ (-3 : ℝ) ≤ a) (j : ℝ) :
    IsEntirePiKHessianSubsolC2 k (3 / 2) 0 (1 / 6) (fun t ↦ Real.exp (0 * t))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 4 : ℝ) * a * ‖x‖ ^ 4 + j) := by
  set K : ℝ := ((k : ℝ) + 1 / 2) ^ ((k : ℝ) / (n : ℝ)) *
      (k : ℝ) ^ (((n : ℝ) - (k : ℝ)) / (n : ℝ))
  have hK_pos : 0 < K := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk1) _)
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.rpow_pos_of_pos hK_pos _) ha
  obtain ⟨hu_c2, hnt, hcalc⟩ := quartic_radial_data (n := n) hk1 hkn ha_pos j
  rw [isEntirePiKHessianSubsolC2_def]
  refine ⟨hu_c2, hnt, fun x hx ↦ ?_⟩
  obtain ⟨hngrad, hdiff, lam, heig, hadm, hnorm⟩ := hcalc x hx
  refine ⟨hdiff, lam, heig, hadm, ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [hnorm, hngrad, Real.rpow_zero, one_mul, zero_mul, Real.exp_zero, mul_one,
    Real.mul_rpow ha_pos.le (pow_nonneg hr.le 3), ← Real.rpow_natCast ‖x‖ 3,
    ← Real.rpow_mul hr.le, Nat.cast_ofNat, show (3 : ℝ) * ((1 : ℝ) / 6) = 1 / 2 by norm_num]
  simpa only [K, show (1 : ℝ) / 6 + 1 / (3 : ℝ) = 1 / 2 by norm_num] using
    rpow_threshold_le hK_pos (by norm_num : (0 : ℝ) < 3) (Real.rpow_nonneg hr.le _) ha (q := 1 / 6)

/-! ### 5. Radial `r^{3/2}` Calculus (`p = 11`) and Example 6.5 -/

private lemma hasDerivWithinAt_rpow_three_halves_Ici (r : ℝ) (hr : 0 ≤ r) :
    HasDerivWithinAt (fun t : ℝ ↦ t ^ ((3 : ℝ) / 2))
      ((3 / 2 : ℝ) * r ^ ((1 : ℝ) / 2)) (Ici 0) r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp only [Real.zero_rpow (by norm_num : ((1 : ℝ) / 2) ≠ 0), mul_zero]
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hev : slope (fun t : ℝ ↦ t ^ ((3 : ℝ) / 2)) 0 =ᶠ[𝓝[Ici (0 : ℝ) \ {0}] 0]
        fun t : ℝ ↦ t ^ ((1 : ℝ) / 2) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht.2)
      rw [slope_def_field, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0), sub_zero, sub_zero,
        show t ^ ((3 : ℝ) / 2) = t ^ ((1 : ℝ) / 2) * t by
          rw [show ((3 : ℝ) / 2) = (1 : ℝ) / 2 + 1 by norm_num, Real.rpow_add ht_pos,
            Real.rpow_one],
        mul_div_cancel_right₀ _ ht_pos.ne']
    have h0 : Tendsto (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) (𝓝 (0 : ℝ))
        (𝓝 ((0 : ℝ) ^ ((1 : ℝ) / 2))) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).continuousAt.tendsto
    rw [Real.zero_rpow (by norm_num : ((1 : ℝ) / 2) ≠ 0)] at h0
    exact (h0.mono_left nhdsWithin_le_nhds).congr' hev.symm
  · exact (Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2)
      (Or.inl hpos.ne')).hasDerivWithinAt.congr_deriv (by norm_num)

private lemma radial_three_halves_profile (a j : ℝ) :
    let v : ℝ → ℝ := fun r ↦ (2 / 3 : ℝ) * a * r ^ ((3 : ℝ) / 2) + j
    ContDiffOn ℝ 1 v (Ici 0) ∧ ContDiffOn ℝ 2 v (Ioi 0) ∧ derivWithin v (Ici 0) 0 = 0 ∧
      (∀ r : ℝ, 0 < r → deriv v r = a * r ^ ((1 : ℝ) / 2)) ∧
      (∀ r : ℝ, 0 < r → deriv (deriv v) r = (a / 2) * r ^ (-(1 / 2 : ℝ))) := by
  let v : ℝ → ℝ := fun r ↦ (2 / 3 : ℝ) * a * r ^ ((3 : ℝ) / 2) + j
  have hdv_Ici : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt v (a * r ^ ((1 : ℝ) / 2)) (Ici 0) r := by
    intro r hr
    have h := ((hasDerivWithinAt_rpow_three_halves_Ici r hr).const_mul ((2 / 3 : ℝ) * a)).add_const
      j
    convert h using 1; ring
  have hv1 : ContDiffOn ℝ 1 v (Ici 0) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun r hr ↦ (hdv_Ici r hr).differentiableWithinAt, ?_⟩
    exact ((continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))).continuousOn).congr
        fun r hr ↦ (hdv_Ici r hr).derivWithin (uniqueDiffOn_Ici 0 r hr)
  have hv2 : ContDiffOn ℝ 2 v (Ioi 0) := fun r hr ↦
    ((contDiffAt_const.mul (Real.contDiffAt_rpow_const (p := (3 : ℝ) / 2) (n := 2)
      (Or.inl (show r ≠ 0 from ne_of_gt hr)))).add contDiffAt_const).contDiffWithinAt
  have hv0 : derivWithin v (Ici 0) 0 = 0 := by
    rw [(hdv_Ici 0 le_rfl).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl),
      Real.zero_rpow (by norm_num : ((1 : ℝ) / 2) ≠ 0), mul_zero]
  have hdv_pos : ∀ r : ℝ, 0 < r → deriv v r = a * r ^ ((1 : ℝ) / 2) := fun r hr ↦ by
    rw [(((Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2) (Or.inl hr.ne')).const_mul
      ((2 / 3 : ℝ) * a)).add_const j).deriv, show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num]; ring
  have hddv_pos : ∀ r : ℝ, 0 < r → deriv (deriv v) r = (a / 2) * r ^ (-(1 / 2 : ℝ)) := fun r hr ↦ by
    have hev : deriv v =ᶠ[𝓝 r] fun t ↦ a * t ^ ((1 : ℝ) / 2) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hr) fun t ht ↦ hdv_pos t ht
    rw [hev.deriv_eq,
      ((Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl hr.ne')).const_mul a).deriv,
      show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num]; ring
  exact ⟨hv1, hv2, hv0, hdv_pos, hddv_pos⟩

private lemma three_halves_radial_data {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {a : ℝ} (ha : 0 < a)
    (j : ℝ) :
    let u : Euc n → ℝ := fun x ↦ (2 / 3 : ℝ) * a * ‖x‖ ^ ((3 : ℝ) / 2) + j
    ContDiff ℝ 1 u ∧ ContDiffOn ℝ 2 u ({0}ᶜ) ∧ (∃ x y, u x ≠ u y) ∧
      ∀ x : Euc n, x ≠ 0 →
        ‖gradient u x‖ = a * ‖x‖ ^ ((1 : ℝ) / 2) ∧ DifferentiableAt ℝ (pGrad 11 u) x ∧
        ∃ lam : Fin n → ℝ, HasRealEigenvalues (pHessianMatrix 11 u x) lam ∧
          lam ∈ PiKVecCone n k ∧
          normalizedPiKVec k lam =
            (((k : ℝ) + 4) ^ ((k : ℝ) / (n : ℝ)) *
              (k : ℝ) ^ (((n : ℝ) - (k : ℝ)) / (n : ℝ))) *
              a ^ (10 : ℝ) * ‖x‖ ^ (4 : ℝ) := by
  let v : ℝ → ℝ := fun r ↦ (2 / 3 : ℝ) * a * r ^ ((3 : ℝ) / 2) + j
  let u : Euc n → ℝ := fun x ↦ (2 / 3 : ℝ) * a * ‖x‖ ^ ((3 : ℝ) / 2) + j
  obtain ⟨hv1, hv2, hv0, hdv, _⟩ := radial_three_halves_profile a j
  refine ⟨contDiff_radial_one hv1 hv0, contDiffOn_radial_two_compl_zero hv2, ?_, ?_⟩
  · let e0 : Euc n := EuclideanSpace.single ⟨0, by omega⟩ 1
    refine ⟨e0, 0, ne_of_gt ?_⟩
    simp only [show ‖e0‖ = 1 by simp [e0], norm_zero, Real.one_rpow,
      Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]; linarith
  · intro x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hv_at : ContDiffAt ℝ 2 v ‖x‖ := hv2.contDiffAt (isOpen_Ioi.mem_nhds hr)
    have hdv_pos : 0 < deriv v ‖x‖ := by rw [hdv ‖x‖ hr]; positivity
    have hngrad : ‖gradient u x‖ = a * ‖x‖ ^ ((1 : ℝ) / 2) := by
      change ‖gradient (fun y : Euc n ↦ v ‖y‖) x‖ = _
      rw [gradient_radial_of_ne_zero hx ((hv_at.differentiableAt (by norm_num)).hasDerivAt),
        hdv ‖x‖ hr, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_mul_cancel₀ _ hr.ne']
    have hψ : (fun t : ℝ ↦ (deriv v t) ^ ((11 : ℝ) - 1)) =ᶠ[𝓝 ‖x‖]
        fun t : ℝ ↦ a ^ (10 : ℝ) * t ^ (5 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
      rw [hdv t ht, show (11 : ℝ) - 1 = (10 : ℝ) by norm_num,
        Real.mul_rpow ha.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]; norm_num
    obtain ⟨hdiff, lam, heig, hadm, hnorm⟩ := radial_pGrad_power_spec hk1 hkn
      (by norm_num : (1 : ℝ) < 11) (Real.rpow_pos_of_pos ha _) (by norm_num : (0 : ℝ) < 5)
      hx hv_at hdv_pos hψ
    rw [show (5 : ℝ) - 1 = 4 by norm_num] at hnorm
    exact ⟨hngrad, hdiff, lam, heig, hadm, hnorm⟩

/-- Counterexample refuting the unadjusted `β = 9 / C_n^k` exponent for all `1 ≤ k < n`: for
every `a > 0`, `j ∈ ℝ`, and `δ ≥ 1`, `u(x) = (2 / 3) a ‖x‖^(3 / 2) + j` fails the `p = 11`
`Π_k`-Hessian subsolution inequality near the origin because `9 / (2 C_n^k) ≤ 9 / 4 < 4`. -/
theorem example_6_5_counterexample {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {a : ℝ} (ha : 0 < a)
    (j δ : ℝ) (hδ : 1 ≤ δ) :
    ¬ IsEntirePiKHessianSubsolW2 k 11 0 (9 / (Nat.choose n k : ℝ)) δ hδ
      (fun t ↦ Real.exp (0 * t))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (2 / 3 : ℝ) * a * ‖x‖ ^ ((3 : ℝ) / 2) + j) := by
  intro hsub; rw [isEntirePiKHessianSubsolW2_def] at hsub
  obtain ⟨_, _, _, hcalc⟩ := three_halves_radial_data (n := n) hk1 hkn.le ha j
  have hC_ge2_nat : 2 ≤ Nat.choose n k := by
    have hpas : Nat.choose n k = Nat.choose (n - 1) (k - 1) + Nat.choose (n - 1) k := by
      have h := Nat.choose_succ_succ' (n - 1) (k - 1)
      rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hk1] at h
    have h1 := Nat.choose_pos (n := n - 1) (k := k - 1) (by omega)
    have h2 := Nat.choose_pos (n := n - 1) (k := k) (by omega); omega
  set C : ℝ := (Nat.choose n k : ℝ)
  have hC2 : (2 : ℝ) ≤ C := by simpa only [C] using (Nat.ofNat_le_cast (α := ℝ)).mpr hC_ge2_nat
  set K : ℝ := ((k : ℝ) + 4) ^ ((k : ℝ) / (n : ℝ)) * (k : ℝ) ^ (((n : ℝ) - (k : ℝ)) / (n : ℝ))
  have hK_pos : 0 < K := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk1) _)
  refine not_forall_rpow_le_rpow (A := a ^ (9 / C)) (B := K * a ^ (10 : ℝ))
    (p₁ := 9 / (2 * C)) (p₂ := 4)
    (Real.rpow_pos_of_pos ha _) (mul_pos hK_pos (Real.rpow_pos_of_pos ha _))
    (by
      have hle : 9 / (2 * C) ≤ 9 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith) fun r hr ↦ ?_
  let e0 : Euc n := EuclideanSpace.single ⟨0, by omega⟩ 1
  let x : Euc n := r • e0
  have hnx : ‖x‖ = r := by
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos hr, show ‖e0‖ = 1 by simp [e0], mul_one]
  have hx0 : x ≠ 0 := by rw [← norm_ne_zero_iff, hnx]; exact hr.ne'
  obtain ⟨_, lam', heig', _, hineq⟩ := hsub.2.2.2.2 x hx0
  obtain ⟨hngrad, _, lam, heig, _, hnorm⟩ := hcalc x hx0
  rw [normalizedPiKVec_eq_of_hasRealEigenvalues k heig' heig, hnorm, hngrad, hnx] at hineq
  simp only [Real.rpow_zero, one_mul, zero_mul, Real.exp_zero, mul_one] at hineq
  rwa [Real.mul_rpow ha.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
    show ((1 : ℝ) / 2) * (9 / C) = 9 / (2 * C) by ring] at hineq

/-- Concrete non-vacuity instance (`n = 2, k = 1, j = 0, δ = 11 / 10`) of
`example_6_5_counterexample` at the exact threshold coefficient from the fifth example. -/
theorem example_6_5_counterexample_concrete :
    ¬ IsEntirePiKHessianSubsolW2 (n := 2) 1 11 0 (9 / (Nat.choose 2 1 : ℝ)) (11 / 10)
      (by norm_num) (fun t ↦ Real.exp (0 * t))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (2 / 3 : ℝ) * (((1 : ℝ) + 9 / 2) * (Nat.choose 1 0 : ℝ) +
          (1 : ℝ) * (Nat.choose 1 1 : ℝ)) ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ ((3 : ℝ) / 2) + 0) :=
  example_6_5_counterexample (n := 2) (k := 1) le_rfl (by omega)
    (Real.rpow_pos_of_pos (by norm_num) _) 0 (11 / 10) (by norm_num)

/-- Sharp repair of the fifth example: for `1 ≤ k ≤ n`, `δ ∈ (1, 2)`, and
`a ≥ ((k + 4)^(k / n) · k^((n - k) / n))^(-1 / 2)`, `u(x) = (2 / 3) a ‖x‖^(3 / 2) + j` is an
entire `C^1(ℝⁿ) ∩ C^2(ℝⁿ \ {0}) ∩ W^{2, δ}_{loc}(ℝⁿ)` `𝒫_k`-admissible subsolution for
`p = 11, α = 0, β = 8, f(t) = e^{0 · t}`. -/
theorem example_6_5_repaired {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {a δ : ℝ}
    (hδ : δ ∈ Ioo (1 : ℝ) 2)
    (ha : (((k : ℝ) + 4) ^ ((k : ℝ) / (n : ℝ)) *
      (k : ℝ) ^ (((n : ℝ) - (k : ℝ)) / (n : ℝ))) ^ (-(1 / 2 : ℝ)) ≤ a) (j : ℝ) :
    IsEntirePiKHessianSubsolW2 k 11 0 8 δ hδ.1.le (fun t ↦ Real.exp (0 * t))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (2 / 3 : ℝ) * a * ‖x‖ ^ ((3 : ℝ) / 2) + j) := by
  set K : ℝ := ((k : ℝ) + 4) ^ ((k : ℝ) / (n : ℝ)) * (k : ℝ) ^ (((n : ℝ) - (k : ℝ)) / (n : ℝ))
  have hK_pos : 0 < K := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk1) _)
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.rpow_pos_of_pos hK_pos _) ha
  obtain ⟨hv1, hv2, hv0, hdv, hddv⟩ := radial_three_halves_profile a j
  obtain ⟨hu1, hu2, hnt, hcalc⟩ := three_halves_radial_data (n := n) hk1 hkn ha_pos j
  have hmemW2 : MemW2pLocRn δ hδ.1.le
      (fun x : Euc n ↦ (2 / 3 : ℝ) * a * ‖x‖ ^ ((3 : ℝ) / 2) + j) := by
    refine memW2pLocRn_radial (by omega) hδ.1 hv1 hv2 hv0
      (γ := -(1 / 2 : ℝ)) (C₀ := a) (r₀ := 1) (by linarith [hδ.2]) ha_pos one_pos ?_
    intro r hr
    have hpow_pos : 0 < r ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hr.1 _
    refine ⟨?_, ?_⟩
    · rw [hddv r hr.1, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) hpow_pos.le
    · rw [hdv r hr.1, show a * r ^ ((1 : ℝ) / 2) / r = a * r ^ (-(1 / 2 : ℝ)) by
        rw [mul_div_assoc, ← Real.rpow_sub_one hr.1.ne']; congr 2; norm_num,
        abs_of_pos (by positivity)]
  rw [isEntirePiKHessianSubsolW2_def]
  refine ⟨hu1, hu2, hmemW2, hnt, fun x hx ↦ ?_⟩
  obtain ⟨hngrad, hdiff, lam, heig, hadm, hnorm⟩ := hcalc x hx
  refine ⟨hdiff, lam, heig, hadm, ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [hnorm, hngrad, Real.rpow_zero, one_mul, zero_mul, Real.exp_zero, mul_one,
    Real.mul_rpow ha_pos.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
    show ((1 : ℝ) / 2) * (8 : ℝ) = 4 by norm_num]
  simpa only [K, show (8 : ℝ) + 1 / ((1 : ℝ) / 2) = 10 by norm_num] using
    rpow_threshold_le hK_pos (by norm_num : (0 : ℝ) < 1 / 2) (Real.rpow_nonneg hr.le _) ha (q := 8)

/-! ### 6. Example 6.6 -/

/-- For `k = n ≥ 1` and `a ≥ (n + 1 / 2)⁻⁶`, the radial quartic `u(x) = (1 / 4) a ‖x‖⁴ + j` is an
entire `C^2` `𝒫_n`-admissible subsolution for `p = 3 / 2, α = -1 / 2, β = 1 / 3, f(t) = e^{0 · t}`,
illustrating the negative-weight range `α ∈ (-1, k / n - 1)`. -/
theorem example_6_6 {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : ((n : ℝ) + 1 / 2) ^ (-6 : ℝ) ≤ a) (j : ℝ) :
    IsEntirePiKHessianSubsolC2 n (3 / 2) (-(1 / 2)) (1 / 3) (fun t ↦ Real.exp (0 * t))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 4 : ℝ) * a * ‖x‖ ^ 4 + j) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hK_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by linarith
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.rpow_pos_of_pos hK_pos _) ha
  obtain ⟨hu_c2, hnt, hcalc⟩ := quartic_radial_data (n := n) hn le_rfl ha_pos j
  rw [isEntirePiKHessianSubsolC2_def]; refine ⟨hu_c2, hnt, fun x hx ↦ ?_⟩
  obtain ⟨hngrad, hdiff, lam, heig, hadm, hnorm⟩ := hcalc x hx
  refine ⟨hdiff, lam, heig, hadm, ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [hnorm, hngrad, show ((n : ℝ) + 1 / 2) ^ ((n : ℝ) / (n : ℝ)) *
      (n : ℝ) ^ (((n : ℝ) - (n : ℝ)) / (n : ℝ)) = (n : ℝ) + 1 / 2 by
      rw [div_self hn_pos.ne', sub_self, zero_div, Real.rpow_one, Real.rpow_zero, mul_one],
    zero_mul, Real.exp_zero, mul_one, Real.mul_rpow ha_pos.le (pow_nonneg hr.le 3),
    ← Real.rpow_natCast ‖x‖ 3, ← Real.rpow_mul hr.le, Nat.cast_ofNat,
    show ‖x‖ ^ (-(1 / 2 : ℝ)) * (a ^ ((1 : ℝ) / 3) * ‖x‖ ^ ((3 : ℝ) * ((1 : ℝ) / 3))) =
      a ^ ((1 : ℝ) / 3) * ‖x‖ ^ ((1 : ℝ) / 2) by
      rw [show ‖x‖ ^ (-(1 / 2 : ℝ)) * (a ^ ((1 : ℝ) / 3) * ‖x‖ ^ ((3 : ℝ) * ((1 : ℝ) / 3))) =
        a ^ ((1 : ℝ) / 3) * (‖x‖ ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ ((3 : ℝ) * ((1 : ℝ) / 3))) by ring,
        ← Real.rpow_add hr]; norm_num]
  simpa only [show (1 : ℝ) / 3 + 1 / (6 : ℝ) = 1 / 2 by norm_num] using
    rpow_threshold_le hK_pos (by norm_num : (0 : ℝ) < 6) (Real.rpow_nonneg hr.le _) ha (q := 1 / 3)

end Papers.arxiv_2601_05550

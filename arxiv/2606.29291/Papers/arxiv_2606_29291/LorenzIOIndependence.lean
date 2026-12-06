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
public import Papers.arxiv_2606_29291.WellPosedness

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Differential-Algebraic Input-Output Independence for the Lorenz-63 System

Differential-algebraic elimination and polynomial root-finiteness proof showing that linear
combinations of differences of the third-order `x`-observation input-output equation
(`lorenzInputOutputResidual`) vanish only trivially along trajectories avoiding
`lorenzDegeneracySet`.

## Main declarations

- `eq_zero_of_lorenz_inputOutput_comb`: unified differential-algebraic linear independence theorem
  for differences and first-order variations of the `x`-observation input-output differential
  equation on `(a, b)` away from `lorenzDegeneracySet`.

## Source correspondence

- `arXiv:2606.29291v1`, `main.tex` Section 4.2 (Theorem 3) and Section 5.1.
-/

public section
namespace Papers.arxiv_2606_29291

open Filter Function Metric Set Topology
open scoped ContDiff
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma eq_const_on_Ioo_of_eval_eq_zero {P : Polynomial ℝ} (hP : P ≠ 0) {a b : ℝ}
    {w : ℝ → ℝ} (hw : ContinuousOn w (Ioo a b)) (heval : ∀ t ∈ Ioo a b, P.eval (w t) = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : w t₁ = w t₂ := by
  by_contra hne
  have hord : (w '' Ioo a b).OrdConnected := (isPreconnected_Ioo.image w hw).ordConnected
  wlog hlt : w t₁ < w t₂ generalizing t₁ t₂
  · exact this ht₂ ht₁ (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have hsub : Ioo (w t₁) (w t₂) ⊆ (P.roots.toFinset : Set ℝ) := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := hord.out ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩ (Ioo_subset_Icc_self hy)
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (heval t ht))
  exact Set.Ioo_infinite hlt (P.roots.toFinset.finite_toSet.subset hsub)

private lemma forall_eq_zero_of_poly_eval_eq_zero_Ioo {P : Polynomial ℝ} {f : ℝ → ℝ}
    (hPf : ∀ y : ℝ, P.eval y = f y) {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Ioo a b)) (hnc : ¬ ∃ c₀ : ℝ, ∀ t ∈ Ioo a b, w t = c₀)
    (hf : ∀ t ∈ Ioo a b, f (w t) = 0) (y : ℝ) : f y = 0 := by
  have hP0 : P = 0 := by
    by_contra hne
    let t_mid : ℝ := (a + b) / 2
    have ht_mid : t_mid ∈ Ioo a b := ⟨by dsimp [t_mid]; linarith, by dsimp [t_mid]; linarith⟩
    exact hnc ⟨w t_mid, fun t ht ↦ eq_const_on_Ioo_of_eval_eq_zero hne hw
      (fun u hu ↦ by rw [hPf]; exact hf u hu) ht ht_mid⟩
  rw [← hPf, hP0, Polynomial.eval_zero]

private lemma exists_sub_Ioo_linear_ne_zero {m q a b : ℝ} (hmq : m ≠ 0 ∨ q ≠ 0) (hab : a < b)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Ioo a b)) (hnc : ¬ ∃ c₀ : ℝ, ∀ t ∈ Ioo a b, w t = c₀) :
    ∃ a₁ b₁ : ℝ, a₁ < b₁ ∧ Ioo a₁ b₁ ⊆ Ioo a b ∧ ∀ t ∈ Ioo a₁ b₁, m * w t + q ≠ 0 := by
  let P : Polynomial ℝ := Polynomial.C m * Polynomial.X + Polynomial.C q
  have hP_ne : P ≠ 0 := by
    intro h0
    rcases hmq with hm | hq
    · apply hm; simpa [P] using congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) h0
    · apply hq; simpa [P] using congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) h0
  have hex : ∃ t₀ ∈ Ioo a b, m * w t₀ + q ≠ 0 := by
    by_contra h0; push Not at h0
    let t_mid : ℝ := (a + b) / 2
    have ht_mid : t_mid ∈ Ioo a b := ⟨by dsimp [t_mid]; linarith, by dsimp [t_mid]; linarith⟩
    exact hnc ⟨w t_mid, fun t ht ↦ eq_const_on_Ioo_of_eval_eq_zero hP_ne hw
      (fun u hu ↦ by simp [P, h0 u hu]) ht ht_mid⟩
  obtain ⟨t₀, ht₀, hne₀⟩ := hex
  have hg_cont : ContinuousAt (fun t ↦ m * w t + q) t₀ :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt.comp
      (hw.continuousAt (isOpen_Ioo.mem_nhds ht₀))
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_Ioo t₀ ht₀
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hg_cont |m * w t₀ + q|
    (abs_pos.mpr hne₀)
  let r : ℝ := min r₁ r₂ / 2
  have hr_pos : 0 < r := half_pos (lt_min hr₁ hr₂)
  refine ⟨t₀ - r, t₀ + r, by linarith, fun t ht ↦ hball₁ ?_, fun t ht hzero ↦ ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [r] at ht; linarith [ht.1, min_le_left r₁ r₂],
      by dsimp [r] at ht; linarith [ht.2, min_le_left r₁ r₂]⟩
  · have hlt := hball₂ (show dist t t₀ < r₂ by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by dsimp [r] at ht; linarith [ht.1, min_le_right r₁ r₂],
        by dsimp [r] at ht; linarith [ht.2, min_le_right r₁ r₂]⟩)
    rw [Real.dist_eq, hzero, zero_sub, abs_neg] at hlt
    exact lt_irrefl _ hlt

private lemma hasDerivAt_zero_of_eq_const_Ioo' {a b c : ℝ} {g : ℝ → ℝ}
    (hg : ∀ s ∈ Ioo a b, g s = c) {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt g 0 t :=
  (hasDerivAt_const t c).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hg s hs)

private lemma not_z_const_of_notMem_degeneracy {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2)
    {a b : ℝ} (hab : a < b) {X : ℝ → ℝ³} (hX : ∀ t ∈ Ioo a b, HasDerivAt X (lorenzField θ (X t)) t)
    (hnd : ∀ t ∈ Ioo a b, X t ∉ lorenzDegeneracySet) :
    ¬ ∃ zBar : ℝ, ∀ t ∈ Ioo a b, X t 2 = zBar := by
  rintro ⟨zBar, hz⟩
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  obtain ⟨hyx₀, _, hz₀_ne⟩ := notMem_lorenzDegeneracySet_iff.mp (hnd t₀ ht₀)
  have hzBar_ne : zBar ≠ 0 := hz t₀ ht₀ ▸ hz₀_ne
  set c : ℝ := θ 2 * zBar
  have hc_ne : c ≠ 0 := mul_ne_zero hβ.ne' hzBar_ne
  have hxy : ∀ t ∈ Ioo a b, X t 0 * X t 1 = c := fun t ht ↦ by
    have h0 := ((hasDerivAt_iff_coords.mp (hX t ht)).2.2).unique
      (hasDerivAt_zero_of_eq_const_Ioo' hz ht)
    simp only [lorenzField_apply_two, hz t ht] at h0; linarith
  have hy_div : ∀ t ∈ Ioo a b, X t 1 = c / X t 0 := fun t ht ↦ by
    have hx_ne : X t 0 ≠ 0 := (notMem_lorenzDegeneracySet_iff.mp (hnd t ht)).2.1
    rw [eq_div_iff hx_ne, mul_comm]; exact hxy t ht
  let P : Polynomial ℝ :=
    Polynomial.C (θ 1 - zBar) * Polynomial.X ^ 4 -
      Polynomial.C (c * (1 + θ 0)) * Polynomial.X ^ 2 + Polynomial.C (θ 0 * c ^ 2)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc0 : P.eval 0 = 0 := by simp [h0]
    simp [P] at hc0
    exact hc0.elim hσ.ne' hc_ne
  have heval : ∀ t ∈ Ioo a b, P.eval (X t 0) = 0 := fun t ht ↦ by
    have hxt_ne : X t 0 ≠ 0 := (notMem_lorenzDegeneracySet_iff.mp (hnd t ht)).2.1
    obtain ⟨hd0, hd1, -⟩ := hasDerivAt_iff_coords.mp (hX t ht)
    have hd_div : HasDerivAt (fun s ↦ c / X s 0)
        (-c * (θ 0 * (X t 1 - X t 0)) / (X t 0) ^ 2) t := by
      simpa [div_eq_mul_inv, neg_mul, mul_assoc, mul_comm, mul_left_comm] using
        (hd0.inv hxt_ne).const_mul c
    have heq := hd1.unique (hd_div.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hy_div s hs))
    rw [lorenzField_apply_one, hz t ht, hy_div t ht] at heq
    field_simp [hxt_ne] at heq
    have hPe : P.eval (X t 0) =
        (θ 1 - zBar) * (X t 0) ^ 4 - c * (1 + θ 0) * (X t 0) ^ 2 + θ 0 * c ^ 2 := by simp [P]
    rw [hPe]; linarith [heq]
  have hx_cont : ContinuousOn (fun t ↦ X t 0) (Ioo a b) := fun t ht ↦
    ((hasDerivAt_iff_coords.mp (hX t ht)).1).continuousAt.continuousWithinAt
  have hx_const : ∀ t ∈ Ioo a b, X t 0 = X t₀ 0 :=
    fun t ht ↦ eq_const_on_Ioo_of_eval_eq_zero hP_ne hx_cont heval ht ht₀
  have hd0 := ((hasDerivAt_iff_coords.mp (hX t₀ ht₀)).1).unique
    (hasDerivAt_zero_of_eq_const_Ioo' hx_const ht₀)
  rw [lorenzField_apply_zero] at hd0
  exact hyx₀ (sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_left hσ.ne'))

private lemma not_logDerivX_const_of_notMem_degeneracy {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2)
    {a b : ℝ} (hab : a < b) {X : ℝ → ℝ³} (hX : ∀ t ∈ Ioo a b, HasDerivAt X (lorenzField θ (X t)) t)
    (hnd : ∀ t ∈ Ioo a b, X t ∉ lorenzDegeneracySet) :
    ¬ ∃ c₀ : ℝ, ∀ t ∈ Ioo a b, deriv (fun s ↦ X s 0) t / X t 0 = c₀ := by
  rintro ⟨c₀, hw⟩
  let k : ℝ := 1 + c₀ / θ 0
  have hy_eq : ∀ t ∈ Ioo a b, X t 1 = k * X t 0 := fun t ht ↦ by
    have hx_ne : X t 0 ≠ 0 := (notMem_lorenzDegeneracySet_iff.mp (hnd t ht)).2.1
    have hwt := hw t ht
    rw [deriv_lorenzCoordZero_eq hX ht, div_eq_iff hx_ne] at hwt
    have hk0 : k * θ 0 = θ 0 + c₀ := by dsimp only [k]; field_simp [hσ.ne']
    exact mul_right_cancel₀ hσ.ne' (by linear_combination hwt - (X t 0) * hk0)
  have hz_eq : ∀ t ∈ Ioo a b, X t 2 = θ 1 - k * (1 + c₀) := fun t ht ↦ by
    have hx_ne : X t 0 ≠ 0 := (notMem_lorenzDegeneracySet_iff.mp (hnd t ht)).2.1
    obtain ⟨hd0, hd1, -⟩ := hasDerivAt_iff_coords.mp (hX t ht)
    have hdy : HasDerivAt (fun s ↦ X s 1) (k * (θ 0 * (X t 1 - X t 0))) t :=
      (hd0.const_mul k).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hy_eq s hs)
    have heq := hd1.unique hdy
    rw [lorenzField_apply_one, hy_eq t ht] at heq
    have hk_id : k * θ 0 * (k - 1) = k * c₀ := by
      dsimp only [k]; field_simp [hσ.ne']; ring
    have hsub : X t 0 * (X t 2 - (θ 1 - k * (1 + c₀))) = 0 := by
      linear_combination -heq - X t 0 * hk_id
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hx_ne)
  exact not_z_const_of_notMem_degeneracy hσ hβ hab hX hnd ⟨θ 1 - k * (1 + c₀), hz_eq⟩

private lemma hasDerivAt_logDeriv_and_secondRatio {θ : ℝ³} {a b : ℝ}
    {X : ℝ → ℝ³} (hX : ∀ t ∈ Ioo a b, HasDerivAt X (lorenzField θ (X t)) t)
    (hnd : ∀ t ∈ Ioo a b, X t ∉ lorenzDegeneracySet)
    {x w f₂ : ℝ → ℝ} (hx_def : x = fun s ↦ X s 0) (hw_def : w = fun s ↦ deriv x s / x s)
    (hf₂_def : f₂ = fun s ↦ deriv^[2] x s / x s) :
    ContinuousOn w (Ioo a b) ∧
      (∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (x s) ^ 2) (2 * (x t) ^ 2 * w t) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt w (f₂ t - (w t) ^ 2) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt f₂
        (-((θ 0 + θ 2 + 1) * f₂ t - (θ 0 + 1) * (w t) ^ 2 + (w t + θ 0) * (x t) ^ 2 +
          θ 2 * (θ 0 + 1) * w t + θ 0 * θ 2 * (1 - θ 1))) t) := by
  subst hx_def hw_def hf₂_def
  have hc_inf : ContDiffOn ℝ (⊤ : ℕ∞) (fun s ↦ X s 0) (Ioo a b) :=
    contDiffOn_lorenzCoordZero isOpen_Ioo hX
  have hx_d0 : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ X s 0) (deriv (fun s ↦ X s 0) t) t :=
    fun t ht ↦ ((hc_inf.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hx_d1 : ∀ t ∈ Ioo a b,
      HasDerivAt (deriv (fun s ↦ X s 0)) (deriv^[2] (fun s ↦ X s 0) t) t := fun t ht ↦ by
    have hc1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (fun s ↦ X s 0)) (Ioo a b) :=
      hc_inf.deriv_of_isOpen isOpen_Ioo (by simp)
    simpa [Function.iterate_succ_apply'] using
      ((hc1.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hx_d2 : ∀ t ∈ Ioo a b,
      HasDerivAt (deriv^[2] (fun s ↦ X s 0)) (deriv^[3] (fun s ↦ X s 0) t) t := fun t ht ↦ by
    have hc1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (fun s ↦ X s 0)) (Ioo a b) :=
      hc_inf.deriv_of_isOpen isOpen_Ioo (by simp)
    have hc2 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv (fun s ↦ X s 0))) (Ioo a b) :=
      hc1.deriv_of_isOpen isOpen_Ioo (by simp)
    simpa [Function.iterate_succ_apply'] using
      ((hc2.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hdw : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ deriv (fun u ↦ X u 0) s / X s 0)
      (deriv^[2] (fun u ↦ X u 0) t / X t 0 - (deriv (fun u ↦ X u 0) t / X t 0) ^ 2) t :=
    fun t ht ↦ by
      have hx_ne : X t 0 ≠ 0 := (notMem_lorenzDegeneracySet_iff.mp (hnd t ht)).2.1
      refine ((hx_d1 t ht).div (hx_d0 t ht) hx_ne).congr_deriv ?_
      field_simp [hx_ne]
  have hdf₂ : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ deriv^[2] (fun u ↦ X u 0) s / X s 0)
      (-((θ 0 + θ 2 + 1) * (deriv^[2] (fun u ↦ X u 0) t / X t 0) -
        (θ 0 + 1) * (deriv (fun u ↦ X u 0) t / X t 0) ^ 2 +
        (deriv (fun u ↦ X u 0) t / X t 0 + θ 0) * (X t 0) ^ 2 +
        θ 2 * (θ 0 + 1) * (deriv (fun u ↦ X u 0) t / X t 0) +
        θ 0 * θ 2 * (1 - θ 1))) t := fun t ht ↦ by
    have hx_ne : X t 0 ≠ 0 := (notMem_lorenzDegeneracySet_iff.mp (hnd t ht)).2.1
    have hres := lorenzInputOutputResidual_eq_zero_of_hasDerivAt isOpen_Ioo hX ht
    dsimp only at hres
    rw [lorenzInputOutputResidual_def] at hres
    refine ((hx_d2 t ht).div (hx_d0 t ht) hx_ne).congr_deriv ?_
    field_simp [hx_ne]
    linarith [hres]
  refine ⟨fun t ht ↦ (hdw t ht).continuousAt.continuousWithinAt, fun t ht ↦ ?_, hdw, hdf₂⟩
  have hx_ne : X t 0 ≠ 0 := (notMem_lorenzDegeneracySet_iff.mp (hnd t ht)).2.1
  refine ((hx_d0 t ht).pow 2).congr_deriv ?_
  field_simp [hx_ne]; ring

private def case2Poly (s r b c₁ d₁ y : ℝ) : ℝ :=
  let Q := y ^ 2 - c₁ * y - d₁
  let Qp := 2 * y - c₁
  let R2 := Qp * y ^ 2 + 2 * y * Q
  let R2p := 12 * y ^ 2 - 6 * c₁ * y - 2 * d₁
  (R2p * Qp - 2 * R2) * (2 * y * Q) +
    (s + b + 1) * Qp ^ 2 * R2 - (s + 1) * Qp ^ 3 * y ^ 2 +
    (y + s) * Q * Qp ^ 3 + b * (s + 1) * y * Qp ^ 3 + s * b * (1 - r) * Qp ^ 3

private lemma false_of_forall_case2Poly_eq_zero {s r b c₁ d₁ : ℝ}
    (hall : ∀ y : ℝ, case2Poly s r b c₁ d₁ y = 0) : False := by
  have h720 : (28800 : ℝ) = 0 := by
    dsimp only [case2Poly] at hall
    linear_combination hall 3 - 6 * hall 2 + 15 * hall 1 - 20 * hall 0 + 15 * hall (-1) -
      6 * hall (-2) + hall (-3)
  norm_num at h720

private lemma case2_comb_step {y Q Qp R2 R2p s r b : ℝ} (hR2 : R2 = Qp * y ^ 2 + 2 * y * Q)
    (hd : (R2 - Qp * y ^ 2) * (R2p * Qp - R2 * 2) =
      -(Qp ^ 2 * (R2 * (s + b + 1) - Qp * y ^ 2 * (s + 1) + Qp * (y + s) * Q +
        Qp * y * b * (s + 1) + Qp * s * b * (1 - r)))) :
    (R2p * Qp - 2 * R2) * (2 * y * Q) +
      (s + b + 1) * Qp ^ 2 * R2 - (s + 1) * Qp ^ 3 * y ^ 2 +
      (y + s) * Q * Qp ^ 3 + b * (s + 1) * y * Qp ^ 3 + s * b * (1 - r) * Qp ^ 3 = 0 := by
  have hsub : R2 - Qp * y ^ 2 = 2 * y * Q := by linarith
  rw [hsub] at hd
  linear_combination hd

private lemma false_of_inputOutput_case_A_zero {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2)
    {a b_t : ℝ} (hab : a < b_t) {X : ℝ → ℝ³}
    (hX : ∀ t ∈ Ioo a b_t, HasDerivAt X (lorenzField θ (X t)) t)
    (hnd : ∀ t ∈ Ioo a b_t, X t ∉ lorenzDegeneracySet)
    {kB kC kD : ℝ} (hkB : kB ≠ 0)
    (heq : ∀ t ∈ Ioo a b_t, -kB * (deriv (fun s ↦ X s 0) t) ^ 2 + kB * (X t 0) ^ 4 +
      kC * X t 0 * deriv (fun s ↦ X s 0) t + kD * (X t 0) ^ 2 = 0) : False := by
  let x := fun s ↦ X s 0
  let w := fun s ↦ deriv x s / x s
  let f₂ := fun s ↦ deriv^[2] x s / x s
  obtain ⟨hw_cont, hdx2, hdw, hdf₂⟩ :=
    hasDerivAt_logDeriv_and_secondRatio hX hnd rfl rfl rfl (x := x) (w := w) (f₂ := f₂)
  let c₁ : ℝ := kC / kB; let d₁ : ℝ := kD / kB
  have hx2_eq : ∀ t ∈ Ioo a b_t, (x t) ^ 2 = (w t) ^ 2 - c₁ * w t - d₁ := fun t ht ↦ by
    have hx_ne : x t ≠ 0 := (notMem_lorenzDegeneracySet_iff.mp (hnd t ht)).2.1
    have h : -kB * (deriv x t) ^ 2 + kB * (x t) ^ 4 + kC * x t * deriv x t + kD * (x t) ^ 2 =
        0 := heq t ht
    have hdw_eq : deriv x t = w t * x t := by dsimp [w]; field_simp [hx_ne]
    rw [hdw_eq] at h
    have hfac : kB * (x t) ^ 2 * ((x t) ^ 2 - ((w t) ^ 2 - c₁ * w t - d₁)) = 0 := by
      dsimp only [c₁, d₁]; field_simp [hkB]; linarith [h]
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hkB (pow_ne_zero 2 hx_ne)))
  obtain ⟨a₁, b₁, hab₁, hsub₁, hQp_nz⟩ := exists_sub_Ioo_linear_ne_zero (m := 2) (q := -c₁)
    (Or.inl two_ne_zero) hab hw_cont (not_logDerivX_const_of_notMem_degeneracy hσ hβ hab hX hnd)
  have hX₁ : ∀ t ∈ Ioo a₁ b₁, HasDerivAt X (lorenzField θ (X t)) t := fun t ht ↦ hX t (hsub₁ ht)
  have hnd₁ : ∀ t ∈ Ioo a₁ b₁, X t ∉ lorenzDegeneracySet := fun t ht ↦ hnd t (hsub₁ ht)
  let Q_fn : ℝ → ℝ := fun y ↦ y ^ 2 - c₁ * y - d₁
  let Qp_fn : ℝ → ℝ := fun y ↦ 2 * y - c₁
  let R2_fn : ℝ → ℝ := fun y ↦ Qp_fn y * y ^ 2 + 2 * y * Q_fn y
  let R2p_fn : ℝ → ℝ := fun y ↦ 12 * y ^ 2 - 6 * c₁ * y - 2 * d₁
  have hdQ_y : ∀ y : ℝ, HasDerivAt Q_fn (Qp_fn y) y := fun y ↦ by
    have h := (((hasDerivAt_id y).pow 2).sub ((hasDerivAt_id y).const_mul c₁)).sub_const d₁
    exact h.congr_deriv (by dsimp [Qp_fn]; ring)
  have hdR2_y : ∀ y : ℝ, HasDerivAt R2_fn (R2p_fn y) y := fun y ↦ by
    have hpoly : R2_fn = fun z ↦ 4 * z ^ 3 - 3 * c₁ * z ^ 2 - 2 * d₁ * z :=
      funext fun z ↦ by dsimp [R2_fn, Qp_fn, Q_fn]; ring
    rw [hpoly]
    exact (((((hasDerivAt_id y).pow 3).const_mul 4).sub
      (((hasDerivAt_id y).pow 2).const_mul (3 * c₁))).sub
      ((hasDerivAt_id y).const_mul (2 * d₁))).congr_deriv (by dsimp [R2p_fn]; ring)
  have hQp_dw : ∀ t ∈ Ioo a₁ b₁, Qp_fn (w t) * (f₂ t - (w t) ^ 2) = 2 * w t * Q_fn (w t) :=
    fun t ht ↦ by
      have hd_lhs : HasDerivAt (fun s ↦ (x s) ^ 2) (2 * (x t) ^ 2 * w t) t := hdx2 t (hsub₁ ht)
      have hd_rhs : HasDerivAt (fun s ↦ Q_fn (w s)) (Qp_fn (w t) * (f₂ t - (w t) ^ 2)) t :=
        (hdQ_y (w t)).comp t (hdw t (hsub₁ ht))
      have heq_d := (hd_rhs.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (hsub₁ ht)) fun s hs ↦
          hx2_eq s hs)).unique hd_lhs
      rw [hx2_eq t (hsub₁ ht)] at heq_d
      linarith [heq_d]
  have hf₂_eq : ∀ t ∈ Ioo a₁ b₁, f₂ t = R2_fn (w t) / Qp_fn (w t) := fun t ht ↦ by
    have hnz : Qp_fn (w t) ≠ 0 := by simpa [Qp_fn, sub_eq_add_neg] using hQp_nz t ht
    rw [eq_div_iff hnz]; dsimp only [R2_fn]; linarith [hQp_dw t ht]
  have hE2_zero : ∀ t ∈ Ioo a₁ b₁, case2Poly (θ 0) (θ 1) (θ 2) c₁ d₁ (w t) = 0 := fun t ht ↦ by
    have hnz : Qp_fn (w t) ≠ 0 := by simpa [Qp_fn, sub_eq_add_neg] using hQp_nz t ht
    have hdR2 : HasDerivAt (fun s ↦ R2_fn (w s)) (R2p_fn (w t) * (f₂ t - (w t) ^ 2)) t :=
      (hdR2_y (w t)).comp t (hdw t (hsub₁ ht))
    have hdQp : HasDerivAt (fun s ↦ Qp_fn (w s)) (2 * (f₂ t - (w t) ^ 2)) t :=
      (((hdw t (hsub₁ ht)).const_mul 2).sub_const c₁).congr_deriv (by ring)
    have hdf₂_quot := ((hdR2.div hdQp hnz).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
        hf₂_eq s hs)).unique (hdf₂ t (hsub₁ ht))
    rw [hx2_eq t (hsub₁ ht), hf₂_eq t ht] at hdf₂_quot
    have hQ_def : (w t) ^ 2 - c₁ * w t - d₁ = Q_fn (w t) := rfl
    rw [hQ_def] at hdf₂_quot
    field_simp [hnz] at hdf₂_quot
    exact case2_comb_step (y := w t) (Q := Q_fn (w t)) (Qp := Qp_fn (w t)) (R2 := R2_fn (w t))
      (R2p := R2p_fn (w t)) rfl hdf₂_quot
  let Qp_P : Polynomial ℝ := Polynomial.C 2 * Polynomial.X - Polynomial.C c₁
  let Q_P : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.C c₁ * Polynomial.X - Polynomial.C d₁
  let R2_P : Polynomial ℝ := Qp_P * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X * Q_P
  let R2p_P : Polynomial ℝ :=
    Polynomial.C 12 * Polynomial.X ^ 2 - Polynomial.C (6 * c₁) * Polynomial.X -
      Polynomial.C (2 * d₁)
  let E2_P : Polynomial ℝ :=
    (R2p_P * Qp_P - Polynomial.C 2 * R2_P) * (Polynomial.C 2 * Polynomial.X * Q_P) +
      Polynomial.C (θ 0 + θ 2 + 1) * Qp_P ^ 2 * R2_P -
      Polynomial.C (θ 0 + 1) * Qp_P ^ 3 * Polynomial.X ^ 2 +
      (Polynomial.X + Polynomial.C (θ 0)) * Q_P * Qp_P ^ 3 +
      Polynomial.C (θ 2 * (θ 0 + 1)) * Polynomial.X * Qp_P ^ 3 +
      Polynomial.C (θ 0 * θ 2 * (1 - θ 1)) * Qp_P ^ 3
  exact false_of_forall_case2Poly_eq_zero (forall_eq_zero_of_poly_eval_eq_zero_Ioo
    (P := E2_P) (fun y ↦ by simp [E2_P, R2p_P, R2_P, Q_P, Qp_P, case2Poly])
    hab₁ (hw_cont.mono hsub₁) (not_logDerivX_const_of_notMem_degeneracy hσ hβ hab₁ hX₁ hnd₁)
    hE2_zero)

private def case3L (s b br c y : ℝ) : ℝ :=
  (1 - 2 * br - 2 * br ^ 2) * y + (s - br * c - br * (s + b + 1))

private def case3M0 (s r b br c d y : ℝ) : ℝ :=
  (2 * br * y + c) * ((br - 1) * y ^ 2 + c * y + d) +
    (s + b + 1) * (br * y ^ 2 + c * y + d) - (s + 1) * y ^ 2 + b * (s + 1) * y + s * b * (1 - r)

private def case3M0p (s b br c d y : ℝ) : ℝ :=
  6 * br * (br - 1) * y ^ 2 +
    2 * (2 * br * c + c * (br - 1) + (s + b + 1) * br - (s + 1)) * y +
    (2 * br * d + c ^ 2 + (s + b + 1) * c + b * (s + 1))

private def case3PolyA (s r b br c d y : ℝ) : ℝ :=
  (-case3M0p s b br c d y * case3L s b br c y +
      case3M0 s r b br c d y * (1 - 2 * br - 2 * br ^ 2)) *
    (((br - 1) * y ^ 2 + c * y + d) * case3L s b br c y + br * case3M0 s r b br c d y)

private def case3PolyB (s r b br c d y : ℝ) : ℝ :=
  2 * case3M0 s r b br c d y * (case3L s b br c y) ^ 2 * y

private def case3Poly (s r b br c d y : ℝ) : ℝ :=
  case3PolyA s r b br c d y + case3PolyB s r b br c d y

private lemma fd6_deg6 (f : ℝ → ℝ) (a6 a5 a4 a3 a2 a1 a0 : ℝ)
    (hf : ∀ y : ℝ, f y = a6 * y ^ 6 + a5 * y ^ 5 + a4 * y ^ 4 + a3 * y ^ 3 +
      a2 * y ^ 2 + a1 * y + a0) :
    f 3 - 6 * f 2 + 15 * f 1 - 20 * f 0 + 15 * f (-1) - 6 * f (-2) + f (-3) = 720 * a6 := by
  simp only [hf]; ring

private lemma fd6_case3Poly (s r b br c d : ℝ) :
    case3Poly s r b br c d 3 - 6 * case3Poly s r b br c d 2 + 15 * case3Poly s r b br c d 1 -
      20 * case3Poly s r b br c d 0 + 15 * case3Poly s r b br c d (-1) -
      6 * case3Poly s r b br c d (-2) + case3Poly s r b br c d (-3) =
      -2880 * br * (br - 1) * (5 * br - 2) * (1 - 2 * br - 2 * br ^ 2) := by
  let l1 := 1 - 2 * br - 2 * br ^ 2
  let l0 := s - br * c - br * (s + b + 1)
  let m3 := 2 * br * (br - 1)
  let m2 := 2 * br * c + c * (br - 1) + (s + b + 1) * br - (s + 1)
  let m1 := 2 * br * d + c ^ 2 + (s + b + 1) * c + b * (s + 1)
  let m0 := c * d + (s + b + 1) * d + s * b * (1 - r)
  let p2 := br - 1
  let c3 := -2 * m3 * l1
  let c2 := -m2 * l1 - 3 * m3 * l0
  let c1 := -2 * m2 * l0
  let c0 := m0 * l1 - m1 * l0
  let d3 := p2 * l1 + br * m3
  let d2 := p2 * l0 + c * l1 + br * m2
  let d1 := c * l0 + d * l1 + br * m1
  let d0 := d * l0 + br * m0
  let a6 := c3 * d3 + 2 * m3 * l1 ^ 2
  let a5 := c3 * d2 + c2 * d3 + 2 * (m2 * l1 ^ 2 + 2 * m3 * l1 * l0)
  let a4 := c3 * d1 + c2 * d2 + c1 * d3 + 2 * (m1 * l1 ^ 2 + 2 * m2 * l1 * l0 + m3 * l0 ^ 2)
  let a3 := c3 * d0 + c2 * d1 + c1 * d2 + c0 * d3 +
    2 * (m0 * l1 ^ 2 + 2 * m1 * l1 * l0 + m2 * l0 ^ 2)
  let a2 := c2 * d0 + c1 * d1 + c0 * d2 + 2 * (2 * m0 * l1 * l0 + m1 * l0 ^ 2)
  let a1 := c1 * d0 + c0 * d1 + 2 * m0 * l0 ^ 2
  let a0 := c0 * d0
  have hpoly : ∀ y : ℝ, case3Poly s r b br c d y =
      a6 * y ^ 6 + a5 * y ^ 5 + a4 * y ^ 4 + a3 * y ^ 3 + a2 * y ^ 2 + a1 * y + a0 := fun y ↦ by
    have hL : case3L s b br c y = l1 * y + l0 := rfl
    have hM0 : case3M0 s r b br c d y = m3 * y ^ 3 + m2 * y ^ 2 + m1 * y + m0 := by
      dsimp only [case3M0, m3, m2, m1, m0]; ring
    have hM0p : case3M0p s b br c d y = 3 * m3 * y ^ 2 + 2 * m2 * y + m1 := by
      dsimp only [case3M0p, m3, m2, m1]; ring
    have hF1 : -case3M0p s b br c d y * case3L s b br c y + case3M0 s r b br c d y * l1 =
        c3 * y ^ 3 + c2 * y ^ 2 + c1 * y + c0 := by
      rw [hL, hM0, hM0p]; dsimp only [c3, c2, c1, c0]; ring
    have hF2 : ((br - 1) * y ^ 2 + c * y + d) * case3L s b br c y + br * case3M0 s r b br c d y =
        d3 * y ^ 3 + d2 * y ^ 2 + d1 * y + d0 := by
      rw [hL, hM0]; dsimp only [d3, d2, d1, d0, p2]; ring
    have hB : 2 * case3M0 s r b br c d y * (case3L s b br c y) ^ 2 * y =
        (2 * m3 * l1 ^ 2) * y ^ 6 + 2 * (m2 * l1 ^ 2 + 2 * m3 * l1 * l0) * y ^ 5 +
          2 * (m1 * l1 ^ 2 + 2 * m2 * l1 * l0 + m3 * l0 ^ 2) * y ^ 4 +
          2 * (m0 * l1 ^ 2 + 2 * m1 * l1 * l0 + m2 * l0 ^ 2) * y ^ 3 +
          2 * (2 * m0 * l1 * l0 + m1 * l0 ^ 2) * y ^ 2 + (2 * m0 * l0 ^ 2) * y := by
      rw [hL, hM0]; ring
    rw [case3Poly, case3PolyA, case3PolyB]
    change (-case3M0p s b br c d y * case3L s b br c y + case3M0 s r b br c d y * l1) *
      (((br - 1) * y ^ 2 + c * y + d) * case3L s b br c y + br * case3M0 s r b br c d y) +
      2 * case3M0 s r b br c d y * (case3L s b br c y) ^ 2 * y = _
    rw [hF1, hF2, hB]
    dsimp only [a6, a5, a4, a3, a2, a1, a0]; ring
  rw [fd6_deg6 _ a6 a5 a4 a3 a2 a1 a0 hpoly]
  dsimp only [a6, c3, d3, m3, p2, l1]; ring

private lemma case3_comb_step {L M0 M0p P2 br w x2 Lp_c : ℝ} (hLM : L * x2 + M0 = 0)
    (hd : (Lp_c * x2 + M0p) * (P2 - br * x2) + L * (2 * x2 * w) = 0) :
    (-M0p * L + M0 * Lp_c) * (P2 * L + br * M0) + 2 * M0 * L ^ 2 * w = 0 := by
  have hLx2 : L * x2 = -M0 := by linarith
  have hid : (-M0p * L - (L * x2) * Lp_c) * (P2 * L - br * (L * x2)) - 2 * (L * x2) * L ^ 2 * w =
      -(L ^ 2) * ((Lp_c * x2 + M0p) * (P2 - br * x2) + L * (2 * x2 * w)) := by ring
  rw [hLx2] at hid
  rw [hd, mul_zero] at hid
  linarith [hid]

private lemma false_of_forall_case3Poly_eq_zero {s r b br c d x₁ y₁ : ℝ}
    (hs : 0 < s) (hb : 0 < b) (hbr : br ≠ 0) (hx₁ : x₁ ≠ 0)
    (hL_or : 1 - 2 * br - 2 * br ^ 2 ≠ 0 ∨ s - br * c - br * (s + b + 1) ≠ 0)
    (hbr1_c : br = 1 → c = -b)
    (hL₁ : case3L s b br c y₁ ≠ 0)
    (hLM₁ : case3L s b br c y₁ * x₁ ^ 2 + case3M0 s r b br c d y₁ = 0)
    (hall : ∀ y : ℝ, case3Poly s r b br c d y = 0) : False := by
  by_cases hbr1 : br = 1
  · have hc_eq : c = -b := hbr1_c hbr1
    have h5 : -2160 * b = 0 := by
      have hall' : ∀ y : ℝ, case3Poly s r b 1 (-b) d y = 0 := fun y ↦ by
        simpa [hbr1, hc_eq] using hall y
      dsimp only [case3Poly, case3PolyA, case3PolyB, case3L, case3M0, case3M0p] at hall'
      linear_combination hall' 3 - 5 * hall' 2 + 10 * hall' 1 - 10 * hall' 0 + 5 * hall' (-1) -
        hall' (-2)
    linarith
  · by_cases hbr25 : 5 * br - 2 = 0
    · have hbr_val : br = 2 / 5 := by linarith
      have hc_val : c = (-22 * b + 33 * s - 11) / 15 := by
        have hall' : ∀ y : ℝ, case3Poly s r b (2 / 5) c d y = 0 := fun y ↦ by
          simpa [hbr_val] using hall y
        have h5 : 1080 * (-22 * b - 15 * c + 33 * s - 11) / 3125 = 0 := by
          dsimp only [case3Poly, case3PolyA, case3PolyB, case3L, case3M0, case3M0p] at hall'
          linear_combination hall' 3 - 5 * hall' 2 + 10 * hall' 1 - 10 * hall' 0 +
            5 * hall' (-1) - hall' (-2)
        linarith
      have hprod : (-b + 2 * s) * (b + 3 * s - 1) = 0 := by
        have hall' : ∀ y : ℝ, case3Poly s r b (2 / 5) ((-22 * b + 33 * s - 11) / 15) d y = 0 :=
          fun y ↦ by simpa [hbr_val, hc_val] using hall y
        have h4 : -864 * (-b + 2 * s) * (b + 3 * s - 1) / 3125 = 0 := by
          dsimp only [case3Poly, case3PolyA, case3PolyB, case3L, case3M0, case3M0p] at hall'
          linear_combination hall' 2 - 4 * hall' 1 + 6 * hall' 0 - 4 * hall' (-1) + hall' (-2)
        linarith
      rcases mul_eq_zero.mp hprod with hb_2s | hb_13s
      · have hb_eq : b = 2 * s := by linarith
        have hall' : ∀ y : ℝ,
            case3Poly s r (2 * s) (2 / 5) ((-22 * (2 * s) + 33 * s - 11) / 15) d y = 0 :=
          fun y ↦ by simpa [hbr_val, hc_val, hb_eq] using hall y
        have hc3 : 2 * (-225 * d * s - 90 * d + 81 * r * s ^ 2 - 22 * s ^ 3 - 141 * s ^ 2 -
            54 * s - 16) / (9 * 3125) = 0 := by
          dsimp only [case3Poly, case3PolyA, case3PolyB, case3L, case3M0, case3M0p] at hall'
          linear_combination (hall' 2 - hall' (-2) - 2 * (hall' 1 - hall' (-1))) / 12
        have hc2 : -2 * (-4140 * d * s ^ 2 + 11025 * d * s + 990 * d + 1296 * r * s ^ 3 -
            7209 * r * s ^ 2 - 448 * s ^ 4 - 1834 * s ^ 3 + 7653 * s ^ 2 + 710 * s + 176) /
            (81 * 3125) = 0 := by
          dsimp only [case3Poly, case3PolyA, case3PolyB, case3L, case3M0, case3M0p] at hall'
          linear_combination (hall' 1 + hall' (-1) - 2 * hall' 0) / 2
        have hd_sol : d = (-8 * s ^ 2 - 16 * s - 8) / 45 := by
          have he_r : -8 * (s + 1) * (s + 13) * (45 * d + 8 * s ^ 2 + 16 * s + 8) /
              (3 * 3125) = 0 := by linear_combination (89 - 16 * s) * hc3 - 9 * hc2
          have hfac : 45 * d + 8 * s ^ 2 + 16 * s + 8 = 0 :=
            ((mul_eq_zero.mp (by linarith :
              ((s + 1) * (s + 13)) * (45 * d + 8 * s ^ 2 + 16 * s + 8) = 0)).resolve_left
              (by positivity))
          linarith
        have hrs_sol : r * s = (-2 * s ^ 2 + 5 * s - 2) / 9 := by
          have he_d : 80 * s * (s + 1) * (s + 13) * (9 * (r * s) + 2 * s ^ 2 - 5 * s + 2) /
              (3 * 3125) = 0 := by
            linear_combination (920 * s ^ 2 / 9 - 2450 * s / 9 - 220 / 9) * hc3 +
              (50 * s + 20) * hc2
          have hfac : 9 * (r * s) + 2 * s ^ 2 - 5 * s + 2 = 0 :=
            ((mul_eq_zero.mp (by linarith :
              (s * (s + 1) * (s + 13)) * (9 * (r * s) + 2 * s ^ 2 - 5 * s + 2) = 0)).resolve_left
              (by positivity))
          linarith
        have hM0_id : case3M0 s r b br c d y₁ =
            4 * (s + 3 * y₁ + 1) ^ 2 * case3L s b br c y₁ / 9 := by
          have hrs : s * (2 * s) * (1 - r) = 2 * s ^ 2 - 2 * s * (r * s) := by ring
          dsimp only [case3M0, case3L]
          rw [hbr_val, hc_val, hb_eq, hd_sol, hrs, hrs_sol]; ring
        rw [hM0_id] at hLM₁
        have hsum_zero : x₁ ^ 2 + 4 * (s + 3 * y₁ + 1) ^ 2 / 9 = 0 :=
          (mul_eq_zero.mp (show case3L s b br c y₁ * (x₁ ^ 2 + 4 * (s + 3 * y₁ + 1) ^ 2 / 9) = 0
            by linarith)).resolve_left hL₁
        nlinarith [sq_pos_of_ne_zero hx₁, sq_nonneg (s + 3 * y₁ + 1)]
      · have hb_eq : b = 1 - 3 * s := by linarith
        have hb_pos : 0 < 1 - 3 * s := hb_eq ▸ hb
        have hs1_ne : 3 * s - 1 ≠ 0 := by linarith
        have hs5_ne : 3 * s - 5 ≠ 0 := by linarith
        have hall' : ∀ y : ℝ,
            case3Poly s r (1 - 3 * s) (2 / 5)
              ((-22 * (1 - 3 * s) + 33 * s - 11) / 15) d y = 0 :=
          fun y ↦ by simpa [hbr_val, hc_val, hb_eq] using hall y
        have hc3 : -3 * (3 * s - 1) * (-25 * d + 3 * (r * s) - 396 * s ^ 2 + 249 * s - 40) /
            3125 = 0 := by
          dsimp only [case3Poly, case3PolyA, case3PolyB, case3L, case3M0, case3M0p] at hall'
          linear_combination (hall' 2 - hall' (-2) - 2 * (hall' 1 - hall' (-1))) / 12
        have hc2 : -(3 * s - 1) * (-1560 * d * s + 125 * d + 144 * r * s ^ 2 + 57 * r * s -
            24192 * s ^ 3 + 16524 * s ^ 2 - 3525 * s + 200) / 3125 = 0 := by
          dsimp only [case3Poly, case3PolyA, case3PolyB, case3L, case3M0, case3M0p] at hall'
          linear_combination (hall' 1 + hall' (-1) - 2 * hall' 0) / 2
        have hd_sol : d = (-72 * s ^ 2 + 48 * s - 8) / 5 := by
          have he_r : 72 * (3 * s - 5) * (3 * s - 1) * (5 * d + 72 * s ^ 2 - 48 * s + 8) /
              3125 = 0 := by linear_combination (-48 * s - 19) * hc3 + 3 * hc2
          have hfac : 5 * d + 72 * s ^ 2 - 48 * s + 8 = 0 :=
            ((mul_eq_zero.mp (by linarith :
              ((3 * s - 5) * (3 * s - 1)) * (5 * d + 72 * s ^ 2 - 48 * s + 8) = 0)).resolve_left
              (mul_ne_zero hs5_ne hs1_ne))
          linarith
        have hr_sol : r = 12 * s - 3 := by
          have he_d : -216 * s * (3 * s - 5) * (3 * s - 1) * (r - 12 * s + 3) / 3125 = 0 := by
            linear_combination (312 * s - 25) * hc3 - 15 * hc2
          have hfac : r - 12 * s + 3 = 0 :=
            ((mul_eq_zero.mp (by linarith :
              (s * (3 * s - 5) * (3 * s - 1)) * (r - 12 * s + 3) = 0)).resolve_left
              (mul_ne_zero (mul_ne_zero hs.ne' hs5_ne) hs1_ne))
          linarith
        have hM0_id : case3M0 s r b br c d y₁ =
            4 * (3 * s - y₁ - 1) ^ 2 * case3L s b br c y₁ := by
          dsimp only [case3M0, case3L]
          rw [hbr_val, hc_val, hb_eq, hd_sol, hr_sol]; ring
        rw [hM0_id] at hLM₁
        have hsum_zero : x₁ ^ 2 + 4 * (3 * s - y₁ - 1) ^ 2 = 0 :=
          (mul_eq_zero.mp (show case3L s b br c y₁ * (x₁ ^ 2 + 4 * (3 * s - y₁ - 1) ^ 2) = 0
            by linarith)).resolve_left hL₁
        nlinarith [sq_pos_of_ne_zero hx₁, sq_nonneg (3 * s - y₁ - 1)]
    · by_cases hLp : 1 - 2 * br - 2 * br ^ 2 = 0
      · have hL0_ne : s - br * c - br * (s + b + 1) ≠ 0 := hL_or.resolve_left (not_not.mpr hLp)
        let L0 := s - br * c - br * (s + b + 1)
        have hall' : ∀ y : ℝ, (-case3M0p s b br c d y * L0) *
            (((br - 1) * y ^ 2 + c * y + d) * L0 + br * case3M0 s r b br c d y) +
            2 * case3M0 s r b br c d y * L0 ^ 2 * y = 0 := fun y ↦ by
          have hy := hall y
          dsimp only [case3Poly, case3PolyA, case3PolyB, case3L, L0] at hy ⊢
          rw [hLp] at hy; linarith [hy]
        have h5 : -1440 * L0 * br ^ 3 * (br - 1) ^ 2 = 0 := by
          dsimp only [case3M0p, case3M0] at hall'
          linear_combination hall' 3 - 5 * hall' 2 + 10 * hall' 1 - 10 * hall' 0 +
            5 * hall' (-1) - hall' (-2)
        exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hL0_ne)
          (pow_ne_zero 3 hbr)) (pow_ne_zero 2 (sub_ne_zero.mpr hbr1))) h5
      · have h6 : -2880 * br * (br - 1) * (5 * br - 2) * (1 - 2 * br - 2 * br ^ 2) = 0 := by
          rw [← fd6_case3Poly s r b br c d, hall 3, hall 2, hall 1, hall 0, hall (-1),
            hall (-2), hall (-3)]
          ring
        exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hbr)
          (sub_ne_zero.mpr hbr1)) hbr25) hLp) h6

private lemma false_of_inputOutput_case_A_ne_zero {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2)
    {a b_t : ℝ} (hab : a < b_t) {X : ℝ → ℝ³}
    (hX : ∀ t ∈ Ioo a b_t, HasDerivAt X (lorenzField θ (X t)) t)
    (hnd : ∀ t ∈ Ioo a b_t, X t ∉ lorenzDegeneracySet)
    {kA kB kC kD ε : ℝ} (hkA : kA ≠ 0) (hkB : kB ≠ 0)
    (hkC : kC = (kA - kB) * (θ 0 + 1) + θ 2 * kB - ε * kB * (kA - kB))
    (heq : ∀ t ∈ Ioo a b_t, kA * X t 0 * deriv^[2] (fun s ↦ X s 0) t -
      kB * (deriv (fun s ↦ X s 0) t) ^ 2 + kB * (X t 0) ^ 4 +
      kC * X t 0 * deriv (fun s ↦ X s 0) t + kD * (X t 0) ^ 2 = 0) : False := by
  let x := fun s ↦ X s 0
  let w := fun s ↦ deriv x s / x s
  let f₂ := fun s ↦ deriv^[2] x s / x s
  obtain ⟨hw_cont, hdx2, hdw, hdf₂⟩ :=
    hasDerivAt_logDeriv_and_secondRatio hX hnd rfl rfl rfl (x := x) (w := w) (f₂ := f₂)
  let s : ℝ := θ 0; let r : ℝ := θ 1; let b : ℝ := θ 2
  let br : ℝ := kB / kA; let c : ℝ := -kC / kA; let d : ℝ := -kD / kA
  have hbr_ne : br ≠ 0 := div_ne_zero hkB hkA
  have hf₂_rel : ∀ t ∈ Ioo a b_t, f₂ t = br * (w t) ^ 2 + c * w t + d - br * (x t) ^ 2 :=
    fun t ht ↦ by
      have hx_ne : x t ≠ 0 := (notMem_lorenzDegeneracySet_iff.mp (hnd t ht)).2.1
      have h : kA * x t * deriv^[2] x t - kB * (deriv x t) ^ 2 + kB * (x t) ^ 4 +
          kC * x t * deriv x t + kD * (x t) ^ 2 = 0 := heq t ht
      have hdw_eq : deriv x t = w t * x t := by dsimp [w]; field_simp [hx_ne]
      have hdf₂_eq : deriv^[2] x t = f₂ t * x t := by dsimp [f₂]; field_simp [hx_ne]
      rw [hdw_eq, hdf₂_eq] at h
      have hfac : kA * (x t) ^ 2 *
          (f₂ t - (br * (w t) ^ 2 + c * w t + d - br * (x t) ^ 2)) = 0 := by
        dsimp only [br, c, d]; field_simp [hkA]; linarith [h]
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hkA (pow_ne_zero 2 hx_ne)))
  have hdM0_y : ∀ y : ℝ, HasDerivAt (case3M0 s r b br c d) (case3M0p s b br c d y) y := fun y ↦ by
    have hpoly : case3M0 s r b br c d = fun z ↦ 2 * br * (br - 1) * z ^ 3 +
        (2 * br * c + c * (br - 1) + (s + b + 1) * br - (s + 1)) * z ^ 2 +
        (2 * br * d + c ^ 2 + (s + b + 1) * c + b * (s + 1)) * z +
        (c * d + (s + b + 1) * d + s * b * (1 - r)) := funext fun z ↦ by dsimp [case3M0]; ring
    rw [hpoly]
    exact ((((((hasDerivAt_id y).pow 3).const_mul (2 * br * (br - 1))).add
      (((hasDerivAt_id y).pow 2).const_mul
        (2 * br * c + c * (br - 1) + (s + b + 1) * br - (s + 1)))).add
      ((hasDerivAt_id y).const_mul
        (2 * br * d + c ^ 2 + (s + b + 1) * c + b * (s + 1)))).add_const _).congr_deriv
        (by dsimp [case3M0p]; ring)
  have hLM_eq : ∀ t ∈ Ioo a b_t,
      case3L s b br c (w t) * (x t) ^ 2 + case3M0 s r b br c d (w t) = 0 := fun t ht ↦ by
    have hd_rhs : HasDerivAt (fun u ↦ br * (w u) ^ 2 + c * w u + d - br * (x u) ^ 2)
        ((2 * br * w t + c) * (f₂ t - (w t) ^ 2) - br * (2 * (x t) ^ 2 * w t)) t :=
      ((((((hdw t ht).pow 2).const_mul br).add ((hdw t ht).const_mul c)).add_const d).sub
        ((hdx2 t ht).const_mul br)).congr_deriv (by ring)
    have hdf₂_eq := (hd_rhs.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu ↦
        hf₂_rel u hu)).unique (hdf₂ t ht)
    rw [hf₂_rel t ht] at hdf₂_eq
    dsimp only [case3L, case3M0, s, r, b] at hdf₂_eq ⊢
    linarith [hdf₂_eq]
  let M0_P : Polynomial ℝ :=
    (Polynomial.C (2 * br) * Polynomial.X + Polynomial.C c) *
        (Polynomial.C (br - 1) * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X +
          Polynomial.C d) +
      Polynomial.C (s + b + 1) *
        (Polynomial.C br * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C d) -
      Polynomial.C (s + 1) * Polynomial.X ^ 2 + Polynomial.C (b * (s + 1)) * Polynomial.X +
      Polynomial.C (s * b * (1 - r))
  by_cases hL_both : 1 - 2 * br - 2 * br ^ 2 = 0 ∧ s - br * c - br * (s + b + 1) = 0
  · obtain ⟨hLp0, hL00⟩ := hL_both
    have hbr_ne1 : br ≠ 1 := fun h1 ↦ by
      have hbad : 1 - 2 * (1 : ℝ) - 2 * (1 : ℝ) ^ 2 = 0 := by rw [← hLp0, h1]
      norm_num at hbad
    have hM0_zero : ∀ t ∈ Ioo a b_t, case3M0 s r b br c d (w t) = 0 := fun t ht ↦ by
      have h := hLM_eq t ht; dsimp only [case3L] at h; rw [hLp0, hL00] at h; linarith
    have hall : ∀ y : ℝ, case3M0 s r b br c d y = 0 := forall_eq_zero_of_poly_eval_eq_zero_Ioo
      (P := M0_P) (fun y ↦ by simp [M0_P, case3M0]) hab hw_cont
      (not_logDerivX_const_of_notMem_degeneracy hσ hβ hab hX hnd) hM0_zero
    have h3 : 12 * br * (br - 1) = 0 := by
      dsimp only [case3M0] at hall
      linear_combination hall 2 - 3 * hall 1 + 3 * hall 0 - hall (-1)
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hbr_ne) (sub_ne_zero.mpr hbr_ne1)) h3
  · have hL_or : 1 - 2 * br - 2 * br ^ 2 ≠ 0 ∨ s - br * c - br * (s + b + 1) ≠ 0 := by tauto
    obtain ⟨a₁, b₁, hab₁, hsub₁, hL_nz⟩ := exists_sub_Ioo_linear_ne_zero hL_or hab hw_cont
      (not_logDerivX_const_of_notMem_degeneracy hσ hβ hab hX hnd)
    have hX₁ : ∀ t ∈ Ioo a₁ b₁, HasDerivAt X (lorenzField θ (X t)) t := fun t ht ↦ hX t (hsub₁ ht)
    have hnd₁ : ∀ t ∈ Ioo a₁ b₁, X t ∉ lorenzDegeneracySet := fun t ht ↦ hnd t (hsub₁ ht)
    have hE_zero : ∀ t ∈ Ioo a₁ b₁, case3Poly s r b br c d (w t) = 0 := fun t ht ↦ by
      let Lp_c := 1 - 2 * br - 2 * br ^ 2
      have hdL : HasDerivAt (fun u ↦ case3L s b br c (w u)) (Lp_c * (f₂ t - (w t) ^ 2)) t :=
        (((hdw t (hsub₁ ht)).const_mul Lp_c).add_const _).congr_deriv (by ring)
      have hdM0 : HasDerivAt (fun u ↦ case3M0 s r b br c d (w u))
          (case3M0p s b br c d (w t) * (f₂ t - (w t) ^ 2)) t :=
        (hdM0_y (w t)).comp t (hdw t (hsub₁ ht))
      have hd_comb := ((hdL.mul (hdx2 t (hsub₁ ht))).add hdM0).unique
        (hasDerivAt_zero_of_eq_const_Ioo' (c := 0) hLM_eq (hsub₁ ht))
      have hLM_t := hLM_eq t (hsub₁ ht)
      rw [hf₂_rel t (hsub₁ ht)] at hd_comb
      have hd_clean : (Lp_c * (x t) ^ 2 + case3M0p s b br c d (w t)) *
          (((br - 1) * (w t) ^ 2 + c * w t + d) - br * (x t) ^ 2) +
          case3L s b br c (w t) * (2 * (x t) ^ 2 * w t) = 0 := by
        linear_combination hd_comb
      exact case3_comb_step hLM_t hd_clean
    let L_P : Polynomial ℝ :=
      Polynomial.C (1 - 2 * br - 2 * br ^ 2) * Polynomial.X +
        Polynomial.C (s - br * c - br * (s + b + 1))
    let M0p_P : Polynomial ℝ :=
      Polynomial.C (6 * br * (br - 1)) * Polynomial.X ^ 2 +
        Polynomial.C (2 * (2 * br * c + c * (br - 1) + (s + b + 1) * br - (s + 1))) *
          Polynomial.X +
        Polynomial.C (2 * br * d + c ^ 2 + (s + b + 1) * c + b * (s + 1))
    let E_P : Polynomial ℝ :=
      (-M0p_P * L_P + M0_P * Polynomial.C (1 - 2 * br - 2 * br ^ 2)) *
          ((Polynomial.C (br - 1) * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X +
              Polynomial.C d) * L_P + Polynomial.C br * M0_P) +
        Polynomial.C 2 * M0_P * L_P ^ 2 * Polynomial.X
    have hE_eval : ∀ y : ℝ, E_P.eval y = case3Poly s r b br c d y := fun y ↦ by
      have hL_ev : L_P.eval y = case3L s b br c y := by simp [L_P, case3L]
      have hM0_ev : M0_P.eval y = case3M0 s r b br c d y := by simp [M0_P, case3M0]
      have hM0p_ev : M0p_P.eval y = case3M0p s b br c d y := by simp [M0p_P, case3M0p]
      simp only [E_P, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
        hL_ev, hM0_ev, hM0p_ev, case3Poly, case3PolyA, case3PolyB]
    have hall : ∀ y : ℝ, case3Poly s r b br c d y = 0 :=
      forall_eq_zero_of_poly_eval_eq_zero_Ioo hE_eval hab₁ (hw_cont.mono hsub₁)
        (not_logDerivX_const_of_notMem_degeneracy hσ hβ hab₁ hX₁ hnd₁) hE_zero
    let t₁ : ℝ := (a₁ + b₁) / 2
    have ht₁ : t₁ ∈ Ioo a₁ b₁ := ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
    exact false_of_forall_case3Poly_eq_zero hσ hβ hbr_ne
      ((notMem_lorenzDegeneracySet_iff.mp (hnd₁ t₁ ht₁)).2.1) hL_or
      (fun hbr1 ↦ by
        have hBA : kB = kA := (div_eq_one_iff_eq hkA).mp hbr1
        dsimp only [c, b]; rw [hkC, hBA]; field_simp [hkA]; ring)
      (hL_nz t₁ ht₁) (hLM_eq t₁ (hsub₁ ht₁)) hall

/-- Unified differential-algebraic independence lemma for the Lorenz-63 `x`-observation equation
away from `lorenzDegeneracySet`. -/
theorem eq_zero_of_lorenz_inputOutput_comb {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2)
    {a b_t : ℝ} (hab : a < b_t) {X : ℝ → ℝ³}
    (hX : ∀ t ∈ Ioo a b_t, HasDerivAt X (lorenzField θ (X t)) t)
    (hnd : ∀ t ∈ Ioo a b_t, X t ∉ lorenzDegeneracySet)
    {kA kB kC kD ε : ℝ} (hkC : kC = (kA - kB) * (θ 0 + 1) + θ 2 * kB - ε * kB * (kA - kB))
    (heq : ∀ t ∈ Ioo a b_t, kA * X t 0 * deriv^[2] (fun s ↦ X s 0) t -
      kB * (deriv (fun s ↦ X s 0) t) ^ 2 + kB * (X t 0) ^ 4 +
      kC * X t 0 * deriv (fun s ↦ X s 0) t + kD * (X t 0) ^ 2 = 0) :
    kA = 0 ∧ kB = 0 ∧ kC = 0 ∧ kD = 0 := by
  by_cases hkB : kB = 0
  · subst hkB
    have hkC_eq : kC = kA * (θ 0 + 1) := by linarith [hkC]
    have hlin : ∀ t ∈ Ioo a b_t, kA * θ 0 * (θ 1 - 1 - X t 2) + kD = 0 := fun t ht ↦ by
      have hx_ne : X t 0 ≠ 0 := (notMem_lorenzDegeneracySet_iff.mp (hnd t ht)).2.1
      have h := heq t ht
      rw [hkC_eq, deriv_lorenzCoordZero_eq hX ht,
        deriv_iterate_two_lorenzCoordZero_eq isOpen_Ioo hX ht] at h
      have hfac : (X t 0) ^ 2 * (kA * θ 0 * (θ 1 - 1 - X t 2) + kD) = 0 := by linarith [h]
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hx_ne)
    have hkA : kA = 0 := by
      by_contra hkA_ne
      have hAs_ne : kA * θ 0 ≠ 0 := mul_ne_zero hkA_ne hσ.ne'
      refine not_z_const_of_notMem_degeneracy hσ hβ hab hX hnd ⟨θ 1 - 1 + kD / (kA * θ 0), ?_⟩
      intro t ht
      have ht_eq := hlin t ht
      field_simp [hAs_ne]; linarith
    subst hkA
    have hkC0 : kC = 0 := by linarith [hkC_eq]
    let t₀ : ℝ := (a + b_t) / 2
    have ht₀ : t₀ ∈ Ioo a b_t := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    have hkD0 : kD = 0 := by simpa using hlin t₀ ht₀
    exact ⟨rfl, rfl, hkC0, hkD0⟩
  · by_cases hkA : kA = 0
    · subst hkA
      exact (false_of_inputOutput_case_A_zero hσ hβ hab hX hnd hkB
        (fun t ht ↦ by simpa using heq t ht)).elim
    · exact (false_of_inputOutput_case_A_ne_zero hσ hβ hab hX hnd hkA hkB hkC heq).elim

end Papers.arxiv_2606_29291

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borga, Victor Dubach, "The longest
   increasing subsequences of Luce permutations and permutons", arXiv:2610.30382,
   https://arxiv.org/abs/2610.30382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30382.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Concrete Growth-Rate Examples and Smooth Convex-Log Level-Measure Bounds

Formalization of Examples 2.9–2.10 and Lemma 2.11 of Borga and Dubach, *The longest increasing
subsequences of Luce permutations and permutons* (`arXiv:2610.30382`).
-/

public section

namespace Papers.arxiv_2610_30382

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

private lemma volume_real_eq_of_Ioo_subset_Icc {S : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (h1 : Ioo a b ⊆ S) (h2 : S ⊆ Icc a b) : volume.real S = b - a := by
  have hne : volume (Icc a b) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  exact le_antisymm ((measureReal_mono h2 hne).trans_eq
      (by rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab)]))
    ((by rw [Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab)] :
      b - a = volume.real (Ioo a b)).trans_le
      (measureReal_mono h1 (ne_top_of_le_ne_top hne (measure_mono h2))))

private lemma summable_psiTerm {p : ℕ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : Summable p) (n : ℕ) :
    Summable (fun k : ℕ ↦ min ((n : ℝ) * p k) (Real.sqrt ((n : ℝ) * p k))) :=
  Summable.of_nonneg_of_le (fun k ↦ le_min (mul_nonneg (Nat.cast_nonneg n) (hp_nn k))
    (Real.sqrt_nonneg _)) (fun _ ↦ min_le_left _ _) (hp_sum.mul_left (n : ℝ))


/-! ### Section 4: Example 2.9 (Sukhatme, Polynomial Sukhatme, and Expoly-Sukhatme) -/

/-- Polynomial Sukhatme profile $f(x) = (1 - x)^\alpha$ for $\alpha > 0$. -/
noncomputable def polySukhatmeFn (α : ℝ) (x : ℝ) : ℝ := (1 - x) ^ α

/-- Expoly-Sukhatme profile $f(x) = \exp(1 - (1 - x)^{-\alpha})$ for $\alpha > 0$. -/
noncomputable def expolySukhatmeFn (α : ℝ) (x : ℝ) : ℝ := Real.exp (1 - (1 - x) ^ (-α))

private lemma levelMeasure_eq_sub_of_bounds {f : ℝ → ℝ} {k : ℕ} {a b : ℝ} (ha0 : 0 ≤ a)
    (hab : a ≤ b) (hb1 : b < 1)
    (h1 : ∀ x ∈ Ioo a b, (k : ℝ) ≤ -Real.log (f x) ∧ -Real.log (f x) < (k : ℝ) + 1)
    (h2 : ∀ x ∈ Ioo (0 : ℝ) 1,
      (k : ℝ) ≤ -Real.log (f x) → -Real.log (f x) < (k : ℝ) + 1 → x ∈ Icc a b) :
    levelMeasure f k = b - a :=
  (levelMeasure_def f k).trans <| volume_real_eq_of_Ioo_subset_Icc hab
    (fun x hx ↦ mem_levelSet_iff.mpr ⟨⟨lt_of_le_of_lt ha0 hx.1, lt_trans hx.2 hb1⟩, h1 x hx⟩)
    (fun x hx ↦ let hx' := mem_levelSet_iff.mp hx; h2 x hx'.1 hx'.2.1 hx'.2.2)

/-- Example 2.9 (first bullet): for $f(x) = (1 - x)^\alpha$ ($\alpha > 0$), $-\log f$ is convex
on $[0, 1)$. -/
theorem polySukhatme_convex_neg_log {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ (Ico (0 : ℝ) 1) (fun x ↦ -Real.log (polySukhatmeFn α x)) := by
  refine ⟨convex_Ico 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hxy1 : 0 < 1 - (a * x + b * y) := by rcases eq_or_lt_of_le ha with rfl | _ <;> nlinarith
  simp only [polySukhatmeFn, smul_eq_mul, Real.log_rpow hx1, Real.log_rpow hy1, Real.log_rpow hxy1]
  have hcv := strictConcaveOn_log_Ioi.concaveOn.2 hx1 hy1 ha hb hab
  simp only [smul_eq_mul] at hcv
  rw [show a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) by nlinarith] at hcv; nlinarith

/-- Example 2.9 (first bullet): for $f(x) = (1 - x)^\alpha$ ($\alpha > 0$), the level measures
are $p_k = e^{-k/\alpha}(1 - e^{-1/\alpha})$. -/
theorem polySukhatme_levelMeasure {α : ℝ} (hα : 0 < α) (k : ℕ) :
    levelMeasure (polySukhatmeFn α) k = Real.exp (-(k : ℝ) / α) * (1 - Real.exp (-1 / α)) := by
  let a : ℝ := 1 - Real.exp (-(k : ℝ) / α); let b : ℝ := 1 - Real.exp (-((k : ℝ) + 1) / α)
  have hmeas : levelMeasure (polySukhatmeFn α) k = b - a := levelMeasure_eq_sub_of_bounds
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) hα.le)))
    (sub_le_sub_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hα.le)) 1)
    (sub_lt_self 1 (Real.exp_pos _))
    (fun x hx ↦ by
      have hx1 : 0 < 1 - x := by linarith [hx.2, Real.exp_pos (-((k : ℝ) + 1) / α)]
      simp only [polySukhatmeFn, Real.log_rpow hx1]
      have h1 : Real.log (1 - x) ≤ -(k : ℝ) / α :=
        (Real.log_le_log hx1 (by linarith [hx.1])).trans_eq (Real.log_exp _)
      have h2 : -((k : ℝ) + 1) / α < Real.log (1 - x) :=
        (Real.log_exp _).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) (by linarith [hx.2]))
      rw [le_div_iff₀ hα] at h1; rw [div_lt_iff₀ hα] at h2; exact ⟨by linarith, by linarith⟩)
    (fun x hx hlo hhi ↦ by
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      simp only [polySukhatmeFn, Real.log_rpow hx1] at hlo hhi
      have h1 : 1 - x ≤ Real.exp (-(k : ℝ) / α) :=
        (Real.exp_log hx1).symm.trans_le
          (Real.exp_le_exp.mpr ((le_div_iff₀ hα).mpr (by linarith)))
      have h2 : Real.exp (-((k : ℝ) + 1) / α) ≤ 1 - x :=
        (Real.exp_le_exp.mpr ((div_le_iff₀ hα).mpr (by linarith))).trans_eq (Real.exp_log hx1)
      exact ⟨by linarith, by linarith⟩)
  rw [hmeas]; dsimp only [a, b]
  rw [show Real.exp (-((k : ℝ) + 1) / α) = Real.exp (-(k : ℝ) / α) * Real.exp (-1 / α) by
    rw [← Real.exp_add]; congr 1; ring]; ring

/-- Example 2.9 (first bullet): $\sum_{k \ge 0} \sqrt{p_k} < \infty$ for $f(x) = (1 - x)^\alpha$. -/
theorem polySukhatme_summable_sqrt {α : ℝ} (hα : 0 < α) :
    Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure (polySukhatmeFn α) k)) := by
  refine ((summable_geometric_of_lt_one (r := Real.exp (-1 / (2 * α))) (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity)))).mul_right
    (Real.sqrt (1 - Real.exp (-1 / α)))).congr fun k ↦ ?_
  rw [polySukhatme_levelMeasure hα k, Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 1; rw [← Real.exp_half]; congr 1; ring

/-- Example 2.9 (second bullet): for $f(x) = \exp(1 - (1 - x)^{-\alpha})$ ($\alpha > 0$),
$-\log f$ is convex on $[0, 1)$. -/
theorem expolySukhatme_convex_neg_log {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ (Ico (0 : ℝ) 1) (fun x ↦ -Real.log (expolySukhatmeFn α x)) := by
  have hd1 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ ↦ t ^ (-α)) ((-α) * y ^ (-α - 1)) y :=
    fun _ hy ↦ Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  have hd2 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (deriv fun t : ℝ ↦ t ^ (-α))
      ((-α) * ((-α - 1) * y ^ (-α - 1 - 1))) y := fun y hy ↦
    ((Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul (-α)).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi 0, isOpen_Ioi.mem_nhds hy, fun t ht ↦ (hd1 t ht).deriv⟩)
  have hg_conv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun y : ℝ ↦ y ^ (-α)) :=
    convexOn_of_deriv2_nonneg' (convex_Ioi 0)
      (fun y hy ↦ (hd1 y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hd2 y hy).differentiableAt.differentiableWithinAt) fun y hy ↦ by
        change 0 ≤ deriv (deriv fun t : ℝ ↦ t ^ (-α)) y
        rw [(hd2 y hy).deriv, ← mul_assoc]
        exact mul_nonneg (by nlinarith) (Real.rpow_nonneg hy.le _)
  refine ⟨convex_Ico 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [expolySukhatmeFn, Real.log_exp, smul_eq_mul]
  have hcv := hg_conv.2 (show 0 < 1 - x by linarith [hx.2]) (show 0 < 1 - y by linarith [hy.2])
    ha hb hab
  simp only [smul_eq_mul] at hcv
  rw [show a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) by nlinarith] at hcv; linarith

/-- Example 2.9 (second bullet): for $f(x) = \exp(1 - (1 - x)^{-\alpha})$ ($\alpha > 0$),
$p_k = (k + 1)^{-1/\alpha} - (k + 2)^{-1/\alpha}$. -/
theorem expolySukhatme_levelMeasure {α : ℝ} (hα : 0 < α) (k : ℕ) :
    levelMeasure (expolySukhatmeFn α) k =
      ((k : ℝ) + 1) ^ (-1 / α) - ((k : ℝ) + 2) ^ (-1 / α) := by
  let a : ℝ := 1 - ((k : ℝ) + 1) ^ (-1 / α); let b : ℝ := 1 - ((k : ℝ) + 2) ^ (-1 / α)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hneg : -1 / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le
  have hinv : ∀ u : ℝ, 0 < u → (u ^ (-1 / α)) ^ (-α) = u := fun u hu ↦ by
    rw [← Real.rpow_mul hu.le, show (-1 / α) * (-α) = 1 by field_simp, Real.rpow_one]
  have hmeas : levelMeasure (expolySukhatmeFn α) k = b - a := levelMeasure_eq_sub_of_bounds
    (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hneg))
    (sub_le_sub_left (Real.rpow_le_rpow_of_nonpos hk1 (by linarith) hneg) 1)
    (sub_lt_self 1 (Real.rpow_pos_of_pos hk2 _))
    (fun x hx ↦ by
      have hx1 : 0 < 1 - x := by linarith [hx.2, Real.rpow_pos_of_pos hk2 (-1 / α)]
      simp only [expolySukhatmeFn, Real.log_exp]
      have h1 : (k : ℝ) + 1 ≤ (1 - x) ^ (-α) := by
        have := Real.rpow_le_rpow_of_nonpos hx1
          (by linarith [hx.1] : 1 - x ≤ ((k : ℝ) + 1) ^ (-1 / α)) (by linarith : -α ≤ 0)
        rwa [hinv _ hk1] at this
      have h2 : (1 - x) ^ (-α) < (k : ℝ) + 2 := by
        have := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hk2 (-1 / α))
          (by linarith [hx.2] : ((k : ℝ) + 2) ^ (-1 / α) < 1 - x) (by linarith : -α < 0)
        rwa [hinv _ hk2] at this
      exact ⟨by linarith, by linarith⟩)
    (fun x hx hlo hhi ↦ by
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      simp only [expolySukhatmeFn, Real.log_exp] at hlo hhi
      have hmul : ((1 - x) ^ (-α)) ^ (-1 / α) = 1 - x := by
        rw [← Real.rpow_mul hx1.le, show (-α) * (-1 / α) = 1 by field_simp, Real.rpow_one]
      have h1 : 1 - x ≤ ((k : ℝ) + 1) ^ (-1 / α) := by
        have := Real.rpow_le_rpow_of_nonpos hk1
          (by linarith : (k : ℝ) + 1 ≤ (1 - x) ^ (-α)) hneg
        rwa [hmul] at this
      have h2 : ((k : ℝ) + 2) ^ (-1 / α) ≤ 1 - x := by
        have := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx1 (-α))
          (by linarith : (1 - x) ^ (-α) ≤ (k : ℝ) + 2) hneg
        rwa [hmul] at this
      exact ⟨by linarith, by linarith⟩)
  rw [hmeas]; dsimp only [a, b]; ring

/-- Example 2.9 (second bullet): $p_k \asymp k^{-(\alpha + 1)/\alpha}$ for $k \ge 1$. -/
theorem expolySukhatme_levelMeasure_asymp {α : ℝ} (hα : 0 < α) :
    AsympEq (fun k : {k : ℕ // 1 ≤ k} ↦ levelMeasure (expolySukhatmeFn α) k.1)
      (fun k ↦ (k.1 : ℝ) ^ (-(α + 1) / α)) := by
  rw [asympEq_def]
  let c₁ : ℝ := (1 / α) * (3 : ℝ) ^ (-(α + 1) / α); let c₂ : ℝ := 1 / α
  have hc1 : 0 < c₁ := by positivity
  let C : ℝ := max c₁⁻¹ c₂
  have hC_pos : 0 < C := lt_of_lt_of_le (inv_pos.mpr hc1) (le_max_left _ _)
  refine ⟨C, hC_pos, fun ⟨k, hk⟩ ↦ ?_⟩
  rw [expolySukhatme_levelMeasure hα k]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (-1 / α)) _
    (by linarith : (k : ℝ) + 1 < (k : ℝ) + 2)
    (fun t ht ↦ (Real.continuousAt_rpow_const t (-1 / α)
      (Or.inl (lt_of_lt_of_le hk1 ht.1).ne')).continuousWithinAt)
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans hk1 ht.1).ne'))
  have heq : ((k : ℝ) + 1) ^ (-1 / α) - ((k : ℝ) + 2) ^ (-1 / α) =
      (1 / α) * ξ ^ (-(α + 1) / α) := by
    rw [show ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 by ring, div_one] at hmvt
    rw [show -(α + 1) / α = -1 / α - 1 by field_simp; ring,
      show (1 / α) * ξ ^ (-1 / α - 1) = -((-1 / α) * ξ ^ (-1 / α - 1)) by ring]; linarith
  rw [heq]
  have hexp_neg : -(α + 1) / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hα.le
  have hpow_lo := Real.rpow_le_rpow_of_nonpos (lt_trans hk1 hξ.1) (by linarith [hξ.2] : ξ ≤ 3 * k)
    hexp_neg
  rw [Real.mul_rpow (by norm_num) hk_pos.le] at hpow_lo
  have hlo : c₁ * (k : ℝ) ^ (-(α + 1) / α) ≤ (1 / α) * ξ ^ (-(α + 1) / α) := by
    rw [show c₁ * (k : ℝ) ^ (-(α + 1) / α) =
      (1 / α) * ((3 : ℝ) ^ (-(α + 1) / α) * (k : ℝ) ^ (-(α + 1) / α)) by dsimp [c₁]; ring]
    exact mul_le_mul_of_nonneg_left hpow_lo (by positivity)
  have hhi : (1 / α) * ξ ^ (-(α + 1) / α) ≤ c₂ * (k : ℝ) ^ (-(α + 1) / α) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hk_pos (by linarith [hξ.1]) hexp_neg) (by positivity)
  exact ⟨(mul_le_mul_of_nonneg_right ((inv_le_comm₀ hC_pos hc1).mpr (le_max_left _ _))
      (Real.rpow_nonneg hk_pos.le _)).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hk_pos.le _))⟩

/-- Example 2.9 (second bullet): for $f(x) = \exp(1 - (1 - x)^{-\alpha})$ ($\alpha > 0$),
$\sum_{k \ge 0} \sqrt{p_k} < \infty$ if and only if $\alpha < 1$. -/
theorem expolySukhatme_summable_sqrt_iff {α : ℝ} (hα : 0 < α) :
    Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure (expolySukhatmeFn α) k)) ↔ α < 1 := by
  obtain ⟨C, hC_pos, hC⟩ := (asympEq_def _ _).mp (expolySukhatme_levelMeasure_asymp hα)
  rw [← summable_nat_add_iff 1]
  have hrpow_iff : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(α + 1) / (2 * α))) ↔ α < 1 := by
    rw [summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-(α + 1) / (2 * α))) 1,
      Real.summable_nat_rpow, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * α)]
    constructor <;> intro h <;> linarith
  rw [← hrpow_iff]
  have hsq : ∀ k : ℕ, Real.sqrt (((k + 1 : ℕ) : ℝ) ^ (-(α + 1) / α)) =
      ((k + 1 : ℕ) : ℝ) ^ (-(α + 1) / (2 * α)) := fun k ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
  refine ⟨fun hsum ↦ Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun k ↦ ?_) (hsum.mul_left (Real.sqrt C)),
    fun hsum ↦ Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun k ↦ ?_)
      (hsum.mul_left (Real.sqrt C))⟩
  · have h1 := Real.sqrt_le_sqrt (hC ⟨k + 1, Nat.succ_pos k⟩).1
    rw [Real.sqrt_mul (inv_nonneg.mpr hC_pos.le), Real.sqrt_inv, hsq] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg C)
    rwa [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hC_pos).ne', one_mul] at h2
  · have h1 := Real.sqrt_le_sqrt (hC ⟨k + 1, Nat.succ_pos k⟩).2
    rwa [Real.sqrt_mul hC_pos.le, hsq] at h1

/-! ### Section 5: Example 2.10 (Power-Law Growth Rates $n^\beta$ and $\sqrt{n}\log n$) -/

/-- Growth-rate proxy $\psi_p(n) = \sum_{k=0}^\infty \min\{n p_k, \sqrt{n p_k}\}$ for an
arbitrary nonnegative summable sequence $p : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def psiSeq (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, min ((n : ℝ) * p k) (Real.sqrt ((n : ℝ) * p k))

private lemma canonicalSeq_props {γ : ℝ} (hγ : 1 < γ) :
    let q : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (k : ℝ) ^ (-γ)
    (∀ k, 0 ≤ q k) ∧ Summable q := by
  intro q; refine ⟨fun k ↦ by dsimp [q]; split_ifs <;> [exact le_rfl; positivity], ?_⟩
  refine (Real.summable_nat_rpow.mpr (by linarith : -γ < -1)).congr_cofinite <|
    Filter.eventually_cofinite.mpr ((Set.finite_singleton 0).subset fun k hk ↦ ?_)
  by_contra h0
  have hk0 : k ≠ 0 := by simpa using h0
  exact hk (by simp [q, hk0])

private lemma sum_Icc_telescope {f F : ℕ → ℝ} :
    ((∀ k : ℕ, 1 ≤ k → F (k + 1) - F k ≤ f k) →
      ∀ m : ℕ, F (m + 1) - F 1 ≤ ∑ k ∈ Finset.Icc 1 m, f k) ∧
    ((∀ k : ℕ, 1 ≤ k → f (k + 1) ≤ F (k + 1) - F k) →
      ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Icc 1 m, f k ≤ f 1 + (F m - F 1)) := by
  have hIcc : ∀ m, Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := fun m ↦ by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  refine ⟨fun h m ↦ ?_, fun h m hm ↦ ?_⟩
  · induction m with
    | zero => simp
    | succ m ih => rw [hIcc, Finset.sum_insert (by simp)]; linarith [h (m + 1) (Nat.succ_pos m)]
  · induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · simp
      · rw [hIcc, Finset.sum_insert (by simp)]; linarith [ih hm', h m hm']

private lemma rpow_mvt_step {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ (-β) ≤ (((k + 1 : ℕ) : ℝ) ^ (1 - β) - (k : ℝ) ^ (1 - β)) / (1 - β) ∧
      (((k + 1 : ℕ) : ℝ) ^ (1 - β) - (k : ℝ) ^ (1 - β)) / (1 - β) ≤ (k : ℝ) ^ (-β) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1b : (1 - β : ℝ) ≠ 0 := sub_ne_zero.mpr hβ1.symm
  obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (1 - β) / (1 - β))
    (fun s ↦ s ^ (-β)) (by push_cast; linarith : (k : ℝ) < ((k + 1 : ℕ) : ℝ))
    (fun t ht ↦ ((Real.continuousAt_rpow_const t (1 - β)
      (Or.inl (lt_of_lt_of_le hk_pos ht.1).ne')).div_const _).continuousWithinAt)
    (fun t ht ↦ by
      convert (Real.hasDerivAt_rpow_const (p := 1 - β)
        (Or.inl (lt_trans hk_pos ht.1).ne')).div_const (1 - β) using 1
      field_simp; ring_nf)
  rw [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, div_one] at hmvt
  rw [sub_div, ← hmvt]
  exact ⟨Real.rpow_le_rpow_of_nonpos (lt_trans hk_pos hξ.1) hξ.2.le (by linarith),
    Real.rpow_le_rpow_of_nonpos hk_pos hξ.1.le (by linarith)⟩

private lemma rpow_tail_tsum_le {γ : ℝ} (hγ : 1 < γ) {M : ℕ} (hM : 1 ≤ M) :
    ∑' j : ℕ, ((j + M + 1 : ℕ) : ℝ) ^ (-γ) ≤ (M : ℝ) ^ (1 - γ) / (γ - 1) := by
  have hsum : Summable (fun j : ℕ ↦ ((j + M + 1 : ℕ) : ℝ) ^ (-γ)) :=
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-γ)) (M + 1)).mpr
      (Real.summable_nat_rpow.mpr (by linarith))).congr fun j ↦ by
        rw [show j + (M + 1) = j + M + 1 by omega]
  refine hsum.tsum_le_of_sum_range_le fun R ↦ ?_
  have htel : ∑ j ∈ Finset.range R, ((j + M + 1 : ℕ) : ℝ) ^ (-γ) ≤
      (((R + M : ℕ) : ℝ) ^ (1 - γ) - (M : ℝ) ^ (1 - γ)) / (1 - γ) := by
    induction R with
    | zero => simp
    | succ R ih =>
      rw [Finset.sum_range_succ]
      have h1 := add_le_add ih
        (rpow_mvt_step (by linarith : 0 < γ) (by linarith : γ ≠ 1) (k := R + M) (by omega)).1
      rw [← add_div, sub_add_sub_cancel'] at h1
      simpa [show R + M + 1 = R + 1 + M by omega] using h1
  refine htel.trans ?_
  rw [show (((R + M : ℕ) : ℝ) ^ (1 - γ) - (M : ℝ) ^ (1 - γ)) / (1 - γ) =
    ((M : ℝ) ^ (1 - γ) - ((R + M : ℕ) : ℝ) ^ (1 - γ)) / (γ - 1) by
      rw [show (1 - γ : ℝ) = -(γ - 1) by ring, div_neg]; ring]
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by linarith)

private lemma psiSeq_canonical_split {γ : ℝ} (hγ : 1 < γ) {n : ℕ} (hn : 1 ≤ n) :
    let q : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (k : ℝ) ^ (-γ)
    let M : ℕ := ⌊(n : ℝ) ^ (1 / γ)⌋₊
    psiSeq q n = Real.sqrt (n : ℝ) * (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-γ / 2)) +
      (n : ℝ) * ∑' j : ℕ, ((j + M + 1 : ℕ) : ℝ) ^ (-γ) := by
  intro q M
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hγ_pos : 0 < γ := by linarith
  obtain ⟨hq_nn, hq_sum⟩ := canonicalSeq_props hγ
  rw [psiSeq, ← (summable_psiTerm hq_nn hq_sum n).sum_add_tsum_nat_add (M + 1)]
  congr 1
  · have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), Finset.mul_sum]
    simp only [ite_true, mul_zero, Real.sqrt_zero, min_self, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkM⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    simp only [show k ≠ 0 by omega, ite_false]
    have hpow : (k : ℝ) ^ γ ≤ (n : ℝ) := by
      have := Real.rpow_le_rpow hk_pos.le
        ((Nat.cast_le.mpr hkM).trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))) hγ_pos.le
      rwa [← Real.rpow_mul hn_pos.le, one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at this
    have hnp : 1 ≤ (n : ℝ) * (k : ℝ) ^ (-γ) := by
      rwa [Real.rpow_neg hk_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hk_pos γ)]
    rw [min_eq_right ((Real.sqrt_le_left (by linarith)).mpr (by nlinarith)),
      Real.sqrt_mul hn_pos.le, Real.sqrt_eq_rpow ((k : ℝ) ^ (-γ)), ← Real.rpow_mul hk_pos.le]
    congr 2; ring
  · rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
    have hj_pos : (0 : ℝ) < ((j + (M + 1) : ℕ) : ℝ) := by positivity
    simp only [show j + (M + 1) ≠ 0 by omega, ite_false]
    have hpow : (n : ℝ) ≤ ((j + (M + 1) : ℕ) : ℝ) ^ γ := by
      have hgt : (n : ℝ) ^ (1 / γ) ≤ ((j + (M + 1) : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / γ)); push_cast; linarith
      have := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hgt hγ_pos.le
      rwa [← Real.rpow_mul hn_pos.le, one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at this
    have hnp : (n : ℝ) * ((j + (M + 1) : ℕ) : ℝ) ^ (-γ) ≤ 1 := by
      rwa [Real.rpow_neg hj_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hj_pos γ)]
    have hnn : 0 ≤ (n : ℝ) * ((j + (M + 1) : ℕ) : ℝ) ^ (-γ) := by positivity
    rw [min_eq_left ((Real.le_sqrt hnn hnn).mpr (by nlinarith)),
      show j + (M + 1) = j + M + 1 by omega]

private lemma one_le_floor_rpow {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ ⌊(n : ℝ) ^ (1 / γ)⌋₊ := by
  refine Nat.le_floor ?_
  simpa using Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) (by positivity)

private lemma psiSeq_transfer {p : ℕ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : Summable p)
    {γ : ℝ} (hγ : 1 < γ)
    (hp_asymp : AsympEq (fun k : {k : ℕ // 1 ≤ k} ↦ p k.1) (fun k ↦ (k.1 : ℝ) ^ (-γ)))
    {P : ℕ → Prop} {g : {n : ℕ // P n} → ℝ} (hg_pos : ∀ n : {n : ℕ // P n}, 0 < g n)
    (hsqrt_le : ∃ B : ℝ, 0 < B ∧ ∀ n : {n : ℕ // P n}, Real.sqrt (n.1 : ℝ) ≤ B * g n)
    (hq_asymp : AsympEq (fun n : {n : ℕ // P n} ↦
      psiSeq (fun k ↦ if k = 0 then 0 else (k : ℝ) ^ (-γ)) n.1) g) :
    AsympEq (fun n : {n : ℕ // P n} ↦ psiSeq p n.1) g := by
  let q : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (k : ℝ) ^ (-γ)
  obtain ⟨hq_nn, hq_sum⟩ := canonicalSeq_props hγ
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := (asympEq_def _ _).mp hp_asymp
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := (asympEq_def _ _).mp hq_asymp
  obtain ⟨B, _, hB⟩ := hsqrt_le
  let K : ℝ := max 1 C₁
  have hK1 : 1 ≤ K := le_max_left 1 C₁; have hK_pos : 0 < K := by linarith
  have hKinv_nn : 0 ≤ K⁻¹ := inv_nonneg.mpr hK_pos.le
  let C : ℝ := max (K * C₂) (Real.sqrt (p 0) * B + K * C₂)
  have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos hK_pos hC₂_pos) (le_max_left _ _)
  rw [asympEq_def]; refine ⟨C, hC_pos, fun n ↦ ?_⟩
  have hsp := (summable_psiTerm hp_nn hp_sum n.1).sum_add_tsum_nat_add 1
  have hsq := (summable_psiTerm hq_nn hq_sum n.1).sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsp hsq
  have hsh_p := (summable_nat_add_iff 1).mpr (summable_psiTerm hp_nn hp_sum n.1)
  have hsh_q := (summable_nat_add_iff 1).mpr (summable_psiTerm hq_nn hq_sum n.1)
  have hscale_lo : K⁻¹ * psiSeq q n.1 ≤ psiSeq p n.1 := by
    rw [psiSeq, psiSeq, ← hsp, ← hsq]
    simp only [ite_true, mul_zero, Real.sqrt_zero, min_self, zero_add]; rw [← tsum_mul_left]
    have h0_nn : 0 ≤ min ((n.1 : ℝ) * p 0) (Real.sqrt ((n.1 : ℝ) * p 0)) :=
      le_min (mul_nonneg (Nat.cast_nonneg _) (hp_nn 0)) (Real.sqrt_nonneg _)
    refine (zero_add _).symm.trans_le (add_le_add h0_nn
      ((hsh_q.mul_left K⁻¹).tsum_le_tsum (fun k ↦ ?_) hsh_p))
    have hmul_lo : K⁻¹ * ((n.1 : ℝ) * q (k + 1)) ≤ (n.1 : ℝ) * p (k + 1) := by
      rw [← mul_assoc, mul_comm K⁻¹, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      simp only [q, Nat.succ_ne_zero, ite_false]
      exact (mul_le_mul_of_nonneg_right (inv_anti₀ hC₁_pos (le_max_right 1 C₁))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (hC₁ ⟨k + 1, Nat.succ_pos k⟩).1
    have h1 : K⁻¹ ≤ Real.sqrt K⁻¹ :=
      (Real.le_sqrt hKinv_nn hKinv_nn).mpr (by nlinarith [inv_le_one_of_one_le₀ hK1])
    refine le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) hKinv_nn).trans hmul_lo)
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hKinv_nn).trans
        ((mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans
          ((Real.sqrt_mul hKinv_nn _).symm.trans_le (Real.sqrt_le_sqrt hmul_lo))))
  have hscale_hi : psiSeq p n.1 ≤ Real.sqrt (p 0) * Real.sqrt (n.1 : ℝ) + K * psiSeq q n.1 := by
    rw [psiSeq, psiSeq, ← hsp, ← hsq]
    simp only [ite_true, mul_zero, Real.sqrt_zero, min_self, zero_add]; rw [← tsum_mul_left]
    refine add_le_add ((min_le_right _ _).trans_eq
      (by rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]))
      (hsh_p.tsum_le_tsum (fun k ↦ ?_) (hsh_q.mul_left K))
    have hmul_hi : (n.1 : ℝ) * p (k + 1) ≤ K * ((n.1 : ℝ) * q (k + 1)) := by
      rw [← mul_assoc, mul_comm K, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      simp only [q, Nat.succ_ne_zero, ite_false]
      exact (hC₁ ⟨k + 1, Nat.succ_pos k⟩).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 C₁) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    rw [mul_min_of_nonneg _ _ hK_pos.le]
    refine le_min ((min_le_left _ _).trans hmul_hi) ((min_le_right _ _).trans
      ((Real.sqrt_le_sqrt hmul_hi).trans ((Real.sqrt_mul hK_pos.le _).trans_le
        (mul_le_mul_of_nonneg_right ((Real.sqrt_le_left hK_pos.le).mpr (by nlinarith))
          (Real.sqrt_nonneg _)))))
  obtain ⟨hq_lo, hq_hi⟩ := hC₂ n
  have hinv_C : C⁻¹ ≤ (K * C₂)⁻¹ := inv_anti₀ (mul_pos hK_pos hC₂_pos) (le_max_left _ _)
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hinv_C (hg_pos n).le).trans <|
      (by rw [mul_inv]; ring : (K * C₂)⁻¹ * g n = K⁻¹ * (C₂⁻¹ * g n)).trans_le <|
        (mul_le_mul_of_nonneg_left hq_lo hKinv_nn).trans hscale_lo
  · exact hscale_hi.trans <|
      (add_le_add (mul_le_mul_of_nonneg_left (hB n) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left hq_hi hK_pos.le)).trans <|
      (by ring : Real.sqrt (p 0) * (B * g n) + K * (C₂ * g n) =
        (Real.sqrt (p 0) * B + K * C₂) * g n).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg_pos n).le)

private lemma canonical_tail_bound {γ : ℝ} (hγ : 1 < γ) {n : ℕ} (hn : 1 ≤ n) :
    let M : ℕ := ⌊(n : ℝ) ^ (1 / γ)⌋₊
    (n : ℝ) * (∑' j : ℕ, ((j + M + 1 : ℕ) : ℝ) ^ (-γ)) ≤
      ((2 : ℝ) ^ (γ - 1) / (γ - 1)) * (n : ℝ) ^ (1 / γ) := by
  intro M
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hM1 : 1 ≤ M := one_le_floor_rpow (by linarith) hn
  have hM_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / γ) ≤ (M : ℝ) := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    linarith [Nat.lt_floor_add_one ((n : ℝ) ^ (1 / γ))]
  have hpow : (M : ℝ) ^ (1 - γ) ≤ (2 : ℝ) ^ (γ - 1) * (n : ℝ) ^ ((1 - γ) / γ) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge (by linarith : 1 - γ ≤ 0)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
      show (1 / γ) * (1 - γ) = (1 - γ) / γ by ring,
      show (1 / 2 : ℝ) ^ (1 - γ) = (2 : ℝ) ^ (γ - 1) by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1; ring] at h1
    exact h1
  refine (mul_le_mul_of_nonneg_left
    ((rpow_tail_tsum_le hγ hM1).trans (div_le_div_of_nonneg_right hpow (by linarith)))
    hn_pos.le).trans_eq ?_
  rw [show (n : ℝ) * ((2 : ℝ) ^ (γ - 1) * (n : ℝ) ^ ((1 - γ) / γ) / (γ - 1)) =
      ((2 : ℝ) ^ (γ - 1) / (γ - 1)) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((1 - γ) / γ)) by
    rw [Real.rpow_one]; ring, ← Real.rpow_add hn_pos]
  congr 2; field_simp; ring

/-- Example 2.10 ($\gamma > 2$): if $p_k \asymp k^{-\gamma}$ with $\gamma > 2$, then
$\psi_p(n) \asymp \sqrt{n}$. -/
theorem psiSeq_asymp_sqrt_of_gt_two {p : ℕ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : Summable p)
    {γ : ℝ} (hγ : 2 < γ)
    (hp_asymp : AsympEq (fun k : {k : ℕ // 1 ≤ k} ↦ p k.1) (fun k ↦ (k.1 : ℝ) ^ (-γ))) :
    AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ psiSeq p n.1) (fun n ↦ Real.sqrt (n.1 : ℝ)) := by
  refine psiSeq_transfer hp_nn hp_sum (by linarith) hp_asymp
    (fun n ↦ Real.sqrt_pos.mpr (by exact_mod_cast n.2))
    ⟨1, one_pos, fun _ ↦ by rw [one_mul]⟩ ?_
  rw [asympEq_def]
  have hsum_h : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-γ / 2)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  let S₀ : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-γ / 2)
  let C : ℝ := max 1 (S₀ + (2 : ℝ) ^ (γ - 1) / (γ - 1))
  have hC1 : 1 ≤ C := le_max_left _ _
  refine ⟨C, by linarith, fun ⟨n, hn⟩ ↦ ?_⟩
  rw [psiSeq_canonical_split (by linarith : 1 < γ) hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hM1 : 1 ≤ ⌊(n : ℝ) ^ (1 / γ)⌋₊ := one_le_floor_rpow (by linarith) hn
  refine ⟨?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 ⌊(n : ℝ) ^ (1 / γ)⌋₊, (k : ℝ) ^ (-γ / 2) :=
      (by simp : (1 : ℝ) = ((1 : ℕ) : ℝ) ^ (-γ / 2)).trans_le
        (Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ) ^ (-γ / 2))
          (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩))
    have htail_nn : 0 ≤ (n : ℝ) * ∑' j : ℕ, ((j + ⌊(n : ℝ) ^ (1 / γ)⌋₊ + 1 : ℕ) : ℝ) ^ (-γ) :=
      mul_nonneg hn_pos.le (tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    nlinarith [inv_le_one_of_one_le₀ hC1, Real.sqrt_nonneg (n : ℝ)]
  · have hhead : ∑ k ∈ Finset.Icc 1 ⌊(n : ℝ) ^ (1 / γ)⌋₊, (k : ℝ) ^ (-γ / 2) ≤ S₀ :=
      hsum_h.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have htail := canonical_tail_bound (by linarith : 1 < γ) hn
    have hpow_le : (n : ℝ) ^ (1 / γ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
        (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    have h2pos : 0 ≤ (2 : ℝ) ^ (γ - 1) / (γ - 1) :=
      div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)
    nlinarith [le_max_right (1 : ℝ) (S₀ + (2 : ℝ) ^ (γ - 1) / (γ - 1)), Real.sqrt_nonneg (n : ℝ)]

/-- Example 2.10 ($\gamma = 2$): if $p_k \asymp k^{-2}$, then $\psi_p(n) \asymp \sqrt{n}\log n$. -/
theorem psiSeq_asymp_sqrt_log_of_eq_two {p : ℕ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : Summable p)
    (hp_asymp : AsympEq (fun k : {k : ℕ // 1 ≤ k} ↦ p k.1) (fun k ↦ (k.1 : ℝ) ^ (-(2 : ℝ)))) :
    AsympEq (fun n : {n : ℕ // 2 ≤ n} ↦ psiSeq p n.1)
      (fun n ↦ Real.sqrt (n.1 : ℝ) * Real.log (n.1 : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine psiSeq_transfer hp_nn hp_sum (by norm_num : (1 : ℝ) < 2) hp_asymp
    (fun n ↦ mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n.1)))
      (lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast n.2))))
    ⟨(Real.log 2)⁻¹, inv_pos.mpr hlog2, fun n ↦ by
      have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log (n.1 : ℝ) := by
        rw [inv_mul_eq_div, one_le_div hlog2]
        exact Real.log_le_log (by norm_num) (by exact_mod_cast n.2)
      nlinarith [Real.sqrt_nonneg (n.1 : ℝ)]⟩ ?_
  rw [asympEq_def]
  let C : ℝ := max 2 (3 / Real.log 2 + 1 / 2)
  have hC2 : 2 ≤ C := le_max_left _ _
  refine ⟨C, by linarith, fun ⟨n, hn⟩ ↦ ?_⟩
  rw [psiSeq_canonical_split (by norm_num : (1 : ℝ) < 2) (by omega : 1 ≤ n)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let M : ℕ := ⌊(n : ℝ) ^ (1 / (2 : ℝ))⌋₊
  have hM1 : 1 ≤ M := one_le_floor_rpow (by norm_num) (by omega)
  have hlog_step : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ∧
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (k : ℝ)⁻¹ := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
    refine ⟨?_, (Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)).trans_eq
      (by push_cast; field_simp; ring)⟩
    have h := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h; rw [Real.log_div hk1_pos.ne' hk_pos.ne']
    have : ((k + 1 : ℕ) : ℝ)⁻¹ = 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
    linarith
  have hsimp : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-(2 : ℝ) / 2) = ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hsum_ge : Real.log ((M + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-(2 : ℝ) / 2) := by
    rw [hsimp]
    simpa using (sum_Icc_telescope (f := fun k : ℕ ↦ (k : ℝ)⁻¹)
      (F := fun k : ℕ ↦ Real.log (k : ℝ))).1 (fun k hk ↦ (hlog_step k hk).2) M
  have hsum_le : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-(2 : ℝ) / 2) ≤ 1 + Real.log (M : ℝ) := by
    rw [hsimp]
    simpa using (sum_Icc_telescope (f := fun k : ℕ ↦ (k : ℝ)⁻¹)
      (F := fun k : ℕ ↦ Real.log (k : ℝ))).2 (fun k hk ↦ (hlog_step k hk).1) M hM1
  have hlog_M1 : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
    have h1 : (n : ℝ) ^ (1 / (2 : ℝ)) ≤ ((M + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / (2 : ℝ))); push_cast; linarith
    have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) h1; rwa [Real.log_rpow hn_pos] at this
  have hlog_M : Real.log (M : ℝ) ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    have := Real.log_le_log (by exact_mod_cast hM1) (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))
    rwa [Real.log_rpow hn_pos] at this
  have hlog_n_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := le_trans hlog2.le hlog_n_ge
  refine ⟨?_, ?_⟩
  · have htail_nn : 0 ≤ (n : ℝ) * ∑' j : ℕ, ((j + M + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
      mul_nonneg hn_pos.le (tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hinv : C⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hC2
    have := mul_le_mul_of_nonneg_left (hlog_M1.trans hsum_ge) (Real.sqrt_nonneg (n : ℝ))
    nlinarith [mul_le_mul_of_nonneg_right hinv (mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hlog_nn)]
  · have htail : (n : ℝ) * ∑' j : ℕ, ((j + M + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤
        2 * Real.sqrt (n : ℝ) := by
      have h := canonical_tail_bound (by norm_num : (1 : ℝ) < 2) (by omega : 1 ≤ n)
      dsimp only at h; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, div_one] at h
      exact h.trans_eq (by rw [Real.sqrt_eq_rpow])
    have := mul_le_mul_of_nonneg_left
      (hsum_le.trans (by linarith : 1 + Real.log (M : ℝ) ≤ 1 + (1 / 2 : ℝ) * Real.log (n : ℝ)))
      (Real.sqrt_nonneg (n : ℝ))
    have h3 : 3 ≤ (3 / Real.log 2) * Real.log (n : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
    have hC_ge : 3 / Real.log 2 + 1 / 2 ≤ C := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hC_ge (mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hlog_nn),
      Real.sqrt_nonneg (n : ℝ)]

/-- Example 2.10 ($1 < \gamma < 2$): if $p_k \asymp k^{-\gamma}$ with $1 < \gamma < 2$, then
$\psi_p(n) \asymp n^{1/\gamma}$. -/
theorem psiSeq_asymp_rpow_of_lt_two {p : ℕ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : Summable p)
    {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    (hp_asymp : AsympEq (fun k : {k : ℕ // 1 ≤ k} ↦ p k.1) (fun k ↦ (k.1 : ℝ) ^ (-γ))) :
    AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ psiSeq p n.1) (fun n ↦ (n.1 : ℝ) ^ (1 / γ)) := by
  refine psiSeq_transfer hp_nn hp_sum hγ1 hp_asymp
    (fun n ↦ Real.rpow_pos_of_pos (by exact_mod_cast n.2) _)
    ⟨1, one_pos, fun n ↦ by
      rw [one_mul, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n.2)
        (by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith)⟩ ?_
  rw [asympEq_def]
  let α : ℝ := 1 - γ / 2; have hα : 0 < α := by dsimp [α]; linarith
  have h2α : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let c₁ : ℝ := (1 - (2 : ℝ) ^ (-α)) / α
  let c₂ : ℝ := 1 + 1 / α + (2 : ℝ) ^ (γ - 1) / (γ - 1)
  have hc1 : 0 < c₁ := div_pos (by linarith) hα
  let C : ℝ := max c₁⁻¹ c₂
  have hC_pos : 0 < C := lt_of_lt_of_le (inv_pos.mpr hc1) (le_max_left _ _)
  refine ⟨C, hC_pos, fun ⟨n, hn⟩ ↦ ?_⟩
  rw [psiSeq_canonical_split hγ1 hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let M : ℕ := ⌊(n : ℝ) ^ (1 / γ)⌋₊
  have hM1 : 1 ≤ M := one_le_floor_rpow (by linarith) hn
  have hsum_ge : (((M + 1 : ℕ) : ℝ) ^ α - 1) / α ≤ ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-γ / 2) := by
    have h := (sum_Icc_telescope (f := fun k : ℕ ↦ (k : ℝ) ^ (-γ / 2))
      (F := fun k : ℕ ↦ (k : ℝ) ^ α / α)).1 (fun k hk ↦ by
        have hst := (rpow_mvt_step (β := γ / 2) (by linarith) (by linarith) hk).2
        rw [show -(γ / 2) = -γ / 2 by ring, sub_div] at hst; exact hst) M
    simp only [Nat.cast_one, Real.one_rpow] at h; rwa [sub_div]
  have hsum_le : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-γ / 2) ≤ 1 + ((M : ℝ) ^ α - 1) / α := by
    have h := (sum_Icc_telescope (f := fun k : ℕ ↦ (k : ℝ) ^ (-γ / 2))
      (F := fun k : ℕ ↦ (k : ℝ) ^ α / α)).2 (fun k hk ↦ by
        have hst := (rpow_mvt_step (β := γ / 2) (by linarith) (by linarith) hk).1
        rw [show -(γ / 2) = -γ / 2 by ring, sub_div] at hst; exact hst) M hM1
    simp only [Nat.cast_one, Real.one_rpow] at h; rwa [sub_div]
  have hsqrt_mul_pow : Real.sqrt (n : ℝ) * (n : ℝ) ^ (α / γ) = (n : ℝ) ^ (1 / γ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; congr 1; dsimp [α]; field_simp; ring
  refine ⟨?_, ?_⟩
  · have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (-α) * ((M + 1 : ℕ) : ℝ) ^ α := by
      have h2 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2)
          (by exact_mod_cast (by omega : 2 ≤ M + 1) : (2 : ℝ) ≤ ((M + 1 : ℕ) : ℝ)) hα.le)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-α))
      rwa [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero] at h2
    have hpow_ge : (n : ℝ) ^ (α / γ) ≤ ((M + 1 : ℕ) : ℝ) ^ α := by
      have hM1n : (n : ℝ) ^ (1 / γ) ≤ ((M + 1 : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / γ)); push_cast; linarith
      have := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hM1n hα.le
      rwa [← Real.rpow_mul hn_pos.le, one_div_mul_eq_div] at this
    have hlo_head : c₁ * (n : ℝ) ^ (α / γ) ≤ ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-γ / 2) :=
      (mul_le_mul_of_nonneg_left hpow_ge hc1.le).trans <|
        (by dsimp [c₁]; ring : c₁ * ((M + 1 : ℕ) : ℝ) ^ α =
          ((1 - (2 : ℝ) ^ (-α)) * ((M + 1 : ℕ) : ℝ) ^ α) / α).trans_le <|
        (div_le_div_of_nonneg_right (by linarith) hα.le).trans hsum_ge
    have htail_nn : 0 ≤ (n : ℝ) * ∑' j : ℕ, ((j + M + 1 : ℕ) : ℝ) ^ (-γ) :=
      mul_nonneg hn_pos.le (tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hmul := mul_le_mul_of_nonneg_left hlo_head (Real.sqrt_nonneg (n : ℝ))
    rw [mul_left_comm, hsqrt_mul_pow] at hmul
    exact (mul_le_mul_of_nonneg_right ((inv_le_comm₀ hC_pos hc1).mpr (le_max_left _ _))
      (Real.rpow_nonneg hn_pos.le _)).trans (by linarith)
  · have hpow_le : (M : ℝ) ^ α ≤ (n : ℝ) ^ (α / γ) := by
      have := Real.rpow_le_rpow (Nat.cast_nonneg M)
        (Nat.floor_le (Real.rpow_nonneg hn_pos.le _)) hα.le
      rwa [← Real.rpow_mul hn_pos.le, one_div_mul_eq_div] at this
    have h1_le_pow : (1 : ℝ) ≤ (n : ℝ) ^ (α / γ) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
    have hhead_le : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-γ / 2) ≤ (1 + 1 / α) * (n : ℝ) ^ (α / γ) := by
      have : ((M : ℝ) ^ α - 1) / α ≤ (1 / α) * (n : ℝ) ^ (α / γ) := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (by linarith) hα.le
      linarith
    have hmul := mul_le_mul_of_nonneg_left hhead_le (Real.sqrt_nonneg (n : ℝ))
    rw [mul_left_comm, hsqrt_mul_pow] at hmul
    have htail := canonical_tail_bound hγ1 hn
    exact (by dsimp [c₂]; linarith : _ ≤ c₂ * (n : ℝ) ^ (1 / γ)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _))

/-- Example 2.10 (corollary for expoly-Sukhatme): for $f(x) = \exp(1 - (1 - x)^{-\alpha})$
($\alpha > 0$), $\psi_f(n)$ has order $\sqrt{n}$ for $\alpha < 1$, $\sqrt{n}\log n$ for
$\alpha = 1$, and $n^{\alpha / (\alpha + 1)}$ for $\alpha > 1$. -/
theorem expolySukhatme_psiFn_asymp {α : ℝ} (hα : 0 < α) :
    (α < 1 → AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ psiFn (expolySukhatmeFn α) n.1)
      (fun n ↦ Real.sqrt (n.1 : ℝ))) ∧
    (α = 1 → AsympEq (fun n : {n : ℕ // 2 ≤ n} ↦ psiFn (expolySukhatmeFn α) n.1)
      (fun n ↦ Real.sqrt (n.1 : ℝ) * Real.log (n.1 : ℝ))) ∧
    (1 < α → AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ psiFn (expolySukhatmeFn α) n.1)
      (fun n ↦ (n.1 : ℝ) ^ (α / (α + 1)))) := by
  have hp_sum : Summable (levelMeasure (expolySukhatmeFn α)) := by
    refine summable_of_sum_range_le (levelMeasure_nonneg _) (c := 1) fun K ↦ ?_
    have htel : ∑ k ∈ Finset.range K, levelMeasure (expolySukhatmeFn α) k =
        1 - ((K : ℝ) + 1) ^ (-1 / α) := by
      have h := Finset.sum_range_sub' (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-1 / α)) K
      simp only [Nat.cast_zero, zero_add, Real.one_rpow] at h
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
      rw [expolySukhatme_levelMeasure hα k, Nat.cast_add, Nat.cast_one, add_assoc]; norm_num
    rw [htel]; linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1) (-1 / α)]
  have hp_asymp := expolySukhatme_levelMeasure_asymp hα
  have hpsi : ∀ n, psiFn (expolySukhatmeFn α) n = psiSeq (levelMeasure (expolySukhatmeFn α)) n :=
    fun n ↦ psiFn_def _ n
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · simp_rw [hpsi]
    exact psiSeq_asymp_sqrt_of_gt_two (γ := (α + 1) / α) (levelMeasure_nonneg _) hp_sum
      (by rw [lt_div_iff₀ hα]; linarith) (by simpa only [neg_div] using hp_asymp)
  · subst heq; simp_rw [hpsi]
    exact psiSeq_asymp_sqrt_log_of_eq_two (levelMeasure_nonneg _) hp_sum
      (by simpa only [show -((1 : ℝ) + 1) / 1 = -(2 : ℝ) by norm_num] using hp_asymp)
  · simp_rw [hpsi]
    have h := psiSeq_asymp_rpow_of_lt_two (γ := (α + 1) / α) (levelMeasure_nonneg _) hp_sum
      (by rw [lt_div_iff₀ hα]; linarith) (by rw [div_lt_iff₀ hα]; linarith)
      (by simpa only [neg_div] using hp_asymp)
    rwa [show (1 : ℝ) / ((α + 1) / α) = α / (α + 1) by field_simp] at h

/-! ### Section 6: Lemma 2.11 (Smooth Convex-Log Level-Measure Bounds) -/

/-- Existence and uniqueness of the level point $x_k \in (0, 1)$ solving $f(x_k) = e^{-k}$ for
a continuous strictly decreasing $f : [0, 1] \to \mathbb{R}$ with $f(0) = 1$ and $f(1) = 0$. -/
theorem existsUnique_levelPoint_of_strictAnti {f : ℝ → ℝ}
    (hf_santi : StrictAntiOn f (Icc (0 : ℝ) 1)) (hf0 : f 0 = 1) (hf1 : f 1 = 0)
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1)) {k : ℕ} (hk : 1 ≤ k) :
    ∃! x : ℝ, x ∈ Ioo (0 : ℝ) 1 ∧ f x = Real.exp (-(k : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have he_lt1 : Real.exp (-(k : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hmem : Real.exp (-(k : ℝ)) ∈ Icc (f 1) (f 0) := by
    rw [hf0, hf1]; exact ⟨(Real.exp_pos _).le, he_lt1.le⟩
  obtain ⟨x, hx_Icc, hx_eq⟩ := intermediate_value_Icc' zero_le_one hf_cont hmem
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, hf0] at hx_eq; linarith
  have hx1 : x ≠ 1 := fun h ↦ by rw [h, hf1] at hx_eq; linarith [Real.exp_pos (-(k : ℝ))]
  exact ⟨x, ⟨⟨lt_of_le_of_ne hx_Icc.1 (Ne.symm hx0), lt_of_le_of_ne hx_Icc.2 hx1⟩, hx_eq⟩,
    fun y ⟨hy_Ioo, hy_eq⟩ ↦
      hf_santi.injOn (Ioo_subset_Icc_self hy_Ioo) hx_Icc (hy_eq.trans hx_eq.symm)⟩

/-- Lemma 2.11: for a strictly decreasing $\mathcal{C}^1$ function $f$ on $[0, 1]$ with $f > 0$
on $[0, 1)$, $f(0) = 1$, $f(1) = 0$, and $H := -\log f$ convex on $[0, 1)$, for every $k \ge 1$
and the unique point $x_k \in (0, 1)$ with $f(x_k) = e^{-k}$:
$$p_k \le \frac{1}{H'(x_k)} = \frac{-e^{-k}}{f'(x_k)} \le p_{k-1}.$$ -/
theorem levelMeasure_bounds_of_convex_neg_log {f : ℝ → ℝ}
    (hf_santi : StrictAntiOn f (Icc (0 : ℝ) 1))
    (hf_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < f x) (hf0 : f 0 = 1) (hf1 : f 1 = 0)
    (hf_c1 : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (hconv : ConvexOn ℝ (Ico (0 : ℝ) 1) (fun x ↦ -Real.log (f x)))
    {k : ℕ} (hk : 1 ≤ k) {x_k : ℝ} (hxk_mem : x_k ∈ Ioo (0 : ℝ) 1)
    (hxk_eq : f x_k = Real.exp (-(k : ℝ))) :
    let H : ℝ → ℝ := fun x ↦ -Real.log (f x)
    levelMeasure f k ≤ (deriv H x_k)⁻¹ ∧
      (deriv H x_k)⁻¹ = -Real.exp (-(k : ℝ)) / deriv f x_k ∧
      (deriv H x_k)⁻¹ ≤ levelMeasure f (k - 1) := by
  intro H
  have hH_smono : StrictMonoOn H (Ico (0 : ℝ) 1) := fun _ hx _ hy hxy ↦
    neg_lt_neg (Real.log_lt_log (hf_pos _ hy) (hf_santi (Ico_subset_Icc_self hx)
      (Ico_subset_Icc_self hy) hxy))
  have hex_pt : ∀ m : ℕ, ∃ x ∈ Ico (0 : ℝ) 1, H x = (m : ℝ) := fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, left_mem_Ico.mpr zero_lt_one, by simp [H, hf0]⟩
    · obtain ⟨x, ⟨hx, hfx⟩, _⟩ :=
        existsUnique_levelPoint_of_strictAnti hf_santi hf0 hf1 hf_c1.continuousOn hm
      exact ⟨x, Ioo_subset_Ico_self hx, by simp [H, hfx]⟩
  have hmeas_eq : ∀ (m : ℕ) (a b : ℝ), a ∈ Ico (0 : ℝ) 1 → b ∈ Ico (0 : ℝ) 1 →
      H a = (m : ℝ) → H b = (m : ℝ) + 1 → a < b ∧ levelMeasure f m = b - a :=
    fun m a b ha hb hHa hHb ↦ by
      have hab : a < b := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hba <;> [linarith; linarith [hH_smono hb ha hba]]
      refine ⟨hab, levelMeasure_eq_sub_of_bounds ha.1 hab.le hb.2
        (fun x hx ↦ ?_) (fun x hx _ _ ↦ ?_)⟩
      · have hxI : x ∈ Ico (0 : ℝ) 1 := ⟨le_trans ha.1 hx.1.le, lt_trans hx.2 hb.2⟩
        exact ⟨hHa ▸ (hH_smono ha hxI hx.1).le, hHb ▸ hH_smono hxI hb hx.2⟩
      · exact ⟨by by_contra h; push Not at h; linarith [hH_smono (Ioo_subset_Ico_self hx) ha h],
          by by_contra h; push Not at h; linarith [hH_smono hb (Ioo_subset_Ico_self hx) h]⟩
  obtain ⟨x_prev, hxp_mem, hHxp⟩ := hex_pt (k - 1)
  obtain ⟨x_next, hxn_mem, hHxn⟩ := hex_pt (k + 1)
  have hHxk : H x_k = (k : ℝ) := by simp [H, hxk_eq]
  have hprev_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hk, Nat.cast_one]; ring
  have hnext_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  obtain ⟨hlt_prev, hpm_prev⟩ := hmeas_eq (k - 1) x_prev x_k hxp_mem
    (Ioo_subset_Ico_self hxk_mem) hHxp (hHxk.trans hprev_eq)
  obtain ⟨hlt_next, hpm_cur⟩ := hmeas_eq k x_k x_next (Ioo_subset_Ico_self hxk_mem)
    hxn_mem hHxk (hHxn.trans hnext_eq)
  have hf_diff : DifferentiableAt ℝ f x_k := (hf_c1.differentiableOn (by norm_num)).differentiableAt
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxk_mem) Ioo_subset_Icc_self)
  have hH_hd : HasDerivAt H (-(deriv f x_k / f x_k)) x_k :=
    (hf_diff.hasDerivAt.log (hf_pos x_k (Ioo_subset_Ico_self hxk_mem)).ne').neg
  have hder_le : deriv H x_k ≤ (x_next - x_k)⁻¹ := by
    have h := hconv.deriv_le_slope (Ioo_subset_Ico_self hxk_mem) hxn_mem hlt_next
      hH_hd.differentiableAt
    rw [slope_def_field] at h
    change deriv H x_k ≤ (H x_next - H x_k) / (x_next - x_k) at h
    rw [hHxk, hHxn, hnext_eq, add_sub_cancel_left, one_div] at h
    exact h
  have hder_ge : (x_k - x_prev)⁻¹ ≤ deriv H x_k := by
    have h := hconv.slope_le_deriv hxp_mem (Ioo_subset_Ico_self hxk_mem) hlt_prev
      hH_hd.differentiableAt
    rw [slope_def_field] at h
    change (H x_k - H x_prev) / (x_k - x_prev) ≤ deriv H x_k at h
    rw [hHxk, hHxp, hprev_eq, add_sub_cancel_left, one_div] at h
    exact h
  have hder_pos : 0 < deriv H x_k := lt_of_lt_of_le (inv_pos.mpr (sub_pos.mpr hlt_prev)) hder_ge
  refine ⟨?_, ?_, ?_⟩
  · rw [hpm_cur, ← inv_inv (x_next - x_k)]; exact inv_anti₀ hder_pos hder_le
  · rw [hH_hd.deriv, hxk_eq, inv_neg, inv_div, neg_div]
  · rw [hpm_prev, ← inv_inv (x_k - x_prev)]
    exact inv_anti₀ (inv_pos.mpr (sub_pos.mpr hlt_prev)) hder_ge

end Papers.arxiv_2610_30382

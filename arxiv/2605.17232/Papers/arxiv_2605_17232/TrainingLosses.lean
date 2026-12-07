module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis, "Vocabulary-size-independent Convergence
   of Discrete Diffusion Models: adjoint equations induce the right space", arXiv:2605.17232
   (v5), https://arxiv.org/abs/2605.17232v5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Papers.arxiv_2605_17232.ForwardProcess

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Training Loss Bounds, Bregman Cubic Remainder, and Masked Prior Mismatch

Training-loss identities, Bregman divergence inequalities with cubic remainder, and masked prior
mismatch bounds on `Fin d → S` for `arXiv:2605.17232v5` under standard Lean axioms.

## Main results

* `Lemma E.2` (`main.tex:1194-1202`): `sum_productTokGenerator_uniform_incoming`,
  `integral_sum_uniformRateMatrix_le`, `sqrt_integral_sum_uniformRateMatrix_le`.
* `Lemma E.3` (`main.tex:1228-1234`), `Appendix H.2` (`main.tex:1943`):
  `productTokGenerator_masked_eq_ite_mem_successorFinset`,
  `sum_maskedRateMatrix_eq_sum_successorFinset`, `sum_nonMask_successor_eq_condExpect`.
* `Lemma E.4` (`main.tex:1247-1254`), `Eq. (57)` (`main.tex:1304`):
  `elementary_log_cubic_lt_of_ne_zero`,
  `elementary_log_cubic_bound`, `hasDerivAt_bregmanGen`, `bregmanDiv_eq_sub_deriv`,
  `bregmanDiv_nonneg`, `half_rel_sq_le_bregmanDiv_add_cubic`.
* `Lemma E.12` (`main.tex:1508-1527`), `Eq. (69)` (`main.tex:1521`):
  `wrsmLoss_le_two_seLoss_add_cubic_masked`, `integral_wrsm_Icc_le_wrsmLoss`.
* `Lemma E.14` (`main.tex:1595-1600`): `singleTokenMaskProb`,
  `ae_hasDerivAt_singleTokenMaskProb`, `forwardMarginal_masked_allMaskSeq_eq_pow`,
  `pow_singleTokenMaskProb_le_forwardMarginal_masked_allMaskSeq`,
  `tvDistVec_maskedBaseDist_eq`, `tvDistVec_forwardMarginal_masked_le`.

## References

* `main.tex` (`arXiv:2605.17232v5`).
-/

public section

namespace Papers.arxiv_2605_17232

open scoped BigOperators Matrix
open MeasureTheory Set

section UniformSumBound

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma productTokGenerator_uniform_symm (d : ℕ) (x y : Fin d → S) :
    productTokGenerator (uniformTokGenerator S) d y x =
      productTokGenerator (uniformTokGenerator S) d x y := by
  simp only [productTokGenerator_apply, ProbabilityTheory.liftGenerator_apply,
    uniformTokGenerator_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [eq_comm]

variable [Nonempty S]

/-- Incoming off-diagonal sum of `productTokGenerator (uniformTokGenerator S) d` at `x`. -/
theorem sum_productTokGenerator_uniform_incoming (d : ℕ) (x : Fin d → S) :
    ∑ y ∈ Finset.univ.erase x, productTokGenerator (uniformTokGenerator S) d y x =
      (d : ℝ) * ((Fintype.card S : ℝ) - 1) / (Fintype.card S : ℝ) := by
  have hsymm : ∑ y ∈ Finset.univ.erase x, productTokGenerator (uniformTokGenerator S) d y x =
      ∑ y ∈ Finset.univ.erase x, productTokGenerator (uniformTokGenerator S) d x y :=
    Finset.sum_congr rfl fun y _ ↦ productTokGenerator_uniform_symm d x y
  have hdep : ∑ y ∈ Finset.univ.erase x, productTokGenerator (uniformTokGenerator S) d x y =
      -productTokGenerator (uniformTokGenerator S) d x x :=
    (isMarkovGenerator_productTokGenerator
      (isMarkovGenerator_uniformTokGenerator (S := S)) d).departureRate_eq_neg_diag x
  have hdiag : productTokGenerator (uniformTokGenerator S) d x x =
      (d : ℝ) * ((Fintype.card S : ℝ)⁻¹ - 1) := by
    rw [productTokGenerator_def, ProbabilityTheory.productGenerator_apply_diag]
    simp only [uniformTokGenerator_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hs : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsymm, hdep, hdiag]; field_simp [hs]; ring

/-- The incoming off-diagonal sum of `productTokGenerator (uniformTokGenerator S) d` is `≤ d`. -/
theorem sum_productTokGenerator_uniform_incoming_le (d : ℕ) (x : Fin d → S) :
    ∑ y ∈ Finset.univ.erase x, productTokGenerator (uniformTokGenerator S) d y x ≤ d := by
  rw [sum_productTokGenerator_uniform_incoming, mul_div_assoc]
  have hs : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  exact (mul_le_mul_of_nonneg_left ((div_le_one hs).mpr (by linarith))
    (Nat.cast_nonneg d)).trans_eq (mul_one _)

private lemma sum_prob_mul_uniformRateMatrix_eq (d : ℕ) (β : ℝ → ℝ) (t : ℝ)
    {q : (Fin d → S) → ℝ} (hq : ProbabilityTheory.IsProbDist q) :
    ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x, q x * uniformRateMatrix S d β t y x =
      β t * ((d : ℝ) * ((Fintype.card S : ℝ) - 1) / (Fintype.card S : ℝ)) := by
  have hinner (x : Fin d → S) :
      ∑ y ∈ Finset.univ.erase x, q x * uniformRateMatrix S d β t y x =
        q x * (β t * ((d : ℝ) * ((Fintype.card S : ℝ) - 1) / (Fintype.card S : ℝ))) := by
    simp_rw [uniformRateMatrix_apply, ← mul_assoc, mul_comm (q x) (β t), mul_assoc,
      ← Finset.mul_sum, sum_productTokGenerator_uniform_incoming]
  simp_rw [hinner, ← Finset.sum_mul, hq.sum_eq_one, one_mul]

/-- Interval integrability of the incoming uniform transition flux on `0..T`. -/
theorem intervalIntegrable_sum_uniformRateMatrix (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint : IntervalIntegrable β volume 0 T) {p : ℝ → (Fin d → S) → ℝ}
    (hp : ∀ t ∈ Icc 0 T, ProbabilityTheory.IsProbDist (p t)) :
    IntervalIntegrable (fun t ↦ ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
      p t x * uniformRateMatrix S d β t y x) volume 0 T :=
  (hint.mul_const ((d : ℝ) * ((Fintype.card S : ℝ) - 1) / (Fintype.card S : ℝ))).congr fun t ht ↦
    (sum_prob_mul_uniformRateMatrix_eq d β t
      (hp t (Ioc_subset_Icc_self (uIoc_of_le hT ▸ ht)))).symm

/-- Time-integrated incoming uniform transition flux bound `≤ d * ∫_0^T β(t) dt`. -/
theorem integral_sum_uniformRateMatrix_le (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    {p : ℝ → (Fin d → S) → ℝ} (hp : ∀ t ∈ Icc 0 T, ProbabilityTheory.IsProbDist (p t)) :
    ∫ t in (0 : ℝ)..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
        p t x * uniformRateMatrix S d β t y x ≤ (d : ℝ) * ∫ t in (0 : ℝ)..T, β t := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hT
    (intervalIntegrable_sum_uniformRateMatrix d hT hint hp) (hint.const_mul d) fun t ht ↦ ?_
  rw [sum_prob_mul_uniformRateMatrix_eq d β t (hp t ht), mul_div_assoc]
  have hs : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((div_le_one hs).mpr (by linarith))
    (Nat.cast_nonneg d)) (hnn t ht)).trans_eq (by ring)

/-- Square-root training-loss prefactor bound under the uniform forward CTMC. -/
theorem sqrt_integral_sum_uniformRateMatrix_le (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
        forwardMarginal (uniformTokGenerator S) d β T p₀ t x * uniformRateMatrix S d β t y x) ≤
      Real.sqrt d * Real.sqrt (∫ t in (0 : ℝ)..T, β t) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
  exact Real.sqrt_le_sqrt (integral_sum_uniformRateMatrix_le d hT hnn hint fun t ht ↦
    isProbDist_forwardMarginal isMarkovGenerator_uniformTokGenerator d hT hint hp₀ ht.1)

omit [Nonempty S] in
/-- Symmetry of the off-diagonal uniform flux sum under swapping `q y` and `q x`. -/
theorem sum_uniformRateMatrix_swap_eq (d : ℕ) (β : ℝ → ℝ) (t : ℝ) (q : (Fin d → S) → ℝ) :
    ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x, q y * uniformRateMatrix S d β t y x =
      ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x, q x * uniformRateMatrix S d β t y x := by
  calc ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x, q y * uniformRateMatrix S d β t y x
      = ∑ x : Fin d → S, ∑ y : Fin d → S,
          if y ≠ x then q y * uniformRateMatrix S d β t y x else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_filter, Finset.filter_ne']
    _ = ∑ y : Fin d → S, ∑ x : Fin d → S,
          if x ≠ y then q y * uniformRateMatrix S d β t x y else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h : y = x
        · simp [h]
        · simp only [ne_eq, h, Ne.symm h, not_false_eq_true, ↓reduceIte, uniformRateMatrix_apply]
          rw [productTokGenerator_uniform_symm]
    _ = ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x, q x * uniformRateMatrix S d β t y x :=
        Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_filter, Finset.filter_ne']

/-- Full two-part uniform flux square-root identity and bound:
`√(∫_0^T ∑_x ∑_{y≠x} p_t(y) Q_t(y, x) dt) = √(∫_0^T ∑_x ∑_{y≠x} p_t(x) Q_t(y, x) dt)
 ≤ √d √‖β‖_1`. -/
theorem sqrt_integral_sum_uniformRateMatrix_eq_and_le (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
        forwardMarginal (uniformTokGenerator S) d β T p₀ t y * uniformRateMatrix S d β t y x) =
      Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
        forwardMarginal (uniformTokGenerator S) d β T p₀ t x * uniformRateMatrix S d β t y x) ∧
    Real.sqrt (∫ t in (0 : ℝ)..T, ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x,
        forwardMarginal (uniformTokGenerator S) d β T p₀ t x * uniformRateMatrix S d β t y x) ≤
      Real.sqrt d * Real.sqrt (∫ t in (0 : ℝ)..T, β t) :=
  ⟨congrArg Real.sqrt (intervalIntegral.integral_congr fun t _ ↦
      sum_uniformRateMatrix_swap_eq d β t _),
    sqrt_integral_sum_uniformRateMatrix_le d hT hnn hint hp₀⟩

end UniformSumBound

section MaskedReindexing

/-- For `x ≠ y`, `productTokGenerator (maskedTokGenerator S m) d y x` equals `1` on
`successorFinset m d y` and `0` otherwise. -/
theorem productTokGenerator_masked_eq_ite_mem_successorFinset {S : Type*} [DecidableEq S]
    (m : S) (d : ℕ) {x y : Fin d → S} (hxy : x ≠ y) :
    productTokGenerator (maskedTokGenerator S m) d y x =
      if x ∈ successorFinset m d y then 1 else 0 := by
  by_cases hx : x ∈ successorFinset m d y
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
    obtain ⟨i, hother, hxm, hym⟩ := (mem_successorFinset_iff m d y x).mp hx
    have hx_upd : x = Function.update y i m := by
      ext j; by_cases hj : j = i
      · subst hj; simp [hxm]
      · rw [Function.update_of_ne hj, hother j hj]
    rw [hx_upd, productTokGenerator_update_ne _ _ y i hym.symm, maskedTokGenerator_apply]
    simp [hym]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
    by_cases hd : hammingDist y x = 1
    · obtain ⟨i, ⟨hyxi, hother, hgen⟩, _⟩ :=
        productTokGenerator_eq_of_hammingDist_eq_one (maskedTokGenerator S m) d hd
      have hxim : x i ≠ m := fun hxm ↦ hx ((mem_successorFinset_iff m d y x).mpr
        ⟨i, fun j hj ↦ (hother j hj).symm, hxm, fun hym ↦ hyxi (hym.trans hxm.symm)⟩)
      rw [hgen, maskedTokGenerator_apply]; simp [hxim, hyxi]
    · exact productTokGenerator_eq_zero_of_hammingDist_ne_one _ d hxy.symm hd

/-- Off-diagonal masked transition sums re-index over `y ≠ allMaskSeq m d` and
`x ∈ successorFinset m d y`. -/
theorem sum_maskedRateMatrix_eq_sum_successorFinset {S : Type*} [Fintype S] [DecidableEq S]
    (m : S) (d : ℕ) (β : ℝ → ℝ) (t : ℝ) (h : (Fin d → S) → (Fin d → S) → ℝ) :
    ∑ y : Fin d → S, ∑ x ∈ Finset.univ.erase y, maskedRateMatrix m d β t y x * h x y =
      ∑ y ∈ Finset.univ.erase (allMaskSeq m d), ∑ x ∈ successorFinset m d y, β t * h x y := by
  have hinner (y : Fin d → S) : ∑ x ∈ Finset.univ.erase y, maskedRateMatrix m d β t y x * h x y =
      ∑ x ∈ successorFinset m d y, β t * h x y := by
    have hcongr : ∑ x ∈ Finset.univ.erase y, maskedRateMatrix m d β t y x * h x y =
        ∑ x ∈ Finset.univ.erase y, if x ∈ successorFinset m d y then β t * h x y else 0 :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [maskedRateMatrix_apply,
          productTokGenerator_masked_eq_ite_mem_successorFinset m d (Finset.ne_of_mem_erase hx)]
        split_ifs <;> ring
    rw [hcongr, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨ne_of_mem_successorFinset hx, hx⟩⟩
  simp_rw [hinner, ← Finset.sum_erase_add _ _ (Finset.mem_univ (allMaskSeq m d)),
    successorFinset_allMaskSeq, Finset.sum_empty, add_zero]

/-- Swapped off-diagonal masked transition sums re-index over `y ≠ allMaskSeq m d` and
`x ∈ successorFinset m d y`. -/
theorem sum_maskedRateMatrix_swap_eq_sum_successorFinset {S : Type*} [Fintype S] [DecidableEq S]
    (m : S) (d : ℕ) (β : ℝ → ℝ) (t : ℝ) (h : (Fin d → S) → (Fin d → S) → ℝ) :
    ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x, maskedRateMatrix m d β t y x * h x y =
      ∑ y ∈ Finset.univ.erase (allMaskSeq m d), ∑ x ∈ successorFinset m d y, β t * h x y := by
  rw [← sum_maskedRateMatrix_eq_sum_successorFinset]
  have hl (z : Fin d → S) (f : (Fin d → S) → ℝ) :
      ∑ w ∈ Finset.univ.erase z, f w = ∑ w : Fin d → S, if w = z then 0 else f w := by
    rw [← Finset.sum_erase_add Finset.univ (fun w ↦ if w = z then 0 else f w) (Finset.mem_univ z)]
    simp only [↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun w hw ↦
      (ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hw) h).elim).symm
  simp_rw [hl]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by simp [eq_comm]

/-- Conditional non-mask expectation identity over single-mask successor sets. -/
theorem sum_nonMask_successor_eq_condExpect {S : Type*} [Fintype S] [DecidableEq S] (m : S)
    (d : ℕ) {p : (Fin d → S) → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (g : (Fin d → S) → (Fin d → S) → ℝ) :
    ∑ y ∈ Finset.univ.erase (allMaskSeq m d), ∑ x ∈ successorFinset m d y, p y * g x y =
      (1 - p (allMaskSeq m d)) *
        ∑ y : Fin d → S, condNonMaskDist p m y * ∑ x ∈ successorFinset m d y, g x y := by
  by_cases hm : p (allMaskSeq m d) = 1
  · have hsum : ∑ y ∈ Finset.univ.erase (allMaskSeq m d), p y = 0 := by
      linarith [Finset.sum_erase_add Finset.univ p (Finset.mem_univ (allMaskSeq m d)),
        hp.sum_eq_one]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hp.nonneg y).mp hsum
    rw [hm, sub_self, zero_mul]
    exact Finset.sum_eq_zero fun y hy ↦ Finset.sum_eq_zero fun x _ ↦ by rw [hzero y hy, zero_mul]
  · have hden : 1 - p (allMaskSeq m d) ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
    rw [(Finset.sum_erase_add Finset.univ
      (fun y : Fin d → S ↦ condNonMaskDist p m y * ∑ x ∈ successorFinset m d y, g x y)
      (Finset.mem_univ (allMaskSeq m d))).symm]
    simp only [condNonMaskDist_apply, ↓reduceIte, zero_mul, add_zero]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hy) h).elim, ← mul_assoc,
      mul_div_cancel₀ _ hden, Finset.mul_sum]

end MaskedReindexing

section ElementaryLogBound

private lemma hasDerivAt_cubic_aux2 (c : ℝ) {x : ℝ} (hx : 1 - x ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ 2 * c * u - 1 + ((1 - u) ^ 2)⁻¹)
      (2 * c + 2 * ((1 - x) ^ 3)⁻¹) x := by
  have hlin : HasDerivAt (fun u : ℝ ↦ 2 * c * u - 1) (2 * c) x :=
    (((hasDerivAt_id' x).const_mul (2 * c)).sub_const 1).congr_deriv (by ring)
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  have hsq : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2) (-2 * (1 - x)) x :=
    (h1.pow 2).congr_deriv (by ring)
  exact hlin.add ((hsq.inv (pow_ne_zero 2 hx)).congr_deriv (by field_simp [hx]))

private lemma hasDerivAt_cubic_aux1 (c : ℝ) {x : ℝ} (hx : 1 - x ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ c * u ^ 2 - u - 1 + (1 - u)⁻¹)
      (2 * c * x - 1 + ((1 - x) ^ 2)⁻¹) x := by
  have hq : HasDerivAt (fun u : ℝ ↦ c * u ^ 2 - u - 1) (2 * c * x - 1) x :=
    (((((hasDerivAt_id' x).pow 2).const_mul c).fun_sub (hasDerivAt_id' x)).sub_const 1).congr_deriv
      (by ring)
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  exact hq.add ((h1.inv hx).congr_deriv (by field_simp [hx]))

private lemma hasDerivAt_cubic_aux0 (c : ℝ) {x : ℝ} (hx : 1 - x ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ c * u ^ 3 / 3 - u ^ 2 / 2 - u - Real.log (1 - u))
      (c * x ^ 2 - x - 1 + (1 - x)⁻¹) x := by
  have h3 := (((hasDerivAt_id' x).pow 3).const_mul (c / 3)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u : ℝ ↦ show c * u ^ 3 / 3 = c / 3 * u ^ 3 by ring)
  have h2 := (((hasDerivAt_id' x).pow 2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u : ℝ ↦ show u ^ 2 / 2 = (1 / 2 : ℝ) * u ^ 2 by ring)
  have hp : HasDerivAt (fun u : ℝ ↦ c * u ^ 3 / 3 - u ^ 2 / 2 - u) (c * x ^ 2 - x - 1) x :=
    ((h3.fun_sub h2).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  exact (hp.fun_sub (h1.log hx)).congr_deriv (by field_simp [hx]; ring)

private lemma strictMonoOn_Icc_of_hasDerivAt {a b : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Ioo a b, 0 < f' x) :
    StrictMonoOn f (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hd x (Ioo_subset_Icc_self hx)).deriv]; exact hpos x hx

private lemma strictAntiOn_Icc_of_hasDerivAt {a b : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ Ioo a b, f' x < 0) :
    StrictAntiOn f (Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hd x (Ioo_subset_Icc_self hx)).deriv]; exact hneg x hx

/-- Strict third-order logarithmic inequality on `[-1/2, 1/2] \ {0}`. -/
theorem elementary_log_cubic_lt_of_ne_zero {u : ℝ} (hu : |u| ≤ 1 / 2) (hne : u ≠ 0) :
    u ^ 2 / 2 + u + Real.log (1 - u) < 2 * |u| ^ 3 / 3 := by
  obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hu
  rcases lt_or_gt_of_ne hne with hu_neg | hu_pos
  · have hm₂ := strictAntiOn_Icc_of_hasDerivAt (a := -(1 / 2)) (b := 0)
      (fun x hx ↦ hasDerivAt_cubic_aux2 (-2) (by linarith [hx.2])) fun x hx ↦ by
        linarith [inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [hx.2]) : (1 : ℝ) ≤ (1 - x) ^ 3)]
    have hm₁ := strictMonoOn_Icc_of_hasDerivAt (a := -(1 / 2)) (b := 0)
      (fun x hx ↦ hasDerivAt_cubic_aux1 (-2) (by linarith [hx.2])) fun x hx ↦ by
        linarith [hm₂ (Ioo_subset_Icc_self hx) ⟨by norm_num, le_rfl⟩ hx.2,
          show 2 * (-2 : ℝ) * 0 - 1 + ((1 - 0) ^ 2)⁻¹ = 0 by norm_num]
    have hm₀ := strictAntiOn_Icc_of_hasDerivAt (a := -(1 / 2)) (b := 0)
      (fun x hx ↦ hasDerivAt_cubic_aux0 (-2) (by linarith [hx.2])) fun x hx ↦ by
        linarith [hm₁ (Ioo_subset_Icc_self hx) ⟨by norm_num, le_rfl⟩ hx.2,
          show (-2 : ℝ) * 0 ^ 2 - 0 - 1 + (1 - 0)⁻¹ = 0 by norm_num]
    have hu0 := hm₀ ⟨hu_lo, hu_neg.le⟩ ⟨by norm_num, le_rfl⟩ hu_neg
    linarith [show (-2 : ℝ) * 0 ^ 3 / 3 - 0 ^ 2 / 2 - 0 - Real.log (1 - 0) = 0 by simp,
      show |u| ^ 3 = -u ^ 3 by rw [abs_of_neg hu_neg]; ring]
  · have hm₂ := strictMonoOn_Icc_of_hasDerivAt (a := 0) (b := 1 / 2)
      (fun x hx ↦ hasDerivAt_cubic_aux2 2 (by linarith [hx.2])) fun x hx ↦ by
        have hx1 : 0 < 1 - x := by linarith [hx.2]
        positivity
    have hm₁ := strictMonoOn_Icc_of_hasDerivAt (a := 0) (b := 1 / 2)
      (fun x hx ↦ hasDerivAt_cubic_aux1 2 (by linarith [hx.2])) fun x hx ↦ by
        linarith [hm₂ ⟨le_rfl, by norm_num⟩ (Ioo_subset_Icc_self hx) hx.1,
          show 2 * (2 : ℝ) * 0 - 1 + ((1 - 0) ^ 2)⁻¹ = 0 by norm_num]
    have hm₀ := strictMonoOn_Icc_of_hasDerivAt (a := 0) (b := 1 / 2)
      (fun x hx ↦ hasDerivAt_cubic_aux0 2 (by linarith [hx.2])) fun x hx ↦ by
        linarith [hm₁ ⟨le_rfl, by norm_num⟩ (Ioo_subset_Icc_self hx) hx.1,
          show (2 : ℝ) * 0 ^ 2 - 0 - 1 + (1 - 0)⁻¹ = 0 by norm_num]
    have hu0 := hm₀ ⟨le_rfl, by norm_num⟩ ⟨hu_pos.le, hu_hi⟩ hu_pos
    linarith [show (2 : ℝ) * 0 ^ 3 / 3 - 0 ^ 2 / 2 - 0 - Real.log (1 - 0) = 0 by simp,
      show |u| ^ 3 = u ^ 3 by rw [abs_of_pos hu_pos]]

/-- Elementary third-order logarithmic inequality on `[-1/2, 1/2]`. -/
theorem elementary_log_cubic_bound {u : ℝ} (hu : |u| ≤ 1 / 2) :
    u ^ 2 / 2 + u + Real.log (1 - u) ≤ 2 * |u| ^ 3 / 3 := by
  by_cases h0 : u = 0
  · subst h0; simp
  · exact (elementary_log_cubic_lt_of_ne_zero hu h0).le

end ElementaryLogBound

section BregmanCubic

/-- For every `a ≠ 0`, `bregmanGen` (`φ(a) = a log a - a`) has derivative `log a` at `a`. -/
theorem hasDerivAt_bregmanGen {a : ℝ} (ha : a ≠ 0) : HasDerivAt bregmanGen (Real.log a) a := by
  rw [funext bregmanGen_def]
  exact (((hasDerivAt_id' a).mul (Real.hasDerivAt_log ha)).fun_sub
    (hasDerivAt_id' a)).congr_deriv (by rw [mul_inv_cancel₀ ha]; ring)

/-- Canonical Bregman identity `D_φ(s, sTil) = φ(s) - φ(sTil) - φ'(sTil)(s - sTil)` for `0 < s`
and `0 < sTil`. -/
theorem bregmanDiv_eq_sub_deriv {s sTil : ℝ} (hs : 0 < s) (hsTil : 0 < sTil) :
    bregmanDiv s sTil = bregmanGen s - bregmanGen sTil - Real.log sTil * (s - sTil) := by
  rw [bregmanDiv_def, bregmanGen_def, bregmanGen_def, Real.log_div hs.ne' hsTil.ne']; ring

@[simp, grind =]
theorem bregmanDiv_zero_left (sTil : ℝ) : bregmanDiv 0 sTil = sTil := by simp [bregmanDiv_def]

/-- `bregmanDiv s sTil` is nonnegative for all `0 ≤ s` and `0 < sTil`. -/
theorem bregmanDiv_nonneg {s sTil : ℝ} (hs : 0 ≤ s) (hsTil : 0 < sTil) : 0 ≤ bregmanDiv s sTil := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [hsTil.le]
  · rw [bregmanDiv_def]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hsTil hs_pos)
    rw [Real.log_div hsTil.ne' hs_pos.ne', ← neg_sub, ← Real.log_div hs_pos.ne' hsTil.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left (show 1 - sTil / s ≤ Real.log (s / sTil) by linarith)
      hs_pos.le
    linarith [show s * (1 - sTil / s) = s - sTil by field_simp [hs_pos.ne']]

/-- Quadratic relative-error lower bound for `bregmanDiv` with positive cubic remainder when
`0 < s` and `sTil ∈ [s / 2, 3 * s / 2]`. -/
theorem half_rel_sq_le_bregmanDiv_add_cubic {s sTil : ℝ} (hs : 0 < s)
    (hsTil : sTil ∈ Icc (s / 2) (3 * s / 2)) :
    s / 2 * (1 - sTil / s) ^ 2 ≤ bregmanDiv s sTil + 2 * |s - sTil| ^ 3 / (3 * s ^ 2) := by
  let u : ℝ := (s - sTil) / s
  have hs_ne : s ≠ 0 := hs.ne'
  have hsTil_pos : 0 < sTil := by linarith [hsTil.1]
  have habs : |s - sTil| ≤ s / 2 := abs_le.mpr ⟨by linarith [hsTil.2], by linarith [hsTil.1]⟩
  have hu : |u| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]; linarith
  have h1u : 1 - u = sTil / s := by simp only [u]; field_simp [hs_ne]; ring
  have hlog : Real.log (1 - u) = -Real.log (s / sTil) := by
    rw [h1u, Real.log_div hsTil_pos.ne' hs_ne, Real.log_div hs_ne hsTil_pos.ne']; ring
  have hmul := mul_le_mul_of_nonneg_left (elementary_log_cubic_bound hu) hs.le
  have hlhs : s * (u ^ 2 / 2 + u + Real.log (1 - u)) =
      s / 2 * (1 - sTil / s) ^ 2 - bregmanDiv s sTil := by
    rw [bregmanDiv_def, hlog]; simp only [u]; field_simp [hs_ne]; ring
  have hrhs : s * (2 * |u| ^ 3 / 3) = 2 * |s - sTil| ^ 3 / (3 * s ^ 2) := by
    simp only [u, abs_div, abs_of_pos hs]; field_simp [hs_ne]
  linarith

end BregmanCubic

section MaskedWRSMLoss

private lemma wrsm_se_scalar_bounds {px py q b r : ℝ} (hpx : 0 ≤ px) (hpy : 0 ≤ py)
    (hpy1 : py ≤ 1) (hq : 0 ≤ q) (hqb : q ≤ b) (hb : 0 ≤ b)
    (hr : 0 < px * q → r ∈ Icc ((py / px) / 2) (3 * (py / px) / 2)) :
    0 ≤ px * (q * bregmanDiv (py / px) r) ∧
      px * (q * bregmanDiv (py / px) r) ≤ (3 / 2 : ℝ) * b ∧
      px * (q * (py / px) * (1 - r / (py / px)) ^ 2) ≤ b := by
  rcases eq_or_lt_of_le (mul_nonneg hpx hq) with hw0 | hw_pos
  · have hz1 : px * (q * bregmanDiv (py / px) r) = 0 := by rw [← mul_assoc, ← hw0, zero_mul]
    have hz2 : px * (q * (py / px) * (1 - r / (py / px)) ^ 2) = 0 := by
      rw [show px * (q * (py / px) * (1 - r / (py / px)) ^ 2) =
        (px * q) * ((py / px) * (1 - r / (py / px)) ^ 2) by ring, ← hw0, zero_mul]
    rw [hz1, hz2]; exact ⟨le_rfl, by linarith, hb⟩
  · have hmem := hr hw_pos
    have hs_nn : 0 ≤ py / px := div_nonneg hpy hpx
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · rw [← hs0, show r = 0 by linarith [hmem.1, hmem.2, hs0], bregmanDiv_self]
      simp only [mul_zero, div_zero, sub_zero, one_pow, mul_one]; exact ⟨le_rfl, by linarith, hb⟩
    · have hpx_pos : 0 < px := pos_of_mul_pos_left hw_pos hq
      have hr_pos : 0 < r := by linarith [hmem.1]
      have hps : px * (py / px) = py := mul_div_cancel₀ py hpx_pos.ne'
      have hratio : (py / px) / r ≤ 2 := by rw [div_le_iff₀ hr_pos]; linarith [hmem.1]
      have hlog_le : Real.log ((py / px) / r) ≤ 1 :=
        (Real.log_le_sub_one_of_pos (div_pos hs_pos hr_pos)).trans (by linarith)
      have hb_le : bregmanDiv (py / px) r ≤ (3 / 2 : ℝ) * (py / px) := by
        rw [bregmanDiv_def]; linarith [mul_le_mul_of_nonneg_left hlog_le hs_pos.le, hmem.2]
      have hlo : 1 / 2 ≤ r / (py / px) := (le_div_iff₀ hs_pos).mpr (by linarith [hmem.1])
      have hhi : r / (py / px) ≤ 3 / 2 := (div_le_iff₀ hs_pos).mpr (by linarith [hmem.2])
      have hsq : (1 - r / (py / px)) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_le]; exact ⟨by linarith, by linarith⟩
      have hqpy : q * py ≤ b := (mul_le_mul hqb hpy1 hpy hb).trans_eq (mul_one b)
      refine ⟨mul_nonneg hpx (mul_nonneg hq (bregmanDiv_nonneg hs_nn hr_pos)), ?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb_le hq) hpx
        rw [show px * (q * ((3 / 2 : ℝ) * (py / px))) =
          (3 / 2 : ℝ) * (q * (px * (py / px))) by ring, hps] at h1; linarith
      · rw [show px * (q * (py / px) * (1 - r / (py / px)) ^ 2) =
          (q * (px * (py / px))) * (1 - r / (py / px)) ^ 2 by ring, hps]
        exact (mul_le_mul hqpy hsq (sq_nonneg _) hb).trans_eq (mul_one b)

private lemma wrsm_scalar_le_two_se_add_cubic {px py q r : ℝ} (hpx : 0 ≤ px) (hpy : 0 ≤ py)
    (hq : 0 ≤ q) (hsupp : 0 < q → 0 < py → 0 < px)
    (hr : 0 < px * q → r ∈ Icc ((py / px) / 2) (3 * (py / px) / 2)) :
    px * (q * (py / px) * (1 - r / (py / px)) ^ 2) ≤ 2 * (px * (q * bregmanDiv (py / px) r)) +
      (4 / 3 : ℝ) * (q * (py * (|py / px - r| ^ 3 / (py / px) ^ 3))) := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simp
  · rcases eq_or_lt_of_le hpy with rfl | hpy_pos
    · rcases eq_or_lt_of_le hpx with rfl | hpx_pos
      · simp
      · have hmem := hr (mul_pos hpx_pos hq_pos)
        simp [show r = 0 by linarith [hmem.1, hmem.2, zero_div px]]
    · have hpx_pos : 0 < px := hsupp hq_pos hpy_pos
      have hs_pos : 0 < py / px := div_pos hpy_pos hpx_pos
      have hmul := mul_le_mul_of_nonneg_left
        (half_rel_sq_le_bregmanDiv_add_cubic hs_pos (hr (mul_pos hpx_pos hq_pos)))
        (mul_nonneg zero_le_two (mul_pos hpx_pos hq_pos).le)
      have hps : px * (py / px) = py := mul_div_cancel₀ py hpx_pos.ne'
      have hcube : (2 * (px * q)) * (2 * |py / px - r| ^ 3 / (3 * (py / px) ^ 2)) =
          (4 / 3 : ℝ) * (q * (py * (|py / px - r| ^ 3 / (py / px) ^ 3))) := by
        rw [← hps]; field_simp [hs_pos.ne']; ring
      linarith

private lemma cubic_scalar_le {b py s r : ℝ} (hb : 0 ≤ b) (hpy0 : 0 ≤ py) (hpy1 : py ≤ 1)
    (hs : 0 ≤ s) (hsupp : 0 < b → 0 < py → 0 < s ∧ r ∈ Icc (s / 2) (3 * s / 2)) :
    b * (py * (|s - r| ^ 3 / s ^ 3)) ≤ b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  · rcases eq_or_lt_of_le hpy0 with rfl | hpy_pos
    · simp [hb_pos.le]
    · obtain ⟨hs_pos, hr1, hr2⟩ := hsupp hb_pos hpy_pos
      have hdiv : |s - r| ^ 3 / s ^ 3 ≤ 1 := (div_le_one (pow_pos hs_pos 3)).mpr
        (pow_le_pow_left₀ (abs_nonneg (s - r)) (abs_le.mpr ⟨by linarith, by linarith⟩) 3)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hpy1 hdiv
        (div_nonneg (pow_nonneg (abs_nonneg _) 3) (pow_nonneg hs 3)) zero_le_one)
        hb_pos.le).trans_eq (by ring)

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma ae_masked_support_pos (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x y : Fin d → S, x ∈ successorFinset m d y →
      0 < β t → 0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x ∧
        0 < maskedRateMatrix m d β t y x := by
  have hae_zero : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ≤ tStar β T → β t = 0 := by
    have hz := ae_eq_zero_of_le_tStar hT hnn hint
    rw [ae_restrict_iff' measurableSet_Icc] at hz ⊢
    filter_upwards [hz] with t ht htT htle using ht ⟨htT.1, htle⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_zero] with t ht hzero x y hx hβ_pos hpy
  have hlt : tStar β T < t := by by_contra hle; push Not at hle; linarith [hzero hle]
  have hxy : x ≠ y := ne_of_mem_successorFinset hx
  have hgen : 0 < productTokGenerator (maskedTokGenerator S m) d y x := by
    rw [productTokGenerator_masked_eq_ite_mem_successorFinset m d hxy,
      ite_eq_left_iff.mpr fun h ↦ (h hx).elim]; exact zero_lt_one
  have hc : 0 < 1 - Real.exp (-∫ u in (0 : ℝ)..t, β u) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (pos_integral_of_tStar_lt hT hnn hint ⟨hlt, ht.2⟩)))
  refine ⟨lt_of_lt_of_le (mul_pos hc hpy) (forwardMarginal_masked_ge_mul_of_pos_gen m d hT hnn
    hint (fun z ↦ hp₀.nonneg z) ht.1 ht.2 hxy hgen), ?_⟩
  rw [maskedRateMatrix_apply]; exact mul_pos hβ_pos hgen

omit [Fintype S] in
private lemma maskedRate_bounds (m : S) (d : ℕ) {β : ℝ → ℝ} {t : ℝ} (hβ : 0 ≤ β t)
    {x y : Fin d → S} (hxy : x ≠ y) :
    0 ≤ maskedRateMatrix m d β t y x ∧ maskedRateMatrix m d β t y x ≤ β t := by
  rw [maskedRateMatrix_apply, productTokGenerator_masked_eq_ite_mem_successorFinset m d hxy]
  split_ifs <;> exact ⟨by linarith, by linarith⟩

private lemma masked_meas_setup (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint : IntervalIntegrable β volume 0 T) (p₀ : (Fin d → S) → ℝ) :
    let p := forwardMarginal (maskedTokGenerator S m) d β T p₀
    IntegrableOn β (Icc 0 T) ∧
      (∀ z, AEStronglyMeasurable (fun t ↦ p t z) (volume.restrict (Icc 0 T))) ∧
      (∀ x y, AEStronglyMeasurable (fun t ↦ p t y / p t x) (volume.restrict (Icc 0 T))) ∧
      (∀ y x, AEStronglyMeasurable (fun t ↦ maskedRateMatrix m d β t y x)
        (volume.restrict (Icc 0 T))) := by
  have hint_β := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hint
  have hp_meas (z : Fin d → S) : AEStronglyMeasurable
      (fun t ↦ forwardMarginal (maskedTokGenerator S m) d β T p₀ t z) (volume.restrict (Icc 0 T)) :=
    (continuousOn_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT hint p₀
      z).aestronglyMeasurable measurableSet_Icc
  refine ⟨hint_β, hp_meas, fun x y ↦ (hp_meas y).div₀ (hp_meas x), fun y x ↦ ?_⟩
  simp_rw [maskedRateMatrix_apply]; exact hint_β.aestronglyMeasurable.mul aestronglyMeasurable_const

private lemma intervalIntegrable_masked_sum {d : ℕ} {T C : ℝ} (hT : 0 ≤ T) {β : ℝ → ℝ}
    (hint : IntervalIntegrable β volume 0 T) {f : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hmeas : ∀ x y, x ≠ y → AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Icc 0 T)))
    (hbdd : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ f t x y ∧ f t x y ≤ C * β t) :
    IntervalIntegrable (fun t ↦ ∑ x : Fin d → S, ∑ y ∈ Finset.univ.erase x, f t x y)
      volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  have hint_β := ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hint).const_mul C
  refine integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y hy ↦ ?_
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  refine hint_β.mono' (hmeas x y hxy) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (hbdd t ht x y hxy).1]; exact (hbdd t ht x y hxy).2

private lemma cubicRemainder_integrand_eq (m : S) (d : ℕ) (β : ℝ → ℝ) (t : ℝ)
    {q : (Fin d → S) → ℝ} (hq : ProbabilityTheory.IsProbDist q)
    (r : (Fin d → S) → (Fin d → S) → ℝ) :
    β t * (1 - q (allMaskSeq m d)) * ∑ y : Fin d → S, condNonMaskDist q m y *
        ∑ x ∈ successorFinset m d y, |discreteScore q x y - r x y| ^ 3 / (discreteScore q x y) ^ 3 =
      ∑ y ∈ Finset.univ.erase (allMaskSeq m d), ∑ x ∈ successorFinset m d y,
        β t * (q y * (|discreteScore q x y - r x y| ^ 3 / (discreteScore q x y) ^ 3)) := by
  rw [mul_assoc, ← sum_nonMask_successor_eq_condExpect m d hq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [Finset.mul_sum]

private lemma wrsm_integrand_nonneg (m : S) (d : ℕ) {β : ℝ → ℝ} {t : ℝ} (hβ : 0 ≤ β t)
    {q : (Fin d → S) → ℝ} (hq : ProbabilityTheory.IsProbDist q)
    (r : (Fin d → S) → (Fin d → S) → ℝ) :
    0 ≤ ∑ x : Fin d → S, q x * ∑ y ∈ Finset.univ.erase x, maskedRateMatrix m d β t y x *
      discreteScore q x y * (1 - r x y / discreteScore q x y) ^ 2 := by
  simp_rw [discreteScore_apply]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hq.nonneg x) (Finset.sum_nonneg fun y hy ↦
    mul_nonneg (mul_nonneg (maskedRate_bounds m d hβ (Finset.ne_of_mem_erase hy).symm).1
      (div_nonneg (hq.nonneg y) (hq.nonneg x))) (sq_nonneg _))

/-- `wrsmLoss` under `maskedRateMatrix` is nonnegative on `[0, T]` when `0 ≤ T` and `β ≥ 0`. -/
theorem wrsmLoss_masked_nonneg (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    (sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ) :
    0 ≤ wrsmLoss (maskedRateMatrix m d β) (forwardMarginal (maskedTokGenerator S m) d β T p₀)
      (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T := by
  rw [wrsmLoss_def]; exact intervalIntegral.integral_nonneg hT fun t ht ↦
    wrsm_integrand_nonneg m d (hnn t ht) (isProbDist_forwardMarginal
      (isMarkovGenerator_maskedTokGenerator m) d hT hint hp₀ ht.1) (sTil t)

/-- `cubicRemainderLoss` is nonnegative on `[0, T]` when `0 ≤ T` and `β ≥ 0`. -/
theorem cubicRemainderLoss_masked_nonneg (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    (sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ) :
    0 ≤ cubicRemainderLoss m d β (forwardMarginal (maskedTokGenerator S m) d β T p₀)
      (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T := by
  rw [cubicRemainderLoss_def]; simp_rw [discreteScore_apply]
  refine intervalIntegral.integral_nonneg hT fun t ht ↦ ?_
  have hpt := isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT hint hp₀ ht.1
  have h1p := sub_nonneg.mpr (hpt.le_one (allMaskSeq m d))
  refine mul_nonneg (mul_nonneg (hnn t ht) h1p) (Finset.sum_nonneg fun y _ ↦ ?_)
  have hcond : 0 ≤ condNonMaskDist (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) m y := by
    rw [condNonMaskDist_apply]; split_ifs; exacts [le_rfl, div_nonneg (hpt.nonneg y) h1p]
  exact mul_nonneg hcond (Finset.sum_nonneg fun x _ ↦ div_nonneg (pow_nonneg (abs_nonneg _) 3)
    (pow_nonneg (div_nonneg (hpt.nonneg y) (hpt.nonneg x)) 3))

/-- `seLoss` under `maskedRateMatrix` is nonnegative on `[0, T]` under the score-ratio bound. -/
theorem seLoss_masked_nonneg (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)) :
    0 ≤ seLoss (maskedRateMatrix m d β) (forwardMarginal (maskedTokGenerator S m) d β T p₀)
      (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T := by
  rw [seLoss_def]; simp_rw [discreteScore_apply, Finset.mul_sum]
  refine intervalIntegral.integral_nonneg hT fun t ht ↦ Finset.sum_nonneg fun x _ ↦
    Finset.sum_nonneg fun y hy ↦ ?_
  have hpt := isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT hint hp₀ ht.1
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  obtain ⟨hQ_nn, hQ_le⟩ := maskedRate_bounds m d (hnn t ht) hxy
  exact (wrsm_se_scalar_bounds (hpt.nonneg x) (hpt.nonneg y) (hpt.le_one y) hQ_nn hQ_le
    (hnn t ht) fun hw ↦ by simpa only [discreteScore_apply] using hsTil_bdd t ht x y hxy hw).1

/-- Interval integrability of the masked WRSM integrand on `0..T` under the score-ratio bound. -/
theorem intervalIntegrable_wrsm_masked (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)) :
    IntervalIntegrable (fun t ↦ ∑ x : Fin d → S,
      forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * ∑ y ∈ Finset.univ.erase x,
        maskedRateMatrix m d β t y x *
          discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y *
          (1 - sTil t x y /
            discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y) ^ 2)
      volume 0 T := by
  simp_rw [discreteScore_apply, Finset.mul_sum]
  obtain ⟨_, hp_meas, hs_meas, hQ_meas⟩ := masked_meas_setup m d hT hint p₀
  refine intervalIntegrable_masked_sum (C := 1) hT hint
    (fun x y _ ↦ (hp_meas x).mul (((hQ_meas y x).mul (hs_meas x y)).mul
      (((aestronglyMeasurable_const (b := (1 : ℝ))).sub
        ((hsTil_meas x y).div₀ (hs_meas x y))).pow 2))) fun t ht x y hxy ↦ ?_
  have hpt := isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT hint hp₀ ht.1
  obtain ⟨hQ_nn, hQ_le⟩ := maskedRate_bounds m d (hnn t ht) hxy
  exact ⟨mul_nonneg (hpt.nonneg x) (mul_nonneg (mul_nonneg hQ_nn
    (div_nonneg (hpt.nonneg y) (hpt.nonneg x))) (sq_nonneg _)),
    ((wrsm_se_scalar_bounds (hpt.nonneg x) (hpt.nonneg y) (hpt.le_one y) hQ_nn hQ_le (hnn t ht)
      fun hw ↦ by simpa only [discreteScore_apply] using hsTil_bdd t ht x y hxy hw).2.2).trans_eq
      (one_mul _).symm⟩

/-- Interval integrability of the masked score-entropy integrand on `0..T`. -/
theorem intervalIntegrable_se_masked (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)) :
    IntervalIntegrable (fun t ↦ ∑ x : Fin d → S,
      forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * ∑ y ∈ Finset.univ.erase x,
        maskedRateMatrix m d β t y x *
          bregmanDiv (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y)
            (sTil t x y)) volume 0 T := by
  simp_rw [discreteScore_apply, Finset.mul_sum]
  obtain ⟨_, hp_meas, hs_meas, hQ_meas⟩ := masked_meas_setup m d hT hint p₀
  refine intervalIntegrable_masked_sum (C := 3 / 2) hT hint (fun x y _ ↦ ?_) fun t ht x y hxy ↦ ?_
  · have hlog := (Real.measurable_log.comp_aemeasurable
      ((hs_meas x y).div₀ (hsTil_meas x y)).aemeasurable).aestronglyMeasurable
    simp_rw [bregmanDiv_def]
    exact (hp_meas x).mul ((hQ_meas y x).mul
      ((((hs_meas x y).mul hlog).add (hsTil_meas x y)).sub (hs_meas x y)))
  · have hpt := isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT hint hp₀
      ht.1
    obtain ⟨hQ_nn, hQ_le⟩ := maskedRate_bounds m d (hnn t ht) hxy
    have hbds := wrsm_se_scalar_bounds (hpt.nonneg x) (hpt.nonneg y) (hpt.le_one y) hQ_nn hQ_le
      (hnn t ht) fun hw ↦ by simpa only [discreteScore_apply] using hsTil_bdd t ht x y hxy hw
    exact ⟨hbds.1, hbds.2.1⟩

/-- Interval integrability of the masked `cubicRemainderLoss` integrand on `0..T`. -/
theorem intervalIntegrable_cubicRemainder_masked (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)) :
    IntervalIntegrable (fun t ↦ β t *
      (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ t (allMaskSeq m d)) *
      ∑ y : Fin d → S, condNonMaskDist (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) m y *
        ∑ x ∈ successorFinset m d y,
          |discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y -
            sTil t x y| ^ 3 /
            (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y) ^ 3)
      volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  obtain ⟨hint_β, hp_meas, hs_meas, _⟩ := masked_meas_setup m d hT hint p₀
  let p := forwardMarginal (maskedTokGenerator S m) d β T p₀
  have hsum_int : IntegrableOn (fun t ↦ ∑ y ∈ Finset.univ.erase (allMaskSeq m d),
      ∑ x ∈ successorFinset m d y, β t * (p t y * (|discreteScore (p t) x y - sTil t x y| ^ 3 /
        (discreteScore (p t) x y) ^ 3))) (Icc 0 T) := by
    simp_rw [discreteScore_apply]
    refine integrable_finsetSum _ fun y _ ↦ integrable_finsetSum _ fun x hx ↦ ?_
    refine hint_β.mono' (hint_β.aestronglyMeasurable.mul ((hp_meas y).mul
      ((((hs_meas x y).sub (hsTil_meas x y)).norm.pow 3).div₀ ((hs_meas x y).pow 3)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_masked_support_pos m d hT hnn hint hp₀] with t ht hsupp
    have hpt := isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT hint hp₀
      ht.1
    have hs_nn := div_nonneg (hpt.nonneg y) (hpt.nonneg x)
    rw [Real.norm_of_nonneg (mul_nonneg (hnn t ht) (mul_nonneg (hpt.nonneg y)
      (div_nonneg (pow_nonneg (abs_nonneg _) 3) (pow_nonneg hs_nn 3))))]
    refine cubic_scalar_le (hnn t ht) (hpt.nonneg y) (hpt.le_one y) hs_nn fun hβ_pos hpy_pos ↦ ?_
    obtain ⟨hpx_pos, hQ_pos⟩ := hsupp x y hx hβ_pos hpy_pos
    have hb := hsTil_bdd t ht x y (ne_of_mem_successorFinset hx) (mul_pos hpx_pos hQ_pos)
    rw [discreteScore_apply] at hb; exact ⟨div_pos hpy_pos hpx_pos, hb⟩
  exact hsum_int.congr_fun (fun t ht ↦ (cubicRemainder_integrand_eq m d β t
    (isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT hint hp₀ ht.1)
    (sTil t)).symm) measurableSet_Icc

/-- Under the masked forward process and the relative score-ratio condition on `supp(p_t Q_t)`,
`L_WRSM ≤ 2 L_SE + (4 / 3) L_3`. -/
theorem wrsmLoss_le_two_seLoss_add_cubic_masked (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)) :
    wrsmLoss (maskedRateMatrix m d β) (forwardMarginal (maskedTokGenerator S m) d β T p₀)
        (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T ≤
      2 * seLoss (maskedRateMatrix m d β) (forwardMarginal (maskedTokGenerator S m) d β T p₀)
          (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T +
        (4 / 3 : ℝ) * cubicRemainderLoss m d β (forwardMarginal (maskedTokGenerator S m) d β T p₀)
          (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T := by
  have hint_wrsm := intervalIntegrable_wrsm_masked m d hT hnn hint hp₀ hsTil_meas hsTil_bdd
  have hint_se := intervalIntegrable_se_masked m d hT hnn hint hp₀ hsTil_meas hsTil_bdd
  have hint_cub := intervalIntegrable_cubicRemainder_masked m d hT hnn hint hp₀ hsTil_meas hsTil_bdd
  rw [wrsmLoss_def, seLoss_def, cubicRemainderLoss_def,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hint_se.const_mul 2) (hint_cub.const_mul (4 / 3 : ℝ))]
  refine intervalIntegral.integral_mono_ae_restrict hT hint_wrsm
    ((hint_se.const_mul 2).add (hint_cub.const_mul (4 / 3 : ℝ))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_masked_support_pos m d hT hnn hint hp₀] with t ht hsupp
  have hpt := isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT hint hp₀ ht.1
  rw [cubicRemainder_integrand_eq m d β t hpt (sTil t),
    ← sum_maskedRateMatrix_swap_eq_sum_successorFinset]
  simp_rw [discreteScore_apply, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun y hy ↦ ?_
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  refine wrsm_scalar_le_two_se_add_cubic (hpt.nonneg x) (hpt.nonneg y)
    (maskedRate_bounds m d (hnn t ht) hxy).1 (fun hQ_pos hpy_pos ↦ ?_)
    (fun hw ↦ by simpa only [discreteScore_apply] using hsTil_bdd t ht x y hxy hw)
  rw [maskedRateMatrix_apply, productTokGenerator_masked_eq_ite_mem_successorFinset m d hxy]
    at hQ_pos
  by_cases hx_succ : x ∈ successorFinset m d y
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hx_succ).elim, mul_one] at hQ_pos
    exact (hsupp x y hx_succ hQ_pos hpy_pos).1
  · rw [ite_eq_right_iff.mpr fun h ↦ (hx_succ h).elim, mul_zero] at hQ_pos
    exact (lt_irrefl 0 hQ_pos).elim

/-- Subinterval monotonicity of the masked WRSM integral for any `0 ≤ t₀ ≤ T`. -/
theorem integral_wrsm_Icc_le_wrsmLoss (m : S) (d : ℕ) {β : ℝ → ℝ} {T t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 T)))
    (hsTil_bdd : ∀ t ∈ Icc 0 T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)) :
    ∫ t in t₀..T, ∑ x : Fin d → S, forwardMarginal (maskedTokGenerator S m) d β T p₀ t x *
        ∑ y ∈ Finset.univ.erase x, maskedRateMatrix m d β t y x *
          discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y *
          (1 - sTil t x y /
            discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y) ^ 2 ≤
      wrsmLoss (maskedRateMatrix m d β) (forwardMarginal (maskedTokGenerator S m) d β T p₀)
        (fun t ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t)) sTil T := by
  have hT : 0 ≤ T := ht₀.trans ht₀T
  have hint_full := intervalIntegrable_wrsm_masked m d hT hnn hint hp₀ hsTil_meas hsTil_bdd
  have hint1 := hint_full.mono_set
    (by rw [uIcc_of_le ht₀, uIcc_of_le hT]; exact Icc_subset_Icc_right ht₀T)
  have hint2 := hint_full.mono_set
    (by rw [uIcc_of_le ht₀T, uIcc_of_le hT]; exact Icc_subset_Icc_left ht₀)
  rw [wrsmLoss_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  linarith [intervalIntegral.integral_nonneg (μ := volume) ht₀ fun t ht ↦
    wrsm_integrand_nonneg m d (hnn t ⟨ht.1, ht.2.trans ht₀T⟩) (isProbDist_forwardMarginal
      (isMarkovGenerator_maskedTokGenerator m) d hT hint hp₀ ht.1) (sTil t)]

end MaskedWRSMLoss

section MaskedPriorMismatch

/-- Single-token mask absorption probability `α_t = 1 - exp(-∫_0^t β(u) du)` under schedule `β`. -/
noncomputable def singleTokenMaskProb (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - Real.exp (-∫ u in (0 : ℝ)..t, β u)

theorem singleTokenMaskProb_def (β : ℝ → ℝ) :
    singleTokenMaskProb β = fun t ↦ 1 - Real.exp (-∫ u in (0 : ℝ)..t, β u) := by rfl

theorem singleTokenMaskProb_apply (β : ℝ → ℝ) (t : ℝ) :
    singleTokenMaskProb β t = 1 - Real.exp (-∫ u in (0 : ℝ)..t, β u) := by rfl

@[simp, grind =]
theorem singleTokenMaskProb_zero (β : ℝ → ℝ) : singleTokenMaskProb β 0 = 0 := by
  simp [singleTokenMaskProb]

/-- Almost-everywhere single-token absorption ODE `∂_t α_t = β(t) (1 - α_t)` on `[0, T]`. -/
theorem ae_hasDerivAt_singleTokenMaskProb {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint : IntervalIntegrable β volume 0 T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (singleTokenMaskProb β) (β t * (1 - singleTokenMaskProb β t)) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hint.ae_hasDerivAt_integral] with t hdt ht
  have hexp := (hdt (uIcc_of_le hT ▸ ht) 0 left_mem_uIcc).fun_neg.exp
  rw [singleTokenMaskProb_def]
  exact ((hasDerivAt_const t (1 : ℝ)).fun_sub hexp).congr_deriv (by dsimp only; ring)

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- When `p₀` is supported on non-mask sequences, the joint all-mask marginal equals
`singleTokenMaskProb β t ^ d` on `[0, T]`. -/
theorem forwardMarginal_masked_allMaskSeq_eq_pow (m : S) (d : ℕ) {β : ℝ → ℝ} {T t : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    (hsupp : ∀ x₀, p₀ x₀ ≠ 0 → ∀ i : Fin d, x₀ i ≠ m) (ht : t ∈ Icc 0 T) :
    forwardMarginal (maskedTokGenerator S m) d β T p₀ t (allMaskSeq m d) =
      singleTokenMaskProb β t ^ d := by
  rw [forwardMarginal_eq_sum_prod (isMarkovGenerator_maskedTokGenerator m)
    (maskedTokGenerator_mul_self m) d hT hnn hint ht.1 ht.2]
  have hterm (x₀ : Fin d → S) : p₀ x₀ * (∏ i : Fin d,
      (1 + (1 - Real.exp (-∫ u in (0 : ℝ)..t, β u)) • maskedTokGenerator S m)
        (x₀ i) (allMaskSeq m d i)) = p₀ x₀ * singleTokenMaskProb β t ^ d := by
    by_cases hx₀ : p₀ x₀ = 0
    · simp [hx₀]
    · congr 1
      have hprod (i : Fin d) : (1 + (1 - Real.exp (-∫ u in (0 : ℝ)..t, β u)) •
          maskedTokGenerator S m) (x₀ i) (allMaskSeq m d i) = singleTokenMaskProb β t := by
        rw [allMaskSeq_apply, one_add_smul_maskedTokGenerator_apply, singleTokenMaskProb_apply]
        simp [hsupp x₀ hx₀ i]
      rw [Finset.prod_congr rfl fun i _ ↦ hprod i, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
  simp_rw [hterm, ← Finset.sum_mul, hp₀.sum_eq_one, one_mul]

/-- For every initial probability distribution `p₀`, `singleTokenMaskProb β t ^ d` is a lower
bound on the joint all-mask marginal at `t ∈ [0, T]`. -/
theorem pow_singleTokenMaskProb_le_forwardMarginal_masked_allMaskSeq (m : S) (d : ℕ)
    {β : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T) (hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u)
    (hint : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) (ht : t ∈ Icc 0 T) :
    singleTokenMaskProb β t ^ d ≤
      forwardMarginal (maskedTokGenerator S m) d β T p₀ t (allMaskSeq m d) := by
  rw [forwardMarginal_eq_sum_prod (isMarkovGenerator_maskedTokGenerator m)
    (maskedTokGenerator_mul_self m) d hT hnn hint ht.1 ht.2]
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..t, β u :=
    intervalIntegral.integral_nonneg ht.1 fun u hu ↦ hnn u ⟨hu.1, hu.2.trans ht.2⟩
  have hc0 : 0 ≤ singleTokenMaskProb β t := by
    rw [singleTokenMaskProb_apply]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hint_nn))
  have hc1 : 0 ≤ 1 - singleTokenMaskProb β t := by
    rw [singleTokenMaskProb_apply]; linarith [Real.exp_pos (-∫ u in (0 : ℝ)..t, β u)]
  calc singleTokenMaskProb β t ^ d
      = ∑ x₀ : Fin d → S, p₀ x₀ * ∏ _i : Fin d, singleTokenMaskProb β t := by
          rw [← Finset.sum_mul, hp₀.sum_eq_one, one_mul]; simp
    _ ≤ ∑ x₀ : Fin d → S, p₀ x₀ * ∏ i : Fin d,
          (1 + (1 - Real.exp (-∫ u in (0 : ℝ)..t, β u)) • maskedTokGenerator S m)
            (x₀ i) (allMaskSeq m d i) :=
          Finset.sum_le_sum fun x₀ _ ↦ mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun _ _ ↦ hc0) fun i _ ↦ by
              rw [allMaskSeq_apply, one_add_smul_maskedTokGenerator_apply,
                ← singleTokenMaskProb_apply]
              (by_cases h : x₀ i = m <;> simp [h]); linarith) (hp₀.nonneg x₀)

/-- Total-variation distance from any probability distribution `q` on `Fin d → S` to
`maskedBaseDist m d` equals `1 - q (allMaskSeq m d)`. -/
theorem tvDistVec_maskedBaseDist_eq (m : S) (d : ℕ) {q : (Fin d → S) → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) :
    ProbabilityTheory.tvDistVec q (maskedBaseDist m d) = 1 - q (allMaskSeq m d) := by
  rw [ProbabilityTheory.tvDistVec_apply,
    ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (allMaskSeq m d))]
  have herase_val : ∑ x ∈ Finset.univ.erase (allMaskSeq m d), |q x - maskedBaseDist m d x| =
      ∑ x ∈ Finset.univ.erase (allMaskSeq m d), q x := Finset.sum_congr rfl fun x hx ↦ by
    rw [maskedBaseDist_apply, ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hx) h).elim,
      sub_zero, abs_of_nonneg (hq.nonneg x)]
  have hdiag : |q (allMaskSeq m d) - maskedBaseDist m d (allMaskSeq m d)| =
      1 - q (allMaskSeq m d) := by
    rw [maskedBaseDist_apply]; simp only [↓reduceIte, abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr (hq.le_one _))
  rw [herase_val, hdiag]
  linarith [Finset.sum_erase_add Finset.univ q (Finset.mem_univ (allMaskSeq m d)), hq.sum_eq_one]

private lemma one_sub_one_sub_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ d : ℕ, 1 - (1 - r) ^ d ≤ (d : ℝ) * r
  | 0 => by simp
  | d + 1 => by
      have hp1 : (1 - r) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      calc 1 - (1 - r) ^ (d + 1)
          = (1 - (1 - r) ^ d) + (1 - r) ^ d * r := by rw [pow_succ]; ring
        _ ≤ (d : ℝ) * r + 1 * r :=
            add_le_add (one_sub_one_sub_pow_le hr0 hr1 d) (mul_le_mul_of_nonneg_right hp1 hr0)
        _ = ((d + 1 : ℕ) : ℝ) * r := by push_cast; ring

/-- Vocabulary-size-independent total-variation prior mismatch bound under masked diffusion. -/
theorem tvDistVec_forwardMarginal_masked_le (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    ProbabilityTheory.tvDistVec
        (forwardMarginal (maskedTokGenerator S m) d β T p₀ T) (maskedBaseDist m d) ≤
      (d : ℝ) * Real.exp (-∫ s in (0 : ℝ)..T, β s) := by
  rw [tvDistVec_maskedBaseDist_eq m d
    (isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT hint hp₀ hT)]
  have hpow := pow_singleTokenMaskProb_le_forwardMarginal_masked_allMaskSeq m d hT hnn hint hp₀
    ⟨hT, le_rfl⟩
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..T, β s :=
    intervalIntegral.integral_nonneg hT fun s hs ↦ hnn s hs
  let r : ℝ := Real.exp (-∫ s in (0 : ℝ)..T, β s)
  calc 1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ T (allMaskSeq m d)
      ≤ 1 - singleTokenMaskProb β T ^ d := sub_le_sub_left hpow 1
    _ = 1 - (1 - r) ^ d := by rw [singleTokenMaskProb_apply]
    _ ≤ (d : ℝ) * r := one_sub_one_sub_pow_le (Real.exp_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hint_nn)) d

end MaskedPriorMismatch

end Papers.arxiv_2605_17232

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "Optimal discrepancy for
   triangles", arXiv:2610.00375, https://arxiv.org/abs/2610.00375. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.SubgaussianBalancing
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_00375.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Online Vector Thinning via Smooth Test Densities

This module formalizes the online vector-thinning theorem in Gleb Smirnov, *Optimal discrepancy
for triangles* (`arXiv:2610.00375`, `arXiv:2610.00375v2`), proved under standard Lean axioms:

1. **Online acceptance rules, accepted prefix sums, and discarded counts**
   (`IsOnlineAcceptRule`, `acceptedPrefixSum`, `discardedCount`): causal decision rules
   `accept : (Fin m → ℝ) → Fin m → Bool` whose step-`i` decision depends only on coordinates
   `j ≤ i`, together with accepted partial sums `∑_{i < k, accepted} ε_i • v_i` and discarded step
   counts `#{i | accept ε i = false}`.
2. **Directional `L¹`-shift bound** (`integrable_inner_gradient_sq_of_contDiff_hasCompactSupport`,
   `half_integral_abs_sq_sub_sq_le`): for any smooth compactly supported unit-`L²` function
   `ψ : ℝⁿ → ℝ` and shift `w ∈ ℝⁿ`,
   `(1 / 2) * ∫ x, |ψ x ^ 2 - ψ (x + w) ^ 2| ≤ √(∫ x, ⟪gradient ψ x, w⟫ ^ 2)` via the fundamental
   theorem of calculus, Fubini's theorem, Lebesgue translation invariance, and `L²`
   Cauchy--Schwarz.
3. **Backward-induction thinning and online balancing** (`thm_SV_rademacher`, `thm_SV`): state-by-
   state backward dynamic programming on `m` steps constructing a measurable online acceptance
   rule keeping all accepted prefix sums deterministically inside `(2 : ℝ) • K` for every sign
   vector while bounding the expected number of discarded terms under iid fair Rademacher signs by
   `∑ i, √(∫ z, ⟪gradient ψ z, v i⟫ ^ 2)`.

## Main declarations

* `Papers.arxiv_2610_00375.IsOnlineAcceptRule`, `Papers.arxiv_2610_00375.acceptedPrefixSum`,
  `Papers.arxiv_2610_00375.discardedCount`
* `Papers.arxiv_2610_00375.integrable_inner_gradient_sq_of_contDiff_hasCompactSupport`,
  `Papers.arxiv_2610_00375.half_integral_abs_sq_sub_sq_le`
* `Papers.arxiv_2610_00375.thm_SV_rademacher`, `Papers.arxiv_2610_00375.thm_SV`

## Source correspondence

Corresponds to §4 (`main.tex:581-597`, Theorem 4.2
of `arXiv:2610.00375v2`).

## Formalization Notes

None.
-/

public section

open scoped ContDiff MeasureTheory Pointwise RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2610_00375

noncomputable section

/-! ### 1. Online Acceptance Rules, Prefix Sums, and Discarded Counts -/

/-- A decision rule `accept : (Fin m → ℝ) → Fin m → Bool` is an *online algorithm* if the
decision at step `i` depends only on the signs revealed up to step `i`. -/
def IsOnlineAcceptRule {m : ℕ} (accept : (Fin m → ℝ) → Fin m → Bool) : Prop :=
  ∀ (i : Fin m) {ε₁ ε₂ : Fin m → ℝ}, (∀ j : Fin m, j ≤ i → ε₁ j = ε₂ j) →
    accept ε₁ i = accept ε₂ i

lemma isOnlineAcceptRule_def {m : ℕ} (accept : (Fin m → ℝ) → Fin m → Bool) :
    IsOnlineAcceptRule accept =
      ∀ (i : Fin m) {ε₁ ε₂ : Fin m → ℝ}, (∀ j : Fin m, j ≤ i → ε₁ j = ε₂ j) →
        accept ε₁ i = accept ε₂ i := by rfl

@[simp]
lemma isOnlineAcceptRule_iff {m : ℕ} {accept : (Fin m → ℝ) → Fin m → Bool} :
    IsOnlineAcceptRule accept ↔
      ∀ (i : Fin m) {ε₁ ε₂ : Fin m → ℝ}, (∀ j : Fin m, j ≤ i → ε₁ j = ε₂ j) →
        accept ε₁ i = accept ε₂ i := by rfl

/-- Accepted partial sum `∑_{i < k, accept ε i = true} ε_i • v_i` up to step `k`. -/
def acceptedPrefixSum {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n))
    (accept : (Fin m → ℝ) → Fin m → Bool) (ε : Fin m → ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k ∧ accept ε i = true), ε i • v i

lemma acceptedPrefixSum_def {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n))
    (accept : (Fin m → ℝ) → Fin m → Bool) :
    acceptedPrefixSum v accept = fun ε k ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k ∧ accept ε i = true),
        ε i • v i := by rfl

@[simp]
lemma acceptedPrefixSum_apply {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n))
    (accept : (Fin m → ℝ) → Fin m → Bool) (ε : Fin m → ℝ) (k : ℕ) :
    acceptedPrefixSum v accept ε k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k ∧ accept ε i = true),
        ε i • v i := by rfl

lemma acceptedPrefixSum_zero {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n))
    (accept : (Fin m → ℝ) → Fin m → Bool) (ε : Fin m → ℝ) :
    acceptedPrefixSum v accept ε 0 = 0 := by
  simp

lemma acceptedPrefixSum_of_ge {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n))
    (accept : (Fin m → ℝ) → Fin m → Bool) (ε : Fin m → ℝ) {k : ℕ} (hk : m ≤ k) :
    acceptedPrefixSum v accept ε k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ accept ε i = true), ε i • v i := by
  rw [acceptedPrefixSum_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp [lt_of_lt_of_le i.isLt hk]

/-- Count of discarded steps `#{i : Fin m | accept ε i = false}`. -/
def discardedCount {m : ℕ} (accept : (Fin m → ℝ) → Fin m → Bool) (ε : Fin m → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ accept ε i = false).card

lemma discardedCount_def {m : ℕ} (accept : (Fin m → ℝ) → Fin m → Bool) :
    discardedCount accept = fun ε ↦
      (Finset.univ.filter fun i : Fin m ↦ accept ε i = false).card := by rfl

@[simp]
lemma discardedCount_apply {m : ℕ} (accept : (Fin m → ℝ) → Fin m → Bool) (ε : Fin m → ℝ) :
    discardedCount accept ε =
      (Finset.univ.filter fun i : Fin m ↦ accept ε i = false).card := by rfl

lemma discardedCount_le {m : ℕ} (accept : (Fin m → ℝ) → Fin m → Bool) (ε : Fin m → ℝ) :
    discardedCount accept ε ≤ m := by
  rw [discardedCount_apply]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-! ### 2. Product Rademacher Hypercube Averaging and Measurability Helpers -/

private lemma measurable_bool_of_measurableSet {α : Type*} [MeasurableSpace α] {f : α → Bool}
    (hf : MeasurableSet {x | f x = true}) : Measurable f := by
  classical
  intro s _
  have hs : f ⁻¹' s = (if true ∈ s then {x | f x = true} else ∅) ∪
      (if false ∈ s then {x | f x = true}ᶜ else ∅) := by
    ext x
    cases hfx : f x <;> by_cases ht : true ∈ s <;> by_cases hfl : false ∈ s <;>
      simp [hfx, ht, hfl]
  rw [hs]
  refine MeasurableSet.union ?_ ?_
  · split_ifs <;> simp [hf]
  · split_ifs <;> simp [hf.compl]

private def signBool {m : ℕ} (ε : Fin m → ℝ) : Fin m → Bool :=
  fun j ↦ decide (0 ≤ ε j)

private lemma measurable_signBool (m : ℕ) : Measurable (signBool (m := m)) := by
  refine Measurable.of_eval fun j ↦ measurable_bool_of_measurableSet ?_
  have heq : {ε : Fin m → ℝ | signBool ε j = true} = (Function.eval j) ⁻¹' Ici (0 : ℝ) := by
    ext ε; simp [signBool]
  rw [heq]
  exact measurableSet_Ici.preimage (measurable_pi_apply j)

private lemma signBool_signVecOfBool {m : ℕ} (b : Fin m → Bool) :
    signBool (Discrepancy.signVecOfBool b) = b := by
  ext j
  rw [signBool, Discrepancy.signVecOfBool_apply]
  cases b j <;> norm_num

private lemma discardedCount_cast_eq_sum {m : ℕ} (accept : (Fin m → ℝ) → Fin m → Bool)
    (ε : Fin m → ℝ) :
    (discardedCount accept ε : ℝ) =
      ∑ i : Fin m, if accept ε i = false then (1 : ℝ) else 0 := by
  rw [discardedCount_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

private lemma measurable_discardedCount_of_measurable {m : ℕ}
    {accept : (Fin m → ℝ) → Fin m → Bool} (hacc : Measurable accept) :
    Measurable (fun ε ↦ (discardedCount accept ε : ℝ)) := by
  have heq : (fun ε ↦ (discardedCount accept ε : ℝ)) =
      fun ε ↦ ∑ i : Fin m, if accept ε i = false then (1 : ℝ) else 0 :=
    funext (discardedCount_cast_eq_sum accept)
  rw [heq]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact Measurable.ite
    ((measurableSet_singleton false).preimage ((measurable_pi_apply i).comp hacc))
    measurable_const measurable_const

private lemma integral_rademacherPi_eq_sum_bool :
    ∀ {m : ℕ} {f : (Fin m → ℝ) → ℝ}, Measurable f → (∃ B : ℝ, ∀ ε, ‖f ε‖ ≤ B) →
      ∫ ε, f ε ∂(Discrepancy.rademacherPi (Fin m)) =
        (1 / 2 : ℝ) ^ m * ∑ b : Fin m → Bool, f (Discrepancy.signVecOfBool b)
  | 0, f, _, _ => by
      have hf_const : f = fun _ ↦ f default := funext fun ε ↦ congrArg f (Subsingleton.elim ε _)
      rw [hf_const, integral_const, probReal_univ, one_smul, pow_zero, one_mul,
        Finset.univ_unique, Finset.sum_singleton]
  | m + 1, f, hf_meas, ⟨B, hB⟩ => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have hmp : MeasurePreserving e (Discrepancy.rademacherPi (Fin (m + 1)))
          (TauCeti.Probability.rademacherMeasure.prod (Discrepancy.rademacherPi (Fin m))) := by
        rw [Discrepancy.rademacherPi_def, Discrepancy.rademacherPi_def]
        exact measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) ↦ TauCeti.Probability.rademacherMeasure) 0
      have h_eq : ∀ ε, f ε = (f ∘ e.symm) (e ε) := fun _ ↦ by simp
      simp_rw [h_eq]
      rw [hmp.integral_comp']
      have hint_prod : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ (f ∘ e.symm) p)
          (TauCeti.Probability.rademacherMeasure.prod (Discrepancy.rademacherPi (Fin m))) :=
        (integrable_const B).mono' (hf_meas.comp e.symm.measurable).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p ↦ hB (e.symm p))
      rw [integral_prod _ hint_prod, TauCeti.Probability.integral_rademacherMeasure]
      have h_slice : ∀ b₀ : Bool,
          ∫ y, (f ∘ e.symm) (if b₀ then (1 : ℝ) else -1, y) ∂(Discrepancy.rademacherPi (Fin m)) =
            (1 / 2 : ℝ) ^ m * ∑ b_tail : Fin m → Bool,
              f (Discrepancy.signVecOfBool (Fin.cons b₀ b_tail)) := by
        intro b₀
        let s : ℝ := if b₀ then 1 else -1
        have hfm : Measurable (fun y : Fin m → ℝ ↦ f (e.symm (s, y))) :=
          hf_meas.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
        rw [Function.comp_def,
          integral_rademacherPi_eq_sum_bool hfm ⟨B, fun y ↦ hB (e.symm (s, y))⟩]
        congr 1
        refine Finset.sum_congr rfl fun b_tail _ ↦ ?_
        congr 1
        rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
        ext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;>
          simp [Discrepancy.signVecOfBool_apply, s]
      have h_neg := h_slice false
      have h_pos := h_slice true
      simp only [Bool.false_eq_true, ↓reduceIte] at h_neg h_pos
      rw [h_neg, h_pos, smul_eq_mul, smul_eq_mul]
      have h_sum_split : ∑ b : Fin (m + 1) → Bool, f (Discrepancy.signVecOfBool b) =
          (∑ b_tail : Fin m → Bool, f (Discrepancy.signVecOfBool (Fin.cons false b_tail))) +
          (∑ b_tail : Fin m → Bool, f (Discrepancy.signVecOfBool (Fin.cons true b_tail))) := by
        rw [← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Bool)).sum_comp]
        simp [Fintype.sum_prod_type, add_comm]
      have h_lhs_restore : ∀ b : Fin (m + 1) → Bool,
          (f ∘ e.symm) (e (Discrepancy.signVecOfBool b)) = f (Discrepancy.signVecOfBool b) :=
        fun _ ↦ by simp
      simp_rw [h_lhs_restore]
      rw [h_sum_split, pow_succ]
      ring

/-! ### 3. Directional `L¹`-Shift Bound via FTC and `L²` Cauchy--Schwarz -/

private lemma continuous_gradient_of_contDiff {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) : Continuous (gradient ψ) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    (hψ_smooth.continuous_fderiv (by simp))

/-- Every `C_c^∞(ℝⁿ)` test function has integrable directional derivative square
`z ↦ ⟪gradient ψ z, w⟫ ^ 2` along any vector `w ∈ ℝⁿ`. -/
lemma integrable_inner_gradient_sq_of_contDiff_hasCompactSupport {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_smooth : ContDiff ℝ ∞ ψ)
    (hψ_supp : HasCompactSupport ψ) (w : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ ⟪gradient ψ z, w⟫ ^ 2) := by
  have hgrad_int := integrable_norm_gradient_sq_of_contDiff_hasCompactSupport hψ_smooth hψ_supp
  have hcont : Continuous (fun z ↦ ⟪gradient ψ z, w⟫ ^ 2) :=
    ((continuous_gradient_of_contDiff hψ_smooth).inner continuous_const).pow 2
  refine (hgrad_int.mul_const (‖w‖ ^ 2)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
  have hcs := abs_real_inner_le_norm (gradient ψ z) w
  exact sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])

private lemma integral_abs_mul_abs_inner_gradient_le {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_smooth : ContDiff ℝ ∞ ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_norm : ∫ z, ψ z ^ 2 = 1)
    (w : EuclideanSpace ℝ (Fin n)) :
    ∫ y, |ψ y| * |⟪gradient ψ y, w⟫| ≤ Real.sqrt (∫ y, ⟪gradient ψ y, w⟫ ^ 2) := by
  have hψ2_int := integrable_sq_of_contDiff_hasCompactSupport hψ_smooth hψ_supp
  have hg2_int := integrable_inner_gradient_sq_of_contDiff_hasCompactSupport hψ_smooth hψ_supp w
  have hprod_int : Integrable (fun y ↦ |ψ y| * |⟪gradient ψ y, w⟫|) := by
    have hcont : Continuous (fun y ↦ |ψ y| * |⟪gradient ψ y, w⟫|) :=
      (continuous_abs.comp hψ_smooth.continuous).mul
        (continuous_abs.comp ((continuous_gradient_of_contDiff hψ_smooth).inner continuous_const))
    refine (hψ2_int.add hg2_int).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)), Pi.add_apply]
    nlinarith [sq_nonneg (|ψ y| - |⟪gradient ψ y, w⟫|), sq_abs (ψ y), sq_abs ⟪gradient ψ y, w⟫]
  set B : ℝ := ∫ y, ⟪gradient ψ y, w⟫ ^ 2
  rcases (integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ B).eq_or_lt with hB0 | hB_pos
  · have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hg2_int).mp hB0.symm
    have hae_prod : (fun y ↦ |ψ y| * |⟪gradient ψ y, w⟫|) =ᵐ[volume] fun _ ↦ 0 := by
      filter_upwards [hae] with y hy
      simp [sq_eq_zero_iff.mp hy]
    rw [integral_congr_ae hae_prod, integral_zero]
    exact Real.sqrt_nonneg B
  · set s : ℝ := Real.sqrt B
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hB_pos
    have hs_sq : s ^ 2 = B := Real.sq_sqrt hB_pos.le
    have h_pw : ∀ y, 2 * s * (|ψ y| * |⟪gradient ψ y, w⟫|) ≤
        B * ψ y ^ 2 + ⟪gradient ψ y, w⟫ ^ 2 := fun y ↦ by
      nlinarith [sq_nonneg (s * |ψ y| - |⟪gradient ψ y, w⟫|), hs_sq, sq_abs (ψ y),
        sq_abs ⟪gradient ψ y, w⟫]
    have hBψ2_int : Integrable (fun y ↦ B * ψ y ^ 2) := hψ2_int.const_mul B
    have hrhs_int : Integrable (fun y ↦ B * ψ y ^ 2 + ⟪gradient ψ y, w⟫ ^ 2) :=
      hBψ2_int.add hg2_int
    have h_int_le := integral_mono (hprod_int.const_mul (2 * s)) hrhs_int h_pw
    rw [integral_const_mul, integral_add hBψ2_int hg2_int,
      integral_const_mul, hψ_norm, mul_one] at h_int_le
    nlinarith [hs_sq]

/-- Directional `L¹`-shift bound for a unit-`L²` test function `ψ ∈ C_c^∞(ℝⁿ)`:
`(1 / 2) * ∫ x, |ψ x ^ 2 - ψ (x + w) ^ 2| ≤ √(∫ x, ⟪gradient ψ x, w⟫ ^ 2)`. -/
lemma half_integral_abs_sq_sub_sq_le {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_norm : ∫ z, ψ z ^ 2 = 1) (w : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * ∫ x, |ψ x ^ 2 - ψ (x + w) ^ 2| ≤
      Real.sqrt (∫ x, ⟪gradient ψ x, w⟫ ^ 2) := by
  have hdiff : Differentiable ℝ ψ := hψ_smooth.differentiable (by simp)
  have hcont_grad : Continuous (gradient ψ) := continuous_gradient_of_contDiff hψ_smooth
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Icc (0 : ℝ) 1, clamp t = t := fun t ht ↦ by
    simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ |ψ (p.2 + clamp p.1 • w)| * |⟪gradient ψ (p.2 + clamp p.1 • w), w⟫|
  have hF_cont : Continuous F := by
    have hshift : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.2 + clamp p.1 • w) :=
      continuous_snd.add ((hclamp_cont.comp continuous_fst).smul continuous_const)
    exact (continuous_abs.comp (hψ_smooth.continuous.comp hshift)).mul
      (continuous_abs.comp ((hcont_grad.comp hshift).inner continuous_const))
  let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hμI_fin : IsFiniteMeasure μI := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    simp
  obtain ⟨R₀, hR₀⟩ := hψ_supp.isBounded.subset_closedBall 0
  let B_ball : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (R₀ + ‖w‖)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod
    (ProperSpace.isCompact_closedBall 0 (R₀ + ‖w‖))).exists_bound_of_continuousOn
      hF_cont.continuousOn
  let M' : ℝ := max M 0
  have hF_supp : ∀ p : ℝ × EuclideanSpace ℝ (Fin n),
      ‖F p‖ ≤ B_ball.indicator (fun _ ↦ M') p.2 := by
    intro p
    by_cases hxB : p.2 ∈ B_ball
    · rw [indicator_of_mem hxB]
      have hFp : F (clamp p.1, p.2) = F p := by simp [F, hclamp_eq _ (hclamp_mem p.1)]
      rw [← hFp]
      exact (hM (clamp p.1, p.2) ⟨hclamp_mem p.1, hxB⟩).trans (le_max_left M 0)
    · rw [indicator_of_notMem hxB]
      have hψ0 : ψ (p.2 + clamp p.1 • w) = 0 := by
        by_contra hne
        have hmem_ball := hR₀ (subset_tsupport ψ (Function.mem_support.mpr hne))
        rw [Metric.mem_closedBall, dist_zero_right] at hmem_ball
        apply hxB
        rw [Metric.mem_closedBall, dist_zero_right]
        have hclamp_abs : |clamp p.1| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(hclamp_mem p.1).1], (hclamp_mem p.1).2⟩
        have htw : ‖clamp p.1 • w‖ ≤ ‖w‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg w) hclamp_abs
        calc ‖p.2‖ = ‖(p.2 + clamp p.1 • w) - clamp p.1 • w‖ := by abel_nf
          _ ≤ ‖p.2 + clamp p.1 • w‖ + ‖clamp p.1 • w‖ := norm_sub_le _ _
          _ ≤ R₀ + ‖w‖ := add_le_add hmem_ball htw
      simp [F, hψ0]
  have hB_meas_ne : (volume : Measure (EuclideanSpace ℝ (Fin n))) B_ball ≠ ⊤ :=
    (ProperSpace.isCompact_closedBall 0 (R₀ + ‖w‖)).measure_lt_top.ne
  have hB_int : Integrable (B_ball.indicator fun _ ↦ M') volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := hB_meas_ne))
  have hF_int : Integrable F (μI.prod volume) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hB_int).mono' hF_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    simpa only [one_mul] using hF_supp p
  have h_ftc : ∀ x : EuclideanSpace ℝ (Fin n),
      (1 / 2 : ℝ) * |ψ x ^ 2 - ψ (x + w) ^ 2| ≤ ∫ t, F (t, x) ∂μI := by
    intro x
    let g : ℝ → ℝ := fun t ↦ ψ (x + t • w) ^ 2
    let g' : ℝ → ℝ := fun t ↦ 2 * ψ (x + t • w) * ⟪gradient ψ (x + t • w), w⟫
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ s • w) ((1 : ℝ) • w) t := (hasDerivAt_id t).smul_const w
      rw [one_smul] at h1
      have hlin : HasDerivAt (fun s : ℝ ↦ x + s • w) w t := h1.const_add x
      have h2 := (hdiff (x + t • w)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hlin
      rw [InnerProductSpace.toDual_apply_apply] at h2
      convert h2.mul h2 using 1
      · ext s; exact sq (ψ (x + s • w))
      · dsimp only [g', Function.comp_apply]; ring
    have hg'_cont : Continuous g' := by
      have hlin_c : Continuous (fun s : ℝ ↦ x + s • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact (continuous_const.mul (hψ_smooth.continuous.comp hlin_c)).mul
        ((hcont_grad.comp hlin_c).inner continuous_const)
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg'_cont.intervalIntegrable 0 1)
    have hdiff_eq : ψ (x + w) ^ 2 - ψ x ^ 2 = ∫ t in (0 : ℝ)..1, g' t := by
      simpa [g] using hsub.symm
    have hnorm_le : |ψ x ^ 2 - ψ (x + w) ^ 2| ≤
        ∫ t in (0 : ℝ)..1, 2 * (|ψ (x + t • w)| * |⟪gradient ψ (x + t • w), w⟫|) := by
      rw [abs_sub_comm, hdiff_eq, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [g', Real.norm_eq_abs, mul_assoc]
    rw [intervalIntegral.integral_of_le zero_le_one] at hnorm_le
    have hcongr : ∫ t in Ioc (0 : ℝ) 1,
          2 * (|ψ (x + t • w)| * |⟪gradient ψ (x + t • w), w⟫|) =
        2 * ∫ t, F (t, x) ∂μI := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      simp [F, hclamp_eq t (Ioc_subset_Icc_self ht)]
    linarith
  have hψ2_int := integrable_sq_of_contDiff_hasCompactSupport hψ_smooth hψ_supp
  have hlhs_int : Integrable (fun x ↦ (1 / 2 : ℝ) * |ψ x ^ 2 - ψ (x + w) ^ 2|) :=
    ((hψ2_int.sub (hψ2_int.comp_add_right w)).norm).const_mul (1 / 2 : ℝ)
  calc (1 / 2 : ℝ) * ∫ x, |ψ x ^ 2 - ψ (x + w) ^ 2|
      = ∫ x, (1 / 2 : ℝ) * |ψ x ^ 2 - ψ (x + w) ^ 2| := (integral_const_mul _ _).symm
    _ ≤ ∫ x, ∫ t, F (t, x) ∂μI := integral_mono hlhs_int hF_int.integral_prod_right h_ftc
    _ = ∫ t, ∫ x, F (t, x) ∂volume ∂μI :=
        (integral_prod_symm F hF_int).symm.trans (integral_prod F hF_int)
    _ = ∫ _t, (∫ y, |ψ y| * |⟪gradient ψ y, w⟫|) ∂μI :=
        integral_congr_ae (Filter.Eventually.of_forall fun t ↦
          integral_add_right_eq_self (fun y ↦ |ψ y| * |⟪gradient ψ y, w⟫|) (clamp t • w))
    _ = ∫ y, |ψ y| * |⟪gradient ψ y, w⟫| := by
        rw [integral_const]
        have hμ1 : μI.real Set.univ = 1 := by
          rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc]
          norm_num
        rw [hμ1, one_smul]
    _ ≤ Real.sqrt (∫ x, ⟪gradient ψ x, w⟫ ^ 2) :=
        integral_abs_mul_abs_inner_gradient_le hψ_smooth hψ_supp hψ_norm w

/-! ### 4. State-Parametrized Backward Induction and Main Thinning Theorems -/

private def expectedDiscard {n m : ℕ}
    (accBool : EuclideanSpace ℝ (Fin n) → (Fin m → Bool) → Fin m → Bool)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) ^ m * ∑ b : Fin m → Bool,
    (discardedCount (fun s ↦ accBool x₀ (signBool s)) (Discrepancy.signVecOfBool b) : ℝ)

private lemma measurable_expectedDiscard {n m : ℕ}
    {accBool : EuclideanSpace ℝ (Fin n) → (Fin m → Bool) → Fin m → Bool}
    (h_meas : ∀ (b : Fin m → Bool) (i : Fin m), Measurable (fun x₀ ↦ accBool x₀ b i)) :
    Measurable (expectedDiscard accBool) := by
  refine measurable_const.mul (Finset.measurable_sum _ fun b _ ↦ ?_)
  have heq : (fun x₀ ↦ (discardedCount (fun s ↦ accBool x₀ (signBool s))
      (Discrepancy.signVecOfBool b) : ℝ)) =
      fun x₀ ↦ ∑ i : Fin m, if accBool x₀ b i = false then (1 : ℝ) else 0 := by
    ext x₀; rw [discardedCount_cast_eq_sum]; simp [signBool_signVecOfBool]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦
    Measurable.ite ((measurableSet_singleton false).preimage (h_meas b i))
      measurable_const measurable_const

private lemma expectedDiscard_nonneg {n m : ℕ}
    (accBool : EuclideanSpace ℝ (Fin n) → (Fin m → Bool) → Fin m → Bool)
    (x₀ : EuclideanSpace ℝ (Fin n)) : 0 ≤ expectedDiscard accBool x₀ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

private lemma half_pow_mul_two_pow (m : ℕ) : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by
  rw [← mul_pow]; norm_num

private lemma expectedDiscard_le {n m : ℕ}
    (accBool : EuclideanSpace ℝ (Fin n) → (Fin m → Bool) → Fin m → Bool)
    (x₀ : EuclideanSpace ℝ (Fin n)) : expectedDiscard accBool x₀ ≤ (m : ℝ) := by
  have hsum : ∑ b : Fin m → Bool,
      (discardedCount (fun s ↦ accBool x₀ (signBool s)) (Discrepancy.signVecOfBool b) : ℝ) ≤
      ∑ _b : Fin m → Bool, (m : ℝ) :=
    Finset.sum_le_sum fun _ _ ↦ Nat.cast_le.mpr (discardedCount_le _ _)
  calc expectedDiscard accBool x₀
      ≤ (1 / 2 : ℝ) ^ m * ∑ _b : Fin m → Bool, (m : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (m : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          ← mul_assoc, half_pow_mul_two_pow, one_mul]

private lemma integrable_mul_of_measurable_bounded {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f) {B : ℝ}
    (hf_bdd : ∀ x, |f x| ≤ B) (hg : Integrable g) :
    Integrable (fun x ↦ f x * g x) := by
  refine (hg.norm.const_mul (max B 0)).mono'
    (hf_meas.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hf_bdd x).trans (le_max_left B 0)) (abs_nonneg (g x))

private def step0Accept {n : ℕ} (ψ D_tail : EuclideanSpace ℝ (Fin n) → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (b₀ : Bool) : Bool := by
  classical
  exact decide (ψ (x₀ + (if b₀ then (1 : ℝ) else -1) • v₀) ≠ 0 ∧
    D_tail (x₀ + (if b₀ then (1 : ℝ) else -1) • v₀) ≤ 1 + D_tail x₀)

private lemma step0Accept_eq_true_iff {n : ℕ} (ψ D_tail : EuclideanSpace ℝ (Fin n) → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (b₀ : Bool) :
    step0Accept ψ D_tail v₀ x₀ b₀ = true ↔
      ψ (x₀ + (if b₀ then (1 : ℝ) else -1) • v₀) ≠ 0 ∧
        D_tail (x₀ + (if b₀ then (1 : ℝ) else -1) • v₀) ≤ 1 + D_tail x₀ := by
  classical
  simp [step0Accept]

private def stepCost {n : ℕ} (ψ D_tail : EuclideanSpace ℝ (Fin n) → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (b₀ : Bool) : ℝ :=
  if step0Accept ψ D_tail v₀ x₀ b₀ = true then
    D_tail (x₀ + (if b₀ then (1 : ℝ) else -1) • v₀)
  else
    1 + D_tail x₀

private lemma stepCost_mul_sq_le {n : ℕ} (ψ D_tail : EuclideanSpace ℝ (Fin n) → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (b₀ : Bool) :
    stepCost ψ D_tail v₀ x₀ b₀ * ψ x₀ ^ 2 ≤
      D_tail (x₀ + (if b₀ then (1 : ℝ) else -1) • v₀) *
        min (ψ x₀ ^ 2) (ψ (x₀ + (if b₀ then (1 : ℝ) else -1) • v₀) ^ 2) +
      (1 + D_tail x₀) * (ψ x₀ ^ 2 -
        min (ψ x₀ ^ 2) (ψ (x₀ + (if b₀ then (1 : ℝ) else -1) • v₀) ^ 2)) := by
  set y := x₀ + (if b₀ then (1 : ℝ) else -1) • v₀
  have ha : 0 ≤ ψ x₀ ^ 2 := sq_nonneg _
  have hb : 0 ≤ ψ y ^ 2 := sq_nonneg _
  have hmin_le : min (ψ x₀ ^ 2) (ψ y ^ 2) ≤ ψ x₀ ^ 2 := min_le_left _ _
  have hmin_nn : 0 ≤ min (ψ x₀ ^ 2) (ψ y ^ 2) := le_min ha hb
  rw [stepCost]
  cases h0 : step0Accept ψ D_tail v₀ x₀ b₀
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ (ψ y ≠ 0 ∧ D_tail y ≤ 1 + D_tail x₀) := by
      intro hc
      have ht := (step0Accept_eq_true_iff ψ D_tail v₀ x₀ b₀).mpr hc
      rw [h0] at ht
      exact Bool.false_ne_true ht
    by_cases hy0 : ψ y = 0
    · have hy2 : ψ y ^ 2 = 0 := by simp [hy0]
      rw [hy2, min_eq_right ha]
      linarith
    · have hgt : 1 + D_tail x₀ < D_tail y := not_le.mp fun hle ↦ hnot ⟨hy0, hle⟩
      nlinarith
  · simp only [↓reduceIte]
    have hle : D_tail y ≤ 1 + D_tail x₀ := ((step0Accept_eq_true_iff ψ D_tail v₀ x₀ b₀).mp h0).2
    nlinarith

private lemma exists_state_online_thinning {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_norm : ∫ z, ψ z ^ 2 = 1) :
    ∀ (m : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin n)),
      ∃ accBool : EuclideanSpace ℝ (Fin n) → (Fin m → Bool) → Fin m → Bool,
        (∀ (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin m) {b₁ b₂ : Fin m → Bool},
          (∀ j : Fin m, j ≤ i → b₁ j = b₂ j) → accBool x₀ b₁ i = accBool x₀ b₂ i) ∧
        (∀ (b : Fin m → Bool) (i : Fin m), Measurable (fun x₀ ↦ accBool x₀ b i)) ∧
        (∀ (x₀ : EuclideanSpace ℝ (Fin n)), ψ x₀ ≠ 0 →
          ∀ (ε : Fin m → ℝ), Discrepancy.IsSignVector ε → ∀ k : ℕ,
            ψ (x₀ + acceptedPrefixSum v (fun s ↦ accBool x₀ (signBool s)) ε k) ≠ 0) ∧
        (∫ x₀, expectedDiscard accBool x₀ * ψ x₀ ^ 2 ≤
          ∑ i : Fin m, Real.sqrt (∫ z, ⟪gradient ψ z, v i⟫ ^ 2)) := by
  intro m
  induction m with
  | zero =>
    intro v
    refine ⟨fun _ _ i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i, ?_, ?_⟩
    · intro x₀ hψ0 ε _ k
      have h0 : acceptedPrefixSum v (fun _ i ↦ Fin.elim0 i) ε k = 0 := by
        simp [acceptedPrefixSum_apply]
      simpa [h0] using hψ0
    · simp [expectedDiscard]
  | succ m ih =>
    intro v
    let v_tail : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ v j.succ
    obtain ⟨accBool_tail, h_online_tail, h_meas_tail, h_supp_tail, h_int_tail⟩ := ih v_tail
    let D_tail : EuclideanSpace ℝ (Fin n) → ℝ := expectedDiscard accBool_tail
    have hD_meas : Measurable D_tail := measurable_expectedDiscard h_meas_tail
    have hD_abs : ∀ x, |D_tail x| ≤ (m : ℝ) := fun x ↦ by
      rw [abs_of_nonneg (expectedDiscard_nonneg accBool_tail x)]
      exact expectedDiscard_le accBool_tail x
    have hstep0_meas : ∀ b₀ : Bool, Measurable (fun x₀ ↦ step0Accept ψ D_tail (v 0) x₀ b₀) := by
      intro b₀
      refine measurable_bool_of_measurableSet ?_
      have heq : {x₀ | step0Accept ψ D_tail (v 0) x₀ b₀ = true} =
          {x₀ | ψ (x₀ + (if b₀ then (1 : ℝ) else -1) • v 0) ≠ 0} ∩
          {x₀ | D_tail (x₀ + (if b₀ then (1 : ℝ) else -1) • v 0) ≤ 1 + D_tail x₀} := by
        ext x₀; exact step0Accept_eq_true_iff ψ D_tail (v 0) x₀ b₀
      rw [heq]
      exact ((isOpen_ne.preimage (hψ_smooth.continuous.comp
        (continuous_id.add continuous_const))).measurableSet).inter
          (measurableSet_le (hD_meas.comp (measurable_id.add_const _))
            (measurable_const.add hD_meas))
    let nextState : EuclideanSpace ℝ (Fin n) → Bool → EuclideanSpace ℝ (Fin n) := fun x₀ b₀ ↦
      if step0Accept ψ D_tail (v 0) x₀ b₀ = true then
        x₀ + (if b₀ then (1 : ℝ) else -1) • v 0 else x₀
    have hnext_meas : ∀ b₀ : Bool, Measurable (fun x₀ ↦ nextState x₀ b₀) := fun b₀ ↦
      Measurable.ite ((measurableSet_singleton true).preimage (hstep0_meas b₀))
        (measurable_id.add_const _) measurable_id
    let accBool : EuclideanSpace ℝ (Fin n) → (Fin (m + 1) → Bool) → Fin (m + 1) → Bool :=
      fun x₀ b i ↦ Fin.cases (step0Accept ψ D_tail (v 0) x₀ (b 0))
        (fun j ↦ accBool_tail (nextState x₀ (b 0)) (fun r ↦ b r.succ) j) i
    refine ⟨accBool, ?_, ?_, ?_, ?_⟩
    · intro x₀ i b₁ b₂ hb
      have hb0 : b₁ 0 = b₂ 0 := hb 0 (Fin.zero_le i)
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp [accBool, hb0]
      · simp only [accBool, Fin.cases_succ, hb0]
        exact h_online_tail _ j fun r hr ↦ hb r.succ (Fin.succ_le_succ_iff.mpr hr)
    · intro b i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact hstep0_meas (b 0)
      · exact (h_meas_tail (fun r ↦ b r.succ) j).comp (hnext_meas (b 0))
    · intro x₀ hψ0 ε hε k
      have hs0 : (if signBool ε 0 then (1 : ℝ) else -1) = ε 0 := by
        rcases Discrepancy.isSignVector_iff.mp hε 0 with h1 | h1 <;> simp [signBool, h1]
      cases k with
      | zero => simpa using hψ0
      | succ k' =>
        let b₀ := signBool ε 0
        let x₁ := nextState x₀ b₀
        let ε_tail : Fin m → ℝ := fun j ↦ ε j.succ
        have hx₁_nz : ψ x₁ ≠ 0 := by
          by_cases hacc0 : step0Accept ψ D_tail (v 0) x₀ b₀ = true
          · simp only [x₁, nextState, hacc0, ↓reduceIte]
            exact ((step0Accept_eq_true_iff ψ D_tail (v 0) x₀ b₀).mp hacc0).1
          · simp only [x₁, nextState, hacc0]
            exact hψ0
        have hsum_eq : x₀ + acceptedPrefixSum v (fun s ↦ accBool x₀ (signBool s)) ε (k' + 1) =
            x₁ + acceptedPrefixSum v_tail (fun s ↦ accBool_tail x₁ (signBool s)) ε_tail k' := by
          rw [acceptedPrefixSum_apply, acceptedPrefixSum_apply, Finset.sum_filter,
            Finset.sum_filter, Fin.sum_univ_succ]
          have htail_eq : ∀ j : Fin m,
              (if (j.succ : ℕ) < k' + 1 ∧ accBool x₀ (signBool ε) j.succ = true then
                ε j.succ • v j.succ else 0) =
              (if (j : ℕ) < k' ∧ accBool_tail x₁ (signBool ε_tail) j = true then
                ε_tail j • v_tail j else 0) := fun j ↦ by
            have hlt : ((j.succ : ℕ) < k' + 1) ↔ ((j : ℕ) < k') := Nat.succ_lt_succ_iff
            have hss : (fun r : Fin m ↦ signBool ε r.succ) = signBool ε_tail := rfl
            simp only [accBool, Fin.cases_succ, hlt, hss, x₁, b₀, ε_tail, v_tail]
          simp_rw [htail_eq]
          have h0_lt : ((0 : Fin (m + 1)) : ℕ) < k' + 1 := Nat.zero_lt_succ k'
          simp only [accBool, Fin.cases_zero, h0_lt, true_and]
          by_cases hacc0 : step0Accept ψ D_tail (v 0) x₀ b₀ = true
          · simp only [x₁, nextState, b₀, hacc0, ↓reduceIte, hs0, add_assoc]
          · simp only [x₁, nextState, b₀, hacc0, Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [hsum_eq]
        exact h_supp_tail x₁ hx₁_nz ε_tail (hε.comp Fin.succ) k'
    · have hD_step : ∀ x₀ : EuclideanSpace ℝ (Fin n),
          expectedDiscard accBool x₀ =
            (1 / 2 : ℝ) * (stepCost ψ D_tail (v 0) x₀ true +
              stepCost ψ D_tail (v 0) x₀ false) := by
        intro x₀
        rw [expectedDiscard]
        have h_card : ∀ b : Fin (m + 1) → Bool,
            (discardedCount (fun s ↦ accBool x₀ (signBool s))
              (Discrepancy.signVecOfBool b) : ℝ) =
            (if step0Accept ψ D_tail (v 0) x₀ (b 0) = false then (1 : ℝ) else 0) +
              (discardedCount (fun s ↦ accBool_tail (nextState x₀ (b 0)) (signBool s))
                (Discrepancy.signVecOfBool (fun r ↦ b r.succ)) : ℝ) := fun b ↦ by
          rw [discardedCount_cast_eq_sum, discardedCount_cast_eq_sum, Fin.sum_univ_succ]
          simp only [signBool_signVecOfBool, accBool, Fin.cases_zero, Fin.cases_succ]
        simp_rw [h_card]
        rw [← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Bool)).sum_comp]
        simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
        have h_branch : ∀ b₀ : Bool,
            (1 / 2 : ℝ) ^ m * ∑ b_tail : Fin m → Bool,
              ((if step0Accept ψ D_tail (v 0) x₀ b₀ = false then (1 : ℝ) else 0) +
                (discardedCount (fun s ↦ accBool_tail (nextState x₀ b₀) (signBool s))
                  (Discrepancy.signVecOfBool b_tail) : ℝ)) =
              stepCost ψ D_tail (v 0) x₀ b₀ := by
          intro b₀
          rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ,
            Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, half_pow_mul_two_pow,
            one_mul]
          dsimp only [stepCost, nextState]
          cases step0Accept ψ D_tail (v 0) x₀ b₀ <;> simp [D_tail, expectedDiscard]
        rw [Fintype.sum_bool, pow_succ,
          show (1 / 2 : ℝ) ^ m * (1 / 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m by ring,
          mul_assoc, mul_add, h_branch true, h_branch false]
      simp_rw [hD_step]
      have hψ2_int := integrable_sq_of_contDiff_hasCompactSupport hψ_smooth hψ_supp
      have hcost_int : ∀ b₀ : Bool,
          Integrable (fun x₀ ↦ stepCost ψ D_tail (v 0) x₀ b₀ * ψ x₀ ^ 2) := by
        intro b₀
        have hm_c : Measurable (fun x₀ ↦ stepCost ψ D_tail (v 0) x₀ b₀) :=
          Measurable.ite ((measurableSet_singleton true).preimage (hstep0_meas b₀))
            (hD_meas.comp (measurable_id.add_const _)) (measurable_const.add hD_meas)
        refine integrable_mul_of_measurable_bounded (B := (m : ℝ) + 1) hm_c (fun x₀ ↦ ?_) hψ2_int
        rw [stepCost]
        cases h0 : step0Accept ψ D_tail (v 0) x₀ b₀
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [abs_of_nonneg (by linarith [expectedDiscard_nonneg accBool_tail x₀])]
          linarith [expectedDiscard_le accBool_tail x₀]
        · simp only [↓reduceIte]
          exact (hD_abs _).trans (by linarith)
      let u := v 0
      let minShift : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
        fun w x ↦ min (ψ x ^ 2) (ψ (x + w) ^ 2)
      have hmin_int : ∀ w, Integrable (minShift w) := fun w ↦
        hψ2_int.mono' ((hψ_smooth.continuous.pow 2).min
          ((hψ_smooth.continuous.comp (continuous_id.add continuous_const)).pow 2)
          ).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
            exact min_le_left _ _)
      have hD1_abs : ∀ x, |1 + D_tail x| ≤ (m : ℝ) + 1 := fun x ↦ by
        rw [abs_of_nonneg (by linarith [expectedDiscard_nonneg accBool_tail x])]
        linarith [expectedDiscard_le accBool_tail x]
      have hI_Dψ := integrable_mul_of_measurable_bounded hD_meas hD_abs hψ2_int
      have h_branch_int : ∀ b₀ : Bool,
          let w := (if b₀ then (1 : ℝ) else -1) • u
          ∫ x, stepCost ψ D_tail u x b₀ * ψ x ^ 2 ≤
            (∫ y, D_tail y * ψ y ^ 2) +
              ((∫ y, D_tail y * minShift (-w) y) - ∫ y, D_tail y * minShift w y) +
              ∫ y, (ψ y ^ 2 - minShift w y) := by
        intro b₀ w
        have hrem_int : Integrable (fun y ↦ ψ y ^ 2 - minShift w y) := hψ2_int.sub (hmin_int w)
        have hI1 : Integrable (fun x ↦ D_tail (x + w) * minShift w x) :=
          integrable_mul_of_measurable_bounded
            (hD_meas.comp (measurable_id.add_const w)) (fun x ↦ hD_abs (x + w)) (hmin_int w)
        have hI2 : Integrable (fun x ↦ (1 + D_tail x) * (ψ x ^ 2 - minShift w x)) :=
          integrable_mul_of_measurable_bounded (measurable_const.add hD_meas) hD1_abs hrem_int
        have hrhs : Integrable
            (fun x ↦ D_tail (x + w) * minShift w x + (1 + D_tail x) * (ψ x ^ 2 - minShift w x)) :=
          hI1.add hI2
        have h_mono : ∫ x, stepCost ψ D_tail u x b₀ * ψ x ^ 2 ≤
            (∫ x, D_tail (x + w) * minShift w x) +
              ∫ x, (1 + D_tail x) * (ψ x ^ 2 - minShift w x) := by
          refine (integral_mono (hcost_int b₀) hrhs fun x ↦ ?_).trans_eq (integral_add hI1 hI2)
          exact stepCost_mul_sq_le ψ D_tail u x b₀
        have h_sh : ∫ x, D_tail (x + w) * minShift w x = ∫ y, D_tail y * minShift (-w) y := by
          rw [← integral_add_right_eq_self (fun x ↦ D_tail (x + w) * minShift w x) (-w)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only [minShift]
          have h1 : y + -w + w = y := by abel
          rw [h1, min_comm]
        have hI_Dm := integrable_mul_of_measurable_bounded hD_meas hD_abs (hmin_int w)
        have hI_Dsub : Integrable (fun y ↦ D_tail y * ψ y ^ 2 - D_tail y * minShift w y) :=
          hI_Dψ.sub hI_Dm
        have h_sp : ∫ y, (1 + D_tail y) * (ψ y ^ 2 - minShift w y) =
            (∫ y, (ψ y ^ 2 - minShift w y)) +
              ((∫ y, D_tail y * ψ y ^ 2) - ∫ y, D_tail y * minShift w y) := by
          have hrew : (fun y ↦ (1 + D_tail y) * (ψ y ^ 2 - minShift w y)) =
              fun y ↦ (ψ y ^ 2 - minShift w y) + (D_tail y * ψ y ^ 2 - D_tail y * minShift w y) :=
            funext fun _ ↦ by ring
          rw [hrew, integral_add hrem_int hI_Dsub, integral_sub hI_Dψ hI_Dm]
        linarith
      have h_pos := h_branch_int true
      have h_neg := h_branch_int false
      have hw_pos : (if true then (1 : ℝ) else -1) • u = u := one_smul ℝ u
      have hw_neg : (if false then (1 : ℝ) else -1) • u = -u := neg_one_smul ℝ u
      dsimp only at h_pos h_neg
      rw [hw_pos] at h_pos
      rw [hw_neg, neg_neg] at h_neg
      have h_shift_rem : ∫ x, (ψ x ^ 2 - minShift (-u) x) =
          ∫ y, (ψ (y + u) ^ 2 - minShift u y) := by
        rw [← integral_add_right_eq_self (fun x ↦ ψ x ^ 2 - minShift (-u) x) u]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only [minShift]
        have h1 : y + u + -u = y := by abel
        rw [h1, min_comm]
      have hremP_int : Integrable (fun y ↦ ψ y ^ 2 - minShift u y) := hψ2_int.sub (hmin_int u)
      have hremS_int : Integrable (fun y ↦ ψ (y + u) ^ 2 - minShift u y) :=
        (hψ2_int.comp_add_right u).sub (hmin_int u)
      have h_abs_eq : (∫ y, (ψ y ^ 2 - minShift u y)) + ∫ y, (ψ (y + u) ^ 2 - minShift u y) =
          ∫ y, |ψ y ^ 2 - ψ (y + u) ^ 2| := by
        rw [← integral_add hremP_int hremS_int]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only [minShift]
        rcases le_total (ψ y ^ 2) (ψ (y + u) ^ 2) with hle | hle
        · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
        · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
      have h_lhs_split : ∫ x₀, (1 / 2 : ℝ) *
            (stepCost ψ D_tail u x₀ true + stepCost ψ D_tail u x₀ false) * ψ x₀ ^ 2 =
          (1 / 2 : ℝ) * ((∫ x₀, stepCost ψ D_tail u x₀ true * ψ x₀ ^ 2) +
            ∫ x₀, stepCost ψ D_tail u x₀ false * ψ x₀ ^ 2) := by
        have hrew : (fun x₀ ↦ (1 / 2 : ℝ) *
              (stepCost ψ D_tail u x₀ true + stepCost ψ D_tail u x₀ false) * ψ x₀ ^ 2) =
            fun x₀ ↦ (1 / 2 : ℝ) * (stepCost ψ D_tail u x₀ true * ψ x₀ ^ 2 +
              stepCost ψ D_tail u x₀ false * ψ x₀ ^ 2) := funext fun _ ↦ by ring
        rw [hrew, integral_const_mul, integral_add (hcost_int true) (hcost_int false)]
      have h_l1 := half_integral_abs_sq_sub_sq_le hψ_smooth hψ_supp hψ_norm u
      rw [Fin.sum_univ_succ]
      linarith

/-- Online vector-thinning theorem under the product Rademacher measure
`Discrepancy.rademacherPi (Fin m)`: for any centrally symmetric convex set `K ⊆ ℝⁿ`, any smooth
compactly supported unit-`L²` function `ψ` with `tsupport ψ ⊆ K`, and any vectors
`v : Fin m → ℝⁿ`, there exists a measurable online acceptance rule keeping all accepted prefix
sums inside `(2 : ℝ) • K` for every sign vector while bounding the expected number of discarded
steps by `∑ i, √(∫ z, ⟪gradient ψ z, v i⟫ ^ 2)`. -/
theorem thm_SV_rademacher {n m : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_conv : Convex ℝ K) (hK_symm : Discrepancy.IsZeroSymmetric K)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_smooth : ContDiff ℝ ∞ ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_norm : ∫ z, ψ z ^ 2 = 1)
    (hψ_sub : tsupport ψ ⊆ K) (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    ∃ accept : (Fin m → ℝ) → Fin m → Bool,
      IsOnlineAcceptRule accept ∧
      Measurable accept ∧
      (∀ ε : Fin m → ℝ, Discrepancy.IsSignVector ε →
        ∀ k : ℕ, acceptedPrefixSum v accept ε k ∈ (2 : ℝ) • K) ∧
      Integrable (fun ε ↦ (discardedCount accept ε : ℝ))
        (Discrepancy.rademacherPi (Fin m)) ∧
      ∫ ε, (discardedCount accept ε : ℝ) ∂(Discrepancy.rademacherPi (Fin m)) ≤
        ∑ i : Fin m, Real.sqrt (∫ z, ⟪gradient ψ z, v i⟫ ^ 2) := by
  obtain ⟨accBool, h_online, h_meas_x, h_supp, h_int_bound⟩ :=
    exists_state_online_thinning hψ_smooth hψ_supp hψ_norm m v
  let D : EuclideanSpace ℝ (Fin n) → ℝ := expectedDiscard accBool
  have hψ2_int := integrable_sq_of_contDiff_hasCompactSupport hψ_smooth hψ_supp
  have hDψ_int : Integrable (fun x₀ ↦ D x₀ * ψ x₀ ^ 2) :=
    integrable_mul_of_measurable_bounded (measurable_expectedDiscard h_meas_x)
      (fun x₀ ↦ by
        rw [abs_of_nonneg (expectedDiscard_nonneg accBool x₀)]
        exact expectedDiscard_le accBool x₀) hψ2_int
  set B : ℝ := ∫ x₀, D x₀ * ψ x₀ ^ 2
  have hex_x₀ : ∃ x₀ : EuclideanSpace ℝ (Fin n), ψ x₀ ≠ 0 ∧ D x₀ ≤ B := by
    by_contra! hbad
    have hg_nonneg : ∀ x, 0 ≤ (D x - B) * ψ x ^ 2 := fun x ↦ by
      by_cases hx0 : ψ x = 0
      · simp [hx0]
      · exact mul_nonneg (sub_nonneg.mpr (hbad x hx0).le) (sq_nonneg _)
    have hrew : (fun x ↦ (D x - B) * ψ x ^ 2) = fun x ↦ D x * ψ x ^ 2 - B * ψ x ^ 2 :=
      funext fun _ ↦ by ring
    have hg_int : Integrable (fun x ↦ (D x - B) * ψ x ^ 2) :=
      hrew ▸ hDψ_int.sub (hψ2_int.const_mul B)
    have hg_zero_int : ∫ x, (D x - B) * ψ x ^ 2 = 0 := by
      rw [hrew, integral_sub hDψ_int (hψ2_int.const_mul B), integral_const_mul, hψ_norm, mul_one,
        sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall hg_nonneg) hg_int).mp hg_zero_int
    have hψ2_ae : (fun x ↦ ψ x ^ 2) =ᵐ[volume] fun _ ↦ 0 := by
      filter_upwards [hae] with x hx
      by_contra hx2
      exact mul_ne_zero (sub_pos.mpr (hbad x fun h0 ↦ hx2 (by simp [h0]))).ne' hx2 hx
    exact one_ne_zero (by rw [← hψ_norm, integral_congr_ae hψ2_ae, integral_zero])
  obtain ⟨x₀, hψ0, hDx₀⟩ := hex_x₀
  let accept : (Fin m → ℝ) → Fin m → Bool := fun ε ↦ accBool x₀ (signBool ε)
  have hacc_meas : Measurable accept :=
    (Measurable.of_discrete (f := accBool x₀)).comp (measurable_signBool m)
  have hdisc_meas := measurable_discardedCount_of_measurable hacc_meas
  have hdisc_bdd : ∀ ε : Fin m → ℝ, ‖(discardedCount accept ε : ℝ)‖ ≤ (m : ℝ) := fun ε ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (discardedCount_le accept ε)
  refine ⟨accept, ?_, hacc_meas, ?_, ?_, ?_⟩
  · rw [isOnlineAcceptRule_iff]
    exact fun i _ _ hε ↦ h_online x₀ i fun j hj ↦ by simp [signBool, hε j hj]
  · intro ε hε k
    have hx₀K : x₀ ∈ K := hψ_sub (subset_tsupport ψ (Function.mem_support.mpr hψ0))
    have hyK : x₀ + acceptedPrefixSum v accept ε k ∈ K :=
      hψ_sub (subset_tsupport ψ (Function.mem_support.mpr (h_supp x₀ hψ0 ε hε k)))
    have hmidK :
        (1 / 2 : ℝ) • (x₀ + acceptedPrefixSum v accept ε k) + (1 / 2 : ℝ) • (-x₀) ∈ K :=
      hK_conv hyK (hK_symm.neg_mem hx₀K) (by norm_num) (by norm_num) (by norm_num)
    have h2K := Set.smul_mem_smul_set (a := (2 : ℝ)) hmidK
    have hid : (2 : ℝ) • ((1 / 2 : ℝ) • (x₀ + acceptedPrefixSum v accept ε k) +
        (1 / 2 : ℝ) • (-x₀)) = acceptedPrefixSum v accept ε k := by module
    rwa [hid] at h2K
  · exact (integrable_const (m : ℝ)).mono' hdisc_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hdisc_bdd)
  · rw [integral_rademacherPi_eq_sum_bool hdisc_meas ⟨m, hdisc_bdd⟩]
    exact hDx₀.trans h_int_bound

/-- General probability-space form of the online vector-thinning theorem for any mutually
independent fair Rademacher sign sequence `ε : Fin m → Ω → ℝ` on a probability space `(Ω, μ)`. -/
theorem thm_SV {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_conv : Convex ℝ K) (hK_symm : Discrepancy.IsZeroSymmetric K)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_smooth : ContDiff ℝ ∞ ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_norm : ∫ z, ψ z ^ 2 = 1)
    (hψ_sub : tsupport ψ ⊆ K) (v : Fin m → EuclideanSpace ℝ (Fin n))
    {ε : Fin m → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun ε μ)
    (h_rad : ∀ i : Fin m, Measure.map (ε i) μ = TauCeti.Probability.rademacherMeasure) :
    ∃ accept : (Fin m → ℝ) → Fin m → Bool,
      IsOnlineAcceptRule accept ∧
      Measurable accept ∧
      (∀ s : Fin m → ℝ, Discrepancy.IsSignVector s →
        ∀ k : ℕ, acceptedPrefixSum v accept s k ∈ (2 : ℝ) • K) ∧
      (∀ᵐ x ∂μ, ∀ k : ℕ,
        acceptedPrefixSum v accept (fun i ↦ ε i x) k ∈ (2 : ℝ) • K) ∧
      Integrable (fun x ↦ (discardedCount accept (fun i ↦ ε i x) : ℝ)) μ ∧
      ∫ x, (discardedCount accept (fun i ↦ ε i x) : ℝ) ∂μ ≤
        ∑ i : Fin m, Real.sqrt (∫ z, ⟪gradient ψ z, v i⟫ ^ 2) := by
  obtain ⟨accept, h_online, h_meas, h_det, h_int_rad, h_exp_rad⟩ :=
    thm_SV_rademacher hK_conv hK_symm hψ_smooth hψ_supp hψ_norm hψ_sub v
  have hε_meas : ∀ i : Fin m, AEMeasurable (ε i) μ := fun i ↦
    TauCeti.Probability.aemeasurable_of_map_eq_rademacherMeasure (h_rad i)
  let Φ : Ω → Fin m → ℝ := fun x i ↦ ε i x
  have hΦ_meas : AEMeasurable Φ μ := AEMeasurable.of_eval hε_meas
  have hmap : Measure.map Φ μ = Discrepancy.rademacherPi (Fin m) := by
    rw [(ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hε_meas).mp h_indep,
      Discrepancy.rademacherPi_def]
    congr 1
    exact funext h_rad
  have hdisc_meas := measurable_discardedCount_of_measurable h_meas
  have hae_sign : ∀ᵐ x ∂μ, Discrepancy.IsSignVector (Φ x) :=
    (ae_all_iff.mpr fun i ↦
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (h_rad i)).mono
      fun _ hx ↦ Discrepancy.isSignVector_iff.mpr hx
  refine ⟨accept, h_online, h_meas, h_det, hae_sign.mono fun x hx k ↦ h_det (Φ x) hx k, ?_, ?_⟩
  · rw [← hmap] at h_int_rad
    exact h_int_rad.comp_aemeasurable hΦ_meas
  · rw [← integral_map hΦ_meas hdisc_meas.aestronglyMeasurable, hmap]
    exact h_exp_rad

end

end Papers.arxiv_2610_00375

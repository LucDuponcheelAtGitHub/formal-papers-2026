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

public import Papers.arxiv_2605_17232.Adjoint
public import Papers.arxiv_2605_17232.TrainingLosses

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Score Representations, Time-Ratio Bounds, and Uniformization Step Complexity Lemmas

Auxiliary score-representation, logarithmic time-ratio, and uniformization expected step-count
lemmas for `arXiv:2605.17232v5` under standard Lean axioms.

## Main definitions

* `prodKernelMarginal`, `posteriorDist`, `posteriorCoordMarginal`, `maskedTokKernel`,
  `uniformTokKernel`: factorized forward marginals, Bayes posteriors, and single-token kernels.
* `uniformizationPoissonRate`, `expectedUniformizationSteps`: uniformization Poisson rates
  `\Lambda_k` and expected step counts `\mathbb{E}[N]`.

## Main results

* `discreteScore_prodKernelMarginal_eq_posterior_expectation`,
  `discreteScore_masked_eq_ratio_mul_posteriorCoord`,
  `sum_discreteScore_mul_maskedRateMatrix_le`,
  `sum_discreteScore_mul_maskedRateMatrix_le_div_integral`.
* `sub_one_le_div_log_mul_log`, `time_ratio_sub_div_le`, `timeGrid_ratio_sub_div_le`.
* `expectedUniformizationSteps_masked_le`, `expectedUniformizationSteps_uniform_le`.

## References

* `main.tex` (`arXiv:2605.17232v5`):
  `Lemma I.1` (`main.tex:2056-2061`), `Eq. (111)` (`main.tex:2263-2272`).
-/

public section

namespace Papers.arxiv_2605_17232

open scoped BigOperators Matrix
open MeasureTheory Set

/-! ### 1. Factorized posteriors and conditional score representation -/

section TokenKernels

/-- Single-token masked transition kernel `I + \alpha_t Q^{\mathrm{masked}}`. -/
noncomputable def maskedTokKernel (S : Type*) [DecidableEq S] (m : S) (β : ℝ → ℝ) (t : ℝ) :
    Matrix S S ℝ := 1 + singleTokenMaskProb β t • maskedTokGenerator S m

theorem maskedTokKernel_apply {S : Type*} [DecidableEq S] (m : S) (β : ℝ → ℝ) (t : ℝ) (u v : S) :
    maskedTokKernel S m β t u v =
      (if u = v then 1 - singleTokenMaskProb β t else 0) +
        (if v = m then singleTokenMaskProb β t else 0) :=
  one_add_smul_maskedTokGenerator_apply m (singleTokenMaskProb β t) u v

/-- Single-token uniform transition kernel `I + \alpha_t Q^{\mathrm{uniform}}`. -/
noncomputable def uniformTokKernel (S : Type*) [Fintype S] [DecidableEq S] (β : ℝ → ℝ) (t : ℝ) :
    Matrix S S ℝ := 1 + singleTokenMaskProb β t • uniformTokGenerator S

theorem uniformTokKernel_apply {S : Type*} [Fintype S] [DecidableEq S] (β : ℝ → ℝ) (t : ℝ)
    (u v : S) :
    uniformTokKernel S β t u v =
      (if u = v then 1 - singleTokenMaskProb β t else 0) +
        singleTokenMaskProb β t * (Fintype.card S : ℝ)⁻¹ :=
  one_add_smul_uniformTokGenerator_apply (singleTokenMaskProb β t) u v

/-- Entrywise nonnegativity of `maskedTokKernel S m β t` whenever `0 ≤ ∫_0^t β`. -/
theorem maskedTokKernel_nonneg {S : Type*} [DecidableEq S] (m : S) {β : ℝ → ℝ} {t : ℝ}
    (hint_nn : 0 ≤ ∫ u in (0 : ℝ)..t, β u) (u v : S) : 0 ≤ maskedTokKernel S m β t u v := by
  have hα0 : 0 ≤ singleTokenMaskProb β t := by
    rw [singleTokenMaskProb_apply]; exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hα1 : 0 ≤ 1 - singleTokenMaskProb β t := by
    rw [singleTokenMaskProb_apply]; linarith [Real.exp_pos (-∫ u in (0 : ℝ)..t, β u)]
  rw [maskedTokKernel_apply]; split_ifs <;> linarith

/-- Under `0 < ∫_0^t β`, every transition into `m` has strictly positive likelihood. -/
theorem maskedTokKernel_mask_pos {S : Type*} [DecidableEq S] (m : S) {β : ℝ → ℝ} {t : ℝ}
    (hpos : 0 < ∫ u in (0 : ℝ)..t, β u) (u : S) : 0 < maskedTokKernel S m β t u m := by
  have hα : 0 < singleTokenMaskProb β t := by
    rw [singleTokenMaskProb_apply]; exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [maskedTokKernel_apply]; by_cases hum : u = m <;> simp [hum, hα]

end TokenKernels

section FactorizedPosterior

variable {S : Type*} [Fintype S] {d : ℕ}

/-- Forward marginal induced by `p₀` and a factorized single-token transition kernel `K`. -/
def prodKernelMarginal (K : Matrix S S ℝ) (p₀ : (Fin d → S) → ℝ) (x : Fin d → S) : ℝ :=
  ∑ x₀ : Fin d → S, p₀ x₀ * ∏ k : Fin d, K (x₀ k) (x k)

theorem prodKernelMarginal_apply (K : Matrix S S ℝ) (p₀ : (Fin d → S) → ℝ) (x : Fin d → S) :
    prodKernelMarginal K p₀ x = ∑ x₀ : Fin d → S, p₀ x₀ * ∏ k : Fin d, K (x₀ k) (x k) := by rfl

/-- `prodKernelMarginal K p₀ x` is nonnegative whenever `p₀` and `K` are nonnegative. -/
theorem prodKernelMarginal_nonneg {K : Matrix S S ℝ} {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ∀ x₀, 0 ≤ p₀ x₀) (hK : ∀ u v, 0 ≤ K u v) (x : Fin d → S) :
    0 ≤ prodKernelMarginal K p₀ x :=
  Finset.sum_nonneg fun x₀ _ ↦ mul_nonneg (hp₀ x₀) (Finset.prod_nonneg fun k _ ↦ hK (x₀ k) (x k))

/-- Bayes posterior distribution `p_{0|t}(x₀ | x)` for a factorized transition kernel `K`. -/
noncomputable def posteriorDist (K : Matrix S S ℝ) (p₀ : (Fin d → S) → ℝ) (x x₀ : Fin d → S) : ℝ :=
  p₀ x₀ * (∏ k : Fin d, K (x₀ k) (x k)) / prodKernelMarginal K p₀ x

theorem posteriorDist_apply (K : Matrix S S ℝ) (p₀ : (Fin d → S) → ℝ) (x x₀ : Fin d → S) :
    posteriorDist K p₀ x x₀ =
      p₀ x₀ * (∏ k : Fin d, K (x₀ k) (x k)) / prodKernelMarginal K p₀ x := by rfl

/-- When `p₀` is a probability distribution, `K ≥ 0`, and `prodKernelMarginal K p₀ x ≠ 0`,
`posteriorDist K p₀ x` is a probability distribution. -/
theorem isProbDist_posteriorDist {K : Matrix S S ℝ} {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) (hK : ∀ u v, 0 ≤ K u v) {x : Fin d → S}
    (hx : prodKernelMarginal K p₀ x ≠ 0) :
    ProbabilityTheory.IsProbDist (posteriorDist K p₀ x) := by
  have hden_nn := prodKernelMarginal_nonneg hp₀.nonneg hK x
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun x₀ ↦ div_nonneg
    (mul_nonneg (hp₀.nonneg x₀) (Finset.prod_nonneg fun k _ ↦ hK (x₀ k) (x k))) hden_nn, ?_⟩
  simp_rw [posteriorDist_apply, ← Finset.sum_div, ← prodKernelMarginal_apply]; exact div_self hx

/-- Single-coordinate posterior marginal `p_{0|t}^i(v | x)` at coordinate `i` and token `v`. -/
noncomputable def posteriorCoordMarginal [DecidableEq S] (K : Matrix S S ℝ)
    (p₀ : (Fin d → S) → ℝ) (i : Fin d) (v : S) (x : Fin d → S) : ℝ :=
  ∑ x₀ ∈ Finset.univ.filter (fun x₀ : Fin d → S ↦ x₀ i = v), posteriorDist K p₀ x x₀

theorem posteriorCoordMarginal_apply [DecidableEq S] (K : Matrix S S ℝ) (p₀ : (Fin d → S) → ℝ)
    (i : Fin d) (v : S) (x : Fin d → S) :
    posteriorCoordMarginal K p₀ i v x =
      ∑ x₀ ∈ Finset.univ.filter (fun x₀ : Fin d → S ↦ x₀ i = v), posteriorDist K p₀ x x₀ := by rfl

/-- Expectations depending only on coordinate `i` reduce to `posteriorCoordMarginal`. -/
theorem sum_posteriorDist_mul_coord [DecidableEq S] (K : Matrix S S ℝ) (p₀ : (Fin d → S) → ℝ)
    (i : Fin d) (x : Fin d → S) (f : S → ℝ) :
    ∑ x₀ : Fin d → S, posteriorDist K p₀ x x₀ * f (x₀ i) =
      ∑ v : S, posteriorCoordMarginal K p₀ i v x * f v := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset S)) (g := fun x₀ ↦ x₀ i)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [posteriorCoordMarginal_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x₀ hx₀ ↦ by rw [(Finset.mem_filter.mp hx₀).2]

/-- When `p₀` is a probability distribution, `K ≥ 0`, and `prodKernelMarginal K p₀ x ≠ 0`,
`fun v ↦ posteriorCoordMarginal K p₀ i v x` is a probability distribution on `S`. -/
theorem isProbDist_posteriorCoordMarginal [DecidableEq S] {K : Matrix S S ℝ}
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) (hK : ∀ u v, 0 ≤ K u v)
    {x : Fin d → S} (hx : prodKernelMarginal K p₀ x ≠ 0) (i : Fin d) :
    ProbabilityTheory.IsProbDist (fun v ↦ posteriorCoordMarginal K p₀ i v x) := by
  have hpost := isProbDist_posteriorDist hp₀ hK hx
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun v ↦ Finset.sum_nonneg fun x₀ _ ↦ hpost.nonneg x₀, ?_⟩
  have h1 := sum_posteriorDist_mul_coord K p₀ i x (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h1; rw [← h1, hpost.sum_eq_one]

/-- Conditional representation of the discrete score for a factorized product transition kernel. -/
theorem discreteScore_prodKernelMarginal_eq_posterior_expectation
    (K : Matrix S S ℝ) (p₀ : (Fin d → S) → ℝ) {x y : Fin d → S} (i : Fin d)
    (hy : y = Function.update x i (y i)) (hx : prodKernelMarginal K p₀ x ≠ 0)
    (hdiv : ∀ x₀ : Fin d → S,
      p₀ x₀ * (∏ k ∈ Finset.univ.erase i, K (x₀ k) (x k)) * K (x₀ i) (y i) ≠ 0 →
      K (x₀ i) (x i) ≠ 0) :
    discreteScore (prodKernelMarginal K p₀) x y =
      ∑ x₀ : Fin d → S, posteriorDist K p₀ x x₀ * (K (x₀ i) (y i) / K (x₀ i) (x i)) := by
  rw [discreteScore_apply, prodKernelMarginal_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  rw [posteriorDist_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have herase : ∏ k ∈ Finset.univ.erase i, K (x₀ k) (y k) =
      ∏ k ∈ Finset.univ.erase i, K (x₀ k) (x k) :=
    Finset.prod_congr rfl fun k hk ↦ by rw [hy, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [herase]
  by_cases hkx : K (x₀ i) (x i) = 0
  · have hzero : p₀ x₀ * (∏ k ∈ Finset.univ.erase i, K (x₀ k) (x k)) * K (x₀ i) (y i) = 0 := by
      by_contra hne; exact hdiv x₀ hne hkx
    rw [← mul_assoc, hzero, zero_div, hkx, mul_zero, mul_zero, zero_div, zero_mul]
  · field_simp [hx, hkx]

/-- Identification of `forwardMarginal` with `prodKernelMarginal` when `Q₀ * Q₀ = -Q₀`. -/
theorem forwardMarginal_eq_prodKernelMarginal [DecidableEq S] {Q₀ : Matrix S S ℝ}
    (hQ₀ : Q₀.IsMarkovGenerator) (hidem : Q₀ * Q₀ = -Q₀) (d : ℕ) {β : ℝ → ℝ} {T t : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u) (hint : IntervalIntegrable β volume 0 T)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (p₀ : (Fin d → S) → ℝ) :
    forwardMarginal Q₀ d β T p₀ t =
      prodKernelMarginal (1 + singleTokenMaskProb β t • Q₀) p₀ := by
  ext x
  rw [forwardMarginal_eq_sum_prod hQ₀ hidem d hT hnn hint ht0 htT, prodKernelMarginal_apply,
    singleTokenMaskProb_apply]

/-- Masked forward marginal equals `prodKernelMarginal (maskedTokKernel S m β t) p₀`. -/
theorem forwardMarginal_masked_eq_prodKernelMarginal [DecidableEq S] (m : S) (d : ℕ)
    {β : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T) (hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u)
    (hint : IntervalIntegrable β volume 0 T) (ht0 : 0 ≤ t) (htT : t ≤ T) (p₀ : (Fin d → S) → ℝ) :
    forwardMarginal (maskedTokGenerator S m) d β T p₀ t =
      prodKernelMarginal (maskedTokKernel S m β t) p₀ :=
  forwardMarginal_eq_prodKernelMarginal (isMarkovGenerator_maskedTokGenerator m)
    (maskedTokGenerator_mul_self m) d hT hnn hint ht0 htT p₀

/-- Uniform forward marginal equals `prodKernelMarginal (uniformTokKernel S β t) p₀`. -/
theorem forwardMarginal_uniform_eq_prodKernelMarginal [DecidableEq S] [Nonempty S] (d : ℕ)
    {β : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T) (hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u)
    (hint : IntervalIntegrable β volume 0 T) (ht0 : 0 ≤ t) (htT : t ≤ T) (p₀ : (Fin d → S) → ℝ) :
    forwardMarginal (uniformTokGenerator S) d β T p₀ t =
      prodKernelMarginal (uniformTokKernel S β t) p₀ :=
  forwardMarginal_eq_prodKernelMarginal isMarkovGenerator_uniformTokGenerator
    uniformTokGenerator_mul_self d hT hnn hint ht0 htT p₀

end FactorizedPosterior

/-! ### 2. Masked score representation and upper bound (`Lemma I.2` & `Lemma I.3`) -/

section MaskedScoreBounds

variable {S : Type*} [DecidableEq S]

/-- A strictly positive masked forward transition rate `Q_t(y, x) > 0` (with `β t ≥ 0`) determines
a unique coordinate `i` where `y = Function.update x i (y i)`, `x i = m`, and `y i ≠ m`. -/
theorem existsUnique_coord_of_maskedRateMatrix_pos {m : S} {d : ℕ} {β : ℝ → ℝ} {t : ℝ}
    (hβ : 0 ≤ β t) {x y : Fin d → S} (hpos : 0 < maskedRateMatrix m d β t y x) :
    ∃! i : Fin d, y = Function.update x i (y i) ∧ x i = m ∧ y i ≠ m := by
  have hxy : x ≠ y := by
    intro h; subst h
    have hle : productTokGenerator (maskedTokGenerator S m) d x x ≤ 0 := by
      rw [productTokGenerator_def, ProbabilityTheory.productGenerator_apply_diag]
      exact Finset.sum_nonpos fun i _ ↦ by
        simp only [maskedTokGenerator_apply, ↓reduceIte]; split_ifs <;> norm_num
    linarith [maskedRateMatrix_apply m d β t x x, mul_nonpos_of_nonneg_of_nonpos hβ hle]
  have hmem : x ∈ successorFinset m d y := by
    by_contra hnot
    rw [maskedRateMatrix_apply, productTokGenerator_masked_eq_ite_mem_successorFinset m d hxy,
      ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨i, hother, hxm, hym⟩ := (mem_successorFinset_iff m d y x).mp hmem
  have hy_upd : y = Function.update x i (y i) := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, (hother j hj).symm]
  exact ⟨i, ⟨hy_upd, hxm, hym⟩, fun j ⟨_, hxmj, hyjm⟩ ↦
    by_contra fun hji ↦ hyjm ((hother j hji).symm.trans hxmj)⟩

variable [Fintype S]

/-- Score representation under the masked rate. -/
theorem discreteScore_masked_eq_ratio_mul_posteriorCoord (m : S) (d : ℕ) {β : ℝ → ℝ} {T t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u)
    (hint : IntervalIntegrable β volume 0 T) (hpos_int : 0 < ∫ u in (0 : ℝ)..t, β u)
    {p₀ : (Fin d → S) → ℝ} {x y : Fin d → S}
    (hpx : forwardMarginal (maskedTokGenerator S m) d β T p₀ t x ≠ 0)
    (i : Fin d) (hy : y = Function.update x i (y i)) (hxm : x i = m) (hym : y i ≠ m) :
    discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y =
      (Real.exp (-∫ u in (0 : ℝ)..t, β u) / (1 - Real.exp (-∫ u in (0 : ℝ)..t, β u))) *
        posteriorCoordMarginal (maskedTokKernel S m β t) p₀ i (y i) x := by
  have hmarg := forwardMarginal_masked_eq_prodKernelMarginal m d (ht0.trans htT) hnn hint ht0 htT p₀
  rw [hmarg] at hpx ⊢
  rw [discreteScore_prodKernelMarginal_eq_posterior_expectation (maskedTokKernel S m β t) p₀ i hy
    hpx (fun x₀ _ ↦ by rw [hxm]; exact (maskedTokKernel_mask_pos m hpos_int (x₀ i)).ne'),
    sum_posteriorDist_mul_coord (f := fun v ↦
      maskedTokKernel S m β t v (y i) / maskedTokKernel S m β t v (x i))]
  have hterm (v : S) :
      posteriorCoordMarginal (maskedTokKernel S m β t) p₀ i v x *
          (maskedTokKernel S m β t v (y i) / maskedTokKernel S m β t v (x i)) =
        if v = y i then
          (Real.exp (-∫ u in (0 : ℝ)..t, β u) / (1 - Real.exp (-∫ u in (0 : ℝ)..t, β u))) *
            posteriorCoordMarginal (maskedTokKernel S m β t) p₀ i v x
        else 0 := by
    by_cases hv : v = y i
    · subst hv; rw [hxm, maskedTokKernel_apply, maskedTokKernel_apply, singleTokenMaskProb_apply]
      simp only [hym, ↓reduceIte, sub_sub_cancel, add_zero, zero_add]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ (hv h).elim, maskedTokKernel_apply]; simp [hv, hym]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_masked_incoming_eq_double {m : S} {d : ℕ} (β : ℝ → ℝ) (t : ℝ)
    (x : Fin d → S) (f : (Fin d → S) → ℝ) :
    ∑ y ∈ Finset.univ.erase x, f y * maskedRateMatrix m d β t y x =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ x i = m),
        ∑ v ∈ Finset.univ.filter (fun v : S ↦ v ≠ m), f (Function.update x i v) * β t := by
  let M : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ x i = m
  let N : Finset S := Finset.univ.filter fun v : S ↦ v ≠ m
  let Tset : Finset (Fin d → S) := (Finset.univ.erase x).filter fun y ↦ x ∈ successorFinset m d y
  have h1 : ∑ y ∈ Finset.univ.erase x, f y * maskedRateMatrix m d β t y x =
      ∑ y ∈ Tset, f y * β t := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [maskedRateMatrix_apply,
      productTokGenerator_masked_eq_ite_mem_successorFinset m d (Finset.ne_of_mem_erase hy).symm]
    split_ifs <;> ring
  rw [h1]; change ∑ y ∈ Tset, f y * β t = ∑ i ∈ M, ∑ v ∈ N, f (Function.update x i v) * β t
  rw [← Finset.sum_sigma (s := M) (t := fun _ ↦ N)
    (f := fun p ↦ f (Function.update x p.1 p.2) * β t)]
  refine (Finset.sum_bij (fun p _ ↦ Function.update x p.1 p.2) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro p hp
    simp only [Finset.mem_sigma, M, N, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Tset, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun heq ↦ hp.2 (by simpa [hp.1] using congrFun heq p.1),
      (mem_successorFinset_iff m d _ x).mpr
        ⟨p.1, fun j hj ↦ (Function.update_of_ne hj p.2 x).symm, hp.1, by simp [hp.2]⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, M, N, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have hi : p₁.1 = p₂.1 := by
      by_contra hne; have hval := congrFun heq p₁.1
      rw [Function.update_self, Function.update_of_ne hne, hp₁.1] at hval; exact hp₁.2 hval
    exact Sigma.ext hi (heq_of_eq (by simpa [hi] using congrFun heq p₁.1))
  · intro y hy
    simp only [Tset, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hy
    obtain ⟨i, hother, hxm, hym⟩ := (mem_successorFinset_iff m d y x).mp hy.2
    refine ⟨⟨i, y i⟩, by simp [M, N, hxm, hym], funext fun j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, (hother j hj).symm]

/-- Score upper bound under the masked rate. -/
theorem sum_discreteScore_mul_maskedRateMatrix_le (m : S) (d : ℕ) {β : ℝ → ℝ} {T t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u)
    (hint : IntervalIntegrable β volume 0 T) (hpos_int : 0 < ∫ u in (0 : ℝ)..t, β u)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) (x : Fin d → S) :
    ∑ y ∈ Finset.univ.erase x,
        discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y *
          maskedRateMatrix m d β t y x ≤
      (Real.exp (-∫ u in (0 : ℝ)..t, β u) / (1 - Real.exp (-∫ u in (0 : ℝ)..t, β u))) *
        β t * (maskCount m d x : ℝ) := by
  let p := forwardMarginal (maskedTokGenerator S m) d β T p₀ t
  let r : ℝ := Real.exp (-∫ u in (0 : ℝ)..t, β u) / (1 - Real.exp (-∫ u in (0 : ℝ)..t, β u))
  have hβt : 0 ≤ β t := hnn t ⟨ht0, htT⟩
  have hr_nn : 0 ≤ r := div_nonneg (Real.exp_nonneg _)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos_int))).le
  by_cases hpx : p x = 0
  · rw [Finset.sum_eq_zero fun y _ ↦ by
      change discreteScore p x y * maskedRateMatrix m d β t y x = 0
      rw [discreteScore_apply, hpx, div_zero, zero_mul]]
    positivity
  · have hpx_prod : prodKernelMarginal (maskedTokKernel S m β t) p₀ x ≠ 0 := by
      rwa [← forwardMarginal_masked_eq_prodKernelMarginal m d (ht0.trans htT) hnn hint ht0 htT p₀]
    rw [sum_masked_incoming_eq_double]
    let M : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ x i = m
    let N : Finset S := Finset.univ.filter fun v : S ↦ v ≠ m
    calc ∑ i ∈ M, ∑ v ∈ N, discreteScore p x (Function.update x i v) * β t
        = (r * β t) * ∑ i ∈ M, ∑ v ∈ N,
            posteriorCoordMarginal (maskedTokKernel S m β t) p₀ i v x := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun v hv ↦ ?_
          have hsc := discreteScore_masked_eq_ratio_mul_posteriorCoord m d ht0 htT hnn hint
            hpos_int hpx (y := Function.update x i v) i (by simp)
            (Finset.mem_filter.mp hi).2 (by simpa using (Finset.mem_filter.mp hv).2)
          change discreteScore p x (Function.update x i v) * β t = _
          rw [hsc, Function.update_self]; ring
      _ ≤ (r * β t) * ∑ _i ∈ M, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (mul_nonneg hr_nn hβt)
          have hdist := isProbDist_posteriorCoordMarginal hp₀
            (maskedTokKernel_nonneg m hpos_int.le) hpx_prod i
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N)
            fun v _ _ ↦ hdist.nonneg v).trans_eq hdist.sum_eq_one
      _ = r * β t * (maskCount m d x : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, M, maskCount_def]

private lemma exp_neg_div_one_sub_exp_neg_le_inv {a : ℝ} (ha : 0 < a) :
    Real.exp (-a) / (1 - Real.exp (-a)) ≤ 1 / a := by
  have hden : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  rw [div_le_div_iff₀ hden ha, one_mul]
  have h1 : Real.exp (-a) * (a + 1) ≤ Real.exp (-a) * Real.exp a :=
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) (Real.exp_nonneg _)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1; linarith

/-- Corollary of `Lemma I.3`:
`∑_{y ≠ x} s_t(x)_y Q_t(y, x) ≤ d * β t / ∫_0^t β`. -/
theorem sum_discreteScore_mul_maskedRateMatrix_le_div_integral (m : S) (d : ℕ) {β : ℝ → ℝ}
    {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u)
    (hint : IntervalIntegrable β volume 0 T) (hpos_int : 0 < ∫ u in (0 : ℝ)..t, β u)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) (x : Fin d → S) :
    ∑ y ∈ Finset.univ.erase x,
        discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y *
          maskedRateMatrix m d β t y x ≤
      (d : ℝ) * β t / ∫ u in (0 : ℝ)..t, β u := by
  have hβt : 0 ≤ β t := hnn t ⟨ht0, htT⟩
  exact ((sum_discreteScore_mul_maskedRateMatrix_le m d ht0 htT hnn hint hpos_int hp₀ x).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (exp_neg_div_one_sub_exp_neg_le_inv hpos_int) hβt)
      (Nat.cast_le.mpr (maskCount_le m d x)) (Nat.cast_nonneg _)
      (mul_nonneg (div_nonneg zero_le_one hpos_int.le) hβt))).trans_eq (by ring)

end MaskedScoreBounds

/-! ### 3. Logarithmic ratio inequalities (`Lemma I.4` & `Lemma I.5`) -/

section LogRatioBounds

/-- Elementary convexity bound:
for `1 < R` and `1 ≤ r ≤ R`, `r - 1 ≤ ((R - 1) / log R) * log r`. -/
theorem sub_one_le_div_log_mul_log {R r : ℝ} (hR : 1 < R) (hr1 : 1 ≤ r) (hrR : r ≤ R) :
    r - 1 ≤ ((R - 1) / Real.log R) * Real.log r := by
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  let a : ℝ := Real.log r / Real.log R
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log R))
    (sub_nonneg.mpr ((div_le_one hlogR).mpr (Real.log_le_log hr_pos hrR)))
    (div_nonneg (Real.log_nonneg hr1) hlogR.le) (sub_add_cancel 1 a)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_log (zero_lt_one.trans hR)] at hconv
  rw [show a * Real.log R = Real.log r from div_mul_cancel₀ _ hlogR.ne',
    Real.exp_log hr_pos] at hconv
  have hrhs : (1 - a) + a * R = 1 + ((R - 1) / Real.log R) * Real.log r := by
    simp only [a]; field_simp [hlogR.ne']; ring
  linarith

/-- Time-step ratio bound. -/
theorem time_ratio_sub_div_le {t_k t_next R : ℝ} (htk : 0 < t_k) (hmono : t_k ≤ t_next)
    (hR : 1 < R) (hratio : t_next / t_k ≤ R) :
    (t_next - t_k) / t_k ≤ ((R - 1) / Real.log R) * Real.log (t_next / t_k) := by
  rw [sub_div, div_self htk.ne']
  exact sub_one_le_div_log_mul_log hR ((one_le_div htk).mpr hmono) hratio

/-- Indexed time-grid version of `Lemma I.5`. -/
theorem timeGrid_ratio_sub_div_le {N_B : ℕ} {t : Fin (N_B + 1) → ℝ} {R : ℝ}
    (ht0 : 0 < t 0) (hmono : StrictMono t) (hR : 1 < R)
    (hratio : ∀ k : Fin N_B, t k.succ / t k.castSucc ≤ R) (k : Fin N_B) :
    (t k.succ - t k.castSucc) / t k.castSucc ≤
      ((R - 1) / Real.log R) * Real.log (t k.succ / t k.castSucc) :=
  time_ratio_sub_div_le (lt_of_lt_of_le ht0 (hmono.monotone (Fin.zero_le _)))
    (hmono Fin.castSucc_lt_succ).le hR (hratio k)

end LogRatioBounds

/-! ### 4. Uniformization Poisson rates and expected step-count bounds -/

section UniformizationSteps

section UniformizationDefs

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Uniformization Poisson rate `\Lambda_k = C * sup_{x, t ∈ (t_k, t_{k+1}]} (-Q̃^←_t(x, x))`. -/
noncomputable def uniformizationPoissonRate (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ)
    (C t_k t_next : ℝ) : ℝ :=
  C * sSup {r : ℝ | ∃ x : Ω, ∃ t ∈ Ioc t_k t_next, r = -approxRevGen Q sTil t x x}

theorem uniformizationPoissonRate_def (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ)
    (C t_k t_next : ℝ) :
    uniformizationPoissonRate Q sTil C t_k t_next =
      C * sSup {r : ℝ | ∃ x : Ω, ∃ t ∈ Ioc t_k t_next, r = -approxRevGen Q sTil t x x} := by rfl

/-- Upper bound for `uniformizationPoissonRate` from a uniform pointwise bound `M ≥ 0`. -/
theorem uniformizationPoissonRate_le {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ}
    {C t_k t_next M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hle : ∀ x : Ω, ∀ t ∈ Ioc t_k t_next, -approxRevGen Q sTil t x x ≤ M) :
    uniformizationPoissonRate Q sTil C t_k t_next ≤ C * M :=
  mul_le_mul_of_nonneg_left (Real.sSup_le (fun _ ⟨x, t, ht, hr⟩ ↦ hr ▸ hle x t ht) hM) hC

/-- Expected total number of uniformization steps `\mathbb{E}[N] = ∑_k \Lambda_k (t_{k+1} - t_k)`
on a time discretization `t : Fin (N_B + 1) → ℝ`. -/
noncomputable def expectedUniformizationSteps (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ) (C : ℝ)
    {N_B : ℕ} (t : Fin (N_B + 1) → ℝ) : ℝ :=
  ∑ k : Fin N_B, uniformizationPoissonRate Q sTil C (t k.castSucc) (t k.succ) *
    (t k.succ - t k.castSucc)

theorem expectedUniformizationSteps_def (Q : ℝ → Matrix Ω Ω ℝ) (sTil : ℝ → Ω → Ω → ℝ) (C : ℝ)
    {N_B : ℕ} (t : Fin (N_B + 1) → ℝ) :
    expectedUniformizationSteps Q sTil C t =
      ∑ k : Fin N_B, uniformizationPoissonRate Q sTil C (t k.castSucc) (t k.succ) *
        (t k.succ - t k.castSucc) := by rfl

private lemma neg_approxRevGen_le_of_bound {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ}
    {u : ℝ} {x : Ω} {f : Ω → ℝ} (hQ_nn : ∀ y, x ≠ y → 0 ≤ Q u y x)
    (hs : ∀ y, x ≠ y → 0 < Q u y x → sTil u x y ≤ f y) :
    -approxRevGen Q sTil u x x ≤ ∑ y ∈ Finset.univ.erase x, f y * Q u y x := by
  rw [approxRevGen_diag, neg_neg]; refine Finset.sum_le_sum fun y hy ↦ ?_
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  rcases eq_or_lt_of_le (hQ_nn y hxy) with hQ0 | hQpos
  · simp [← hQ0]
  · exact mul_le_mul_of_nonneg_right (hs y hxy hQpos) hQpos.le

end UniformizationDefs

private lemma sum_fin_succ_sub :
    ∀ {N : ℕ} (f : Fin (N + 1) → ℝ),
      ∑ k : Fin N, (f k.succ - f k.castSucc) = f (Fin.last N) - f 0
  | 0, _ => by simp
  | N + 1, f => by
      rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
      rw [sum_fin_succ_sub (fun i : Fin (N + 1) ↦ f i.castSucc)]
      simp only [Fin.castSucc_zero, Fin.succ_last]; ring

private lemma sum_log_timeGrid_ratio {N_B : ℕ} {t : Fin (N_B + 1) → ℝ}
    (htpos : ∀ i : Fin (N_B + 1), 0 < t i) :
    ∑ k : Fin N_B, Real.log (t k.succ / t k.castSucc) =
      Real.log (t (Fin.last N_B)) + Real.log (t 0)⁻¹ := by
  have hcongr : ∑ k : Fin N_B, Real.log (t k.succ / t k.castSucc) =
      ∑ k : Fin N_B, (Real.log (t k.succ) - Real.log (t k.castSucc)) :=
    Finset.sum_congr rfl fun k _ ↦ Real.log_div (htpos k.succ).ne' (htpos k.castSucc).ne'
  rw [hcongr, sum_fin_succ_sub (fun i ↦ Real.log (t i)), Real.log_inv, sub_eq_add_neg]

/-- Expected uniformization step-count bound for masked diffusion. -/
theorem expectedUniformizationSteps_masked_le {S : Type*} [Fintype S] [DecidableEq S]
    (m : S) (d : ℕ) {β : ℝ → ℝ} {δ T R β_min β_max C c_s : ℝ}
    {p₀ : (Fin d → S) → ℝ} {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    {N_B : ℕ} {t : Fin (N_B + 1) → ℝ}
    (hδ : 0 < δ) (hδT : δ ≤ T) (ht0 : t 0 = δ) (htlast : t (Fin.last N_B) = T)
    (hmono : StrictMono t) (hR : 1 < R)
    (hratio : ∀ k : Fin N_B, t k.succ / t k.castSucc ≤ R)
    (hβmin_pos : 0 < β_min) (hβ_bdd : ∀ u ∈ Icc 0 T, β_min ≤ β u ∧ β u ≤ β_max)
    (hint : IntervalIntegrable β volume 0 T) (hp₀ : ProbabilityTheory.IsProbDist p₀)
    (hC : 1 ≤ C) (hcs : 0 ≤ c_s)
    (hsTil : ∀ u ∈ Ioc δ T, ∀ x y : Fin d → S, x ≠ y → 0 < maskedRateMatrix m d β u y x →
      0 ≤ sTil u x y ∧ sTil u x y ≤
        c_s * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ u) x y) :
    expectedUniformizationSteps (maskedRateMatrix m d β) sTil C t ≤
      C * c_s * ((R - 1) / Real.log R) * (d : ℝ) * (β_max / β_min) *
        (Real.log T + Real.log δ⁻¹) := by
  let Q := maskedRateMatrix m d β
  let p := forwardMarginal (maskedTokGenerator S m) d β T p₀
  have hT : 0 ≤ T := hδ.le.trans hδT
  have hβ_nn : ∀ u ∈ Icc 0 T, 0 ≤ β u := fun u hu ↦ hβmin_pos.le.trans (hβ_bdd u hu).1
  have hβmax_nn : 0 ≤ β_max := hβmin_pos.le.trans
    ((hβ_bdd 0 ⟨le_rfl, hT⟩).1.trans (hβ_bdd 0 ⟨le_rfl, hT⟩).2)
  have htpos : ∀ i : Fin (N_B + 1), 0 < t i := fun i ↦
    lt_of_lt_of_le (ht0 ▸ hδ) (hmono.monotone (Fin.zero_le i))
  have hstep (k : Fin N_B) :
      uniformizationPoissonRate Q sTil C (t k.castSucc) (t k.succ) * (t k.succ - t k.castSucc) ≤
        C * c_s * (d : ℝ) * (β_max / β_min) *
          (((R - 1) / Real.log R) * Real.log (t k.succ / t k.castSucc)) := by
    have htk_pos : 0 < t k.castSucc := htpos k.castSucc
    have hrate : uniformizationPoissonRate Q sTil C (t k.castSucc) (t k.succ) ≤
        C * (c_s * ((d : ℝ) * β_max / (t k.castSucc * β_min))) := by
      refine uniformizationPoissonRate_le (zero_le_one.trans hC) (by positivity) fun x u hu ↦ ?_
      have hu_Ioc : u ∈ Ioc δ T := ⟨lt_of_le_of_lt (ht0 ▸ hmono.monotone (Fin.zero_le _)) hu.1,
        hu.2.trans (htlast ▸ hmono.monotone (Fin.le_last _))⟩
      have hu0 : 0 ≤ u := hδ.le.trans hu_Ioc.1.le
      have hint_ge : t k.castSucc * β_min ≤ ∫ τ in (0 : ℝ)..u, β τ := by
        have hmi := intervalIntegral.integral_mono_on hu0 intervalIntegrable_const
          (hint.mono_set (by
            rw [uIcc_of_le hu0, uIcc_of_le hT]; exact Icc_subset_Icc_right hu_Ioc.2))
          fun τ hτ ↦ (hβ_bdd τ ⟨hτ.1, hτ.2.trans hu_Ioc.2⟩).1
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmi
        exact (mul_le_mul_of_nonneg_right hu.1.le hβmin_pos.le).trans hmi
      have hpos_int : 0 < ∫ τ in (0 : ℝ)..u, β τ :=
        lt_of_lt_of_le (mul_pos htk_pos hβmin_pos) hint_ge
      have hsum_le : -approxRevGen Q sTil u x x ≤
          c_s * ∑ y ∈ Finset.univ.erase x, discreteScore (p u) x y * Q u y x := by
        simpa only [mul_assoc, ← Finset.mul_sum] using
          neg_approxRevGen_le_of_bound (Q := Q) (sTil := sTil) (u := u) (x := x)
            (f := fun y ↦ c_s * discreteScore (p u) x y)
            (fun y hxy ↦ by
              rw [show Q u y x = maskedRateMatrix m d β u y x from rfl, maskedRateMatrix_apply]
              exact mul_nonneg (hβ_nn u ⟨hu0, hu_Ioc.2⟩)
                ((isMarkovGenerator_productTokGenerator
                  (isMarkovGenerator_maskedTokGenerator m) d).offDiag hxy.symm))
            (fun y hxy hQpos ↦ (hsTil u hu_Ioc x y hxy hQpos).2)
      exact hsum_le.trans (mul_le_mul_of_nonneg_left
        ((sum_discreteScore_mul_maskedRateMatrix_le_div_integral m d hu0 hu_Ioc.2 hβ_nn hint
          hpos_int hp₀ x).trans ((div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hβ_bdd u ⟨hu0, hu_Ioc.2⟩).2 (Nat.cast_nonneg d))
            hpos_int.le).trans (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg d) hβmax_nn)
              (mul_pos htk_pos hβmin_pos) hint_ge))) hcs)
    exact ((mul_le_mul_of_nonneg_right hrate
      (sub_nonneg.mpr (hmono Fin.castSucc_lt_succ).le)).trans_eq
      (by field_simp [htk_pos.ne', hβmin_pos.ne'])).trans
      (mul_le_mul_of_nonneg_left
        (timeGrid_ratio_sub_div_le (ht0 ▸ hδ) hmono hR hratio k) (by positivity))
  exact (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq (by
    simp_rw [← Finset.mul_sum]; rw [sum_log_timeGrid_ratio htpos, htlast, ht0]; ring)

/-- Expected uniformization step-count bound for uniform diffusion. -/
theorem expectedUniformizationSteps_uniform_le {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] (d : ℕ) {β : ℝ → ℝ} {δ T R β_max C c_s c_score : ℝ}
    {p₀ : (Fin d → S) → ℝ} {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    {N_B : ℕ} {t : Fin (N_B + 1) → ℝ}
    (hδ : 0 < δ) (hδT : δ ≤ T) (ht0 : t 0 = δ) (htlast : t (Fin.last N_B) = T)
    (hmono : StrictMono t) (hR : 1 < R)
    (hratio : ∀ k : Fin N_B, t k.succ / t k.castSucc ≤ R)
    (hβ_bdd : ∀ u ∈ Icc 0 T, 0 ≤ β u ∧ β u ≤ β_max)
    (hC : 1 ≤ C) (hcs : 0 ≤ c_s) (hcscore : 0 ≤ c_score)
    (hsTil : ∀ u ∈ Ioc δ T, ∀ x y : Fin d → S, x ≠ y → 0 < uniformRateMatrix S d β u y x →
      0 ≤ sTil u x y ∧ sTil u x y ≤
        c_s * discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ u) x y)
    (hscore : ∀ u ∈ Ioc δ T, ∀ x y : Fin d → S, x ≠ y → 0 < uniformRateMatrix S d β u y x →
      discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ u) x y ≤
        c_score * max 1 u⁻¹) :
    expectedUniformizationSteps (uniformRateMatrix S d β) sTil C t ≤
      C * c_s * c_score * β_max * (d : ℝ) *
        (T + ((R - 1) / Real.log R) * (Real.log T + Real.log δ⁻¹)) := by
  let Q := uniformRateMatrix S d β
  have hβmax_nn : 0 ≤ β_max := (hβ_bdd 0 ⟨le_rfl, hδ.le.trans hδT⟩).1.trans
    (hβ_bdd 0 ⟨le_rfl, hδ.le.trans hδT⟩).2
  have htpos : ∀ i : Fin (N_B + 1), 0 < t i := fun i ↦
    lt_of_lt_of_le (ht0 ▸ hδ) (hmono.monotone (Fin.zero_le i))
  have hgen := isMarkovGenerator_productTokGenerator
    (isMarkovGenerator_uniformTokGenerator (S := S)) d
  have hstep (k : Fin N_B) :
      uniformizationPoissonRate Q sTil C (t k.castSucc) (t k.succ) * (t k.succ - t k.castSucc) ≤
        C * c_s * c_score * β_max * (d : ℝ) *
          ((t k.succ - t k.castSucc) +
            ((R - 1) / Real.log R) * Real.log (t k.succ / t k.castSucc)) := by
    have htk_pos : 0 < t k.castSucc := htpos k.castSucc
    have hdt_nn : 0 ≤ t k.succ - t k.castSucc := sub_nonneg.mpr (hmono Fin.castSucc_lt_succ).le
    have hmax_nn : 0 ≤ max (1 : ℝ) (t k.castSucc)⁻¹ := zero_le_one.trans (le_max_left _ _)
    have hrate : uniformizationPoissonRate Q sTil C (t k.castSucc) (t k.succ) ≤
        C * (c_s * c_score * β_max * (d : ℝ) * max 1 (t k.castSucc)⁻¹) := by
      refine uniformizationPoissonRate_le (zero_le_one.trans hC) (by positivity) fun x u hu ↦ ?_
      have hu_Ioc : u ∈ Ioc δ T := ⟨lt_of_le_of_lt (ht0 ▸ hmono.monotone (Fin.zero_le _)) hu.1,
        hu.2.trans (htlast ▸ hmono.monotone (Fin.le_last _))⟩
      have hu_Icc : u ∈ Icc 0 T := ⟨hδ.le.trans hu_Ioc.1.le, hu_Ioc.2⟩
      have hsum_le : -approxRevGen Q sTil u x x ≤
          (c_s * c_score * max 1 (t k.castSucc)⁻¹) * ∑ y ∈ Finset.univ.erase x, Q u y x := by
        simpa only [← Finset.mul_sum] using
          neg_approxRevGen_le_of_bound (Q := Q) (sTil := sTil) (u := u) (x := x)
            (f := fun _ ↦ c_s * c_score * max 1 (t k.castSucc)⁻¹)
            (fun y hxy ↦ by
              rw [show Q u y x = uniformRateMatrix S d β u y x from rfl, uniformRateMatrix_apply]
              exact mul_nonneg (hβ_bdd u hu_Icc).1 (hgen.offDiag hxy.symm))
            (fun y hxy hQpos ↦ ((hsTil u hu_Ioc x y hxy hQpos).2.trans
              (mul_le_mul_of_nonneg_left (hscore u hu_Ioc x y hxy hQpos) hcs)).trans
              ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (max_le_max_left 1 (inv_anti₀ htk_pos hu.1.le)) hcscore) hcs).trans_eq (by ring)))
      have hQ_sum : ∑ y ∈ Finset.univ.erase x, Q u y x ≤ β_max * (d : ℝ) := by
        simp_rw [Q, uniformRateMatrix_apply, ← Finset.mul_sum]
        exact mul_le_mul (hβ_bdd u hu_Icc).2 (sum_productTokGenerator_uniform_incoming_le d x)
          (Finset.sum_nonneg fun y hy ↦ hgen.offDiag (Finset.ne_of_mem_erase hy)) hβmax_nn
      exact hsum_le.trans ((mul_le_mul_of_nonneg_left hQ_sum (by positivity)).trans_eq (by ring))
    have hprod_le : max (1 : ℝ) (t k.castSucc)⁻¹ * (t k.succ - t k.castSucc) ≤
        (t k.succ - t k.castSucc) +
          ((R - 1) / Real.log R) * Real.log (t k.succ / t k.castSucc) := by
      have hmax_le : max (1 : ℝ) (t k.castSucc)⁻¹ ≤ 1 + (t k.castSucc)⁻¹ :=
        max_le (by linarith [inv_nonneg.mpr htk_pos.le]) (by linarith)
      exact ((mul_le_mul_of_nonneg_right hmax_le hdt_nn).trans_eq
        (show (1 + (t k.castSucc)⁻¹) * (t k.succ - t k.castSucc) =
          (t k.succ - t k.castSucc) + (t k.succ - t k.castSucc) / t k.castSucc by
            rw [div_eq_inv_mul]; ring)).trans
        (add_le_add_right (timeGrid_ratio_sub_div_le (ht0 ▸ hδ) hmono hR hratio k) _)
    exact ((mul_le_mul_of_nonneg_right hrate hdt_nn).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hprod_le (by positivity))
  exact ((Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq (by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_fin_succ_sub t, sum_log_timeGrid_ratio htpos, htlast, ht0])).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left (by linarith) _) (by positivity))

end UniformizationSteps

end Papers.arxiv_2605_17232

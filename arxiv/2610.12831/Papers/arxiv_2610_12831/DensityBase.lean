module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Burgin, Anastasios Fragkos, David
   Kruzel, Michael Lacey, Amelia Stokolosa, "Reasonable bounds for Restricted Polynomial
   Progressions in $\mathbb F^n_p$", arXiv:2610.12831, https://arxiv.org/abs/2610.12831.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12831.Prerequisites.Probability.Concentration.EfronSteinNoise
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2610_12831.Defs

import PaperLib.Probability.Concentration.Hoeffding
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Stability, Random Coordinate Restrictions, Correlation, and Fibers

This module formalizes the first half of Section 6 of
`arXiv:2610.12831`:

1. **Stability to low-degree weight** (`lowWeight_ge_of_noiseStability_gt`,
   `Lemma \ref{l;stability}`): $(1 - \delta)$-noise stability $> \delta$ forces
   $W_{\le d}(f - \mathbb{E} f) \ge \delta / 2$ for
   $d \ge \frac{1}{\delta} \log \frac{2}{\delta}$.
2. **Random coordinate restriction** (`exists_coordRestriction_expect_ge`,
   `Lemma \ref{p;restriction}`): large low-degree Efron--Stein weight yields a subset
   $S \subseteq \mathrm{Fin}\,n$ with $|S| \ge n / (2d)$ and a frozen assignment
   $u \in \Sigma^{S^c}$ whose restricted expectation exceeds $\mathbb{E} f + \beta / 16$.
3. **Balanced correlation from progression avoidance** (`diagonal_prob_progDist`,
   `exists_balanced_correlation_of_no_validKTuple`, `Lemma \ref{l;large exp}`): any set
   $A \subseteq \mathbb{F}_p^n$ without valid $k$-tuples exhibits correlation at least
   $\frac{\alpha^k}{2^k - 1} - \frac{\alpha}{2^n (2^k - 1)}$ under $\mu^{\otimes n}$ between the
   balanced indicator $f_A$ and $1$-bounded functions, and each marginal of $\mu$ is uniform.
4. **Coordinate restriction fibers** (`fiberA`, `fiberFin`, `fiberA_density`, `fiberFin_density`,
   `no_validKTuple_coordRestriction`, `no_validKTuple_fiber`, `no_restrictedPolyProg_fiber`,
   `Lemma \ref{l;fiber}` and following Remark): restricting to a free coordinate subset $S$
   preserves the absence of valid $k$-tuples and restricted polynomial progressions while matching
   the restricted expectation density.

## Source correspondence

- `final_draft_with_quantitative_bounds.tex`:
  - Section 6:
    - `Lemma \ref{l;stability}`: `lowWeight_ge_of_noiseStability_gt`.
    - `Lemma \ref{p;restriction}`: `exists_coordRestriction_expect_ge`.
    - `Lemma \ref{l;large exp}`: `map_block_prodPMF_progDist`,
      `pmfExpectC_uniformZModPMF_indicator`, `pmfExpectC_prodPMF_progDist_block_indicator`,
      `diagonal_prob_progDist`, `pmfExpectC_prod_indicator_progDist_of_no_validKTuple`,
      `exists_balanced_correlation_of_no_validKTuple`.
    - `Lemma \ref{l;fiber}` and following `Remark`: `fiberA`, `fiberFin`, `fiberA_density`,
      `fiberFin_density`, `no_validKTuple_coordRestriction`, `no_validKTuple_fiber`,
      `exists_restrictedPolyProg_of_fiber`, `no_restrictedPolyProg_fiber`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2610_12831

open ProbabilityTheory

/-! ### Stability to Low-Degree Weight -/

section Stability

private lemma indicator_norm_le_one {α : Type*} {f : α → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1)
    (x : α) : ‖(f x : ℂ)‖ ≤ 1 := by
  rcases hf x with h | h <;> simp [h]

/-- **Lemma (`l;stability`)**: If $0 < \delta < 1/2$ and a $\{0,1\}$-valued function
$f : (\mathrm{Fin}\,n \to \Omega) \to \mathbb{R}$ satisfies
$\mathrm{Stab}_{1-\delta}(f - \mathbb{E} f) > \delta$, then for every $d \in \mathbb{N}$ with
$d \ge \frac{1}{\delta}\log\frac{2}{\delta}$, we have
$W_{\le d}(f - \mathbb{E} f) \ge \frac{\delta}{2}$. -/
theorem lowWeight_ge_of_noiseStability_gt {Ω : Type*} [Fintype Ω] (π : PMF Ω)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) {n : ℕ} (f : (Fin n → Ω) → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1)
    (hstab : δ < noiseStability π (sub_nonneg.mpr (le_trans hδ₁.le (by norm_num)))
      (sub_le_self _ hδ₀.le)
      (fun x ↦ (f x : ℂ) -
        pmfExpectC (prodPMF fun _ : Fin n ↦ π) (fun y ↦ (f y : ℂ))))
    {d : ℕ} (hd : (1 / δ) * Real.log (2 / δ) ≤ (d : ℝ)) :
    δ / 2 ≤ efronSteinLowWeight π d
      (fun x ↦ (f x : ℂ) -
        pmfExpectC (prodPMF fun _ : Fin n ↦ π) (fun y ↦ (f y : ℂ))) :=
  efronSteinLowWeight_ge_of_noiseStability π hδ₀ (le_trans hδ₁.le (by norm_num)) hd
    (indicator_norm_le_one hf) hstab

end Stability

/-! ### Random Coordinate Restrictions -/

section RandomRestriction

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (P : PMF α) :
    ∑ x : α, (P x).toReal = 1 := by
  simpa only [← PMF.toProbDist_apply] using P.isProbDist_toProbDist.sum_eq_one

private lemma one_sub_inv_nat_pow_ge_quarter {d : ℕ} (hd : 2 ≤ d) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (d : ℝ)) ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    refine ih.trans ?_
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hm_le : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hsq_pos : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
    have h_lhs_pos : 0 < (1 - 1 / (m : ℝ)) ^ m :=
      pow_pos (sub_pos.mpr ((div_lt_one hm_pos).mpr (by linarith))) m
    have h_prev : 1 - 1 / (m : ℝ) = ((m : ℝ) - 1) / (m : ℝ) := by field_simp [hm_pos.ne']
    have h_ratio : (1 - 1 / ((m : ℝ) + 1)) ^ (m + 1) / (1 - 1 / (m : ℝ)) ^ m =
        ((m : ℝ) / ((m : ℝ) + 1)) * (1 + 1 / ((m : ℝ) ^ 2 - 1)) ^ m := by
      rw [pow_succ', h_prev, mul_div_assoc]
      congr 1
      · field_simp [hm1_pos.ne']; ring
      · rw [← div_pow]; congr 1
        field_simp [hm_pos.ne', hm1_pos.ne', hm_le.ne', hsq_pos.ne']; ring
    have h_bern : 1 + (m : ℝ) * (1 / ((m : ℝ) ^ 2 - 1)) ≤
        (1 + 1 / ((m : ℝ) ^ 2 - 1)) ^ m :=
      one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) ^ 2 - 1) by positivity]) m
    have h_ge1 : 1 ≤ ((m : ℝ) / ((m : ℝ) + 1)) * (1 + (m : ℝ) * (1 / ((m : ℝ) ^ 2 - 1))) := by
      rw [show ((m : ℝ) / ((m : ℝ) + 1)) * (1 + (m : ℝ) * (1 / ((m : ℝ) ^ 2 - 1))) =
          ((m : ℝ) * (((m : ℝ) ^ 2 - 1) + m)) / (((m : ℝ) + 1) * ((m : ℝ) ^ 2 - 1)) by
            field_simp [hm1_pos.ne', hsq_pos.ne'], one_le_div (by positivity)]
      nlinarith
    have h_one : 1 ≤ (1 - 1 / ((m : ℝ) + 1)) ^ (m + 1) / (1 - 1 / (m : ℝ)) ^ m := by
      rw [h_ratio]
      exact h_ge1.trans (mul_le_mul_of_nonneg_left h_bern (by positivity))
    exact_mod_cast (one_le_div h_lhs_pos).mp h_one

private lemma pmfExpectC_ofReal_eq {α : Type*} [Fintype α] (P : PMF α) (g : α → ℝ) :
    pmfExpectC P (fun x ↦ (g x : ℂ)) = ((∑ x : α, (P x).toReal * g x : ℝ) : ℂ) := by
  rw [pmfExpectC_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Complex.ofReal_mul]

private lemma pmfExpectC_ofReal_im_eq_zero {α : Type*} [Fintype α] (P : PMF α) (g : α → ℝ) :
    (pmfExpectC P (fun x ↦ (g x : ℂ))).im = 0 := by
  rw [pmfExpectC_ofReal_eq, Complex.ofReal_im]

private lemma pmfExpectC_ofReal_re_mem_Icc {α : Type*} [Fintype α] (P : PMF α) {g : α → ℝ}
    (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    (pmfExpectC P (fun x ↦ (g x : ℂ))).re ∈ Set.Icc (0 : ℝ) 1 := by
  rw [pmfExpectC_ofReal_eq, Complex.ofReal_re]
  refine ⟨Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hg x).1, ?_⟩
  calc ∑ x : α, (P x).toReal * g x
      ≤ ∑ x : α, (P x).toReal * 1 :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hg x).2 ENNReal.toReal_nonneg
    _ = 1 := by simp [sum_pmf_toReal_eq_one P]

private lemma norm_sq_eq_re_sq_of_im_zero {z : ℂ} (hz : z.im = 0) :
    ‖z‖ ^ 2 = z.re ^ 2 := by
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hz
  conv_lhs => rw [hz_eq]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private noncomputable def coordCoinPMF (d : ℕ) (hd : 2 ≤ d) : PMF Bool :=
  rhoCoinPMF (1 / (d : ℝ)) (by positivity)
    ((div_le_one (by positivity : (0 : ℝ) < d)).mpr
      (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hd))

private lemma coordCoinPMF_true {d : ℕ} (hd : 2 ≤ d) :
    (coordCoinPMF d hd true).toReal = 1 / (d : ℝ) := by
  rw [coordCoinPMF, rhoCoinPMF_apply_true, ENNReal.toReal_ofReal (by positivity)]

private lemma coordCoinPMF_false {d : ℕ} (hd : 2 ≤ d) :
    (coordCoinPMF d hd false).toReal = 1 - 1 / (d : ℝ) := by
  have hle : 1 / (d : ℝ) ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < d)).mpr
    (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hd)
  rw [coordCoinPMF, rhoCoinPMF_apply_false, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

private lemma one_sub_inv_nat_mem_Icc {d : ℕ} (hd : 2 ≤ d) :
    0 ≤ 1 - 1 / (d : ℝ) ∧ 1 - 1 / (d : ℝ) ≤ 1 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hle : 1 / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr
    (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hd)
  exact ⟨sub_nonneg.mpr hle, sub_le_self _ (by positivity)⟩

private lemma prodPMF_coin_tail_le {n d : ℕ} (hd : 2 ≤ d) (hn : 0 < n) :
    ∑ b ∈ Finset.univ.filter
        (fun b : Fin n → Bool ↦
          ((Finset.univ.filter fun i : Fin n ↦ b i = true).card : ℝ) <
            (n : ℝ) / (2 * (d : ℝ))),
        ((prodPMF fun _ : Fin n ↦ coordCoinPMF d hd) b).toReal ≤
      Real.exp (-(n : ℝ) / (2 * (d : ℝ) ^ 2)) := by
  let coinPMF := coordCoinPMF d hd
  let πB := prodPMF (fun _ : Fin n ↦ coinPMF)
  let μB : MeasureTheory.Measure Bool := coinPMF.toMeasure
  have hμB : MeasureTheory.IsProbabilityMeasure μB := inferInstance
  let P : MeasureTheory.Measure (Fin n → Bool) := MeasureTheory.Measure.pi fun _ ↦ μB
  have hP : MeasureTheory.IsProbabilityMeasure P := inferInstance
  let Z : Fin n → (Fin n → Bool) → ℝ := fun i b ↦ if b i = true then 1 else 0
  have h_indep : iIndepFun Z P :=
    iIndepFun_pi (X := fun _ (x : Bool) ↦ if x = true then (1 : ℝ) else 0)
      fun _ ↦ (measurable_of_finite _).aemeasurable
  have h_meas : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (Z i) P :=
    fun i _ ↦ (measurable_of_finite (Z i)).aemeasurable
  have h_mem : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ b ∂P, Z i b ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ Filter.Eventually.of_forall fun b ↦ by dsimp [Z]; split_ifs <;> norm_num
  have h_mean (i : Fin n) : ∫ b, Z i b ∂P = 1 / (d : ℝ) := by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μB) i
    trans ∫ x : Bool, (if x = true then (1 : ℝ) else 0) ∂μB
    · rw [← hmp.map_eq, MeasureTheory.integral_map hmp.measurable.aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
    · rw [PMF.integral_eq_sum, Fintype.sum_bool]
      simp [coinPMF, coordCoinPMF_true hd]
  have h_hoeff := hoeffding_sum_sub_integral_le_neg_le (s := Finset.univ)
    h_indep h_meas h_mem zero_le_one (by positivity : 0 ≤ (n : ℝ) / (2 * (d : ℝ)))
  let F : Finset (Fin n → Bool) := Finset.univ.filter fun b : Fin n → Bool ↦
    ((Finset.univ.filter fun i : Fin n ↦ b i = true).card : ℝ) < (n : ℝ) / (2 * (d : ℝ))
  have h_sub : (F : Set (Fin n → Bool)) ⊆
      {b | ∑ i ∈ Finset.univ, (Z i b - ∫ b', Z i b' ∂P) ≤ -((n : ℝ) / (2 * (d : ℝ)))} := by
    intro b hb
    simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp only [Set.mem_ofPred_eq, h_mean, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_card : ∑ i : Fin n, Z i b =
        ((Finset.univ.filter fun i : Fin n ↦ b i = true).card : ℝ) := by
      simp [Z, Finset.sum_boole]
    rw [h_card]
    linarith [show (n : ℝ) * (1 / (d : ℝ)) = 2 * ((n : ℝ) / (2 * (d : ℝ))) by ring]
  have h_mono := (MeasureTheory.measureReal_mono h_sub
    (MeasureTheory.measure_ne_top P _)).trans h_hoeff
  have h_exp : -2 * ((n : ℝ) / (2 * (d : ℝ))) ^ 2 /
      (((Finset.univ : Finset (Fin n)).card : ℝ) * (1 - 0) ^ 2) =
      -(n : ℝ) / (2 * (d : ℝ) ^ 2) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne, hd_ne]
    ring
  rw [h_exp] at h_mono
  have h_meas_eq : P.real (F : Set (Fin n → Bool)) = ∑ b ∈ F, (πB b).toReal := by
    rw [MeasureTheory.measureReal_def,
      show (F : Set (Fin n → Bool)) = ⋃ b ∈ F, ({b} : Set (Fin n → Bool)) by ext; simp,
      MeasureTheory.measure_biUnion_finset (fun b₁ _ b₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun b _ ↦ measurableSet_singleton b),
      ENNReal.toReal_sum fun b _ ↦ MeasureTheory.measure_ne_top P {b}]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show P {b} = πB b by
      rw [MeasureTheory.Measure.pi_singleton, prodPMF_apply]
      exact Finset.prod_congr rfl fun i _ ↦
        PMF.toMeasure_apply_singleton coinPMF (b i) (measurableSet_singleton _)]
  rwa [h_meas_eq] at h_mono

private lemma prob_disjoint_coinPMF {n d : ℕ} (hd : 2 ≤ d) (T : Finset (Fin n)) :
    ∑ b : Fin n → Bool, ((prodPMF fun _ : Fin n ↦ coordCoinPMF d hd) b).toReal *
        (if Disjoint T (Finset.univ.filter fun i : Fin n ↦ b i = true) then (1 : ℝ) else 0) =
      (1 - 1 / (d : ℝ)) ^ T.card := by
  let coinPMF := coordCoinPMF d hd
  have h_iff (b : Fin n → Bool) :
      Disjoint T (Finset.univ.filter fun i : Fin n ↦ b i = true) ↔ ∀ i ∈ T, b i = false := by
    rw [Finset.disjoint_left]
    refine ⟨fun h i hi ↦ ?_, fun h i hi hm ↦ ?_⟩
    · by_contra hne
      exact h hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by cases hbi : b i <;> simp_all⟩)
    · exact Bool.false_ne_true ((h i hi).symm.trans (Finset.mem_filter.mp hm).2)
  have h_prod (b : Fin n → Bool) :
      (if Disjoint T (Finset.univ.filter fun i : Fin n ↦ b i = true) then (1 : ℝ) else 0) =
        ∏ i : Fin n, (if i ∈ T then (if b i = false then (1 : ℝ) else 0) else 1) := by
    by_cases hd_b : Disjoint T (Finset.univ.filter fun i : Fin n ↦ b i = true)
    · have hall := (h_iff b).mp hd_b
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hd_b h]
      exact (Finset.prod_eq_one fun i _ ↦
        if hi : i ∈ T then by simp [hi, hall i hi] else by simp [hi]).symm
    · have h_not_all : ¬ ∀ i ∈ T, b i = false := fun hall ↦ hd_b ((h_iff b).mpr hall)
      push Not at h_not_all
      obtain ⟨i₀, hi₀, hne⟩ := h_not_all
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd_b]
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, hne])).symm
  have h_rewrite :
      ∑ b : Fin n → Bool, ((prodPMF fun _ : Fin n ↦ coinPMF) b).toReal *
          (if Disjoint T (Finset.univ.filter fun i : Fin n ↦ b i = true) then (1 : ℝ) else 0) =
        ∑ b : Fin n → Bool, ∏ i : Fin n, ((coinPMF (b i)).toReal *
          (if i ∈ T then (if b i = false then (1 : ℝ) else 0) else 1)) :=
    Finset.sum_congr rfl fun b _ ↦ by
      rw [h_prod b, toReal_prodPMF_apply, ← Finset.prod_mul_distrib]
  rw [h_rewrite, ← Fintype.prod_sum (fun i x ↦
    (coinPMF x).toReal * (if i ∈ T then (if x = false then (1 : ℝ) else 0) else 1))]
  have h_fac (i : Fin n) : (∑ x : Bool, (coinPMF x).toReal *
      (if i ∈ T then (if x = false then (1 : ℝ) else 0) else 1)) =
      if i ∈ T then (1 - 1 / (d : ℝ)) else 1 := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ T <;> simp [hi, coinPMF, coordCoinPMF_true hd, coordCoinPMF_false hd]
  simp_rw [h_fac, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- **Lemma (`p;restriction`)**: Let $f : (\mathrm{Fin}\,n \to \Omega) \to \{0, 1\}$, $d \ge 2$,
and $\beta > 0$. If $W_{\le d}(f - \mathbb{E} f) \ge \beta$ and
$\beta \ge 16 \exp(-n / (2d^2))$, then there exist $S \subseteq \mathrm{Fin}\,n$ with
$|S| \ge \frac{n}{2d}$ and $u \in \Omega^{S^c}$ such that
$\mathbb{E}_{\pi^{\otimes S}}[f_{\bar S \to u}] \ge \mathbb{E}[f] + \frac{\beta}{16}$. -/
theorem exists_coordRestriction_expect_ge {Ω : Type*} [Fintype Ω] (π : PMF Ω)
    {n : ℕ} (f : (Fin n → Ω) → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1)
    {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ₀ : 0 < β)
    (hW : β ≤ efronSteinLowWeight π d
      (fun x ↦ (f x : ℂ) -
        pmfExpectC (prodPMF fun _ : Fin n ↦ π) (fun y ↦ (f y : ℂ))))
    (hn : 16 * Real.exp (-(n : ℝ) / (2 * (d : ℝ) ^ 2)) ≤ β) :
    ∃ (S : Finset (Fin n)) (u : {i : Fin n // i ∉ S} → Ω),
      (n : ℝ) / (2 * (d : ℝ)) ≤ (S.card : ℝ) ∧
      (pmfExpectC (prodPMF fun _ : Fin n ↦ π) (fun x ↦ (f x : ℂ))).re + β / 16 ≤
        (pmfExpectC (prodPMF fun _ : S ↦ π)
          (coordRestriction S (fun x ↦ (f x : ℂ)) u)).re := by
  classical
  let πX := prodPMF (fun _ : Fin n ↦ π)
  let fC : (Fin n → Ω) → ℂ := fun x ↦ (f x : ℂ)
  let fBal : (Fin n → Ω) → ℂ := fC - fun _ ↦ pmfExpectC πX fC
  have hW_bal : β ≤ efronSteinLowWeight π d fBal := hW
  have hfIcc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    rcases hf x with h | h <;> simp [h]
  have hβ_le_one : β ≤ 1 := by
    calc β ≤ efronSteinLowWeight π d fBal := hW_bal
      _ ≤ ∑ S : Finset (Fin n), pmfNormSq πX (efronSteinProj π S fBal) := by
          rw [efronSteinLowWeight_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ pmfNormSq_nonneg _ _
      _ = pmfNormSq πX fBal := (pmfNormSq_eq_sum_efronSteinProj π fBal).symm
      _ ≤ pmfNormSq πX fC := pmfNormSq_sub_pmfExpectC_le πX fC
      _ ≤ 1 := pmfNormSq_le_one πX (indicator_norm_le_one hf)
  have hn_pos : 0 < n := by
    by_contra! hn0
    have hn_eq : n = 0 := Nat.le_zero.mp hn0
    subst hn_eq
    simp only [CharP.cast_eq_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at hn
    linarith
  let πB := prodPMF (fun _ : Fin n ↦ coordCoinPMF d hd)
  let coordSet (b : Fin n → Bool) : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ b i = true
  let α : ℝ := (pmfExpectC πX fC).re
  have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := pmfExpectC_ofReal_re_mem_Icc πX hfIcc
  let Z (b : Fin n → Bool) (x : Fin n → Ω) : ℝ :=
    (coordCondExp π (coordSet b)ᶜ fC x).re
  have hZ_eq_restrict (b : Fin n → Bool) (x : Fin n → Ω) :
      coordCondExp π (coordSet b)ᶜ fC x =
        pmfExpectC (prodPMF fun _ : coordSet b ↦ π)
          (coordRestriction (coordSet b) fC (fun j ↦ x j.1)) :=
    coordCondExp_compl_eq_pmfExpectC_coordRestriction π (coordSet b) fC x
  have hZ_im (b : Fin n → Bool) (x : Fin n → Ω) :
      (coordCondExp π (coordSet b)ᶜ fC x).im = 0 := by
    rw [hZ_eq_restrict b x, coordRestriction_def]
    exact pmfExpectC_ofReal_im_eq_zero _ _
  have hZ_mem (b : Fin n → Bool) (x : Fin n → Ω) : Z b x ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [Z]
    rw [hZ_eq_restrict b x, coordRestriction_def]
    exact pmfExpectC_ofReal_re_mem_Icc _ fun _ ↦ hfIcc _
  let probBX (E : (Fin n → Bool) → (Fin n → Ω) → Prop) [∀ b x, Decidable (E b x)] : ℝ :=
    ∑ b : Fin n → Bool, ∑ x : Fin n → Ω,
      (πB b).toReal * (πX x).toReal * (if E b x then (1 : ℝ) else 0)
  have h_prob_sum_one :
      (∑ b : Fin n → Bool, ∑ x : Fin n → Ω, (πB b).toReal * (πX x).toReal) = 1 := by
    simp_rw [← Finset.mul_sum, sum_pmf_toReal_eq_one πX, mul_one, sum_pmf_toReal_eq_one πB]
  have h_prob_nonneg (E : (Fin n → Bool) → (Fin n → Ω) → Prop)
      [∀ b x, Decidable (E b x)] : 0 ≤ probBX E :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by split_ifs <;> norm_num)
  let E_second := ∑ b : Fin n → Bool, ∑ x : Fin n → Ω,
    (πB b).toReal * (πX x).toReal * (Z b x) ^ 2
  have h_second_moment : α ^ 2 + β / 4 ≤ E_second := by
    have h_inner (b : Fin n → Bool) :
        ∑ x : Fin n → Ω, (πX x).toReal * (Z b x) ^ 2 =
          ∑ T : Finset (Fin n), (if Disjoint T (coordSet b) then (1 : ℝ) else 0) *
            pmfNormSq πX (efronSteinProj π T fC) := by
      have h_sq_eq : ∑ x : Fin n → Ω, (πX x).toReal * (Z b x) ^ 2 =
          pmfNormSq πX (coordCondExp π (coordSet b)ᶜ fC) := by
        rw [pmfNormSq_def]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [norm_sq_eq_re_sq_of_im_zero (hZ_im b x)]
      rw [h_sq_eq, pmfNormSq_coordCondExp]
      trans ∑ T : Finset (Fin n),
          if T ∈ (coordSet b)ᶜ.powerset then pmfNormSq πX (efronSteinProj π T fC) else 0
      · symm; rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
      · refine Finset.sum_congr rfl fun T _ ↦ ?_
        by_cases hT : Disjoint T (coordSet b) <;>
          simp [Finset.mem_powerset, Finset.subset_compl_iff_disjoint_right, hT]
    have h_E_eq : E_second = ∑ T : Finset (Fin n),
        (1 - 1 / (d : ℝ)) ^ T.card * pmfNormSq πX (efronSteinProj π T fC) := by
      calc E_second
          = ∑ b : Fin n → Bool, (πB b).toReal *
              ∑ x : Fin n → Ω, (πX x).toReal * (Z b x) ^ 2 :=
            Finset.sum_congr rfl fun b _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
        _ = ∑ b : Fin n → Bool, (πB b).toReal * ∑ T : Finset (Fin n),
              (if Disjoint T (coordSet b) then (1 : ℝ) else 0) *
                pmfNormSq πX (efronSteinProj π T fC) :=
            Finset.sum_congr rfl fun b _ ↦ congrArg _ (h_inner b)
        _ = ∑ T : Finset (Fin n),
              (∑ b : Fin n → Bool, (πB b).toReal *
                (if Disjoint T (coordSet b) then (1 : ℝ) else 0)) *
                pmfNormSq πX (efronSteinProj π T fC) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        _ = ∑ T : Finset (Fin n),
              (1 - 1 / (d : ℝ)) ^ T.card * pmfNormSq πX (efronSteinProj π T fC) :=
            Finset.sum_congr rfl fun T _ ↦ by rw [prob_disjoint_coinPMF hd T]
    rw [h_E_eq]
    let 𝒜 := (Finset.univ : Finset (Finset (Fin n))).filter fun T ↦ 0 < T.card ∧ T.card ≤ d
    have h_not_empty : (∅ : Finset (Fin n)) ∉ 𝒜 := by simp [𝒜]
    have h_q := one_sub_inv_nat_mem_Icc hd
    have h_sub_sum :
        ∑ T ∈ insert (∅ : Finset (Fin n)) 𝒜,
            (1 - 1 / (d : ℝ)) ^ T.card * pmfNormSq πX (efronSteinProj π T fC) ≤
          ∑ T : Finset (Fin n),
            (1 - 1 / (d : ℝ)) ^ T.card * pmfNormSq πX (efronSteinProj π T fC) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        mul_nonneg (pow_nonneg h_q.1 _) (pmfNormSq_nonneg _ _)
    have h_empty_term :
        (1 - 1 / (d : ℝ)) ^ (∅ : Finset (Fin n)).card *
            pmfNormSq πX (efronSteinProj π ∅ fC) = α ^ 2 := by
      simp only [Finset.card_empty, pow_zero, one_mul]
      rw [show efronSteinProj π ∅ fC = fun _ ↦ pmfExpectC πX fC from
        funext fun x ↦ efronSteinProj_empty π fC x, pmfNormSq_def]
      simp_rw [← Finset.sum_mul, sum_pmf_toReal_eq_one πX, one_mul]
      exact norm_sq_eq_re_sq_of_im_zero (pmfExpectC_ofReal_im_eq_zero πX f)
    have h_low_term : β / 4 ≤ ∑ T ∈ 𝒜,
        (1 - 1 / (d : ℝ)) ^ T.card * pmfNormSq πX (efronSteinProj π T fC) := by
      have h_pow_ge : (1 / 4 : ℝ) * ∑ T ∈ 𝒜, pmfNormSq πX (efronSteinProj π T fC) ≤
          ∑ T ∈ 𝒜, (1 - 1 / (d : ℝ)) ^ T.card * pmfNormSq πX (efronSteinProj π T fC) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun T hT ↦ mul_le_mul_of_nonneg_right ?_ (pmfNormSq_nonneg _ _)
        exact (one_sub_inv_nat_pow_ge_quarter hd).trans
          (pow_le_pow_of_le_one h_q.1 h_q.2 (Finset.mem_filter.mp hT).2.2)
      rw [← efronSteinLowWeight_sub_expect π d fC] at h_pow_ge
      have h_b : β / 4 ≤ (1 / 4 : ℝ) *
          efronSteinLowWeight π d (fC - fun _ ↦ pmfExpectC (prodPMF fun _ : Fin n ↦ π) fC) := by
        linarith [hW_bal]
      exact h_b.trans h_pow_ge
    rw [Finset.sum_insert h_not_empty, h_empty_term] at h_sub_sum
    linarith
  let G (b : Fin n → Bool) (x : Fin n → Ω) : Prop := α ^ 2 + β / 8 ≤ (Z b x) ^ 2
  have h_markov : β / 8 ≤ probBX G := by
    have h_upper : E_second ≤ probBX G + (α ^ 2 + β / 8) * (1 - probBX G) := by
      have h_pt (b : Fin n → Bool) (x : Fin n → Ω) :
          (πB b).toReal * (πX x).toReal * (Z b x) ^ 2 ≤
            (πB b).toReal * (πX x).toReal * (if G b x then (1 : ℝ) else 0) +
              (α ^ 2 + β / 8) *
                ((πB b).toReal * (πX x).toReal * (1 - if G b x then (1 : ℝ) else 0)) := by
        have h_wt : 0 ≤ (πB b).toReal * (πX x).toReal :=
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        by_cases hG : G b x
        · simp only [hG, ↓reduceIte, sub_self, mul_zero, add_zero, mul_one]
          exact mul_le_of_le_one_right h_wt (by nlinarith [(hZ_mem b x).1, (hZ_mem b x).2])
        · simp only [hG, ↓reduceIte, mul_zero, sub_zero, mul_one, zero_add]
          calc (πB b).toReal * (πX x).toReal * (Z b x) ^ 2
              ≤ (πB b).toReal * (πX x).toReal * (α ^ 2 + β / 8) :=
                mul_le_mul_of_nonneg_left (lt_of_not_ge hG).le h_wt
            _ = (α ^ 2 + β / 8) * ((πB b).toReal * (πX x).toReal) := by ring
      have h_sum : E_second ≤ ∑ b : Fin n → Bool, ∑ x : Fin n → Ω,
          ((πB b).toReal * (πX x).toReal * (if G b x then (1 : ℝ) else 0) +
            (α ^ 2 + β / 8) *
              ((πB b).toReal * (πX x).toReal * (1 - if G b x then (1 : ℝ) else 0))) :=
        Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun x _ ↦ h_pt b x
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_sub, mul_one,
        Finset.sum_sub_distrib, h_prob_sum_one] at h_sum
      exact h_sum
    have h_step : β / 8 ≤ (1 - (α ^ 2 + β / 8)) * probBX G := by linarith
    have h_nonneg_prob : 0 ≤ probBX G := h_prob_nonneg G
    have h_nonneg_coef : 0 ≤ α ^ 2 + β / 8 := by positivity
    nlinarith
  let H (b : Fin n → Bool) (_ : Fin n → Ω) : Prop :=
    (n : ℝ) / (2 * (d : ℝ)) ≤ ((coordSet b).card : ℝ)
  have h_notH : probBX (fun b x ↦ ¬ H b x) ≤ Real.exp (-(n : ℝ) / (2 * (d : ℝ) ^ 2)) := by
    have h_inner_b (b : Fin n → Bool) :
        ∑ x : Fin n → Ω, (πB b).toReal * (πX x).toReal * (if ¬ H b x then (1 : ℝ) else 0) =
          if ((coordSet b).card : ℝ) < (n : ℝ) / (2 * (d : ℝ)) then (πB b).toReal else 0 := by
      dsimp [H]
      by_cases hlt : ((coordSet b).card : ℝ) < (n : ℝ) / (2 * (d : ℝ))
      · have hnot : ¬ (n : ℝ) / (2 * (d : ℝ)) ≤ ((coordSet b).card : ℝ) := not_le.mpr hlt
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hnot h, mul_one, ← Finset.mul_sum,
          sum_pmf_toReal_eq_one πX, mul_one]
      · simp [hlt, not_lt.mp hlt]
    have h_eq : probBX (fun b x ↦ ¬ H b x) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool ↦
          ((coordSet b).card : ℝ) < (n : ℝ) / (2 * (d : ℝ))), (πB b).toReal := by
      dsimp [probBX]; simp_rw [h_inner_b, ← Finset.sum_filter]
    rw [h_eq]
    exact prodPMF_coin_tail_le hd hn_pos
  have h_inter_pos : 0 < probBX (fun b x ↦ G b x ∧ H b x) := by
    have h_union_ineq :
        probBX G - probBX (fun b x ↦ ¬ H b x) ≤ probBX (fun b x ↦ G b x ∧ H b x) := by
      dsimp [probBX]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have h_wt : 0 ≤ (πB b).toReal * (πX x).toReal :=
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      have h_ind : (if G b x then (1 : ℝ) else 0) - (if ¬ H b x then 1 else 0) ≤
          if G b x ∧ H b x then 1 else 0 := by
        by_cases hG : G b x <;> by_cases hH : H b x <;> simp [hG, hH]
      nlinarith
    linarith
  have h_exists : ∃ b x, G b x ∧ H b x := by
    by_contra! hall
    have h_zero : probBX (fun b x ↦ G b x ∧ H b x) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun x _ ↦ by
        rw [ite_eq_right_iff.mpr fun ⟨hG, hH⟩ ↦ absurd hH (hall b x hG), mul_zero]
    linarith
  obtain ⟨b, x, hGb, hHb⟩ := h_exists
  refine ⟨coordSet b, fun j ↦ x j.1, hHb, ?_⟩
  have h_E_le_one : E_second ≤ 1 := by
    calc E_second
        ≤ ∑ b' : Fin n → Bool, ∑ x' : Fin n → Ω, (πB b').toReal * (πX x').toReal * 1 :=
          Finset.sum_le_sum fun b' _ ↦ Finset.sum_le_sum fun x' _ ↦
            mul_le_mul_of_nonneg_left (by nlinarith [(hZ_mem b' x').1, (hZ_mem b' x').2])
              (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      _ = 1 := by simpa using h_prob_sum_one
  let s := Real.sqrt (α ^ 2 + β / 8)
  have hs_sq : s ^ 2 = α ^ 2 + β / 8 := Real.sq_sqrt (by positivity)
  have hs_le_one : s ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hα_le_s : α ≤ s := by
    rw [← Real.sqrt_sq hα_mem.1]; exact Real.sqrt_le_sqrt (by linarith)
  have h_diff_mul : (s - α) * (s + α) = β / 8 := by nlinarith [hs_sq]
  have h_sum_le_two : s + α ≤ 2 := by linarith [hα_mem.2, hs_le_one]
  have h_lin : α + β / 16 ≤ s := by
    have h_sub_nonneg : 0 ≤ s - α := sub_nonneg.mpr hα_le_s
    nlinarith
  have h_re_eq : (pmfExpectC (prodPMF fun _ : coordSet b ↦ π)
      (coordRestriction (coordSet b) (fun y ↦ (f y : ℂ)) (fun j ↦ x j.1))).re = Z b x := by
    dsimp [Z]; rw [hZ_eq_restrict b x]
  rw [h_re_eq]
  exact h_lin.trans (Real.sqrt_le_iff.mpr ⟨(hZ_mem b x).1, hGb⟩)

end RandomRestriction

/-! ### Marginals, Diagonal Probability, and Balanced Correlation -/

section LargeExpectation

private lemma pmfExpectC_prodPMF_uniformZModPMF_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [NeZero p] (B : Finset (ι → ZMod p)) :
    pmfExpectC (prodPMF fun _ : ι ↦ uniformZModPMF p)
      (fun x ↦ if x ∈ B then (1 : ℂ) else 0) =
      (((B.card : ℝ) / (p : ℝ) ^ Fintype.card ι : ℝ) : ℂ) := by
  rw [pmfExpectC_def]
  have h_mass (x : ι → ZMod p) :
      ((prodPMF fun _ : ι ↦ uniformZModPMF p) x).toReal = ((p : ℝ) ^ Fintype.card ι)⁻¹ := by
    rw [toReal_prodPMF_apply]
    simp only [uniformZModPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.prod_const, Finset.card_univ, inv_pow]
  simp_rw [h_mass, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← div_eq_mul_inv]

/-- The $j$-th block marginal of `prodPMF (fun _ : Fin n ↦ progDist k M p hM)` is the uniform
product distribution `prodPMF (fun _ : Fin n ↦ uniformZModPMF p)`. -/
lemma map_block_prodPMF_progDist {k M p n : ℕ} [NeZero p] (hM : 2 ≤ M) (j : Fin k) :
    (prodPMF fun _ : Fin n ↦ progDist k M p hM).map (fun x (r : Fin n) ↦ x r j) =
      prodPMF fun _ : Fin n ↦ uniformZModPMF p := by
  classical
  ext v
  rw [PMF.map_apply, tsum_fintype, prodPMF_apply]
  have h_split (x : Fin n → Fin k → ZMod p) :
      (if v = (fun r ↦ x r j) then prodPMF (fun _ : Fin n ↦ progDist k M p hM) x else 0) =
        ∏ r : Fin n, if v r = x r j then progDist k M p hM (x r) else 0 := by
    rw [prodPMF_apply]
    by_cases hv : v = fun r ↦ x r j
    · subst hv
      simp
    · have hne : ∃ r : Fin n, v r ≠ x r j := by
        by_contra! hall
        exact hv (funext hall)
      obtain ⟨r₀, hr₀⟩ := hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]
      exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])).symm
  trans ∑ x : Fin n → Fin k → ZMod p,
      ∏ r : Fin n, if v r = x r j then progDist k M p hM (x r) else 0
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    convert h_split x
  rw [← Fintype.prod_sum (fun r w ↦ if v r = w j then progDist k M p hM w else 0)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have h_marg := PMF.ext_iff.mp (map_eval_progDist (k := k) hM j) (v r)
  rw [PMF.map_apply, tsum_fintype] at h_marg
  convert h_marg

/-- Under the uniform product measure on $\mathbb{F}_p^n$, the expectation of $1_A$ equals
$|A| / p^n$. -/
lemma pmfExpectC_uniformZModPMF_indicator {p n : ℕ} [NeZero p]
    (A : Finset (Fin n → ZMod p)) :
    pmfExpectC (prodPMF fun _ : Fin n ↦ uniformZModPMF p)
      (fun x ↦ if x ∈ A then (1 : ℂ) else 0) =
      (((A.card : ℝ) / (p : ℝ) ^ n : ℝ) : ℂ) := by
  have h := pmfExpectC_prodPMF_uniformZModPMF_finset A
  rwa [Fintype.card_fin] at h

/-- The expectation of $1_A(x_j)$ under `prodPMF (fun _ : Fin n ↦ progDist k M p hM)` equals
$|A| / p^n$. -/
lemma pmfExpectC_prodPMF_progDist_block_indicator {k M p n : ℕ} [NeZero p] (hM : 2 ≤ M)
    (A : Finset (Fin n → ZMod p)) (j : Fin k) :
    pmfExpectC (prodPMF fun _ : Fin n ↦ progDist k M p hM)
      (fun x ↦ if (fun r ↦ x r j) ∈ A then (1 : ℂ) else 0) =
      (((A.card : ℝ) / (p : ℝ) ^ n : ℝ) : ℂ) := by
  rw [← pmfExpectC_map (prodPMF fun _ : Fin n ↦ progDist k M p hM)
    (fun x (r : Fin n) ↦ x r j) (fun y ↦ if y ∈ A then (1 : ℂ) else 0),
    map_block_prodPMF_progDist hM j]
  exact pmfExpectC_uniformZModPMF_indicator A

private def diagTupleEmb (k p n : ℕ) (hk : 2 ≤ k) :
    (Fin n → ZMod p) ↪ (Fin n → Fin k → ZMod p) where
  toFun a r _ := a r
  inj' a₁ a₂ h := by
    ext r
    have h0 := congrFun (congrFun h r) ⟨0, by omega⟩
    exact h0

private lemma diagTupleEmb_apply {k p n : ℕ} (hk : 2 ≤ k) (a : Fin n → ZMod p)
    (r : Fin n) (j : Fin k) :
    diagTupleEmb k p n hk a r j = a r :=
  rfl

private lemma prodPMF_progDist_diagTupleEmb_toReal {k M p n : ℕ} [NeZero p] (hk : 2 ≤ k)
    (hM : 2 ≤ M) (hMp : M < p) (a : Fin n → ZMod p) :
    ((prodPMF fun _ : Fin n ↦ progDist k M p hM) (diagTupleEmb k p n hk a)).toReal =
      (2 * (p : ℝ))⁻¹ ^ n := by
  rw [toReal_prodPMF_apply]
  have h_coord (r : Fin n) :
      (progDist k M p hM (diagTupleEmb k p n hk a r)).toReal = (2 * (p : ℝ))⁻¹ := by
    change (progDist k M p hM (fun _ ↦ a r)).toReal = (2 * (p : ℝ))⁻¹
    rw [progDist_diag_apply hk hM hMp (a r), ENNReal.toReal_inv, ENNReal.toReal_mul,
      ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  simp_rw [h_coord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Diagonal probability**: under `prodPMF (fun _ : Fin n ↦ progDist k M p hM)`, the event
that all $k$ points $x_0, \dots, x_{k-1} \in \mathbb{F}_p^n$ coincide has probability $2^{-n}$. -/
lemma diagonal_prob_progDist {k M p n : ℕ} [NeZero p] (hk : 2 ≤ k) (hM : 2 ≤ M)
    (hMp : M < p) :
    ∑ x : Fin n → Fin k → ZMod p,
      (if (∀ j₁ j₂ : Fin k, (fun r ↦ x r j₁) = (fun r ↦ x r j₂)) then
        ((prodPMF fun _ : Fin n ↦ progDist k M p hM) x).toReal else 0) =
      (2 : ℝ)⁻¹ ^ n := by
  have h_filt :
      (Finset.univ.filter fun x : Fin n → Fin k → ZMod p ↦
        ∀ j₁ j₂ : Fin k, (fun r ↦ x r j₁) = (fun r ↦ x r j₂)) =
        (Finset.univ : Finset (Fin n → ZMod p)).map (diagTupleEmb k p n hk) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h
      refine ⟨fun r ↦ x r ⟨0, by omega⟩, ?_⟩
      ext r j
      exact congrFun (h ⟨0, by omega⟩ j) r
    · rintro ⟨a, rfl⟩ j₁ j₂
      ext r
      rfl
  rw [← Finset.sum_filter, h_filt, Finset.sum_map]
  simp_rw [prodPMF_progDist_diagTupleEmb_toReal hk hM hMp, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_pow]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [mul_inv, mul_pow, ← mul_assoc, mul_comm ((p : ℝ) ^ n) ((2 : ℝ)⁻¹ ^ n), mul_assoc,
    ← mul_pow, mul_inv_cancel₀ hp_ne, one_pow, mul_one]

/-- Equation `\eqref{eq exp A}`: if $A \subseteq \mathbb{F}_p^n$ has no valid $k$-tuple, then
$\mathbb{E}_{\mu^{\otimes n}}\!\left[\prod_{j=0}^{k-1} 1_A(x_j)\right] = \frac{\alpha}{2^n}$. -/
lemma pmfExpectC_prod_indicator_progDist_of_no_validKTuple {k M p n : ℕ} [NeZero p]
    (hk : 2 ≤ k) (hM : 2 ≤ M) (hMp : M < p) (A : Finset (Fin n → ZMod p))
    (hA : ¬ ∃ x, IsValidKTuple k M A x) :
    pmfExpectC (prodPMF fun _ : Fin n ↦ progDist k M p hM)
      (fun x ↦ ∏ j : Fin k, if (fun r ↦ x r j) ∈ A then (1 : ℂ) else 0) =
      ((((A.card : ℝ) / (p : ℝ) ^ n) / (2 : ℝ) ^ n : ℝ) : ℂ) := by
  let μn := prodPMF (fun _ : Fin n ↦ progDist k M p hM)
  have h_term (x : Fin n → Fin k → ZMod p) :
      ((μn x).toReal : ℂ) * (∏ j : Fin k, if (fun r ↦ x r j) ∈ A then (1 : ℂ) else 0) =
        if x ∈ A.map (diagTupleEmb k p n hk) then ((μn x).toReal : ℂ) else 0 := by
    by_cases hx0 : μn x = 0
    · simp [hx0]
    · have hsupp : ∀ r : Fin n, (fun j : Fin k ↦ x r j) ∈ progSupport k M p := by
        intro r
        have hr0 : progDist k M p hM (x r) ≠ 0 := by
          intro hzr
          apply hx0
          rw [prodPMF_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ r) hzr
        rw [← support_progDist (k := k) hM, PMF.mem_support_iff]
        exact hr0
      by_cases hx_mem : x ∈ A.map (diagTupleEmb k p n hk)
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx_mem
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_map.mpr ⟨a, ha, rfl⟩) h]
        have h_prod : (∏ j : Fin k, if (fun r ↦ diagTupleEmb k p n hk a r j) ∈ A then
            (1 : ℂ) else 0) = 1 :=
          Finset.prod_eq_one fun j _ ↦ by
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ha (by simpa [diagTupleEmb_apply] using h)]
        rw [h_prod, mul_one]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx_mem]
        by_cases hall : ∀ j : Fin k, (fun r ↦ x r j) ∈ A
        · exfalso
          apply hA
          refine ⟨fun j r ↦ x r j, isValidKTuple_iff k M A _ |>.mpr ⟨hall, ?_, hsupp⟩⟩
          by_contra! heq
          apply hx_mem
          refine Finset.mem_map.mpr ⟨fun r ↦ x r ⟨0, by omega⟩, hall ⟨0, by omega⟩, ?_⟩
          ext r j
          exact congrFun (heq ⟨0, by omega⟩ j) r
        · push Not at hall
          obtain ⟨j₀, hj₀⟩ := hall
          have h_prod : (∏ j : Fin k, if (fun r ↦ x r j) ∈ A then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
          rw [h_prod, mul_zero]
  change pmfExpectC μn (fun x ↦ ∏ j : Fin k, if (fun r ↦ x r j) ∈ A then (1 : ℂ) else 0) = _
  rw [pmfExpectC_def]
  simp_rw [h_term, ← Finset.sum_filter]
  have h_filt :
      Finset.univ.filter (fun x ↦ x ∈ A.map (diagTupleEmb k p n hk)) =
        A.map (diagTupleEmb k p n hk) := by
    ext x
    simp
  rw [h_filt, Finset.sum_map]
  have h_real (a : Fin n → ZMod p) :
      ((μn (diagTupleEmb k p n hk a)).toReal : ℂ) = (((2 * (p : ℝ))⁻¹ ^ n : ℝ) : ℂ) := by
    rw [prodPMF_progDist_diagTupleEmb_toReal hk hM hMp a]
  simp_rw [h_real, Finset.sum_const, nsmul_eq_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul]
  congr 1
  rw [mul_inv, mul_pow, inv_pow, inv_pow]
  simp only [div_eq_mul_inv]
  ring

/-- Norm bound for the balanced indicator function $f_A(x) = 1_A(x) - |A|/p^n$. -/
lemma norm_balancedIndicator_le_one {p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p))
    (x : Fin n → ZMod p) :
    ‖(if x ∈ A then (1 : ℂ) else 0) - (((A.card : ℝ) / (p : ℝ) ^ n : ℝ) : ℂ)‖ ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos p)) n
  have h_le : (A.card : ℝ) ≤ (p : ℝ) ^ n := by
    have hc : A.card ≤ Fintype.card (Fin n → ZMod p) := Finset.card_le_univ A
    simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using (Nat.cast_le (α := ℝ)).mpr hc
  have hα₀ : 0 ≤ (A.card : ℝ) / (p : ℝ) ^ n := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα₁ : (A.card : ℝ) / (p : ℝ) ^ n ≤ 1 := (div_le_one hp_pos).mpr h_le
  by_cases hx : x ∈ A
  · simp only [hx, ↓reduceIte]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_le]
    constructor <;> linarith
  · simp only [hx, ↓reduceIte, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hα₀]
    exact hα₁

/-- **Lemma (`l;large exp`)**: If $A \subseteq \mathbb{F}_p^n$ has density $\alpha = |A|/p^n$ and
contains no valid $k$-tuple, then there exist $j \in \mathrm{Fin}\,k$ and $1$-bounded functions
$f_i : \mathbb{F}_p^n \to \mathbb{C}$ ($i \ne j$) with $f_j = f_A = 1_A - \alpha$ such that
$\left|\mathbb{E}_{\mu^{\otimes n}}\!\left[\prod_{i=0}^{k-1} f_i(x_i)\right]\right| \ge
\frac{\alpha^k}{2^k - 1} - \frac{\alpha}{2^n(2^k - 1)}$. -/
theorem exists_balanced_correlation_of_no_validKTuple {k M p n : ℕ} [NeZero p]
    (hk : 2 ≤ k) (hM : 2 ≤ M) (hMp : M < p) (A : Finset (Fin n → ZMod p))
    (hA : ¬ ∃ x, IsValidKTuple k M A x) :
    ∃ (j : Fin k) (f : Fin k → (Fin n → ZMod p) → ℂ),
      f j = (fun x ↦ (if x ∈ A then (1 : ℂ) else 0) -
        (((A.card : ℝ) / (p : ℝ) ^ n : ℝ) : ℂ)) ∧
      (∀ i ≠ j, ∀ x, ‖f i x‖ ≤ 1) ∧
      ((A.card : ℝ) / (p : ℝ) ^ n) ^ k / ((2 : ℝ) ^ k - 1) -
          ((A.card : ℝ) / (p : ℝ) ^ n) / ((2 : ℝ) ^ n * ((2 : ℝ) ^ k - 1)) ≤
        ‖pmfExpectC (prodPMF fun _ : Fin n ↦ progDist k M p hM)
          (fun x ↦ ∏ i : Fin k, f i (fun r ↦ x r i))‖ := by
  classical
  let μn := prodPMF (fun _ : Fin n ↦ progDist k M p hM)
  let α : ℝ := (A.card : ℝ) / (p : ℝ) ^ n
  let fA : (Fin n → ZMod p) → ℂ := fun x ↦ (if x ∈ A then (1 : ℂ) else 0) - (α : ℂ)
  have hα_nonneg : 0 ≤ α := by positivity
  have hα_le_one : α ≤ 1 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos p)) n
    have hc : (A.card : ℝ) ≤ (p : ℝ) ^ n := by
      have := Finset.card_le_univ A
      simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using (Nat.cast_le (α := ℝ)).mpr this
    exact (div_le_one hp_pos).mpr hc
  have h_exp : pmfExpectC μn (fun x ↦ ∏ j : Fin k, if (fun r ↦ x r j) ∈ A then (1 : ℂ) else 0) =
      ((α / (2 : ℝ) ^ n : ℝ) : ℂ) :=
    pmfExpectC_prod_indicator_progDist_of_no_validKTuple hk hM hMp A hA
  have h_expand (x : Fin n → Fin k → ZMod p) :
      (∏ j : Fin k, if (fun r ↦ x r j) ∈ A then (1 : ℂ) else 0) =
        ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
          (∏ j ∈ I, fA (fun r ↦ x r j)) * (∏ _j ∈ Finset.univ \ I, (α : ℂ)) := by
    have h_pt (j : Fin k) :
        (if (fun r ↦ x r j) ∈ A then (1 : ℂ) else 0) = fA (fun r ↦ x r j) + (α : ℂ) := by
      simp [fA]
    simp_rw [h_pt]
    exact Finset.prod_add (fun j ↦ fA (fun r ↦ x r j)) (fun _ ↦ (α : ℂ)) Finset.univ
  let Θ (I : Finset (Fin k)) : ℂ :=
    pmfExpectC μn (fun x ↦ (∏ j ∈ I, fA (fun r ↦ x r j)) * (∏ _j ∈ Finset.univ \ I, (α : ℂ)))
  let Pnonempty := ((Finset.univ : Finset (Fin k)).powerset).erase ∅
  have h_empty_mem : (∅ : Finset (Fin k)) ∈ (Finset.univ : Finset (Fin k)).powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  have h_Θ_empty : Θ ∅ = (α : ℂ) ^ k := by
    simp [Θ, pmfExpectC_const]
  have h_term_eq (I : Finset (Fin k)) :
      Θ I = ∑ x, ((μn x).toReal : ℂ) *
        ((∏ j ∈ I, fA (fun r ↦ x r j)) * (∏ _j ∈ Finset.univ \ I, (α : ℂ))) :=
    pmfExpectC_def _ _
  have h_sum_eq :
      ((α / (2 : ℝ) ^ n : ℝ) : ℂ) = (α : ℂ) ^ k + ∑ I ∈ Pnonempty, Θ I := by
    rw [← h_exp]
    simp_rw [h_expand, pmfExpectC_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← h_term_eq]
    rw [← Finset.add_sum_erase _ Θ h_empty_mem, h_Θ_empty]
  have h_pow_norm : α ^ k ≤ α / (2 : ℝ) ^ n + ∑ I ∈ Pnonempty, ‖Θ I‖ := by
    have h_eq : (α : ℂ) ^ k = ((α / (2 : ℝ) ^ n : ℝ) : ℂ) - ∑ I ∈ Pnonempty, Θ I :=
      eq_sub_of_add_eq h_sum_eq.symm
    have h_norm :
        ‖(α : ℂ) ^ k‖ ≤ ‖((α / (2 : ℝ) ^ n : ℝ) : ℂ)‖ + ‖∑ I ∈ Pnonempty, Θ I‖ := by
      rw [h_eq]
      exact norm_sub_le _ _
    have h_lhs : ‖(α : ℂ) ^ k‖ = α ^ k := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hα_nonneg]
    have h_rhs1 : ‖((α / (2 : ℝ) ^ n : ℝ) : ℂ)‖ = α / (2 : ℝ) ^ n := by
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hα_nonneg (by positivity))]
    rw [h_lhs, h_rhs1] at h_norm
    exact h_norm.trans (add_le_add le_rfl (norm_sum_le _ _))
  have hP_ne : Pnonempty.Nonempty := by
    have h_univ_ne : (Finset.univ : Finset (Fin k)) ≠ ∅ := by
      have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (by omega : 0 < k)
      exact Finset.univ_nonempty.ne_empty
    exact ⟨Finset.univ, Finset.mem_erase.mpr ⟨h_univ_ne,
      Finset.mem_powerset.mpr Finset.Subset.rfl⟩⟩
  have hP_card : (Pnonempty.card : ℝ) = (2 : ℝ) ^ k - 1 := by
    rw [Finset.card_erase_of_mem h_empty_mem, Finset.card_powerset, Finset.card_univ,
      Fintype.card_fin]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have h_denom_pos : 0 < (2 : ℝ) ^ k - 1 := by
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      exact_mod_cast this
    linarith
  obtain ⟨I₀, hI₀_mem, hI₀_max⟩ := Finset.exists_max_image Pnonempty (fun I ↦ ‖Θ I‖) hP_ne
  have h_sum_le : ∑ I ∈ Pnonempty, ‖Θ I‖ ≤ ((2 : ℝ) ^ k - 1) * ‖Θ I₀‖ := by
    calc ∑ I ∈ Pnonempty, ‖Θ I‖
        ≤ ∑ _I ∈ Pnonempty, ‖Θ I₀‖ := Finset.sum_le_sum fun I hI ↦ hI₀_max I hI
      _ = (Pnonempty.card : ℝ) * ‖Θ I₀‖ := by simp
      _ = ((2 : ℝ) ^ k - 1) * ‖Θ I₀‖ := by rw [hP_card]
  have h_max_ge :
      α ^ k / ((2 : ℝ) ^ k - 1) - α / ((2 : ℝ) ^ n * ((2 : ℝ) ^ k - 1)) ≤ ‖Θ I₀‖ := by
    have h_mul : α ^ k - α / (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ k - 1) * ‖Θ I₀‖ := by linarith
    have h_div := div_le_div_of_nonneg_right h_mul h_denom_pos.le
    rw [mul_div_cancel_left₀ _ h_denom_pos.ne'] at h_div
    have h_eq_lhs : (α ^ k - α / (2 : ℝ) ^ n) / ((2 : ℝ) ^ k - 1) =
        α ^ k / ((2 : ℝ) ^ k - 1) - α / ((2 : ℝ) ^ n * ((2 : ℝ) ^ k - 1)) := by
      rw [sub_div, div_div]
    rwa [h_eq_lhs] at h_div
  have hI₀_ne : I₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI₀_mem).1
  let j₀ : Fin k := I₀.min' hI₀_ne
  have hj₀_mem : j₀ ∈ I₀ := Finset.min'_mem I₀ hI₀_ne
  let f : Fin k → (Fin n → ZMod p) → ℂ := fun i x ↦ if i ∈ I₀ then fA x else (α : ℂ)
  refine ⟨j₀, f, ?_, ?_, ?_⟩
  · ext x
    simp [f, hj₀_mem, fA, α]
  · intro i _ x
    dsimp [f]
    split_ifs
    · exact norm_balancedIndicator_le_one A x
    · rw [Complex.norm_real, Real.norm_of_nonneg hα_nonneg]
      exact hα_le_one
  · have h_prod_eq (x : Fin n → Fin k → ZMod p) :
        (∏ i : Fin k, f i (fun r ↦ x r i)) =
          (∏ j ∈ I₀, fA (fun r ↦ x r j)) * (∏ _j ∈ Finset.univ \ I₀, (α : ℂ)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ I₀)]
      have h1 : Finset.univ.filter (fun i : Fin k ↦ i ∈ I₀) = I₀ := by ext; simp
      have h2 : Finset.univ.filter (fun i : Fin k ↦ ¬ i ∈ I₀) = Finset.univ \ I₀ := by ext; simp
      rw [h1, h2]
      congr 1
      · exact Finset.prod_congr rfl fun i hi ↦ by simp [f, hi]
      · exact Finset.prod_congr rfl fun i hi ↦ by
          simp [f, (Finset.mem_sdiff.mp hi).2]
    simpa only [Θ, h_prod_eq] using h_max_ge

end LargeExpectation

/-! ### Coordinate Restriction Fibers -/

section Fibers

/-- The fiber $A_{\bar S \to u} \subseteq \mathbb{F}_p^S$ of points $v \in \mathbb{F}_p^S$
whose extension by $u \in \mathbb{F}_p^{S^c}$ belongs to $A \subseteq \mathbb{F}_p^n$. -/
def fiberA {p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p)) (S : Finset (Fin n))
    (u : {i : Fin n // i ∉ S} → ZMod p) : Finset (S → ZMod p) :=
  Finset.univ.filter fun v ↦
    (fun i ↦ if hi : i ∈ S then v ⟨i, hi⟩ else u ⟨i, hi⟩) ∈ A

/-- Definitional unfolding of `fiberA`. -/
lemma fiberA_def {p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p)) (S : Finset (Fin n))
    (u : {i : Fin n // i ∉ S} → ZMod p) :
    fiberA A S u = Finset.univ.filter fun v ↦
      (fun i ↦ if hi : i ∈ S then v ⟨i, hi⟩ else u ⟨i, hi⟩) ∈ A := by
  simp [fiberA]

/-- Membership characterization for `fiberA`. -/
@[simp, grind =]
lemma mem_fiberA_iff {p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p)) (S : Finset (Fin n))
    (u : {i : Fin n // i ∉ S} → ZMod p) (v : S → ZMod p) :
    v ∈ fiberA A S u ↔ (fun i ↦ if hi : i ∈ S then v ⟨i, hi⟩ else u ⟨i, hi⟩) ∈ A := by
  simp [fiberA]

/-- The fiber $A_{\bar S \to u}$ reindexed into $\mathbb{F}_p^{|S|}$ via the canonical
order-preserving bijection `S.orderIsoOfFin rfl : Fin S.card ≃o S`. -/
def fiberFin {p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p)) (S : Finset (Fin n))
    (u : {i : Fin n // i ∉ S} → ZMod p) : Finset (Fin S.card → ZMod p) :=
  Finset.univ.filter fun w ↦
    (fun i : S ↦ w ((S.orderIsoOfFin rfl).symm i)) ∈ fiberA A S u

/-- Definitional unfolding of `fiberFin`. -/
lemma fiberFin_def {p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p)) (S : Finset (Fin n))
    (u : {i : Fin n // i ∉ S} → ZMod p) :
    fiberFin A S u = Finset.univ.filter fun w ↦
      (fun i : S ↦ w ((S.orderIsoOfFin rfl).symm i)) ∈ fiberA A S u := by
  simp [fiberFin]

/-- Membership characterization for `fiberFin`. -/
@[simp, grind =]
lemma mem_fiberFin_iff {p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p)) (S : Finset (Fin n))
    (u : {i : Fin n // i ∉ S} → ZMod p) (w : Fin S.card → ZMod p) :
    w ∈ fiberFin A S u ↔ (fun i : S ↦ w ((S.orderIsoOfFin rfl).symm i)) ∈ fiberA A S u := by
  simp [fiberFin]

/-- Reindexing `fiberA A S u` to `Fin S.card → ZMod p` preserves cardinality. -/
lemma card_fiberFin {p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p)) (S : Finset (Fin n))
    (u : {i : Fin n // i ∉ S} → ZMod p) :
    (fiberFin A S u).card = (fiberA A S u).card := by
  refine Finset.card_bij (fun w _ i ↦ w ((S.orderIsoOfFin rfl).symm i)) ?_ ?_ ?_
  · intro w hw
    exact (mem_fiberFin_iff A S u w).mp hw
  · intro w₁ _ w₂ _ h
    ext r
    simpa using congrFun h (S.orderIsoOfFin rfl r)
  · intro v hv
    refine ⟨fun r ↦ v (S.orderIsoOfFin rfl r), (mem_fiberFin_iff A S u _).mpr ?_, ?_⟩
    · simpa using hv
    · ext i
      simp

/-- The density of `fiberA A S u` in $\mathbb{F}_p^S$ equals the real part of the restricted
expectation of $1_A$. -/
lemma fiberA_density {p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p)) (S : Finset (Fin n))
    (u : {i : Fin n // i ∉ S} → ZMod p) :
    ((fiberA A S u).card : ℝ) / (p : ℝ) ^ S.card =
      (pmfExpectC (prodPMF fun _ : S ↦ uniformZModPMF p)
        (coordRestriction S (fun x ↦ if x ∈ A then (1 : ℂ) else 0) u)).re := by
  have h_fn : coordRestriction S (fun x ↦ if x ∈ A then (1 : ℂ) else 0) u =
      fun v ↦ if v ∈ fiberA A S u then (1 : ℂ) else 0 := by
    ext v
    simp [coordRestriction_apply, mem_fiberA_iff]
  rw [h_fn, pmfExpectC_prodPMF_uniformZModPMF_finset, Complex.ofReal_re, Fintype.card_coe]

/-- The density of `fiberFin A S u` in $\mathbb{F}_p^{|S|}$ equals the real part of the
restricted expectation of $1_A$. -/
lemma fiberFin_density {p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p)) (S : Finset (Fin n))
    (u : {i : Fin n // i ∉ S} → ZMod p) :
    ((fiberFin A S u).card : ℝ) / (p : ℝ) ^ S.card =
      (pmfExpectC (prodPMF fun _ : S ↦ uniformZModPMF p)
        (coordRestriction S (fun x ↦ if x ∈ A then (1 : ℂ) else 0) u)).re := by
  rw [card_fiberFin, fiberA_density]

/-- **Lemma (`l;fiber`, `S → ZMod p` form)**: If $A \subseteq \mathbb{F}_p^n$ contains no
valid $k$-tuple, then for every $S \subseteq \mathrm{Fin}\,n$ and $u \in \mathbb{F}_p^{S^c}$,
the fiber $A_{\bar S \to u} \subseteq \mathbb{F}_p^S$ contains no valid $k$-tuple. -/
theorem no_validKTuple_coordRestriction {k M p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p))
    (hA : ¬ ∃ x, IsValidKTuple k M A x) (S : Finset (Fin n))
    (u : {i : Fin n // i ∉ S} → ZMod p) :
    ¬ ∃ v : Fin k → S → ZMod p,
      (∀ j : Fin k, v j ∈ fiberA A S u) ∧
      (∃ j₁ j₂ : Fin k, v j₁ ≠ v j₂) ∧
      (∀ i : S, (fun j : Fin k ↦ v j i) ∈ progSupport k M p) := by
  rintro ⟨v, hvA, ⟨j₁, j₂, hj⟩, hsupp⟩
  apply hA
  refine ⟨fun j i ↦ if hi : i ∈ S then v j ⟨i, hi⟩ else u ⟨i, hi⟩, ?_⟩
  rw [isValidKTuple_iff]
  refine ⟨fun j ↦ (mem_fiberA_iff A S u (v j)).mp (hvA j), ?_, ?_⟩
  · have h_ne : ∃ i : S, v j₁ i ≠ v j₂ i := by
      by_contra! hall
      exact hj (funext hall)
    obtain ⟨⟨i, hi⟩, hvi⟩ := h_ne
    refine ⟨j₁, j₂, fun heq ↦ hvi ?_⟩
    have hpt := congrFun heq i
    simpa [hi] using hpt
  · intro i
    by_cases hi : i ∈ S
    · simpa [hi] using hsupp ⟨i, hi⟩
    · simpa [hi] using const_mem_progSupport k M p (u ⟨i, hi⟩)

/-- **Lemma (`l;fiber`, `Fin S.card → ZMod p` form)**: If $A \subseteq \mathbb{F}_p^n$ contains
no valid $k$-tuple, then for every $S \subseteq \mathrm{Fin}\,n$ and $u \in \mathbb{F}_p^{S^c}$,
the reindexed fiber `fiberFin A S u` contains no valid $k$-tuple. -/
theorem no_validKTuple_fiber {k M p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p))
    (hA : ¬ ∃ x, IsValidKTuple k M A x) (S : Finset (Fin n))
    (u : {i : Fin n // i ∉ S} → ZMod p) :
    ¬ ∃ w, IsValidKTuple k M (fiberFin A S u) w := by
  rintro ⟨w, hw⟩
  rw [isValidKTuple_iff] at hw
  rcases hw with ⟨hwA, ⟨j₁, j₂, hj⟩, hsupp⟩
  apply no_validKTuple_coordRestriction A hA S u
  refine ⟨fun j i ↦ w j ((S.orderIsoOfFin rfl).symm i), ?_, ?_, ?_⟩
  · intro j
    exact (mem_fiberFin_iff A S u (w j)).mp (hwA j)
  · have h_ne : ∃ r : Fin S.card, w j₁ r ≠ w j₂ r := by
      by_contra! hall
      exact hj (funext hall)
    obtain ⟨r, hr⟩ := h_ne
    refine ⟨j₁, j₂, fun heq ↦ hr ?_⟩
    have hpt := congrFun heq (S.orderIsoOfFin rfl r)
    simpa using hpt
  · intro i
    exact hsupp ((S.orderIsoOfFin rfl).symm i)

/-- **Remark following Lemma (`l;fiber`)**: Any nontrivial restricted polynomial progression in
`fiberFin A S u` lifts to a nontrivial restricted polynomial progression in $A$ by setting the
frozen coordinates outside $S$ to $u$ with step $0 \in Y$. -/
lemma exists_restrictedPolyProg_of_fiber {k M p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p))
    (S : Finset (Fin n)) (u : {i : Fin n // i ∉ S} → ZMod p)
    (hfib : HasRestrictedPolyProg k M (fiberFin A S u)) :
    HasRestrictedPolyProg k M A := by
  rw [hasRestrictedPolyProg_iff] at hfib ⊢
  obtain ⟨v, y', hy'_set, hy'0, hvA⟩ := hfib
  refine ⟨fun i ↦ if hi : i ∈ S then v ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) else u ⟨i, hi⟩,
    fun i ↦ if hi : i ∈ S then y' ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0,
    mem_restrictedStepSet_iff.mpr fun i ↦ ?_, ?_, fun j ↦ ?_⟩
  · by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte]
      exact mem_restrictedStepSet_iff.mp hy'_set _
    · simp only [hi, ↓reduceDIte]
      exact zero_mem_stepAlphabet p M
  · intro hy0
    apply hy'0
    ext r
    have hpt := congrFun hy0 (S.orderIsoOfFin rfl r).1
    split_ifs at hpt with hi
    · have hsub : (⟨(S.orderIsoOfFin rfl r).1, hi⟩ : S) = S.orderIsoOfFin rfl r := rfl
      rwa [hsub, OrderIso.symm_apply_apply] at hpt
    · exact absurd (S.orderIsoOfFin rfl r).2 hi
  · have hjA := (mem_fiberA_iff A S u _).mp ((mem_fiberFin_iff A S u _).mp (hvA j))
    convert hjA using 1
    ext i
    by_cases hi : i ∈ S
    · by_cases hj0 : j.1 = 0
      · simp [hi, hj0, polyStep_def]
      · simp [hi, hj0, polyStep_apply_of_ne_zero]
    · by_cases hj0 : j.1 = 0
      · simp [hi, hj0, polyStep_def]
      · simp [hi, hj0, polyStep_apply_of_ne_zero, zero_pow hj0]

/-- If $A \subseteq \mathbb{F}_p^n$ has no nontrivial restricted $k$-term polynomial progression,
then neither does `fiberFin A S u`. -/
theorem no_restrictedPolyProg_fiber {k M p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p))
    (hA : ¬ HasRestrictedPolyProg k M A) (S : Finset (Fin n))
    (u : {i : Fin n // i ∉ S} → ZMod p) :
    ¬ HasRestrictedPolyProg k M (fiberFin A S u) :=
  fun hfib ↦ hA (exists_restrictedPolyProg_of_fiber A S u hfib)

end Fibers

end Papers.arxiv_2610_12831

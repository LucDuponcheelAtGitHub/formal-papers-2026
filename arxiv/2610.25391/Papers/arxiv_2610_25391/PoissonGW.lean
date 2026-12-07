module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import PaperLib.Probability.BranchingProcess.TreeMeasure
import PaperLib.Probability.Concentration.Bennett
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Poisson Estimations on Galton–Watson Trees

Poisson tail bounds and $L^p$-moment bounds (`lem:Poisson-inequality`), sub-exponential moment
integral estimates, and Galton–Watson tree population moment bounds (`lem:population-moment`)
for `arXiv:2610.25391v2` (`appendix/Poisson-estimation.tex`).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.poissonMeasure_tail_le_exp`,
  `Papers.arxiv_2610_25391.poissonMeasure_lp_le`,
  `Papers.arxiv_2610_25391.poissonMeasure_add_one_lp_le`,
  `Papers.arxiv_2610_25391.poissonMeasure_cond_high_lp_le`,
  `Papers.arxiv_2610_25391.poisson_inequality_moments` (`lem:Poisson-inequality`).
- `Papers.arxiv_2610_25391.population_exp_moment_exists`,
  `Papers.arxiv_2610_25391.heterogeneous_population_lp_le`,
  `Papers.arxiv_2610_25391.population_lp_le` (`lem:population-moment`).

## Source correspondence

`appendix/Poisson-estimation.tex` (`arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat Topology

/-! ### Poisson Tail Bound and Moment Helpers (`lem:Poisson-inequality`) -/

section PoissonInequality

private lemma poissonTail_threshold_ge {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {d : ℝ} (hd : 60 / η ≤ d) : (1 + η / 5) * (d + 1) ≤ (⌊(1 + η / 3) * d⌋ : ℝ) - 2 := by
  have hηd : 60 ≤ η * d := (div_le_iff₀' hη0).mp hd
  linarith [Int.sub_one_lt_floor ((1 + η / 3) * d),
    show (1 + η / 5) * (d + 1) ≤ (1 + η / 3) * d - 3 by nlinarith]

private lemma poissonTail_rate_lower {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    (η ^ 2 / 60 : ℝ) ≤ bennettRate (η / 5) := by
  have h2 : η ^ 2 / 60 ≤ (η / 5) ^ 2 / (2 * (1 + (η / 5) / 3)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact h2.trans (bernstein_rate_le_bennettRate (by positivity))

/-- Poisson tail bound (`lem:Poisson-inequality`): for `η ∈ (0, 1)` and `d ≥ 60 / η` with
`r = d + 1` and `D = ⌊(1 + η / 3) * d⌋₊`, the upper tail probability
`(poissonMeasure r).real {k | D - 3 < k}` is at most `Real.exp (-(η ^ 2 / 60) * d)`. -/
theorem poissonMeasure_tail_le_exp {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (d : ℝ) (hd : 60 / η ≤ d) :
    let r : ℝ≥0 := ⟨d + 1, by linarith [show 0 < d from lt_of_lt_of_le (by positivity) hd]⟩
    let D : ℕ := ⌊(1 + η / 3) * d⌋₊
    (poissonMeasure r).real {k : ℕ | D - 3 < k} ≤ Real.exp (-(η ^ 2 / 60) * d) := by
  intro r D
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hr_coe : (r : ℝ) = d + 1 := rfl
  have hr_pos : 0 < r := show (0 : ℝ) < d + 1 by linarith
  have hD_cast : (D : ℝ) = (⌊(1 + η / 3) * d⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
  have hthresh := poissonTail_threshold_ge hη0 hη1 hd
  have hD_ge_3 : 3 ≤ D := by
    exact_mod_cast (by linarith [show (1 : ℝ) < (1 + η / 5) * (d + 1) by nlinarith] :
      (3 : ℝ) < (D : ℝ)).le
  have hsub : {k : ℕ | D - 3 < k} ⊆ {k : ℕ | (η / 5) * (d + 1) ≤ (k : ℝ) - (r : ℝ)} := by
    intro k hk; simp only [Set.mem_ofPred_eq] at hk ⊢
    have hk_cast : ((D - 2 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at hk_cast; rw [hr_coe]; linarith
  have hbennett := poissonMeasure_real_sub_ge_le hr_pos (t := (η / 5) * (d + 1)) (by positivity)
  rw [show (η / 5) * (d + 1) / (r : ℝ) = η / 5 by
    rw [hr_coe]; field_simp [(by linarith : d + 1 ≠ 0)]] at hbennett
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans hbennett).trans
    (Real.exp_le_exp.mpr ?_)
  have hrate_lb := poissonTail_rate_lower hη0 hη1
  nlinarith [show 0 < (r : ℝ) by linarith [hr_coe], show d ≤ (r : ℝ) by linarith [hr_coe]]

lemma lintegral_tail_exp_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_nn : 0 ≤ f) (hf_meas : Measurable f)
    {θ : ℝ} (hθ : 0 < θ) (htail : ∀ x : ℝ, 0 ≤ x → μ.real {a | x < f a} ≤ Real.exp (-θ * x))
    (p : ℕ) (hp : 1 ≤ p) :
    ∫⁻ a, ENNReal.ofReal ((f a) ^ p) ∂μ ≤ ENNReal.ofReal (((p : ℝ) / θ) ^ p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [show (fun a ↦ ENNReal.ofReal ((f a) ^ p)) = fun a ↦ ENNReal.ofReal ((f a) ^ (p : ℝ)) from
      funext fun a ↦ by rw [Real.rpow_natCast],
    lintegral_rpow_eq_lintegral_meas_lt_mul μ (.of_forall hf_nn) hf_meas.aemeasurable hp_pos]
  have h2 : ∫⁻ t in Set.Ioi (0 : ℝ), μ {a | t < f a} * ENNReal.ofReal (t ^ ((p : ℝ) - 1)) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((p : ℝ) - 1) * Real.exp (-(θ * t))) := by
    refine lintegral_mono_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [show μ {a | t < f a} = ENNReal.ofReal (μ.real {a | t < f a}) by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)],
      ← ENNReal.ofReal_mul measureReal_nonneg, mul_comm (t ^ ((p : ℝ) - 1))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ((htail t ht.le).trans_eq
      (by rw [neg_mul])) (Real.rpow_nonneg ht.le _))
  have hint_gamma :
      IntegrableOn (fun t : ℝ ↦ t ^ ((p : ℝ) - 1) * Real.exp (-(θ * t))) (Set.Ioi 0) := by
    have hcomp :
        IntegrableOn (fun y : ℝ ↦ y ^ ((p : ℝ) - 1) * Real.exp (-y)) (Set.Ioi (θ * 0)) := by
      rw [mul_zero]
      exact (Real.GammaIntegral_convergent hp_pos).congr_fun
        (fun x _ ↦ mul_comm _ _) measurableSet_Ioi
    refine IntegrableOn.congr_fun (((integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ ↦ y ^ ((p : ℝ) - 1) * Real.exp (-y)) 0 hθ).mpr hcomp).const_mul
      (θ ^ (-((p : ℝ) - 1)))) (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    rw [Real.mul_rpow hθ.le ht.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hθ,
      neg_add_cancel, Real.rpow_zero, one_mul]
  have heval : ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ ((p : ℝ) - 1) * Real.exp (-(θ * t))) =
      ENNReal.ofReal ((1 / θ) ^ (p : ℝ) * Real.Gamma (p : ℝ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_gamma (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
    congr 1; exact Real.integral_rpow_mul_exp_neg_mul_Ioi hp_pos hθ
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  rw [heval, ← ENNReal.ofReal_mul hp_pos.le]; apply ENNReal.ofReal_le_ofReal
  have hgam : (p : ℝ) * Real.Gamma (p : ℝ) = (p ! : ℝ) := by
    rw [← show ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) by rw [Nat.cast_sub hp, Nat.cast_one]; ring,
      Real.Gamma_nat_eq_factorial (p - 1)]
    exact_mod_cast (by simpa [show p - 1 + 1 = p by omega] using Nat.mul_factorial_pred (by omega))
  calc (p : ℝ) * ((1 / θ) ^ (p : ℝ) * Real.Gamma (p : ℝ))
      = (1 / θ) ^ p * (p ! : ℝ) := by rw [Real.rpow_natCast, ← hgam]; ring
    _ ≤ (1 / θ) ^ p * (p : ℝ) ^ p := by gcongr; exact_mod_cast Nat.factorial_le_pow p
    _ = ((p : ℝ) / θ) ^ p := by rw [one_div, inv_pow, div_pow]; ring

private lemma ofReal_pow_rpow_inv {c : ℝ} (hc : 0 ≤ c) {p : ℝ} (hp : 1 ≤ p) :
    (ENNReal.ofReal (c ^ p)) ^ (1 / p) = ENNReal.ofReal c := by
  rw [← ENNReal.ofReal_rpow_of_nonneg hc (by linarith), ← ENNReal.rpow_mul,
    mul_one_div_cancel (by linarith : p ≠ 0), ENNReal.rpow_one]

private lemma lintegral_ofReal_pow_add_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g h : α → ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hgm : Measurable g)
    (hhm : Measurable h) (hle : ∀ a, f a ≤ g a + h a) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ a, ENNReal.ofReal ((f a) ^ p) ∂μ) ^ (1 / p) ≤
      (∫⁻ a, ENNReal.ofReal ((g a) ^ p) ∂μ) ^ (1 / p) +
        (∫⁻ a, ENNReal.ofReal ((h a) ^ p) ∂μ) ^ (1 / p) := by
  have hp0 : 0 ≤ p := by linarith
  have hc {u : α → ℝ} (hu : 0 ≤ u) :
      ∫⁻ a, ENNReal.ofReal ((u a) ^ p) ∂μ = ∫⁻ a, (ENNReal.ofReal (u a)) ^ p ∂μ :=
    lintegral_congr fun a ↦ (ENNReal.ofReal_rpow_of_nonneg (hu a) hp0).symm
  rw [hc hf, hc hg, hc hh]
  refine (ENNReal.rpow_le_rpow (lintegral_mono fun a ↦ ENNReal.rpow_le_rpow ?_ hp0)
    (by positivity)).trans (ENNReal.lintegral_Lp_add_le (μ := μ)
    (ENNReal.measurable_ofReal.comp hgm).aemeasurable
    (ENNReal.measurable_ofReal.comp hhm).aemeasurable hp)
  change ENNReal.ofReal (f a) ≤ ENNReal.ofReal (g a) + ENNReal.ofReal (h a)
  rw [← ENNReal.ofReal_add (hg a) (hh a)]; exact ENNReal.ofReal_le_ofReal (hle a)

private lemma lintegral_ofReal_const_pow_rpow_inv {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ _ : α, ENNReal.ofReal (c ^ p) ∂μ) ^ (1 / p) = ENNReal.ofReal c := by
  rw [lintegral_const, measure_univ, mul_one, ofReal_pow_rpow_inv hc hp]

private lemma integral_rpow_inv_le_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 ≤ p) {f : α → ℝ} (hf : 0 ≤ f) (hint : Integrable (fun a ↦ (f a) ^ p) μ)
    {B : ℝ} (hB : 0 ≤ B)
    (hle : (∫⁻ a, ENNReal.ofReal ((f a) ^ p) ∂μ) ^ (1 / p) ≤ ENNReal.ofReal B) :
    (∫ a, (f a) ^ p ∂μ) ^ (1 / p) ≤ B := by
  have hp0 : 0 ≤ 1 / p := by positivity
  have hf_nn : ∀ᵐ a ∂μ, 0 ≤ (f a) ^ p := .of_forall fun a ↦ Real.rpow_nonneg (hf a) p
  rwa [← ENNReal.ofReal_le_ofReal_iff hB,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun a ↦ Real.rpow_nonneg (hf a) p) hp0,
    ofReal_integral_eq_lintegral_ofReal hint hf_nn]

private lemma lintegral_ofReal_pow_rpow_inv_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 ≤ p) {f : α → ℝ} (hf : 0 ≤ f) (hint : Integrable (fun a ↦ (f a) ^ p) μ)
    {B : ℝ} (hle : (∫ a, (f a) ^ p ∂μ) ^ (1 / p) ≤ B) :
    (∫⁻ a, ENNReal.ofReal ((f a) ^ p) ∂μ) ^ (1 / p) ≤ ENNReal.ofReal B := by
  have hp0 : 0 ≤ 1 / p := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun a ↦ Real.rpow_nonneg (hf a) p),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun a ↦ Real.rpow_nonneg (hf a) p) hp0]
  exact ENNReal.ofReal_le_ofReal hle

private lemma integrable_natCast_pow_poissonMeasure (r : ℝ≥0) (p : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ p) (poissonMeasure r) := by
  simpa only [Real.rpow_natCast] using
    TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (Nat.cast_nonneg p)

private lemma integral_natCast_rpow_inv_le_of_tail (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {c θ : ℝ} (hc : 0 ≤ c) (hθ : 0 < θ) {p : ℕ} (hp : 1 ≤ p)
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ) ^ p) μ)
    (htail : ∀ x : ℝ, 0 ≤ x → μ.real {k : ℕ | x < max ((k : ℝ) - c) 0} ≤ Real.exp (-θ * x)) :
    (∫ k : ℕ, (k : ℝ) ^ p ∂μ) ^ (1 / (p : ℝ)) ≤ c + (p : ℝ) / θ := by
  let X : ℕ → ℝ := fun k ↦ max ((k : ℝ) - c) 0
  have hp_r : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hX_lp : (∫⁻ a, ENNReal.ofReal (X a ^ (p : ℝ)) ∂μ) ^ (1 / (p : ℝ)) ≤
      ENNReal.ofReal ((p : ℝ) / θ) := by
    have h1 := ENNReal.rpow_le_rpow (lintegral_tail_exp_le μ (f := X)
      (fun _ ↦ le_max_right _ _) (by fun_prop) hθ htail p hp) (by positivity : 0 ≤ 1 / (p : ℝ))
    simp only [← Real.rpow_natCast] at h1
    exact h1.trans_eq (ofReal_pow_rpow_inv (by positivity) hp_r)
  have hint' : Integrable (fun k : ℕ ↦ (k : ℝ) ^ (p : ℝ)) μ := by
    simpa only [Real.rpow_natCast] using hint
  have hbound : (∫ k : ℕ, (k : ℝ) ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ)) ≤ c + (p : ℝ) / θ := by
    refine integral_rpow_inv_le_of_lintegral_le hp_r (fun k ↦ Nat.cast_nonneg k) hint'
      (by positivity) ((lintegral_ofReal_pow_add_le μ (fun k ↦ (k : ℝ)) (fun _ ↦ c) X
        (fun k ↦ Nat.cast_nonneg k) (fun _ ↦ hc) (fun _ ↦ le_max_right _ _) measurable_const
        (by fun_prop) (fun k ↦ by dsimp [X]; linarith [le_max_left ((k : ℝ) - c) 0])
        hp_r).trans ?_)
    rw [lintegral_ofReal_const_pow_rpow_inv μ hc hp_r, ENNReal.ofReal_add hc (by positivity)]
    gcongr
  simpa only [Real.rpow_natCast] using hbound

/-- Upper bound on the $L^p$ norm of $K \sim \mathrm{Poisson}(r)$ (`lem:Poisson-inequality`):
$\|K\|_p \le (\exp(1) - 1) r + p$ for $p \ge 1$. -/
theorem poissonMeasure_lp_le (r : ℝ≥0) {p : ℕ} (hp : 1 ≤ p) :
    (∫ k : ℕ, (k : ℝ) ^ p ∂poissonMeasure r) ^ (1 / (p : ℝ)) ≤
      (Real.exp 1 - 1) * (r : ℝ) + (p : ℝ) := by
  set c : ℝ := (Real.exp 1 - 1) * (r : ℝ)
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr (by linarith [Real.exp_one_gt_two])) r.coe_nonneg
  have hmgf_int : Integrable (fun k : ℕ ↦ Real.exp (1 * (k : ℝ))) (poissonMeasure r) :=
    (integrable_map_measure (f := (Nat.cast : ℕ → ℝ)) (by fun_prop) .of_discrete).mp
      (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r 1)
  have hmgf_eq : mgf (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) 1 = Real.exp c := by
    have h1 := congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure r) 1
    rw [mgf_map .of_discrete (by fun_prop)] at h1
    simpa only [Function.comp_def, id_eq, mul_comm (r : ℝ), c] using h1
  refine (integral_natCast_rpow_inv_le_of_tail (poissonMeasure r) hc zero_lt_one hp
    (integrable_natCast_pow_poissonMeasure r p) fun x _ ↦ ?_).trans_eq (by rw [div_one])
  refine ((measureReal_mono (fun k hk ↦ by
      simp only [Set.mem_ofPred_eq, lt_max_iff] at hk ⊢; rcases hk with hk | hk <;> linarith)
    (measure_ne_top _ _)).trans (measure_ge_le_exp_mul_mgf (μ := poissonMeasure r)
    (X := fun k : ℕ ↦ (k : ℝ)) (c + x) zero_le_one hmgf_int)).trans_eq
    (by rw [hmgf_eq, ← Real.exp_add]; congr 1; ring)

/-- Upper bound on the $L^p$ norm of $K + 1$ for $K \sim \mathrm{Poisson}(r)$
(`lem:Poisson-inequality`): $\|K + 1\|_p \le 1 + (\exp(1) - 1) r + p$ for $p \ge 1$. -/
theorem poissonMeasure_add_one_lp_le (r : ℝ≥0) {p : ℕ} (hp : 1 ≤ p) :
    (∫ k : ℕ, ((k : ℝ) + 1) ^ p ∂poissonMeasure r) ^ (1 / (p : ℝ)) ≤
      1 + (Real.exp 1 - 1) * (r : ℝ) + (p : ℝ) := by
  have hint : Integrable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ p) (poissonMeasure r) := by
    refine (((integrable_natCast_pow_poissonMeasure r p).add (integrable_const (1 : ℝ))).const_mul
      ((2 : ℝ) ^ p)).mono' (by fun_prop) (.of_forall fun k ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
    rcases le_total (k : ℝ) 1 with h | h
    · exact (pow_le_pow_left₀ (by positivity) (by linarith) p).trans (le_mul_of_one_le_right
        (by positivity) (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) p]))
    · exact ((pow_le_pow_left₀ (by positivity) (by linarith) p).trans_eq
        (mul_pow 2 (k : ℝ) p)).trans (by gcongr; linarith)
  have hp_r : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hK_int : Integrable (fun k : ℕ ↦ (k : ℝ) ^ (p : ℝ)) (poissonMeasure r) := by
    simpa only [Real.rpow_natCast] using integrable_natCast_pow_poissonMeasure r p
  have hK_lp : (∫ k : ℕ, (k : ℝ) ^ (p : ℝ) ∂poissonMeasure r) ^ (1 / (p : ℝ)) ≤
      (Real.exp 1 - 1) * (r : ℝ) + (p : ℝ) := by
    simpa only [Real.rpow_natCast] using poissonMeasure_lp_le r hp
  have := lintegral_ofReal_pow_rpow_inv_le hp_r (fun k ↦ Nat.cast_nonneg k) hK_int hK_lp
  have hc_nn : 0 ≤ (Real.exp 1 - 1) * (r : ℝ) :=
    mul_nonneg (sub_nonneg.mpr (by linarith [Real.exp_one_gt_two])) r.coe_nonneg
  have hint' : Integrable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (p : ℝ)) (poissonMeasure r) := by
    simpa only [Real.rpow_natCast] using hint
  have hbound : (∫ k : ℕ, ((k : ℝ) + 1) ^ (p : ℝ) ∂poissonMeasure r) ^ (1 / (p : ℝ)) ≤
      1 + (Real.exp 1 - 1) * (r : ℝ) + (p : ℝ) := by
    refine integral_rpow_inv_le_of_lintegral_le hp_r (fun _ ↦ by positivity) hint' (by positivity)
      ((lintegral_ofReal_pow_add_le (poissonMeasure r) (fun k : ℕ ↦ (k : ℝ) + 1)
        (fun _ ↦ (1 : ℝ)) (fun k ↦ (k : ℝ)) (fun _ ↦ by positivity) (fun _ ↦ zero_le_one)
        (fun k ↦ Nat.cast_nonneg k) measurable_const (by fun_prop)
        (fun k ↦ le_of_eq (add_comm _ 1)) hp_r).trans ?_)
    rw [lintegral_ofReal_const_pow_rpow_inv (poissonMeasure r) zero_le_one hp_r, add_assoc,
      ENNReal.ofReal_add zero_le_one (add_nonneg hc_nn (Nat.cast_nonneg p))]; gcongr
  simpa only [Real.rpow_natCast] using hbound

private lemma mul_pow_le_add_factorial {m K₀ k : ℕ} (hm : K₀ ≤ m) :
    m ! * (K₀ + 1) ^ k ≤ (m + k)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ,
      show m ! * ((K₀ + 1) ^ k * (K₀ + 1)) = (K₀ + 1) * (m ! * (K₀ + 1) ^ k) by ring]
    exact Nat.mul_le_mul (by omega) ih

private lemma poissonMeasure_add_ge_le (r : ℝ≥0) (K₀ k : ℕ) :
    poissonMeasure r {n : ℕ | K₀ + k ≤ n} ≤
      ENNReal.ofReal (((r : ℝ) / ((K₀ : ℝ) + 1)) ^ k) * poissonMeasure r {n : ℕ | K₀ ≤ n} := by
  have hset (s : Set ℕ) :
      poissonMeasure r s = ∑' n : ℕ, s.indicator (fun m ↦ poissonMeasure r {m}) n := by
    have h1 := lintegral_countable' (μ := poissonMeasure r) (s.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    rw [lintegral_indicator .of_discrete, lintegral_const, Measure.restrict_apply .univ,
      Set.univ_inter, one_mul] at h1
    exact h1.trans (tsum_congr fun n ↦ by by_cases hn : n ∈ s <;> simp [hn])
  have hsup : Function.support ({n : ℕ | K₀ + k ≤ n}.indicator (fun m ↦ poissonMeasure r {m})) ⊆
      Set.range (fun m : ℕ ↦ m + k) := fun n hn ↦ by
    by_contra hnr
    have hlt : n < k := Nat.lt_of_not_le fun hge ↦ hnr ⟨n - k, Nat.sub_add_cancel hge⟩
    exact hn (by simp [show ¬ (K₀ + k ≤ n) by omega])
  rw [hset {n | K₀ + k ≤ n}, hset {n | K₀ ≤ n},
    ← Function.Injective.tsum_eq (fun _ _ h ↦ Nat.add_right_cancel h) hsup, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun m ↦ ?_
  by_cases hm : K₀ ≤ m
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, Nat.add_le_add_iff_right, hm, ↓reduceIte,
      poissonMeasure_singleton]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfac : (m ! : ℝ) * ((K₀ : ℝ) + 1) ^ k ≤ ((m + k)! : ℝ) := by
      exact_mod_cast mul_pow_le_add_factorial hm
    rw [pow_add, div_pow,
      show Real.exp (-(r : ℝ)) * ((r : ℝ) ^ m * (r : ℝ) ^ k) / ((m + k)! : ℝ) =
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m * (r : ℝ) ^ k) / ((m + k)! : ℝ) by ring,
      show (r : ℝ) ^ k / ((K₀ : ℝ) + 1) ^ k * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / m !) =
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m * (r : ℝ) ^ k) / ((m ! : ℝ) * ((K₀ : ℝ) + 1) ^ k)
        by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
  · simp [hm]

/-- Upper bound on the conditional $L^p$ norm of $K \sim \mathrm{Poisson}(d + 1)$ given
$K > D - 3$ (`lem:Poisson-inequality`): $\|K \mid K > D - 3\|_p \le (6 / \eta)(d + p)$
for $\eta \in (0, 1)$, $d \ge 60 / \eta$, and $p \ge 1$. -/
theorem poissonMeasure_cond_high_lp_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (d : ℝ) (hd : 60 / η ≤ d) {p : ℕ} (hp : 1 ≤ p) :
    let r : ℝ≥0 := ⟨d + 1, by linarith [show 0 < d from lt_of_lt_of_le (by positivity) hd]⟩
    let D : ℕ := ⌊(1 + η / 3) * d⌋₊
    (∫ k : ℕ, (k : ℝ) ^ p ∂(poissonMeasure r)[| {k : ℕ | D - 3 < k}]) ^ (1 / (p : ℝ)) ≤
      (6 / η) * (d + p) := by
  intro r D
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hr_coe : (r : ℝ) = d + 1 := rfl
  have hr_pos : 0 < (r : ℝ) := by rw [hr_coe]; positivity
  have hD_cast : (D : ℝ) = (⌊(1 + η / 3) * d⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
  have hthresh := poissonTail_threshold_ge hη0 hη1 hd
  have hD_ge_3 : 3 ≤ D := by
    exact_mod_cast (by linarith [show (1 : ℝ) < (1 + η / 5) * (d + 1) by nlinarith] :
      (3 : ℝ) < (D : ℝ)).le
  set K₀ : ℕ := D - 2; set S : Set ℕ := {k : ℕ | K₀ ≤ k}; set μ_cond := (poissonMeasure r)[| S]
  have hK₀_cast : (K₀ : ℝ) = (D : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hS_ne : poissonMeasure r S ≠ 0 := ((show 0 < poissonMeasure r {K₀} by
      rw [poissonMeasure_singleton, ENNReal.ofReal_pos]; positivity).trans_le
    (measure_mono (Set.singleton_subset_iff.mpr (by simp [S])))).ne'
  have hprob : IsProbabilityMeasure μ_cond := cond_isProbabilityMeasure hS_ne
  rw [show {k : ℕ | D - 3 < k} = S by ext k; simp only [Set.mem_ofPred_eq, S]; omega]
  set q : ℝ := (r : ℝ) / ((K₀ : ℝ) + 1); have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_ratio : 1 + η / 5 ≤ q⁻¹ := by
    dsimp [q]; rw [hr_coe, inv_div, le_div_iff₀ (by positivity)]; linarith
  have hq_lt_one : q < 1 := by rw [← one_lt_inv₀ hq_pos]; linarith
  set θ : ℝ := -Real.log q
  have hθ_lb : η / 6 ≤ θ := by
    have h1 : Real.log (1 + η / 5) ≤ θ := by
      dsimp [θ]; rw [← Real.log_inv]; exact Real.log_le_log (by positivity) hq_ratio
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 + η / 5)⁻¹ by positivity)
    rw [Real.log_inv] at h2
    have hrew : 1 - (1 + η / 5)⁻¹ = (η / 5) / (1 + η / 5) := by
      field_simp [(by positivity : 1 + η / 5 ≠ 0)]; ring
    linarith [show η / 6 ≤ (η / 5) / (1 + η / 5) by rw [le_div_iff₀ (by positivity)]; nlinarith]
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) hθ_lb
  have htail (x : ℝ) (hx : 0 ≤ x) :
      μ_cond.real {n : ℕ | x < max ((n : ℝ) - (K₀ : ℝ)) 0} ≤ Real.exp (-θ * x) := by
    set k : ℕ := ⌊x⌋₊ + 1
    have hsub : S ∩ {n : ℕ | x < max ((n : ℝ) - (K₀ : ℝ)) 0} ⊆ {n : ℕ | K₀ + k ≤ n} := by
      intro n ⟨hnS, hnx⟩; simp only [Set.mem_ofPred_eq, S] at hnS hnx ⊢
      rw [max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hnS))] at hnx
      exact Nat.cast_lt.mp (by push_cast; linarith [Nat.floor_le hx] : ((K₀ + ⌊x⌋₊ : ℕ) : ℝ) < n)
    have hmeas_le : μ_cond {n : ℕ | x < max ((n : ℝ) - (K₀ : ℝ)) 0} ≤ ENNReal.ofReal (q ^ k) := by
      rw [cond_apply .of_discrete]
      have h1 := mul_le_mul_right ((measure_mono hsub).trans (poissonMeasure_add_ge_le r K₀ k))
        (poissonMeasure r S)⁻¹
      rw [mul_left_comm] at h1
      exact h1.trans (by
        simpa [q] using mul_le_mul_right (ENNReal.inv_mul_le_one _) (ENNReal.ofReal (q ^ k)))
    have hpow : q ^ k ≤ q ^ x := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hq_pos hq_lt_one.le
        (by change x ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ); push_cast; exact (Nat.lt_floor_add_one x).le)
    exact ((ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas_le).trans hpow).trans_eq
      (by rw [Real.rpow_def_of_pos hq_pos, show θ = -Real.log q from rfl, neg_neg])
  refine (integral_natCast_rpow_inv_le_of_tail μ_cond (Nat.cast_nonneg K₀) hθ_pos hp
    (((integrable_natCast_pow_poissonMeasure r p).restrict (s := S)).smul_measure
      (ENNReal.inv_ne_top.mpr hS_ne)) htail).trans ?_
  have hD_le : (D : ℝ) ≤ (1 + η / 3) * d := by rw [hD_cast]; exact Int.floor_le _
  have h43_le : (4 / 3 : ℝ) ≤ 6 / η := by rw [le_div_iff₀ hη0]; nlinarith
  have hK₀_ub : (K₀ : ℝ) ≤ (6 / η) * d := by nlinarith
  have hp_ub : (p : ℝ) / θ ≤ (6 / η) * (p : ℝ) := (div_le_iff₀ hθ_pos).mpr
    ((show (p : ℝ) = (6 / η * (p : ℝ)) * (η / 6) by field_simp [hη0.ne']).trans_le (by gcongr))
  linarith

/-- Combined $L^p$-moment bounds (`lem:Poisson-inequality`): for $\eta \in (0, 1)$,
$d \ge 60 / \eta$, and $p \ge 1$, all three norms $\|K\|_p$, $\|K + 1\|_p$, and
$\|K \mid K > D - 3\|_p$ are at most $(6 / \eta)(d + p)$. -/
theorem poisson_inequality_moments {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (d : ℝ) (hd : 60 / η ≤ d) {p : ℕ} (hp : 1 ≤ p) :
    let r : ℝ≥0 := ⟨d + 1, by linarith [show 0 < d from lt_of_lt_of_le (by positivity) hd]⟩
    let D : ℕ := ⌊(1 + η / 3) * d⌋₊
    (∫ k : ℕ, (k : ℝ) ^ p ∂poissonMeasure r) ^ (1 / (p : ℝ)) ≤ (6 / η) * (d + p) ∧
    (∫ k : ℕ, ((k : ℝ) + 1) ^ p ∂poissonMeasure r) ^ (1 / (p : ℝ)) ≤ (6 / η) * (d + p) ∧
    (∫ k : ℕ, (k : ℝ) ^ p ∂(poissonMeasure r)[| {k : ℕ | D - 3 < k}]) ^ (1 / (p : ℝ)) ≤
      (6 / η) * (d + p) := by
  intro r D
  have hd_gt : 60 < d := lt_of_lt_of_le ((lt_div_iff₀ hη0).mpr (by nlinarith)) hd
  have hexp : Real.exp 1 - 1 < 2 := by linarith [Real.exp_one_lt_three]
  have h6 : 6 < 6 / η := (lt_div_iff₀ hη0).mpr (by nlinarith)
  have hadd : 1 + (Real.exp 1 - 1) * (r : ℝ) + (p : ℝ) ≤ (6 / η) * (d + (p : ℝ)) :=
    (show 1 + (Real.exp 1 - 1) * (d + 1) + (p : ℝ) ≤ 6 * (d + (p : ℝ)) by
      have : (Real.exp 1 - 1) * (d + 1) ≤ 2 * (d + 1) := by gcongr
      linarith).trans (by gcongr)
  exact ⟨(poissonMeasure_lp_le r hp).trans (by linarith),
    (poissonMeasure_add_one_lp_le r hp).trans hadd, poissonMeasure_cond_high_lp_le hη0 hη1 d hd hp⟩

end PoissonInequality

/-! ### Galton–Watson Population Moments (`lem:population-moment`) -/

section PopulationMoment

private lemma ulamHarrisBallSize_zero (ω : List ℕ → ℕ) : ulamHarrisBallSize ω 0 = 1 := by
  rw [ulamHarrisBallSize_eq_sum]; simp

private lemma measurable_ulamHarrisBallSize_real (h : ℕ) :
    Measurable (fun ω : List ℕ → ℕ ↦ (ulamHarrisBallSize ω h : ℝ)) :=
  (measurable_of_countable _).comp (measurable_ulamHarrisBallSize h)

private lemma measurable_ofReal_ulamHarrisBallSize_pow (h : ℕ) (p : ℝ) :
    Measurable (fun ω : List ℕ → ℕ ↦ ENNReal.ofReal ((ulamHarrisBallSize ω h : ℝ) ^ p)) :=
  ENNReal.measurable_ofReal.comp ((measurable_ulamHarrisBallSize_real h).pow_const p)

/-- Top-down decomposition of the closed geodesic ball cardinality $T_{h+1}(\omega) =
1 + \sum_{i < \omega([])} T_h(\theta_{[i]} \omega)$. -/
theorem ulamHarrisBallSize_succ_eq_add_sum_ulamHarrisShift (ω : List ℕ → ℕ) (h : ℕ) :
    ulamHarrisBallSize ω (h + 1) =
      1 + ∑ i ∈ Finset.range (ω []), ulamHarrisBallSize (ulamHarrisShift [i] ω) h := by
  rw [ulamHarrisBallSize_eq_sum, Finset.sum_range_succ', ulamHarrisGenSize_zero, add_comm]
  congr 1; simp_rw [ulamHarrisGenSize_succ_eq_sum_ulamHarrisShift]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (ulamHarrisBallSize_eq_sum _ h).symm

private lemma ofReal_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (Real.exp (∑ i ∈ s, f i)) = ∏ i ∈ s, ENNReal.ofReal (Real.exp (f i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp [Finset.sum_insert hi, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, ih,
      Finset.prod_insert hi]

private def rootShiftMap (ω : List ℕ → ℕ) : ℕ × (ℕ → List ℕ → ℕ) :=
  (ω [], fun i ↦ ulamHarrisShift [i] ω)

private lemma measurable_rootShiftMap : Measurable rootShiftMap :=
  (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i])

/-- Exponential moment existence for Galton–Watson ball population (`lem:population-moment` (1)):
if $\mu$ has an exponential moment at some $t > 0$, then for every height $h \in \mathbb{N}$
there exists $s_h > 0$ such that $\exp(s_h T_h)$ is integrable under `gwTreeMeasure μ`. -/
theorem population_exp_moment_exists (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (hint : Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) μ) (h : ℕ) :
    ∃ s > 0, Integrable (fun ω : List ℕ → ℕ ↦ Real.exp (s * (ulamHarrisBallSize ω h : ℝ)))
      (gwTreeMeasure μ) := by
  induction h with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    simp_rw [ulamHarrisBallSize_zero, Nat.cast_one, mul_one]; exact integrable_const _
  | succ h ih =>
    obtain ⟨η, hη, ih_int⟩ := ih
    have hExp (c : ℝ) : Measurable fun ω ↦ Real.exp (c * (ulamHarrisBallSize ω h : ℝ)) :=
      (measurable_const.mul (measurable_ulamHarrisBallSize_real h)).exp
    let F : ℕ → (List ℕ → ℕ) → ℝ :=
      fun n ω ↦ Real.exp ((η / ((n : ℝ) + 1)) * (ulamHarrisBallSize ω h : ℝ))
    have hF_bound (n : ℕ) : ∀ᵐ ω ∂gwTreeMeasure μ,
        ‖F n ω‖ ≤ Real.exp (η * (ulamHarrisBallSize ω h : ℝ)) := .of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (div_le_self hη.le (by linarith)) (Nat.cast_nonneg _))
    have hF_lim : ∀ᵐ ω ∂gwTreeMeasure μ,
        Filter.Tendsto (fun n : ℕ ↦ F n ω) Filter.atTop (𝓝 (1 : ℝ)) := .of_forall fun ω ↦ by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ η / ((n : ℝ) + 1) * (ulamHarrisBallSize ω h : ℝ))
          Filter.atTop (𝓝 0) := by
        simpa only [zero_mul] using ((tendsto_const_nhds (x := η)).div_atTop
          (Filter.tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right zero_le_one)
            tendsto_natCast_atTop_atTop)).mul_const (ulamHarrisBallSize ω h : ℝ)
      simpa only [Function.comp_def, F, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
    have h_tend := tendsto_integral_of_dominated_convergence _
      (fun n ↦ (hExp _).aestronglyMeasurable) ih_int hF_bound hF_lim
    rw [integral_const, probReal_univ, one_smul] at h_tend
    obtain ⟨N, hN⟩ :=
      ((tendsto_order.1 h_tend).2 (Real.exp t) (Real.one_lt_exp_iff.mpr ht)).exists
    set s : ℝ := η / ((N : ℝ) + 1)
    have hs_int := ih_int.mono' (hExp s).aestronglyMeasurable (hF_bound N)
    refine ⟨s, by positivity, ((measurable_const.mul
      (measurable_ulamHarrisBallSize_real (h + 1))).exp).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    let Psub := Measure.infinitePi (fun _ : ℕ ↦ gwTreeMeasure μ)
    let fi : ℕ → (ℕ → List ℕ → ℕ) → ℝ≥0∞ :=
      fun i g ↦ ENNReal.ofReal (Real.exp (s * (ulamHarrisBallSize (g i) h : ℝ)))
    let G : ℕ × (ℕ → List ℕ → ℕ) → ℝ≥0∞ :=
      fun z ↦ ENNReal.ofReal (Real.exp s) * ∏ i ∈ Finset.range z.1, fi i z.2
    have hEs : Measurable fun ω ↦ ENNReal.ofReal (Real.exp (s * (ulamHarrisBallSize ω h : ℝ))) :=
      ENNReal.measurable_ofReal.comp (hExp s)
    have hfi (i : ℕ) : Measurable (fi i) := hEs.comp (measurable_pi_apply i)
    have hG_meas : Measurable G := measurable_from_prod_countable_right fun k ↦
      measurable_const.mul (Finset.measurable_prod (Finset.range k) fun i _ ↦ hfi i)
    have hcomp : (fun ω ↦ ENNReal.ofReal (Real.exp (s * (ulamHarrisBallSize ω (h + 1) : ℝ)))) =
        fun ω ↦ G (rootShiftMap ω) := by
      ext ω; rw [ulamHarrisBallSize_succ_eq_add_sum_ulamHarrisShift]; push_cast [mul_add]
      rw [Real.exp_add, mul_one, ENNReal.ofReal_mul (Real.exp_pos _).le, Finset.mul_sum,
        ofReal_exp_sum]; rfl
    have hMs : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * (ulamHarrisBallSize ω h : ℝ)))
        ∂gwTreeMeasure μ ≤ ENNReal.ofReal (Real.exp t) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hs_int (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hN.le
    rw [hcomp, ← lintegral_map hG_meas measurable_rootShiftMap,
      show rootShiftMap = fun ω ↦ (ω [], fun i ↦ ulamHarrisShift [i] ω) from rfl,
      gwTreeMeasure_map_root_shift μ, lintegral_prod G hG_meas.aemeasurable]
    have hinner (k : ℕ) : ∫⁻ g, G (k, g) ∂Psub ≤
        ENNReal.ofReal (Real.exp s) * ENNReal.ofReal (Real.exp (t * (k : ℝ))) := by
      have hindep := iIndepFun_infinitePi (P := fun _ : ℕ ↦ gwTreeMeasure μ)
        (X := fun _ ω ↦ ENNReal.ofReal (Real.exp (s * (ulamHarrisBallSize ω h : ℝ))))
        (fun _ ↦ hEs)
      dsimp only [G]
      rw [lintegral_const_mul _ (Finset.measurable_prod _ fun i _ ↦ hfi i),
        lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range k) fi hindep hfi]
      refine mul_le_mul_right ((Finset.prod_le_prod (g := fun _ ↦ ENNReal.ofReal (Real.exp t))
        fun i _ ↦ ?_).trans_eq (by simp only [Finset.prod_const, Finset.card_range,
          ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm (k : ℝ)])) _
      have hmap := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gwTreeMeasure μ) i).map_eq
      rwa [← lintegral_map hEs (measurable_pi_apply i), hmap]
    exact (lintegral_mono hinner).trans_lt (by
      rw [lintegral_const_mul _ .of_discrete, ← ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

private def rootSubtreeCons (p : ℕ × (ℕ → List ℕ → ℕ)) : List ℕ → ℕ
  | [] => p.1 | i :: u => p.2 i u

private lemma measurable_rootSubtreeCons : Measurable rootSubtreeCons :=
  measurable_pi_iff.mpr fun
    | [] => measurable_fst
    | i :: w => (measurable_pi_apply w).comp ((measurable_pi_apply i).comp measurable_snd)

private lemma infinitePi_map_root_shift (μ_node : List ℕ → Measure ℕ)
    [∀ u, IsProbabilityMeasure (μ_node u)] :
    (Measure.infinitePi μ_node).map rootShiftMap = (μ_node []).prod
      (Measure.infinitePi (fun i : ℕ ↦ Measure.infinitePi (fun w ↦ μ_node ([i] ++ w)))) := by
  let Psub := Measure.infinitePi (fun i : ℕ ↦ Measure.infinitePi (fun w ↦ μ_node ([i] ++ w)))
  have hcons : ((μ_node []).prod Psub).map rootSubtreeCons = Measure.infinitePi μ_node := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_; classical
    let sC : Finset (List ℕ) := s.erase []; let I : Finset ℕ := sC.image (fun w ↦ w.headD 0)
    let J : ℕ → Finset (List ℕ) := fun i ↦ (sC.filter (fun w ↦ w.head? = some i)).image List.tail
    let S₀ : Set ℕ := if [] ∈ s then t [] else Set.univ
    have hJ {i u} : u ∈ J i ↔ i :: u ∈ sC := by
      simp only [J, Finset.mem_image, Finset.mem_filter]
      refine ⟨?_, fun h ↦ ⟨i :: u, ⟨h, rfl⟩, rfl⟩⟩
      rintro ⟨w, ⟨hw, hh⟩, rfl⟩; cases w with | nil => simp at hh | cons j v =>
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; exact hw
    have hpre : rootSubtreeCons ⁻¹' Set.pi (s : Set (List ℕ)) t =
        S₀ ×ˢ Set.pi (I : Set ℕ) (fun i ↦ Set.pi (J i : Set (List ℕ)) fun u ↦ t (i :: u)) := by
      ext ⟨k, g⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, S₀]
      refine ⟨fun h ↦ ⟨by split_ifs with h0; exacts [h [] h0, trivial],
        fun i _ u hu ↦ h (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu))⟩, fun ⟨hk, hg⟩ w hw ↦ ?_⟩
      cases w with
      | nil => rw [Finset.mem_coe] at hw; simpa [hw, rootSubtreeCons] using hk
      | cons i u =>
        have hw' : i :: u ∈ sC := Finset.mem_erase.mpr ⟨List.cons_ne_nil i u, hw⟩
        exact hg i (Finset.mem_image.mpr ⟨i :: u, hw', rfl⟩) u (hJ.mpr hw')
    have hU : sC = I.biUnion fun i ↦ (J i).image (fun u ↦ i :: u) := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_image, hJ]
      refine ⟨fun hw ↦ ?_, fun ⟨_, _, _, hu, hw⟩ ↦ hw ▸ hu⟩
      cases w with
      | nil => exact ((Finset.mem_erase.mp hw).1 rfl).elim
      | cons i u => exact ⟨i, Finset.mem_image.mpr ⟨i :: u, hw, rfl⟩, u, hw, rfl⟩
    have hD : Set.PairwiseDisjoint (I : Set ℕ) fun i ↦ (J i).image (fun u ↦ i :: u) :=
      fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun w hwi hwj ↦ hij <| by
        rcases Finset.mem_image.mp hwi with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp hwj with ⟨v, _, heq⟩; exact (List.cons.inj heq).1.symm
    rw [Measure.map_apply measurable_rootSubtreeCons
        (MeasurableSet.pi s.countable_toSet fun u _ ↦ ht u), hpre, Measure.prod_prod,
      Measure.infinitePi_pi _
        fun i _ ↦ MeasurableSet.pi (J i).countable_toSet fun u _ ↦ ht (i :: u),
      Finset.prod_congr rfl fun i _ ↦
        Measure.infinitePi_pi (fun w ↦ μ_node ([i] ++ w)) fun u _ ↦ ht (i :: u),
      show (∏ i ∈ I, ∏ u ∈ J i, μ_node ([i] ++ u) (t (i :: u))) = ∏ w ∈ sC, μ_node w (t w) by
        rw [hU, Finset.prod_biUnion hD]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.prod_image fun _ _ _ _ h ↦ (List.cons.inj h).2]
        exact Finset.prod_congr rfl fun _ _ ↦ by simp]
    by_cases h0 : [] ∈ s
    · simpa [S₀, h0, sC] using Finset.mul_prod_erase s (fun w ↦ μ_node w (t w)) h0
    · simp [S₀, h0, sC]
  rw [← hcons, Measure.map_map measurable_rootShiftMap measurable_rootSubtreeCons,
    show rootShiftMap ∘ rootSubtreeCons = id
      from funext fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ funext fun _ ↦ rfl), Measure.map_id]

private lemma lintegral_eval_infinitePi_sub (μ_node : List ℕ → Measure ℕ)
    [∀ u, IsProbabilityMeasure (μ_node u)] {f : (List ℕ → ℕ) → ℝ≥0∞} (hf : Measurable f)
    (i : ℕ) :
    ∫⁻ g : ℕ → List ℕ → ℕ, f (g i)
        ∂Measure.infinitePi (fun j : ℕ ↦ Measure.infinitePi (fun w ↦ μ_node ([j] ++ w))) =
      ∫⁻ ω : List ℕ → ℕ, f ω ∂Measure.infinitePi (fun w ↦ μ_node ([i] ++ w)) := by
  rw [← lintegral_map hf (measurable_pi_apply i), (measurePreserving_eval_infinitePi
    (fun j : ℕ ↦ Measure.infinitePi (fun w ↦ μ_node ([j] ++ w))) i).map_eq]

private lemma sum_range_pow_le {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (m : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ Finset.range m, x i) ^ p ≤
      (m : ℝ) ^ (p - 1) * ∑ i ∈ Finset.range m, x i ^ p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.range m)
    (fun _ ↦ (m : ℝ)⁻¹) x (fun _ _ ↦ by positivity) (by simp [hm_pos.ne']) (fun i _ ↦ hx i) hp
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    Real.mul_rpow (by positivity) (Finset.sum_nonneg fun i _ ↦ hx i)] at hmean
  have hmul := mul_le_mul_of_nonneg_left hmean (Real.rpow_nonneg hm_pos.le p)
  have hpow : (m : ℝ) ^ p = (m : ℝ) ^ (p - 1) * (m : ℝ) := by
    calc (m : ℝ) ^ p = (m : ℝ) ^ (p - 1 + 1) := by ring_nf
      _ = (m : ℝ) ^ (p - 1) * (m : ℝ) ^ (1 : ℝ) := Real.rpow_add hm_pos (p - 1) 1
      _ = (m : ℝ) ^ (p - 1) * (m : ℝ) := by rw [Real.rpow_one]
  rwa [← mul_assoc, ← Real.mul_rpow hm_pos.le (by positivity), mul_inv_cancel₀ hm_pos.ne',
    Real.one_rpow, one_mul, hpow, mul_assoc, ← mul_assoc (m : ℝ), mul_inv_cancel₀ hm_pos.ne',
    one_mul] at hmul

private lemma lintegral_le_of_rpow_inv_le {a : ℝ≥0∞} {B : ℝ} (hB : 0 ≤ B) {p : ℝ} (hp : 1 ≤ p)
    (ha : a ^ (1 / p) ≤ ENNReal.ofReal B) : a ≤ ENNReal.ofReal (B ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  have h1 := ENNReal.rpow_le_rpow ha hp0
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith : p ≠ 0), ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hB hp0] at h1

private lemma lintegral_ulamHarrisBallSize_succ_pow_infinitePi_le
    (μ_node : List ℕ → Measure ℕ) [∀ u, IsProbabilityMeasure (μ_node u)]
    {p : ℝ} (hp : 1 ≤ p) {B_p : ℝ} (hB : 0 ≤ B_p)
    (h_root : (∫⁻ k : ℕ, ENNReal.ofReal ((k : ℝ) ^ p) ∂(μ_node [])) ^ (1 / p) ≤
      ENNReal.ofReal B_p) (h : ℕ)
    (h_sub : ∀ i : ℕ, (μ_node []) {m | i < m} ≠ 0 →
      (∫⁻ ω : List ℕ → ℕ, ENNReal.ofReal ((ulamHarrisBallSize ω h : ℝ) ^ p)
        ∂(Measure.infinitePi (fun w ↦ μ_node ([i] ++ w)))) ^ (1 / p) ≤
        ENNReal.ofReal ((1 + B_p) ^ h)) :
    (∫⁻ ω : List ℕ → ℕ, ENNReal.ofReal ((ulamHarrisBallSize ω (h + 1) : ℝ) ^ p)
      ∂(Measure.infinitePi μ_node)) ^ (1 / p) ≤ ENNReal.ofReal ((1 + B_p) ^ (h + 1)) := by
  let P := Measure.infinitePi μ_node
  let Psub := Measure.infinitePi (fun i : ℕ ↦ Measure.infinitePi (fun w ↦ μ_node ([i] ++ w)))
  let S_prod : ℕ × (ℕ → List ℕ → ℕ) → ℝ :=
    fun z ↦ ∑ i ∈ Finset.range z.1, (ulamHarrisBallSize (z.2 i) h : ℝ)
  have hTe := measurable_ofReal_ulamHarrisBallSize_pow h p
  have hS_prod : Measurable S_prod := measurable_from_prod_countable_right fun k ↦
    Finset.measurable_sum (Finset.range k) fun i _ ↦
      (measurable_ulamHarrisBallSize_real h).comp (measurable_pi_apply i)
  have hmink := lintegral_ofReal_pow_add_le P
    (fun ω : List ℕ → ℕ ↦ (ulamHarrisBallSize ω (h + 1) : ℝ)) (fun _ ↦ (1 : ℝ))
    (S_prod ∘ rootShiftMap) (fun _ ↦ by positivity) (fun _ ↦ zero_le_one)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) measurable_const
    (hS_prod.comp measurable_rootShiftMap) (fun ω ↦ by
      dsimp [S_prod, rootShiftMap]; rw [ulamHarrisBallSize_succ_eq_add_sum_ulamHarrisShift]
      push_cast; rfl) hp
  let G : ℕ × (ℕ → List ℕ → ℕ) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((S_prod z) ^ p)
  have hG_meas : Measurable G := ENNReal.measurable_ofReal.comp (hS_prod.pow_const p)
  have hS_int : ∫⁻ ω, ENNReal.ofReal (((S_prod ∘ rootShiftMap) ω) ^ p) ∂P ≤
      ENNReal.ofReal ((B_p * (1 + B_p) ^ h) ^ p) := by
    change ∫⁻ ω, G (rootShiftMap ω) ∂P ≤ _
    rw [← lintegral_map hG_meas measurable_rootShiftMap, infinitePi_map_root_shift μ_node,
      lintegral_prod G hG_meas.aemeasurable, lintegral_countable']
    let fi : ℕ → (ℕ → List ℕ → ℕ) → ℝ≥0∞ :=
      fun i g ↦ ENNReal.ofReal ((ulamHarrisBallSize (g i) h : ℝ) ^ p)
    have hfi (i : ℕ) : Measurable (fi i) := hTe.comp (measurable_pi_apply i)
    have hinner (m : ℕ) : (∫⁻ g, G (m, g) ∂Psub) * (μ_node []) {m} ≤
        ENNReal.ofReal ((m : ℝ) ^ p) * ENNReal.ofReal (((1 + B_p) ^ h) ^ p) * (μ_node []) {m} := by
      by_cases hm0 : (μ_node []) {m} = 0; · simp [hm0]
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp [G, S_prod, Real.zero_rpow (by linarith : p ≠ 0)]
      refine mul_le_mul_left ?_ _
      have hG_le : ∫⁻ g, G (m, g) ∂Psub ≤
          ENNReal.ofReal ((m : ℝ) ^ (p - 1)) * ∑ i ∈ Finset.range m, ∫⁻ g, fi i g ∂Psub :=
        (lintegral_mono fun g ↦ (ENNReal.ofReal_le_ofReal (sum_range_pow_le
          (fun _ ↦ by positivity) m hp)).trans_eq (by rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)])).trans_eq (by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ ↦ hfi i),
            lintegral_finsetSum _ fun i _ ↦ hfi i])
      refine (hG_le.trans (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ by
        dsimp only [fi]; rw [lintegral_eval_infinitePi_sub μ_node hTe i]
        exact lintegral_le_of_rpow_inv_le (by positivity) hp (h_sub i fun h0 ↦
          hm0 (measure_mono_null (Set.singleton_subset_iff.mpr (Finset.mem_range.mp hi)) h0)))
        _)).trans_eq ?_
      rw [Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      calc (m : ℝ) ^ (p - 1) * (m : ℝ)
          = (m : ℝ) ^ (p - 1) * (m : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (m : ℝ) ^ (p - 1 + 1) := (Real.rpow_add hm_pos_r (p - 1) 1).symm
        _ = (m : ℝ) ^ p := by ring_nf
    refine (tsum_le_tsum hinner).trans ((le_of_eq ?_).trans ((mul_le_mul_left
      (lintegral_le_of_rpow_inv_le hB hp h_root) _).trans_eq
      (by rw [← ENNReal.ofReal_mul (by positivity),
        Real.mul_rpow hB (pow_nonneg (by linarith) h)])))
    simp_rw [mul_assoc, mul_comm (ENNReal.ofReal (((1 + B_p) ^ h) ^ p)), ← mul_assoc]
    rw [ENNReal.tsum_mul_right, ← lintegral_countable']
  have hS_lp := (ENNReal.rpow_le_rpow hS_int (by positivity)).trans_eq
    (ofReal_pow_rpow_inv (by positivity) hp)
  refine hmink.trans ?_; rw [lintegral_ofReal_const_pow_rpow_inv P zero_le_one hp]
  refine ((add_le_add_right hS_lp _).trans_eq
    (ENNReal.ofReal_add zero_le_one (by positivity)).symm).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow_ge : 1 ≤ (1 + B_p) ^ h := one_le_pow₀ (by linarith); rw [pow_succ']; linarith

private lemma lintegral_ulamHarrisBallSize_pow_infinitePi_le
    (μ_node : List ℕ → Measure ℕ) [∀ u, IsProbabilityMeasure (μ_node u)]
    {p : ℝ} (hp : 1 ≤ p) {B_p : ℝ} (hB : 0 ≤ B_p)
    (h_lint : ∀ u, (∫⁻ k : ℕ, ENNReal.ofReal ((k : ℝ) ^ p) ∂(μ_node u)) ^ (1 / p) ≤
      ENNReal.ofReal B_p) (h : ℕ) :
    (∫⁻ ω : List ℕ → ℕ, ENNReal.ofReal ((ulamHarrisBallSize ω h : ℝ) ^ p)
      ∂(Measure.infinitePi μ_node)) ^ (1 / p) ≤ ENNReal.ofReal ((1 + B_p) ^ h) := by
  induction h generalizing μ_node with
  | zero =>
    simp_rw [ulamHarrisBallSize_zero, Nat.cast_one]
    rw [pow_zero]
    exact (lintegral_ofReal_const_pow_rpow_inv (Measure.infinitePi μ_node) zero_le_one hp).le
  | succ h ih =>
    exact lintegral_ulamHarrisBallSize_succ_pow_infinitePi_le μ_node hp hB (h_lint []) h
      fun i _ ↦ ih (fun w ↦ μ_node ([i] ++ w)) fun w ↦ h_lint ([i] ++ w)

/-- Integrability of $T_h^p$ under a heterogeneous Galton–Watson product measure
(`lem:population-moment` (2)): if every node offspring distribution has finite $L^p$ norm
uniformly bounded by $B_p$, then $T_h^p$ is integrable for all $h \in \mathbb{N}$. -/
theorem integrable_ulamHarrisBallSize_pow_infinitePi (μ_node : List ℕ → Measure ℕ)
    [∀ u, IsProbabilityMeasure (μ_node u)] {p : ℝ} (hp : 1 ≤ p) {B_p : ℝ} (hB : 0 ≤ B_p)
    (hint : ∀ u, Integrable (fun k : ℕ ↦ (k : ℝ) ^ p) (μ_node u))
    (hbound : ∀ u, (∫ k : ℕ, (k : ℝ) ^ p ∂(μ_node u)) ^ (1 / p) ≤ B_p) (h : ℕ) :
    Integrable (fun ω : List ℕ → ℕ ↦ (ulamHarrisBallSize ω h : ℝ) ^ p)
      (Measure.infinitePi μ_node) := by
  refine ⟨((measurable_ulamHarrisBallSize_real h).pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)]
  exact (lintegral_le_of_rpow_inv_le (pow_nonneg (by linarith) h) hp
    (lintegral_ulamHarrisBallSize_pow_infinitePi_le μ_node hp hB
      (fun u ↦ lintegral_ofReal_pow_rpow_inv_le hp (fun k ↦ Nat.cast_nonneg k) (hint u)
        (hbound u)) h)).trans_lt ENNReal.ofReal_lt_top

/-- Heterogeneous population $L^p$-moment bound (`lem:population-moment` (2)): if every node
offspring distribution $\mu_u$ has finite $L^p$ norm uniformly bounded by $\|U_u\|_p \le B_p$,
then $\|T_h\|_p \le (1 + B_p)^h$ for every $h \in \mathbb{N}$. -/
theorem heterogeneous_population_lp_le (μ_node : List ℕ → Measure ℕ)
    [∀ u, IsProbabilityMeasure (μ_node u)] {p : ℝ} (hp : 1 ≤ p) {B_p : ℝ} (hB : 0 ≤ B_p)
    (hint : ∀ u, Integrable (fun k : ℕ ↦ (k : ℝ) ^ p) (μ_node u))
    (hbound : ∀ u, (∫ k : ℕ, (k : ℝ) ^ p ∂(μ_node u)) ^ (1 / p) ≤ B_p) (h : ℕ) :
    (∫ ω : List ℕ → ℕ, (ulamHarrisBallSize ω h : ℝ) ^ p ∂(Measure.infinitePi μ_node)) ^
      (1 / p) ≤ (1 + B_p) ^ h :=
  integral_rpow_inv_le_of_lintegral_le hp (fun _ ↦ by positivity)
    (integrable_ulamHarrisBallSize_pow_infinitePi μ_node hp hB hint hbound h)
    (pow_nonneg (by linarith) h)
    (lintegral_ulamHarrisBallSize_pow_infinitePi_le μ_node hp hB
      (fun u ↦ lintegral_ofReal_pow_rpow_inv_le hp (fun k ↦ Nat.cast_nonneg k) (hint u)
        (hbound u)) h)

/-- Homogeneous Galton–Watson population $L^p$-moment bound (`lem:population-moment` (2)): if
$U \in L^p(\mu)$, then $\|T_h\|_p \le (1 + \|U\|_p)^h$ under `gwTreeMeasure μ` for every
$p \ge 1$ and $h \in \mathbb{N}$. -/
theorem population_lp_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 1 ≤ p) (hint : Integrable (fun k : ℕ ↦ (k : ℝ) ^ p) μ) (h : ℕ) :
    (∫ ω : List ℕ → ℕ, (ulamHarrisBallSize ω h : ℝ) ^ p ∂(gwTreeMeasure μ)) ^
      (1 / p) ≤ (1 + (∫ k : ℕ, (k : ℝ) ^ p ∂μ) ^ (1 / p)) ^ h :=
  gwTreeMeasure_def μ ▸ heterogeneous_population_lp_le (fun _ : List ℕ ↦ μ) hp
    (Real.rpow_nonneg (integral_nonneg fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) p) _)
    (fun _ ↦ hint) (fun _ ↦ le_rfl) h

/-- Homogeneous Galton–Watson integrability corollary (`lem:population-moment` (2)): if
$U \in L^p(\mu)$, then $T_h \in L^p(\mathrm{gwTreeMeasure}\;\mu)$ for every $h \in \mathbb{N}$. -/
theorem integrable_ulamHarrisBallSize_pow_gwTreeMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 1 ≤ p)
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ) ^ p) μ) (h : ℕ) :
    Integrable (fun ω : List ℕ → ℕ ↦ (ulamHarrisBallSize ω h : ℝ) ^ p) (gwTreeMeasure μ) :=
  gwTreeMeasure_def μ ▸ integrable_ulamHarrisBallSize_pow_infinitePi (fun _ : List ℕ ↦ μ) hp
    (Real.rpow_nonneg (integral_nonneg fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) p) _)
    (fun _ ↦ hint) (fun _ ↦ le_rfl) h

end PopulationMoment

end Papers.arxiv_2610_25391

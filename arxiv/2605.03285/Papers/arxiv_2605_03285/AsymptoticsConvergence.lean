module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Ito, Shonosuke Sugasawa, "Causal
   Small Area Estimation with Survey-only Covariates", arXiv:2605.03285,
   https://arxiv.org/abs/2605.03285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03285.AsymptoticsDefs
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

import Mathlib.Probability.StrongLaw

/-!
# Convergence-in-Measure, Survey-$L^2$, and Empirical Sample-Mean Helpers

Develops reusable convergence-in-measure algebra, survey-conditioned $L^2$ norm and Markov tail
bounds, SLLN sample-mean and second-moment convergence lemmas, and Slutsky/perturbation lemmas used
to establish Theorem 3 (`thm:an`) and variance consistency (`eqn:vht`) in
`Papers/arxiv_2605_03285/`.

## Source correspondence

Supports the asymptotic normality and variance consistency proofs in Section 3.4 and Appendix S4 of
`main.tex` (`arXiv:2605.03285`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2605_03285

public section

section ConvergenceHelpers
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma tendstoInMeasure_zero {P : Measure Ω} {l : Filter ℕ} :
    TendstoInMeasure P (fun _ _ ↦ (0 : ℝ)) l 0 := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε
  refine tendsto_const_nhds.congr fun _ ↦ ?_
  rw [← measure_empty (μ := P)]; congr 1; ext ω; simp [hε.not_ge]

/-- If `|f n ω| ≤ g n ω` a.e. and `g → 0` in probability, then `f → 0` in probability. -/
theorem tendstoInMeasure_of_abs_le_ae {P : Measure Ω} {l : Filter ℕ}
    {f g : ℕ → Ω → ℝ} (hfg : ∀ n, ∀ᵐ ω ∂P, |f n ω| ≤ g n ω)
    (hg : TendstoInMeasure P g l 0) : TendstoInMeasure P f l 0 := by
  rw [tendstoInMeasure_iff_dist] at hg ⊢; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hg ε hε)
    (fun _ ↦ zero_le) fun n ↦ measure_mono_ae ?_
  filter_upwards [hfg n] with ω hω hεf
  simp only [Real.dist_eq, Pi.zero_apply, sub_zero] at hεf ⊢
  exact (hεf.trans hω).trans (le_abs_self _)

/-- Convergence in probability is preserved when two sequences disagree only on events of
vanishing probability. -/
theorem tendstoInMeasure_of_tendstoInMeasure_ne_tendsto_zero {P : Measure Ω}
    {f g : ℕ → Ω → ℝ} {l : Ω → ℝ}
    (hf : TendstoInMeasure P f atTop l)
    (hne : Tendsto (fun n ↦ P {ω | f n ω ≠ g n ω}) atTop (𝓝 0)) :
    TendstoInMeasure P g atTop l := by
  rw [tendstoInMeasure_iff_dist] at hf ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hne.add (hf ε hε))
    (fun _ ↦ zero_le) fun n ↦ ?_
  calc P {ω | ε ≤ dist (g n ω) (l ω)}
      ≤ P ({ω | f n ω ≠ g n ω} ∪ {ω | ε ≤ dist (f n ω) (l ω)}) := measure_mono fun ω hω ↦ by
          by_cases heq : f n ω = g n ω
          · refine Or.inr ?_; simpa only [Set.mem_ofPred_eq, heq] using hω
          · exact Or.inl heq
    _ ≤ P {ω | f n ω ≠ g n ω} + P {ω | ε ≤ dist (f n ω) (l ω)} := measure_union_le _ _

/-- Quarter-rate convergence in probability implies the event `¬ (g n ω ≤ 1)` has vanishing
probability. -/
theorem tendsto_measure_not_le_one_of_quarter_rate {P : Measure Ω} {g : ℕ → Ω → ℝ}
    (hqr : TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) ^ ((1 : ℝ) / 4) * g n ω) atTop 0) :
    Tendsto (fun n ↦ P {ω | ¬ g n ω ≤ 1}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendstoInMeasure_iff_dist.mp hqr) 1 one_pos)
    (Eventually.of_forall fun _ ↦ zero_le) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  refine measure_mono fun ω hω ↦ ?_
  have hlt : 1 < g n ω := lt_of_not_ge hω
  have hrpow : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by norm_num)
  have hprod : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * g n ω := by nlinarith [hrpow, hlt]
  simp only [Set.mem_ofPred_eq, Real.dist_eq, Pi.zero_apply, sub_zero,
    abs_of_nonneg (zero_le_one.trans hprod)]
  exact hprod

/-- Sum of two sequences converging in probability to constants converges to the sum. -/
theorem tendstoInMeasure_add_const {P : Measure Ω}
    {l : Filter ℕ} {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInMeasure P f l (fun _ ↦ a)) (hg : TendstoInMeasure P g l (fun _ ↦ b)) :
    TendstoInMeasure P (fun n ω ↦ f n ω + g n ω) l (fun _ ↦ a + b) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε)))
    (fun _ ↦ zero_le) fun n ↦ (measure_mono (t := {ω | ε / 2 ≤ dist (f n ω) a} ∪
      {ω | ε / 2 ≤ dist (g n ω) b}) fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Real.dist_eq, Set.mem_union] at hω ⊢; by_contra! hlt
  have htri := abs_add_le (f n ω - a) (g n ω - b)
  rw [show f n ω + g n ω - (a + b) = (f n ω - a) + (g n ω - b) by ring] at hω; linarith

/-- Difference of two sequences converging in probability to constants converges to the
difference. -/
theorem tendstoInMeasure_sub_const {P : Measure Ω}
    {l : Filter ℕ} {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInMeasure P f l (fun _ ↦ a)) (hg : TendstoInMeasure P g l (fun _ ↦ b)) :
    TendstoInMeasure P (fun n ω ↦ f n ω - g n ω) l (fun _ ↦ a - b) := by
  have hg' : TendstoInMeasure P (fun n ω ↦ -g n ω) l (fun _ ↦ -b) := by
    rw [tendstoInMeasure_iff_dist] at hg ⊢; intro ε hε
    refine (hg ε hε).congr fun n ↦ ?_; congr 1; ext ω; simp [Real.dist_eq, abs_sub_comm]
  simpa [sub_eq_add_neg] using tendstoInMeasure_add_const hf hg'

/-- Sum of two sequences converging in probability to `0` converges to `0`. -/
theorem tendstoInMeasure_add_zero {P : Measure Ω}
    {l : Filter ℕ} {f g : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f l 0) (hg : TendstoInMeasure P g l 0) :
    TendstoInMeasure P (fun n ω ↦ f n ω + g n ω) l 0 := by
  convert tendstoInMeasure_add_const (a := (0 : ℝ)) (b := (0 : ℝ)) hf hg using 1; ext; simp

/-- Difference of two sequences converging in probability to `0` converges to `0`. -/
theorem tendstoInMeasure_sub_zero {P : Measure Ω}
    {l : Filter ℕ} {f g : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f l 0) (hg : TendstoInMeasure P g l 0) :
    TendstoInMeasure P (fun n ω ↦ f n ω - g n ω) l 0 := by
  convert tendstoInMeasure_sub_const (a := (0 : ℝ)) (b := (0 : ℝ)) hf hg using 1; ext; simp

/-- Scalar multiple of a sequence converging in probability to a constant. -/
theorem tendstoInMeasure_const_mul {P : Measure Ω}
    {l : Filter ℕ} {f : ℕ → Ω → ℝ} {a : ℝ} (c : ℝ)
    (hf : TendstoInMeasure P f l (fun _ ↦ a)) :
    TendstoInMeasure P (fun n ω ↦ c * f n ω) l (fun _ ↦ c * a) := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (fun n ω ↦ (0 : ℝ) * f n ω) = fun _ _ ↦ 0 := by ext; simp
    rw [h0]
    convert tendstoInMeasure_zero (P := P) (l := l) using 1; ext; simp
  · rw [tendstoInMeasure_iff_dist] at hf ⊢; intro ε hε
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine (hf (ε / |c|) (div_pos hε hc_pos)).congr fun n ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, Real.dist_eq, div_le_iff₀ hc_pos]
    rw [← mul_sub, abs_mul, mul_comm]

/-- Product of two sequences converging in probability to constants converges to the product. -/
theorem tendstoInMeasure_mul_const_lim {P : Measure Ω}
    {l : Filter ℕ} {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInMeasure P f l (fun _ ↦ a)) (hg : TendstoInMeasure P g l (fun _ ↦ b)) :
    TendstoInMeasure P (fun n ω ↦ f n ω * g n ω) l (fun _ ↦ a * b) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢; intro ε hε
  let δ1 := min 1 (ε / (3 * (|b| + 1))); let δ2 := min (ε / 3) (ε / (3 * (|a| + 1)))
  have hδ1 : 0 < δ1 := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ2 : 0 < δ2 := lt_min (by positivity) (div_pos hε (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hf δ1 hδ1).add (hg δ2 hδ2))
    (fun _ ↦ zero_le) fun n ↦ (measure_mono (t := {ω | δ1 ≤ dist (f n ω) a} ∪
      {ω | δ2 ≤ dist (g n ω) b}) fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Real.dist_eq, Set.mem_union] at hω ⊢; by_contra! hlt
  have ht1 : |(f n ω - a) * (g n ω - b)| < ε / 3 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (hlt.1.trans_le (min_le_left _ _)).le
      (abs_nonneg _)).trans_lt (by simpa using hlt.2.trans_le (min_le_left _ _))
  have ht2 : |a * (g n ω - b)| < ε / 3 := by
    rw [abs_mul]
    calc |a| * |g n ω - b|
        ≤ (|a| + 1) * |g n ω - b| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (|a| + 1) * (ε / (3 * (|a| + 1))) :=
          mul_lt_mul_of_pos_left (hlt.2.trans_le (min_le_right _ _)) (by positivity)
      _ = ε / 3 := by field_simp
  have ht3 : |(f n ω - a) * b| < ε / 3 := by
    rw [abs_mul]
    calc |f n ω - a| * |b|
        ≤ (|f n ω - a|) * (|b| + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (ε / (3 * (|b| + 1))) * (|b| + 1) :=
          mul_lt_mul_of_pos_right (hlt.1.trans_le (min_le_right _ _)) (by positivity)
      _ = ε / 3 := by field_simp
  have htri : |f n ω * g n ω - a * b| < ε := by
    calc |f n ω * g n ω - a * b|
        = |((f n ω - a) * (g n ω - b) + a * (g n ω - b)) + (f n ω - a) * b| := by
            congr 1; ring
      _ ≤ |(f n ω - a) * (g n ω - b) + a * (g n ω - b)| + |(f n ω - a) * b| := abs_add_le _ _
      _ ≤ |(f n ω - a) * (g n ω - b)| + |a * (g n ω - b)| + |(f n ω - a) * b| :=
            add_le_add_left (abs_add_le _ _) _
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add ht1 ht2) ht3
      _ = ε := by ring
  linarith

/-- Reciprocal of a sequence converging in probability to a nonzero constant `c` converges to
`c⁻¹`. -/
theorem tendstoInMeasure_inv_const_lim {P : Measure Ω}
    {l : Filter ℕ} {s : ℕ → Ω → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hs : TendstoInMeasure P s l (fun _ ↦ c)) :
    TendstoInMeasure P (fun n ω ↦ (s n ω)⁻¹) l (fun _ ↦ c⁻¹) := by
  rw [tendstoInMeasure_iff_dist] at hs ⊢; intro ε hε
  let δ : ℝ := min (|c| / 2) (ε * c ^ 2 / 2)
  have hδ : 0 < δ := lt_min (half_pos (abs_pos.mpr hc)) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hs δ hδ)
    (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢; by_contra! hlt
  have hs_ge : |c| / 2 ≤ |s n ω| := by
    have htri := abs_sub_abs_le_abs_sub c (s n ω); rw [abs_sub_comm] at htri
    linarith [hlt.trans_le (min_le_left _ _)]
  have hs_ne : s n ω ≠ 0 := abs_pos.mp (lt_of_lt_of_le (half_pos (abs_pos.mpr hc)) hs_ge)
  have hinv : |(s n ω)⁻¹ - c⁻¹| < ε := by
    rw [inv_sub_inv hs_ne hc, abs_div, abs_mul, abs_sub_comm]
    have hden : c ^ 2 / 2 ≤ |s n ω| * |c| := by
      calc c ^ 2 / 2 = (|c| / 2) * |c| := by rw [← sq_abs]; ring
        _ ≤ |s n ω| * |c| := mul_le_mul_of_nonneg_right hs_ge (abs_nonneg _)
    calc |s n ω - c| / (|s n ω| * |c|) ≤ |s n ω - c| / (c ^ 2 / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
      _ < (ε * c ^ 2 / 2) / (c ^ 2 / 2) :=
          div_lt_div_of_pos_right (hlt.trans_le (min_le_right _ _)) (by positivity)
      _ = ε := by field_simp
  linarith

/-- Finite sum of sequences converging in probability to `0` converges to `0`. -/
theorem tendstoInMeasure_sum_fin {ι : Type*} (s : Finset ι) {P : Measure Ω}
    {l : Filter ℕ} {f : ι → ℕ → Ω → ℝ}
    (hf : ∀ i ∈ s, TendstoInMeasure P (f i) l 0) :
    TendstoInMeasure P (fun n ω ↦ ∑ i ∈ s, f i n ω) l 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendstoInMeasure_zero
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact tendstoInMeasure_add_zero (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_integral_min_one_div_of_tendstoInMeasure {P : Measure Ω}
    [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ}
    (hV_meas : ∀ n, AEMeasurable (V n) P) (hV_nonneg : ∀ n, ∀ᵐ ω ∂P, 0 ≤ V n ω)
    (hV : TendstoInMeasure P V atTop 0) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n ↦ ∫ ω, min (1 : ℝ) (V n ω / c) ∂P) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  let δ : ℝ := min (η / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hη) zero_lt_one
  have htail : Tendsto (fun n ↦ P.real {ω | δ * c ≤ V n ω}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendstoInMeasure_iff_measureReal_dist.mp hV) (δ * c) (mul_pos hδ hc))
      (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, Pi.zero_apply, sub_zero]
    exact hω.trans (le_abs_self _)
  filter_upwards [htail.eventually (gt_mem_nhds (half_pos hη))] with n hn
  have h_int : Integrable (fun ω ↦ min (1 : ℝ) (V n ω / c)) P := by
    refine Integrable.of_bound
      ((aemeasurable_const.min ((hV_meas n).div_const c)).aestronglyMeasurable) 1 ?_
    filter_upwards [hV_nonneg n] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (div_nonneg hω hc.le))]
    exact min_le_left _ _
  have hm : NullMeasurableSet {ω | V n ω < δ * c} P :=
    nullMeasurableSet_lt (hV_meas n) aemeasurable_const
  have hcompl : {ω | δ * c ≤ V n ω} = {ω | V n ω < δ * c}ᶜ := by ext ω; simp [not_lt]
  have hle1 : ∫ ω in {ω | V n ω < δ * c}, min (1 : ℝ) (V n ω / c) ∂P ≤ η / 2 := by
    calc ∫ ω in {ω | V n ω < δ * c}, min (1 : ℝ) (V n ω / c) ∂P
        ≤ ∫ _ in {ω | V n ω < δ * c}, δ ∂P :=
          setIntegral_mono_on₀ h_int.integrableOn integrableOn_const hm fun ω hω ↦
            (min_le_right _ _).trans ((div_le_iff₀ hc).mpr (le_of_lt hω))
      _ = δ * P.real {ω | V n ω < δ * c} := by simp [integral_const, smul_eq_mul, mul_comm]
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left measureReal_le_one hδ.le
      _ ≤ η / 2 := (mul_one δ).trans_le (min_le_left _ _)
  have hle2 :
      ∫ ω in {ω | δ * c ≤ V n ω}, min (1 : ℝ) (V n ω / c) ∂P ≤ P.real {ω | δ * c ≤ V n ω} := by
    calc ∫ ω in {ω | δ * c ≤ V n ω}, min (1 : ℝ) (V n ω / c) ∂P
        ≤ ∫ _ in {ω | δ * c ≤ V n ω}, (1 : ℝ) ∂P :=
          setIntegral_mono h_int.integrableOn integrableOn_const fun _ ↦ min_le_left _ _
      _ = P.real {ω | δ * c ≤ V n ω} := by simp [integral_const]
  have hnonneg : 0 ≤ ∫ ω, min (1 : ℝ) (V n ω / c) ∂P :=
    integral_nonneg_of_ae ((hV_nonneg n).mono fun _ hω ↦ le_min zero_le_one (div_nonneg hω hc.le))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, ← integral_add_compl₀ hm h_int, ← hcompl]
  linarith

/-- Hilbert-space `L²` norm of `hf.toLp f` equals `(∫ f^2)^(1/2)`. -/
theorem memLp_toLp_norm_eq_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have hinner : ⟪hf.toLp f, hf.toLp f⟫_ℝ = ∫ x, f x ^ 2 ∂μ := by
    simp only [L2.inner_def, RCLike.inner_apply, conj_trivial]
    refine integral_congr_ae ?_; filter_upwards [hf.coeFn_toLp] with x hx; simp [hx, sq]
  rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)), ← real_inner_self_eq_norm_sq, hinner]

/-- Cauchy–Schwarz bound `(∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, f i ^ 2`. -/
theorem abs_sum_finset_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s f (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h; linarith

private lemma sample_mean_sq_perturbation_le {n : ℕ} (hn : n ≠ 0) (x d : Fin n → ℝ) :
    |(n : ℝ)⁻¹ * ∑ i : Fin n, (x i + d i) ^ 2 - (n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2| ≤
      2 * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2) *
          Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, d i ^ 2) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, d i ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hx_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hd_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, d i ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hdiff : (n : ℝ)⁻¹ * ∑ i : Fin n, (x i + d i) ^ 2 - (n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2 =
      2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i * d i) + (n : ℝ)⁻¹ * ∑ i : Fin n, d i ^ 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hpt : ∀ i : Fin n, (x i + d i) ^ 2 - x i ^ 2 = 2 * (x i * d i) + d i ^ 2 := fun i ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hcs : |(n : ℝ)⁻¹ * ∑ i : Fin n, x i * d i| ≤
      Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2) *
        Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, d i ^ 2) := by
    have hsq : ((n : ℝ)⁻¹ * ∑ i : Fin n, x i * d i) ^ 2 ≤
        ((n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, d i ^ 2) := by
      have hfin := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) x d
      calc ((n : ℝ)⁻¹ * ∑ i : Fin n, x i * d i) ^ 2
          = (n : ℝ)⁻¹ ^ 2 * (∑ i : Fin n, x i * d i) ^ 2 := by ring
        _ ≤ (n : ℝ)⁻¹ ^ 2 * ((∑ i : Fin n, x i ^ 2) * (∑ i : Fin n, d i ^ 2)) :=
            mul_le_mul_of_nonneg_left hfin (sq_nonneg _)
        _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, d i ^ 2) := by ring
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hx_nn]; exact Real.sqrt_le_sqrt hsq
  calc |(n : ℝ)⁻¹ * ∑ i : Fin n, (x i + d i) ^ 2 - (n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2|
      = |2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i * d i) + (n : ℝ)⁻¹ * ∑ i : Fin n, d i ^ 2| := by
          rw [hdiff]
    _ ≤ |2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i * d i)| + |(n : ℝ)⁻¹ * ∑ i : Fin n, d i ^ 2| :=
          abs_add_le _ _
    _ = 2 * |(n : ℝ)⁻¹ * ∑ i : Fin n, x i * d i| + (n : ℝ)⁻¹ * ∑ i : Fin n, d i ^ 2 := by
          rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg hd_nn]
    _ ≤ 2 * (Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2) *
            Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, d i ^ 2)) +
          (n : ℝ)⁻¹ * ∑ i : Fin n, d i ^ 2 := by linarith
    _ = _ := by ring

/-- Measurability of `x ↦ πS x j` extracted from `IsSamplingProb`. -/
theorem isSamplingProb_meas {𝒳 𝒜 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    {P : Measure Ω} {X : Ω → 𝒳} {A : Ω → 𝒜} {S : Ω → Bool} {πS : 𝒳 → 𝒜 → ℝ}
    (hπS : IsSamplingProb P X A S πS) (j : 𝒜) : Measurable (fun x ↦ πS x j) :=
  (isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)

/-- Measurability of `Function.uncurry (πA₀ j)` extracted from `IsSampleAreaProb`. -/
theorem isSampleAreaProb_meas {𝒳 𝒵 𝒜 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {P : Measure Ω} {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {S : Ω → Bool}
    {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} (hπA₀ : IsSampleAreaProb P X Z A S πA₀) (j : 𝒜) :
    Measurable (Function.uncurry (πA₀ j)) := (isSampleAreaProb_iff.mp hπA₀).1 j

/-- Measurability of `Function.uncurry e₀` extracted from `IsSamplePropensity`. -/
theorem isSamplePropensity_meas {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {P : Measure Ω} {X : Ω → 𝒳} {Z : Ω → 𝒵} {T S : Ω → Bool} {e₀ : 𝒳 → 𝒵 → ℝ}
    (he₀ : IsSamplePropensity P X Z T S e₀) : Measurable (Function.uncurry e₀) :=
  (isSamplePropensity_iff.mp he₀).1

/-- Measurability of `Function.uncurry (m₀ t)` extracted from `IsOutcomeRegression`. -/
theorem isOutcomeRegression_meas {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {P : Measure Ω} {X : Ω → 𝒳} {Z : Ω → 𝒵} {T S : Ω → Bool} {Y' : Ω → ℝ}
    {m₀ : Bool → 𝒳 → 𝒵 → ℝ} (hm₀ : IsOutcomeRegression P X Z T S Y' m₀) (t : Bool) :
    Measurable (Function.uncurry (m₀ t)) := (isOutcomeRegression_iff.mp hm₀).1 t

/-- Converts an a.e. predicate under `sampledMeasure P S` to a `P`-a.e. implication on
`S = true`. -/
theorem ae_imp_of_ae_sampledMeasure {P : Measure Ω} [IsFiniteMeasure P]
    {S : Ω → Bool} (hS : Measurable S) {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂(sampledMeasure P S), Q ω) :
    ∀ᵐ ω ∂P, S ω = true → Q ω := by
  rw [sampledMeasure_def, ProbabilityTheory.cond, ae_iff, smul_apply, smul_eq_mul,
    mul_eq_zero] at hQ
  exact (ae_restrict_iff' (hS (measurableSet_singleton true))).mp
    (ae_iff.mpr (hQ.resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))))

/-- Markov's inequality for second moments: `E[V_n^2] → 0` implies `V_n → 0` in probability. -/
theorem tendstoInMeasure_of_tendsto_integral_sq {P : Measure Ω} [IsFiniteMeasure P]
    {V : ℕ → Ω → ℝ}
    (hV_meas : ∀ n, Measurable (V n)) (hV_int2 : ∀ n, Integrable (fun ω ↦ V n ω ^ 2) P)
    (hV_lim : Tendsto (fun n ↦ ∫ ω, V n ω ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P V atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_div] using hV_lim.div_const (ε ^ 2))
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  rw [le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
  calc ε ^ 2 * P.real {ω | ε ≤ dist (V n ω) 0}
      = ∫ _ in {ω | ε ≤ dist (V n ω) 0}, ε ^ 2 ∂P := by simp [integral_const, mul_comm]
    _ ≤ ∫ ω in {ω | ε ≤ dist (V n ω) 0}, V n ω ^ 2 ∂P :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P _))
            (hV_int2 n).integrableOn ((hV_meas n).dist measurable_const measurableSet_Ici)
            fun ω hω ↦ by
              simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω
              nlinarith [abs_nonneg (V n ω), sq_abs (V n ω)]
    _ ≤ ∫ ω, V n ω ^ 2 ∂P :=
          setIntegral_le_integral (hV_int2 n) (Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- Markov's inequality for nonnegative variables: `E[V_n] → 0` implies `V_n → 0` in
probability. -/
theorem tendstoInMeasure_of_tendsto_integral_nonneg {P : Measure Ω} [IsFiniteMeasure P]
    {V : ℕ → Ω → ℝ}
    (hV_meas : ∀ n, Measurable (V n)) (hV_nonneg : ∀ n ω, 0 ≤ V n ω)
    (hV_int : ∀ n, Integrable (V n) P) (hV_lim : Tendsto (fun n ↦ ∫ ω, V n ω ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P V atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_div] using hV_lim.div_const ε) (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  rw [le_div_iff₀ hε, mul_comm]
  calc ε * P.real {ω | ε ≤ dist (V n ω) 0}
      = ∫ _ in {ω | ε ≤ dist (V n ω) 0}, ε ∂P := by simp [integral_const, mul_comm]
    _ ≤ ∫ ω in {ω | ε ≤ dist (V n ω) 0}, V n ω ∂P :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P _))
            (hV_int n).integrableOn ((hV_meas n).dist measurable_const measurableSet_Ici)
            fun ω hω ↦ by
              simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hV_nonneg n ω)]
                at hω; exact hω
    _ ≤ ∫ ω, V n ω ∂P := setIntegral_le_integral (hV_int n) (Eventually.of_forall (hV_nonneg n))

/-- Product of `o_p(1)` and an `L²`-bounded sequence is `o_p(1)`. -/
theorem tendstoInMeasure_mul_zero_of_bdd_integral_sq {P : Measure Ω} [IsFiniteMeasure P]
    {A_seq B_seq : ℕ → Ω → ℝ}
    (hA_tm : TendstoInMeasure P A_seq atTop 0) (hB_meas : ∀ n, Measurable (B_seq n))
    (hB_int2 : ∀ n, Integrable (fun ω ↦ B_seq n ω ^ 2) P)
    {C : ℝ} (hC : 0 ≤ C) (hB_bdd : ∀ n, ∫ ω, B_seq n ω ^ 2 ∂P ≤ C) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ A_seq n ω * B_seq n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hA_tm ⊢; intro ε hε
  rw [Metric.tendsto_nhds]; intro η hη
  let δ := ε * Real.sqrt (η / (2 * (C + 1)))
  have hδ : 0 < δ := mul_pos hε (Real.sqrt_pos.mpr (by positivity))
  have hB_tail : ∀ n, P.real {ω | ε / δ ≤ dist (B_seq n ω) 0} < η / 2 := fun n ↦ by
    have hmarkov : (ε / δ) ^ 2 * P.real {ω | ε / δ ≤ dist (B_seq n ω) 0} ≤ C := by
      calc (ε / δ) ^ 2 * P.real {ω | ε / δ ≤ dist (B_seq n ω) 0}
          = ∫ _ in {ω | ε / δ ≤ dist (B_seq n ω) 0}, (ε / δ) ^ 2 ∂P := by
              simp [integral_const, mul_comm]
        _ ≤ ∫ ω in {ω | ε / δ ≤ dist (B_seq n ω) 0}, B_seq n ω ^ 2 ∂P :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P _))
                (hB_int2 n).integrableOn ((hB_meas n).dist measurable_const measurableSet_Ici)
                fun ω hω ↦ by
                  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω
                  nlinarith [abs_nonneg (B_seq n ω), sq_abs (B_seq n ω), div_pos hε hδ]
        _ ≤ ∫ ω, B_seq n ω ^ 2 ∂P :=
              setIntegral_le_integral (hB_int2 n) (Eventually.of_forall fun _ ↦ sq_nonneg _)
        _ ≤ C := hB_bdd n
    have hsq_eq : (δ / ε) ^ 2 * C = η / 2 * (C / (C + 1)) := by
      dsimp [δ]; rw [mul_div_cancel_left₀ _ hε.ne', Real.sq_sqrt (by positivity)]; field_simp
    have hlt1 : C / (C + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    calc P.real {ω | ε / δ ≤ dist (B_seq n ω) 0}
        ≤ (δ / ε) ^ 2 * C := by
            have := mul_le_mul_of_nonneg_left hmarkov (sq_nonneg (δ / ε))
            have hinv : (δ / ε) ^ 2 * ((ε / δ) ^ 2 * P.real {ω | ε / δ ≤ dist (B_seq n ω) 0}) =
                P.real {ω | ε / δ ≤ dist (B_seq n ω) 0} := by field_simp [hε.ne', hδ.ne']
            linarith
      _ = η / 2 * (C / (C + 1)) := hsq_eq
      _ < η / 2 * 1 := mul_lt_mul_of_pos_left hlt1 (half_pos hη)
      _ = η / 2 := mul_one _
  filter_upwards [(Metric.tendsto_nhds.mp (hA_tm δ hδ)) (η / 2) (half_pos hη)] with n hnA
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hnA ⊢
  have hsub : {ω | ε ≤ dist (A_seq n ω * B_seq n ω) 0} ⊆
      {ω | δ ≤ dist (A_seq n ω) 0} ∪ {ω | ε / δ ≤ dist (B_seq n ω) 0} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, Set.mem_union] at hω ⊢
    by_contra! hlt
    have hmul : |A_seq n ω * B_seq n ω| < δ * (ε / δ) := by
      rw [abs_mul]; exact mul_lt_mul'' hlt.1 hlt.2 (abs_nonneg _) (abs_nonneg _)
    rw [mul_div_cancel₀ _ hδ.ne'] at hmul; linarith
  calc P.real {ω | ε ≤ dist (A_seq n ω * B_seq n ω) 0}
      ≤ P.real ({ω | δ ≤ dist (A_seq n ω) 0} ∪ {ω | ε / δ ≤ dist (B_seq n ω) 0}) :=
          measureReal_mono hsub
    _ ≤ P.real {ω | δ ≤ dist (A_seq n ω) 0} + P.real {ω | ε / δ ≤ dist (B_seq n ω) 0} :=
          measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add hnA (hB_tail n)
    _ = η := add_halves η

/-- Uniformly bounded survey-$L^2$ norms converging to `0` in probability have `E[‖·‖^2] → 0`. -/
theorem tendsto_integral_l2SurveyNorm_sq_zero {𝒳 𝒵 : Type*} {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → 𝒳} {Z₀ : Ω → 𝒵} {S₀ : Ω → Bool}
    {f : ℕ → Ω → 𝒳 → 𝒵 → ℝ} {f₀ : 𝒳 → 𝒵 → ℝ}
    (hf_meas : ∀ n, Measurable (fun ω ↦ l2SurveyNorm P X₀ Z₀ S₀ (f n ω) f₀))
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ n ω, l2SurveyNorm P X₀ Z₀ S₀ (f n ω) f₀ ≤ B)
    (htendsto : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ l2SurveyNorm P X₀ Z₀ S₀ (f n ω) f₀) atTop 0) :
    Tendsto (fun n ↦ ∫ ω, l2SurveyNorm P X₀ Z₀ S₀ (f n ω) f₀ ^ 2 ∂P) atTop (𝓝 0) := by
  let c := B ^ 2 + 1; have hc : 0 < c := by positivity
  have hB_tm : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ B * l2SurveyNorm P X₀ Z₀ S₀ (f n ω) f₀) atTop (fun _ ↦ B * 0) :=
    tendstoInMeasure_const_mul B htendsto
  rw [show (fun _ : Ω ↦ B * (0 : ℝ)) = 0 by ext; simp] at hB_tm
  have hV_tm : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ l2SurveyNorm P X₀ Z₀ S₀ (f n ω) f₀ ^ 2) atTop 0 :=
    tendstoInMeasure_of_abs_le_ae (fun n ↦ Eventually.of_forall fun ω ↦ by
      have h0 : 0 ≤ l2SurveyNorm P X₀ Z₀ S₀ (f n ω) f₀ := Real.sqrt_nonneg _
      rw [abs_of_nonneg (sq_nonneg _), sq]; exact mul_le_mul_of_nonneg_right (hbdd n ω) h0) hB_tm
  have hmin := tendsto_integral_min_one_div_of_tendstoInMeasure
    (fun n ↦ ((hf_meas n).pow_const 2).aemeasurable)
    (fun _ ↦ Eventually.of_forall fun _ ↦ sq_nonneg _) hV_tm hc
  have hcongr : ∀ n, ∫ ω, min (1 : ℝ) (l2SurveyNorm P X₀ Z₀ S₀ (f n ω) f₀ ^ 2 / c) ∂P =
      (∫ ω, l2SurveyNorm P X₀ Z₀ S₀ (f n ω) f₀ ^ 2 ∂P) / c := fun n ↦ by
    rw [← integral_div]; congr 1; ext ω
    have h0 : 0 ≤ l2SurveyNorm P X₀ Z₀ S₀ (f n ω) f₀ := Real.sqrt_nonneg _
    exact min_eq_right ((div_le_one hc).mpr (by nlinarith [hbdd n ω]))
  have hlim := hmin.mul_const c
  simp only [hcongr, div_mul_cancel₀ _ hc.ne', zero_mul] at hlim; exact hlim

/-- `n^(1/4)`-rate convergence in probability implies convergence to `0` in probability. -/
theorem tendstoInMeasure_l2SurveyNorm_of_quarter_rate {𝒳 𝒵 : Type*} {P : Measure Ω}
    {X₀ : Ω → 𝒳} {Z₀ : Ω → 𝒵} {S₀ : Ω → Bool}
    {f : ℕ → Ω → 𝒳 → 𝒵 → ℝ} {f₀ : 𝒳 → 𝒵 → ℝ}
    (hq : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ ((1 : ℝ) / 4) * l2SurveyNorm P X₀ Z₀ S₀ (f n ω) f₀)
      atTop 0) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ l2SurveyNorm P X₀ Z₀ S₀ (f n ω) f₀) atTop 0 := by
  rw [tendstoInMeasure_iff_dist] at hq ⊢; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hq ε hε)
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  rw [Filter.eventually_atTop]; refine ⟨1, fun n hn ↦ measure_mono fun ω hω ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Real.dist_eq, Pi.zero_apply, sub_zero] at hω ⊢
  have h0 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * l2SurveyNorm P X₀ Z₀ S₀ (f n ω) f₀ :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hnn : 0 ≤ l2SurveyNorm P X₀ Z₀ S₀ (f n ω) f₀ := Real.sqrt_nonneg _
  rw [abs_of_nonneg hnn] at hω
  rw [abs_of_nonneg h0]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by positivity)
  nlinarith

/-- Measurability of `ω ↦ l2SurveyNorm P X₀ Z₀ S₀ (f n ω) f₀` from product measurability. -/
theorem l2SurveyNorm_measurable_of_prod {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {P : Measure Ω} {X₀ : Ω → 𝒳} {Z₀ : Ω → 𝒵} {S₀ : Ω → Bool}
    {f : ℕ → Ω → 𝒳 → 𝒵 → ℝ} {f₀ : 𝒳 → 𝒵 → ℝ}
    (hX₀ : Measurable X₀) (hZ₀ : Measurable Z₀)
    (hf : ∀ n, Measurable (fun p : Ω × 𝒳 × 𝒵 ↦ f n p.1 p.2.1 p.2.2))
    (hf₀ : Measurable (Function.uncurry f₀)) :
    ∀ n, Measurable (fun ω ↦ l2SurveyNorm P X₀ Z₀ S₀ (f n ω) f₀) := fun n ↦ by
  let g : Ω × Ω → ℝ := fun p ↦ (f n p.1 (X₀ p.2) (Z₀ p.2) - f₀ (X₀ p.2) (Z₀ p.2)) ^ 2
  have hg : Measurable g :=
    (((hf n).comp (measurable_fst.prodMk
      ((hX₀.comp measurable_snd).prodMk (hZ₀.comp measurable_snd)))).sub
      (hf₀.comp ((hX₀.comp measurable_snd).prodMk (hZ₀.comp measurable_snd)))).pow_const 2
  exact hg.stronglyMeasurable.integral_prod_right'.measurable.sqrt

/-- Survey-$L^2$ norm bounded by uniform `sampledMeasure` a.e. bound. -/
theorem l2SurveyNorm_le_of_ae_bound {𝒳 𝒵 : Type*} {P : Measure Ω} [IsFiniteMeasure P]
    {X₀ : Ω → 𝒳} {Z₀ : Ω → 𝒵} {S₀ : Ω → Bool}
    {f : 𝒳 → 𝒵 → ℝ} {f₀ : 𝒳 → 𝒵 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hae : ∀ᵐ ω ∂(sampledMeasure P S₀), |f (X₀ ω) (Z₀ ω) - f₀ (X₀ ω) (Z₀ ω)| ≤ B) :
    l2SurveyNorm P X₀ Z₀ S₀ f f₀ ≤ B := by
  by_cases hS0 : P {ω | S₀ ω = true} = 0
  · simp [l2SurveyNorm_def, sampledMeasure_def, ProbabilityTheory.cond, hS0, hB]
  · have : IsProbabilityMeasure (sampledMeasure P S₀) := isProbabilityMeasure_sampledMeasure hS0
    rw [l2SurveyNorm_def, Real.sqrt_le_left hB]
    calc ∫ ω, (f (X₀ ω) (Z₀ ω) - f₀ (X₀ ω) (Z₀ ω)) ^ 2 ∂(sampledMeasure P S₀)
        ≤ ∫ _ : Ω, B ^ 2 ∂(sampledMeasure P S₀) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (integrable_const _) (hae.mono fun ω hω ↦ by
                nlinarith [abs_nonneg (f (X₀ ω) (Z₀ ω) - f₀ (X₀ ω) (Z₀ ω)),
                  sq_abs (f (X₀ ω) (Z₀ ω) - f₀ (X₀ ω) (Z₀ ω))])
      _ = B ^ 2 := by simp

/-- Integrability of squared bounded `l2SurveyNorm`. -/
theorem integrable_l2SurveyNorm_sq_of_bound {𝒳 𝒵 : Type*} {P : Measure Ω} [IsFiniteMeasure P]
    {X₀ : Ω → 𝒳} {Z₀ : Ω → 𝒵} {S₀ : Ω → Bool}
    {f : Ω → 𝒳 → 𝒵 → ℝ} {f₀ : 𝒳 → 𝒵 → ℝ} {B : ℝ}
    (hm : Measurable (fun ω ↦ l2SurveyNorm P X₀ Z₀ S₀ (f ω) f₀))
    (hb : ∀ ω, l2SurveyNorm P X₀ Z₀ S₀ (f ω) f₀ ≤ B) :
    Integrable (fun ω ↦ l2SurveyNorm P X₀ Z₀ S₀ (f ω) f₀ ^ 2) P :=
  Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (B ^ 2)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb ω) 2)

/-- `MemLp · 2 (sampledMeasure P S₀)` from a uniform `sampledMeasure` a.e. bound. -/
theorem memLp_survey_diff_of_ae_bound {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {P : Measure Ω} {X₀ : Ω → 𝒳} {Z₀ : Ω → 𝒵} {S₀ : Ω → Bool}
    {f : Ω → 𝒳 → 𝒵 → ℝ} {f₀ : 𝒳 → 𝒵 → ℝ} {B : ℝ}
    (hX₀ : Measurable X₀) (hZ₀ : Measurable Z₀)
    (hf : Measurable (fun p : Ω × 𝒳 × 𝒵 ↦ f p.1 p.2.1 p.2.2))
    (hf₀ : Measurable (Function.uncurry f₀)) (ω : Ω)
    (hae : ∀ᵐ ω' ∂(sampledMeasure P S₀), |f ω (X₀ ω') (Z₀ ω') - f₀ (X₀ ω') (Z₀ ω')| ≤ B) :
    MemLp (fun ω' ↦ f ω (X₀ ω') (Z₀ ω') - f₀ (X₀ ω') (Z₀ ω')) 2 (sampledMeasure P S₀) := by
  refine MemLp.of_bound
    (((hf.comp (measurable_const.prodMk (hX₀.prodMk hZ₀))).sub
      (hf₀.comp (hX₀.prodMk hZ₀))).aestronglyMeasurable) B (hae.mono fun ω' hω' ↦ ?_)
  rw [Real.norm_eq_abs]; exact hω'

/-- Centered i.i.d. sample mean converges to `0` in probability by SLLN. -/
theorem tendstoInMeasure_iid_sampleMean_sub_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ_int : Integrable (ξ 0) P) (hindep : iIndepFun ξ P)
    (hident : ∀ m, IdentDistrib (ξ m) (ξ 0) P P) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (ξ i.1 ω - ∫ ω', ξ 0 ω' ∂P))
      atTop 0 := by
  have hslln : TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ξ i.1 ω) atTop
      (fun _ ↦ ∫ ω', ξ 0 ω' ∂P) :=
    tendstoInMeasure_of_tendsto_ae
      (fun (n : ℕ) ↦ ((Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
        (hident i.1).aemeasurable_fst).const_mul (n : ℝ)⁻¹).aestronglyMeasurable)
      ((ProbabilityTheory.strong_law_ae_real ξ hξ_int
        (fun i j hij ↦ hindep.indepFun hij) hident).mono fun ω hω ↦
          hω.congr fun n ↦ by
            rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ξ k ω) n, div_eq_inv_mul, mul_comm])
  have hconst : TendstoInMeasure P (fun _ _ ↦ ∫ ω', ξ 0 ω' ∂P) atTop (fun _ ↦ ∫ ω', ξ 0 ω' ∂P) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (Eventually.of_forall fun _ ↦ tendsto_const_nhds)
  refine (tendstoInMeasure_sub_const hslln hconst).congr'
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ Eventually.of_forall fun ω ↦ ?_⟩)
    (Eventually.of_forall fun _ ↦ sub_self _)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  simp [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_ne]

/-- Sample second moment of i.i.d. `L²` variables converges to `E[ξ₀^2]` in probability. -/
theorem tendstoInMeasure_iid_sampleMean_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ_2 : MemLp (ξ 0) 2 P) (hindep : iIndepFun ξ P)
    (hident : ∀ m, IdentDistrib (ξ m) (ξ 0) P P) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ξ i.1 ω ^ 2) atTop
      (fun _ ↦ ∫ ω', ξ 0 ω' ^ 2 ∂P) := by
  let sqFn : ℝ → ℝ := fun x ↦ x ^ 2
  have hsq_meas : Measurable sqFn := by dsimp [sqFn]; fun_prop
  have hslln : TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, sqFn (ξ i.1 ω))
      atTop (fun _ ↦ ∫ ω', sqFn (ξ 0 ω') ∂P) :=
    tendstoInMeasure_of_tendsto_ae
      (fun (n : ℕ) ↦ ((Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
        ((hident i.1).aemeasurable_fst.pow_const 2)).const_mul (n : ℝ)⁻¹).aestronglyMeasurable)
      ((ProbabilityTheory.strong_law_ae_real (fun k ω ↦ sqFn (ξ k ω)) hξ_2.integrable_sq
        (fun i j hij ↦ (hindep.indepFun hij).comp hsq_meas hsq_meas)
        (fun m ↦ (hident m).comp hsq_meas)).mono fun ω hω ↦
          hω.congr fun n ↦ by
            dsimp only [sqFn]
            rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ξ k ω ^ 2) n, div_eq_inv_mul, mul_comm])
  refine hslln.congr' (Eventually.of_forall fun (n : ℕ) ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  simp [sqFn]

/-- Slutsky lemma: convergence in distribution is preserved under `o_p(1)` perturbations. -/
theorem tendstoInDistribution_of_tendstoInMeasure_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {U V : ℕ → Ω → ℝ} {G : Ω' → ℝ}
    (hUG : TendstoInDistribution U atTop G (fun _ ↦ P) P')
    (hV_meas : ∀ n, Measurable (V n))
    (hsub : TendstoInMeasure P (fun (n : ℕ) ω ↦ V n ω - U n ω) atTop 0) :
    TendstoInDistribution V atTop G (fun _ ↦ P) P' := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hUG (fun n ↦ (hV_meas n).aemeasurable)
    fun ε hε ↦ ?_
  refine (tendstoInMeasure_iff_measureReal_dist.mp hsub ε hε).congr fun n ↦ ?_
  congr 1; ext ω; simp [Real.dist_eq]

/-- Deterministic sequence `(√n)⁻¹` converges to `0` in probability. -/
theorem tendstoInMeasure_inv_sqrt_atTop {P : Measure Ω} [IsFiniteMeasure P] :
    TendstoInMeasure P (fun (n : ℕ) (_ : Ω) ↦ (√(n : ℝ))⁻¹) atTop 0 :=
  tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const) (Eventually.of_forall fun _ ↦
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

/-- Perturbed sample mean of squares converges to `σ2` when the perturbation mean square is
`o_p(1)`. -/
theorem tendstoInMeasure_sampleMean_sq_pert {P : Measure Ω} [IsProbabilityMeasure P]
    {u d : ℕ → ℕ → Ω → ℝ} {σ2 : ℝ}
    (hu : TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, u n i.1 ω ^ 2) atTop
      (fun _ ↦ σ2))
    (hd : TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, d n i.1 ω ^ 2) atTop 0) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (u n i.1 ω + d n i.1 ω) ^ 2)
      atTop (fun _ ↦ σ2) := by
  let U : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, u n i.1 ω ^ 2
  let D : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, d n i.1 ω ^ 2
  have hU1 : TendstoInMeasure P (fun (n : ℕ) ω ↦ 2 * (U n ω + 1)) atTop (fun _ ↦ 2 * (σ2 + 1)) :=
    tendstoInMeasure_const_mul 2 (tendstoInMeasure_add_const hu (tendstoInMeasure_of_tendsto_ae
      (fun _ ↦ aestronglyMeasurable_const)
      (Eventually.of_forall fun _ ↦ tendsto_const_nhds (x := (1 : ℝ)))))
  have hsqrtD : TendstoInMeasure P (fun (n : ℕ) ω ↦ Real.sqrt (D n ω)) atTop 0 := by
    rw [tendstoInMeasure_iff_dist] at hd ⊢; intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hd (ε ^ 2) (sq_pos_of_pos hε)) (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, Pi.zero_apply, sub_zero] at hω ⊢
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hω
    calc ε ^ 2 ≤ Real.sqrt (D n ω) ^ 2 := pow_le_pow_left₀ hε.le hω 2
      _ ≤ |D n ω| := by
          by_cases hD : 0 ≤ D n ω
          · rw [Real.sq_sqrt hD, abs_of_nonneg hD]
          · push Not at hD; rw [Real.sqrt_eq_zero_of_nonpos hD.le, sq, zero_mul]; exact abs_nonneg _
  have hrem : TendstoInMeasure P (fun (n : ℕ) ω ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, (u n i.1 ω + d n i.1 ω) ^ 2 - U n ω) atTop 0 := by
    have hprod : TendstoInMeasure P (fun (n : ℕ) ω ↦ 2 * (U n ω + 1) * Real.sqrt (D n ω))
        atTop 0 := by
      convert tendstoInMeasure_mul_const_lim (b := (0 : ℝ)) hU1 hsqrtD using 1; ext; simp
    have hsum := tendstoInMeasure_add_zero hprod hd
    refine tendstoInMeasure_of_abs_le_ae (fun (n : ℕ) ↦ Eventually.of_forall fun ω ↦ ?_) hsum
    by_cases hn : n = 0
    · subst hn; simp [U]
    · have hpert := sample_mean_sq_perturbation_le hn
        (fun i : Fin n ↦ u n i.1 ω) (fun i : Fin n ↦ d n i.1 ω)
      have hU_nn : 0 ≤ U n ω := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsqrtU : Real.sqrt (U n ω) ≤ U n ω + 1 := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
      have hD_nn : 0 ≤ D n ω := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsrD_nn : 0 ≤ Real.sqrt (D n ω) := Real.sqrt_nonneg _
      calc |((n : ℝ)⁻¹ * ∑ i : Fin n, (u n i.1 ω + d n i.1 ω) ^ 2) - U n ω|
          ≤ 2 * Real.sqrt (U n ω) * Real.sqrt (D n ω) + D n ω := hpert
        _ ≤ 2 * (U n ω + 1) * Real.sqrt (D n ω) + D n ω := by nlinarith
        _ = 2 * (U n ω + 1) * Real.sqrt (D n ω) + (n : ℝ)⁻¹ * ∑ i : Fin n, d n i.1 ω ^ 2 := rfl
  have hfin : TendstoInMeasure P (fun (n : ℕ) ω ↦
      U n ω + ((n : ℝ)⁻¹ * ∑ i : Fin n, (u n i.1 ω + d n i.1 ω) ^ 2 - U n ω))
      atTop (fun _ ↦ σ2) := by
    convert tendstoInMeasure_add_const (b := (0 : ℝ)) hu hrem using 1; ext; simp
  refine hfin.congr' (Eventually.of_forall fun (n : ℕ) ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp [U]; ring

end ConvergenceHelpers

end

end Papers.arxiv_2605_03285

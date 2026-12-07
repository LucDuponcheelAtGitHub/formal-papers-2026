module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Pedrotti, Justin Salez, "The
   local product condition implies cutoff", arXiv:2607.05345, https://arxiv.org/abs/2607.05345.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05345.HypercubeSemigroup
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds

import Papers.arxiv_2607_05345.DivergenceAndInterpolation
import TauCeti.Probability.Moments.Variance

/-!
# Hypercube Random Walk Total-Variation Bounds and Mixing-Time Asymptotics (`arXiv:2607.05345v2`)

Non-asymptotic Chebyshev Hamming-weight total-variation lower bounds, exact Pearson
$\chi^2$-divergence, product $\chi^2$ total-variation upper bounds, and sharp
$\frac{1}{4} \log n$ mixing-time asymptotics for the continuous-time random walk on
`Fin n → Bool` (Example 1 in Francesco Pedrotti and Justin Salez, *The local product condition
implies cutoff*, `arXiv:2607.05345v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_05345.one_sub_div_le_probTvDist_hypercubeSemigroup_dirac`: Chebyshev
  Hamming-weight total-variation lower bound $1 - 8 / (n e^{-4t}) \le \mathrm{d}_{\mathrm{TV}}$.
* `Papers.arxiv_2607_05345.chiSqDiv_hypercubeSemigroup_dirac`,
  `Papers.arxiv_2607_05345.probTvDist_hypercubeSemigroup_dirac_le`: exact Pearson
  $\chi^2$-divergence $(1 + e^{-4t})^n - 1$ and product total-variation upper bound.
* `Papers.arxiv_2607_05345.mixingTime_hypercube_dirac_le`,
  `Papers.arxiv_2607_05345.le_mixingTime_hypercube_dirac`,
  `Papers.arxiv_2607_05345.tendsto_mixingTime_hypercube_div_log`,
  `Papers.arxiv_2607_05345.tendsto_mixingTime_hypercube_atTop`: non-asymptotic mixing-time
  bounds, sharp $\frac{1}{4} \log n$ scaling, and divergence of `mixingTime` as $n \to \infty$.

## Source correspondence

In `main.tex` (`arXiv:2607.05345v2`):
* Section 2, Example 1 (lines 231–248): quantitative mixing-time bounds and
  divergence $\mathrm{t}_{\mathrm{mix}}(\varepsilon) \sim \frac{1}{4} \log n \to \infty$ feeding
  into the local product condition on `{0, 1}^n`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2607_05345

section MixingBoundsAndAsymptotics

private lemma bool_prob_real_add (ρ : Measure Bool) [IsProbabilityMeasure ρ] :
    ρ.real {false} + ρ.real {true} = 1 := by
  have huniv : (Set.univ : Set Bool) = {false} ∪ {true} := by ext b; cases b <;> simp
  have hdisj : Disjoint ({false} : Set Bool) {true} := by simp
  have hr := probReal_univ (μ := ρ)
  rwa [huniv, measureReal_union hdisj (measurableSet_singleton true)
    (measure_ne_top _ _) (measure_ne_top _ _)] at hr

private lemma memLp_top_of_fintype {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    MemLp f ⊤ μ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let M : ℝ := ∑ x : α, |f x|
  refine memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) (Finset.mem_univ x)

private noncomputable def coordTransWeight (b y : Bool) (t : ℝ) : ℝ :=
  if y = b then (1 + Real.exp (-2 * t)) / 2 else (1 - Real.exp (-2 * t)) / 2

private lemma coordTransWeight_nonneg {b y : Bool} {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ coordTransWeight b y t := by
  dsimp only [coordTransWeight]
  have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  split_ifs <;> linarith

private lemma boolFlipSemigroup_singleton_of_nonneg {t : ℝ} (ht : 0 ≤ t) (b y : Bool) :
    boolFlipSemigroup t b {y} = ENNReal.ofReal (coordTransWeight b y t) := by
  rw [boolFlipSemigroup_apply, max_eq_left ht, boolFlipKernel_apply]
  dsimp only [coordTransWeight]
  cases b <;> cases y <;> simp <;> ring_nf

private lemma boolUniformMeasure_singleton (b : Bool) :
    boolUniformMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [boolUniformMeasure_def]
  cases b <;> simp [one_div]

private instance instIsMarkovKernelBoolFlipSemigroup (t : ℝ) :
    IsMarkovKernel (boolFlipSemigroup t) := by
  rcases le_or_gt 0 t with ht | ht
  · exact isMarkovSemigroup_boolFlipSemigroup.isMarkovKernel ht
  · have heq : boolFlipSemigroup t = boolFlipSemigroup 0 := by
      ext b E _
      rw [boolFlipSemigroup_apply, boolFlipSemigroup_apply, max_eq_right ht.le, max_self]
    rw [heq]
    exact isMarkovSemigroup_boolFlipSemigroup.isMarkovKernel le_rfl

private lemma measure_pi_singleton {n : ℕ} (ν : Fin n → Measure Bool)
    [∀ i, SigmaFinite (ν i)] (x : Fin n → Bool) :
    Measure.pi ν {x} = ∏ i : Fin n, ν i {x i} := by
  have hset : ({x} : Set (Fin n → Bool)) = Set.pi Set.univ fun i ↦ {x i} := by
    ext y; simp [funext_iff]
  rw [hset, Measure.pi_pi]

private lemma integral_and_variance_signedAgreement_pi {n : ℕ} (x₀ : Fin n → Bool)
    (ν : Fin n → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)] :
    let W : (Fin n → Bool) → ℝ := fun x ↦ ∑ i : Fin n, if x i = x₀ i then 1 else -1
    (∫ x, W x ∂(Measure.pi ν) = ∑ i : Fin n, (2 * (ν i).real {x₀ i} - 1)) ∧
      variance W (Measure.pi ν) ≤ (n : ℝ) := by
  intro W
  let X : Fin n → (Fin n → Bool) → ℝ := fun i x ↦ if x i = x₀ i then 1 else -1
  have hX_mean : ∀ i : Fin n, ∫ x, X i x ∂(Measure.pi ν) = 2 * (ν i).real {x₀ i} - 1 := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval ν i
    let φ : Bool → ℝ := fun b ↦ if b = x₀ i then 1 else -1
    have hint_map : Integrable φ (ν i) := (memLp_top_of_fintype (ν i) φ).integrable le_top
    have hint_eq : ∫ x, φ (Function.eval i x) ∂(Measure.pi ν) = ∫ b, φ b ∂(ν i) := by
      rw [← hmp.map_eq]
      exact (integral_map (measurable_pi_apply i).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable).symm
    have hX_φ : X i = fun x ↦ φ (Function.eval i x) := rfl
    rw [hX_φ, hint_eq, integral_fintype hint_map]
    have hadd := bool_prob_real_add (ν i)
    cases hx : x₀ i <;> simp only [φ, Fintype.sum_bool, smul_eq_mul, hx, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte] <;> linarith
  have hW_mean : ∫ x, W x ∂(Measure.pi ν) = ∑ i : Fin n, (2 * (ν i).real {x₀ i} - 1) := by
    dsimp only [W]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (memLp_top_of_fintype _ (X i)).integrable le_top]
    exact Finset.sum_congr rfl fun i _ ↦ hX_mean i
  have hindep : Pairwise fun i j : Fin n ↦ IndepFun (X i) (X j) (Measure.pi ν) := by
    have hi := ProbabilityTheory.iIndepFun_pi (μ := ν)
      (X := fun i (b : Bool) ↦ if b = x₀ i then (1 : ℝ) else -1)
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
    intro i j hij
    exact hi.indepFun hij
  have hX_lp : ∀ i : Fin n, MemLp (X i) 2 (Measure.pi ν) :=
    fun i ↦ (memLp_top_of_fintype _ (X i)).mono_exponent le_top
  have hW_var : variance W (Measure.pi ν) = ∑ i : Fin n, variance (X i) (Measure.pi ν) := by
    have h := TauCeti.Probability.variance_weighted_coordinate_sum (fun _ : Fin n ↦ (1 : ℝ))
      hX_lp hindep
    simpa [W, X] using h
  have hX_var_le : ∀ i : Fin n, variance (X i) (Measure.pi ν) ≤ 1 := fun i ↦ by
    rw [variance_eq_sub (hX_lp i)]
    have hsq1 : (fun x ↦ (X i x) ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext x; dsimp only [X]; split_ifs <;> norm_num
    change (∫ x, (X i x) ^ 2 ∂(Measure.pi ν)) - (∫ x, X i x ∂(Measure.pi ν)) ^ 2 ≤ 1
    rw [hsq1, integral_const, probReal_univ, smul_eq_mul, mul_one]
    linarith [sq_nonneg (∫ x, X i x ∂(Measure.pi ν))]
  refine ⟨hW_mean, ?_⟩
  rw [hW_var]
  calc ∑ i : Fin n, variance (X i) (Measure.pi ν)
      ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hX_var_le i
    _ = (n : ℝ) := by simp

/-- **Chebyshev Hamming-weight total-variation lower bound**: for $1 \le n$, any initial vertex
$x_0 \in \{0, 1\}^n$, and $t \ge 0$,
`1 - 8 / (n * exp (-4 * t)) ≤ probTvDist ((hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀)
(hypercubeUniform n)`. -/
theorem one_sub_div_le_probTvDist_hypercubeSemigroup_dirac {n : ℕ} (hn : 1 ≤ n)
    (x₀ : Fin n → Bool) {t : ℝ} (ht : 0 ≤ t) :
    1 - 8 / ((n : ℝ) * Real.exp (-4 * t)) ≤
      probTvDist ((hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀) (hypercubeUniform n) := by
  let W : (Fin n → Bool) → ℝ := fun x ↦ ∑ i : Fin n, if x i = x₀ i then 1 else -1
  let μt : Measure (Fin n → Bool) := (hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀
  let π : Measure (Fin n → Bool) := hypercubeUniform n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let m : ℝ := (n : ℝ) * Real.exp (-2 * t)
  have hm_pos : 0 < m := mul_pos hn_pos (Real.exp_pos _)
  have hm2_pos : 0 < m / 2 := half_pos hm_pos
  have hden_pos : 0 < (n : ℝ) * Real.exp (-4 * t) := mul_pos hn_pos (Real.exp_pos _)
  have hπ_mv := integral_and_variance_signedAgreement_pi x₀ (fun _ : Fin n ↦ boolUniformMeasure)
  have hπ_mean : ∫ x, W x ∂π = 0 := by
    dsimp only [π]
    rw [hypercubeUniform_def, hπ_mv.1]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [measureReal_def, boolUniformMeasure_singleton]
    norm_num
  have hπ_var : variance W π ≤ (n : ℝ) := by
    dsimp only [π]; rw [hypercubeUniform_def]; exact hπ_mv.2
  have hμt_mv := integral_and_variance_signedAgreement_pi x₀
    (fun i : Fin n ↦ boolFlipSemigroup t (x₀ i))
  have hμt_mean : ∫ x, W x ∂μt = m := by
    dsimp only [μt, m]
    rw [comp_hypercubeSemigroup_dirac, hμt_mv.1]
    have hcoord : ∀ i : Fin n,
        2 * (boolFlipSemigroup t (x₀ i)).real {x₀ i} - 1 = Real.exp (-2 * t) := fun i ↦ by
      rw [measureReal_def, boolFlipSemigroup_singleton_of_nonneg ht,
        ENNReal.toReal_ofReal (coordTransWeight_nonneg ht)]
      dsimp only [coordTransWeight]
      simp only [↓reduceIte]; ring
    simp_rw [hcoord]
    simp
  have hμt_var : variance W μt ≤ (n : ℝ) := by
    dsimp only [μt]; rw [comp_hypercubeSemigroup_dirac]; exact hμt_mv.2
  have hdiv_eq : (n : ℝ) / (m / 2) ^ 2 = 4 / ((n : ℝ) * Real.exp (-4 * t)) := by
    dsimp only [m]
    have hexp_sq : (Real.exp (-2 * t)) ^ 2 = Real.exp (-4 * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [div_pow, mul_pow, hexp_sq]
    field_simp [hn_pos.ne', (Real.exp_pos (-4 * t)).ne']
    ring
  let E : Set (Fin n → Bool) := {x | m / 2 ≤ W x}
  have hπE : π.real E ≤ 4 / ((n : ℝ) * Real.exp (-4 * t)) := by
    have hsub : E ⊆ {x | m / 2 ≤ |W x - ∫ y, W y ∂π|} := fun x hx ↦ by
      dsimp only [E, mem_ofPred_eq] at hx
      rw [mem_ofPred_eq, hπ_mean, sub_zero]
      exact hx.trans (le_abs_self _)
    have hcheb := (measure_mono hsub).trans
      (meas_ge_le_variance_div_sq ((memLp_top_of_fintype π W).mono_exponent le_top) hm2_pos)
    have hle_enn : π E ≤ ENNReal.ofReal (4 / ((n : ℝ) * Real.exp (-4 * t))) :=
      hcheb.trans <| ENNReal.ofReal_le_ofReal <|
        (div_le_div_of_nonneg_right hπ_var (sq_nonneg _)).trans_eq hdiv_eq
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hμtEc : μt.real Eᶜ ≤ 4 / ((n : ℝ) * Real.exp (-4 * t)) := by
    have hsub : Eᶜ ⊆ {x | m / 2 ≤ |W x - ∫ y, W y ∂μt|} := fun x hx ↦ by
      have hlt : W x < m / 2 := not_le.mp hx
      rw [mem_ofPred_eq, hμt_mean, abs_sub_comm]
      exact (by linarith : m / 2 ≤ m - W x).trans (le_abs_self _)
    have hcheb := (measure_mono hsub).trans
      (meas_ge_le_variance_div_sq ((memLp_top_of_fintype μt W).mono_exponent le_top) hm2_pos)
    have hle_enn : μt Eᶜ ≤ ENNReal.ofReal (4 / ((n : ℝ) * Real.exp (-4 * t))) :=
      hcheb.trans <| ENNReal.ofReal_le_ofReal <|
        (div_le_div_of_nonneg_right hμt_var (sq_nonneg _)).trans_eq hdiv_eq
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hμtE : 1 - 4 / ((n : ℝ) * Real.exp (-4 * t)) ≤ μt.real E := by
    have hsum1 := probReal_add_probReal_compl (μ := μt) (MeasurableSet.of_discrete (s := E))
    linarith
  have htv := abs_measureReal_sub_le_probTvDist μt π (MeasurableSet.of_discrete (s := E))
  have htv2 : μt.real E - π.real E ≤ probTvDist μt π := (le_abs_self _).trans htv
  have h8 : 8 / ((n : ℝ) * Real.exp (-4 * t)) =
      4 / ((n : ℝ) * Real.exp (-4 * t)) + 4 / ((n : ℝ) * Real.exp (-4 * t)) := by ring
  have hdiff : 1 - 8 / ((n : ℝ) * Real.exp (-4 * t)) ≤ μt.real E - π.real E := by linarith
  exact hdiff.trans htv2

/-- **Exact Pearson $\chi^2$-divergence of the hypercube walk from a deterministic start**: for all
$n \in \mathbb{N}$, $x_0 \in \{0, 1\}^n$, and $t \ge 0$,
`chiSqDiv ((hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀) (hypercubeUniform n) =
ENNReal.ofReal ((1 + exp (-4 * t)) ^ n - 1)`. -/
theorem chiSqDiv_hypercubeSemigroup_dirac (n : ℕ) (x₀ : Fin n → Bool) {t : ℝ} (ht : 0 ≤ t) :
    InformationTheory.chiSqDiv ((hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀)
      (hypercubeUniform n) =
      ENNReal.ofReal ((1 + Real.exp (-4 * t)) ^ n - 1) := by
  let ν : Measure (Fin n → Bool) := (hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀
  let π : Measure (Fin n → Bool) := hypercubeUniform n
  have hac : ν ≪ π := absolutelyContinuous_hypercubeUniform n ν
  let r : (Fin n → Bool) → ℝ := fun y ↦
    ∏ i : Fin n, (if y i = x₀ i then 1 + Real.exp (-2 * t) else 1 - Real.exp (-2 * t))
  have hr_nn : ∀ y, 0 ≤ r y := fun y ↦ Finset.prod_nonneg fun i _ ↦ by
    have h1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 0 < Real.exp (-2 * t) := Real.exp_pos _
    split_ifs <;> linarith
  have hwith : π.withDensity (fun y ↦ ENNReal.ofReal (r y)) = ν := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    have hset : ∫⁻ x in {y}, ENNReal.ofReal (r x) ∂π = ENNReal.ofReal (r y) * π {y} := by
      have hsub : Set.EqOn (fun x ↦ ENNReal.ofReal (r x)) (fun _ ↦ ENNReal.ofReal (r y)) {y} :=
        fun z hz ↦ by rw [mem_singleton_iff.mp hz]
      rw [setLIntegral_congr_fun (measurableSet_singleton y) hsub,
        setLIntegral_const, mul_comm]
    rw [withDensity_apply _ (measurableSet_singleton y), hset]
    have hπy : π {y} = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
      exact hypercubeUniform_singleton n y
    have hνy : ν {y} = ENNReal.ofReal (∏ i : Fin n, coordTransWeight (x₀ i) (y i) t) := by
      dsimp only [ν]
      rw [comp_hypercubeSemigroup_dirac, measure_pi_singleton]
      simp_rw [boolFlipSemigroup_singleton_of_nonneg ht]
      exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ coordTransWeight_nonneg ht).symm
    rw [hπy, hνy, ← ENNReal.ofReal_mul (hr_nn y)]
    congr 1
    dsimp only [r, coordTransWeight]
    rw [show ((1 / 2 : ℝ) ^ n) = ∏ _ : Fin n, (1 / 2 : ℝ) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have hrn_ae : ν.rnDeriv π =ᵐ[π] fun y ↦ ENNReal.ofReal (r y) := by
    rw [← hwith]
    exact Measure.rnDeriv_withDensity π Measurable.of_discrete
  have hrn_toReal : ∀ᵐ y ∂π, (ν.rnDeriv π y).toReal = r y := by
    filter_upwards [hrn_ae] with y hy
    rw [hy, ENNReal.toReal_ofReal (hr_nn y)]
  have hr_mean : ∫ y, r y ∂π = 1 := by
    have h1 := Measure.integral_toReal_rnDeriv hac
    rw [probReal_univ] at h1
    exact (integral_congr_ae (hrn_toReal.mono fun _ hy ↦ hy.symm)).trans h1
  have hr2_int : ∫ y, (r y) ^ 2 ∂π = (1 + Real.exp (-4 * t)) ^ n := by
    rw [integral_fintype ((memLp_top_of_fintype π _).integrable le_top)]
    have hπ_real : ∀ y : Fin n → Bool, π.real {y} = (1 / 2 : ℝ) ^ n := fun y ↦ by
      dsimp only [π]
      rw [measureReal_def, hypercubeUniform_singleton, ENNReal.toReal_pow, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, one_div]
    simp_rw [hπ_real, smul_eq_mul, ← Finset.mul_sum]
    have hprod_sq : ∀ y : Fin n → Bool, (r y) ^ 2 =
        ∏ i : Fin n, (if y i = x₀ i then (1 + Real.exp (-2 * t)) ^ 2
          else (1 - Real.exp (-2 * t)) ^ 2) := fun y ↦ by
      dsimp only [r]; rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs <;> rfl
    simp_rw [hprod_sq]
    rw [(Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦
      if b = x₀ i then (1 + Real.exp (-2 * t)) ^ 2 else (1 - Real.exp (-2 * t)) ^ 2).symm]
    have hcoord : ∀ i : Fin n,
        (∑ b : Bool, if b = x₀ i then (1 + Real.exp (-2 * t)) ^ 2
          else (1 - Real.exp (-2 * t)) ^ 2) = 2 * (1 + Real.exp (-4 * t)) := fun i ↦ by
      have hexp_sq : (Real.exp (-2 * t)) ^ 2 = Real.exp (-4 * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      cases x₀ i <;> simp only [Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte] <;> linear_combination 2 * hexp_sq
    simp_rw [hcoord, Finset.prod_const, Finset.card_fin, mul_pow, ← mul_assoc]
    have h2n : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [h2n, one_mul]
  have hint_sq : ∫ y, (r y - 1) ^ 2 ∂π = (1 + Real.exp (-4 * t)) ^ n - 1 := by
    have hpt : (fun y ↦ (r y - 1) ^ 2) =
        fun y ↦ (r y ^ 2 - 2 * r y) + 1 := funext fun y ↦ by ring
    have hint_r : Integrable r π := (memLp_top_of_fintype π r).integrable le_top
    have hint_r2 : Integrable (fun y ↦ r y ^ 2) π :=
      (memLp_top_of_fintype π (fun y ↦ r y ^ 2)).integrable le_top
    have hint_sub : Integrable (fun y ↦ r y ^ 2 - 2 * r y) π := hint_r2.sub (hint_r.const_mul 2)
    rw [hpt, integral_add hint_sub (integrable_const (1 : ℝ)),
      integral_sub hint_r2 (hint_r.const_mul 2), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, mul_one, hr2_int, hr_mean]
    ring
  rw [InformationTheory.chiSqDiv_of_ac hac]
  have hae_lint : (fun y ↦ ENNReal.ofReal (((ν.rnDeriv π y).toReal - 1) ^ 2)) =ᵐ[π]
      fun y ↦ ENNReal.ofReal ((r y - 1) ^ 2) := by
    filter_upwards [hrn_toReal] with y hy; rw [hy]
  rw [lintegral_congr_ae hae_lint, ← ofReal_integral_eq_lintegral_ofReal
    ((memLp_top_of_fintype π (fun y ↦ (r y - 1) ^ 2)).integrable le_top)
    (Eventually.of_forall fun _ ↦ sq_nonneg _), hint_sq]

/-- **Product $\chi^2$ total-variation upper bound**: for all $n \in \mathbb{N}$,
$x_0 \in \{0, 1\}^n$, and $t \ge 0$,
`probTvDist ((hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀) (hypercubeUniform n) ≤
(1 / 2) * √(exp (n * exp (-4 * t)) - 1)`. -/
theorem probTvDist_hypercubeSemigroup_dirac_le (n : ℕ) (x₀ : Fin n → Bool) {t : ℝ}
    (ht : 0 ≤ t) :
    probTvDist ((hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀) (hypercubeUniform n) ≤
      (1 / 2 : ℝ) * √(Real.exp ((n : ℝ) * Real.exp (-4 * t)) - 1) := by
  have hχ := chiSqDiv_hypercubeSemigroup_dirac n x₀ ht
  have hχ_ne : InformationTheory.chiSqDiv ((hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀)
      (hypercubeUniform n) ≠ ⊤ := hχ ▸ ENNReal.ofReal_ne_top
  have h1 := probTvDist_le_half_sqrt_toReal_chiSqDiv hχ_ne
  have hnn : 0 ≤ (1 + Real.exp (-4 * t)) ^ n - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (by linarith [Real.exp_pos (-4 * t)]))
  rw [hχ, ENNReal.toReal_ofReal hnn] at h1
  have hpow_le : (1 + Real.exp (-4 * t)) ^ n ≤ Real.exp ((n : ℝ) * Real.exp (-4 * t)) := by
    calc (1 + Real.exp (-4 * t)) ^ n
        ≤ (Real.exp (Real.exp (-4 * t))) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (Real.exp (-4 * t))]) n
      _ = Real.exp ((n : ℝ) * Real.exp (-4 * t)) := (Real.exp_nat_mul _ n).symm
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num))

/-- Non-asymptotic mixing-time upper bound on the hypercube for $1 \le n$ and $\varepsilon > 0$. -/
theorem mixingTime_hypercube_dirac_le {n : ℕ} (hn : 1 ≤ n) (x₀ : Fin n → Bool) {ε : ℝ}
    (hε : 0 < ε) :
    mixingTime (hypercubeSemigroup n) (hypercubeUniform n) (Measure.dirac x₀) ε ≤
      max 0 ((1 / 4 : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (1 + 4 * ε ^ 2)))) := by
  let δ : ℝ := Real.log (1 + 4 * ε ^ 2)
  have hδ : 0 < δ := Real.log_pos (by nlinarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let t₀ : ℝ := (1 / 4 : ℝ) * (Real.log (n : ℝ) - Real.log δ)
  let t : ℝ := max 0 t₀
  refine mixingTime_le_of_probTvDist_le (le_max_left 0 t₀) ?_
  have hexp_le : (n : ℝ) * Real.exp (-4 * t) ≤ δ := by
    have hle1 : -4 * t ≤ -4 * t₀ := by linarith [le_max_right (0 : ℝ) t₀]
    have h0 : -4 * t₀ = Real.log (δ / (n : ℝ)) := by
      dsimp only [t₀]
      rw [Real.log_div hδ.ne' hn_pos.ne']
      ring
    calc (n : ℝ) * Real.exp (-4 * t)
        ≤ (n : ℝ) * Real.exp (-4 * t₀) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle1) hn_pos.le
      _ = (n : ℝ) * (δ / (n : ℝ)) := by rw [h0, Real.exp_log (div_pos hδ hn_pos)]
      _ = δ := mul_div_cancel₀ δ hn_pos.ne'
  have hexp2 : Real.exp ((n : ℝ) * Real.exp (-4 * t)) - 1 ≤ 4 * ε ^ 2 := by
    have h1 := Real.exp_le_exp.mpr hexp_le
    rw [Real.exp_log (by positivity : 0 < 1 + 4 * ε ^ 2)] at h1
    linarith
  calc probTvDist ((hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀) (hypercubeUniform n)
      ≤ (1 / 2 : ℝ) * √(Real.exp ((n : ℝ) * Real.exp (-4 * t)) - 1) :=
        probTvDist_hypercubeSemigroup_dirac_le n x₀ (le_max_left 0 t₀)
    _ ≤ (1 / 2 : ℝ) * √(4 * ε ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hexp2) (by norm_num)
    _ = ε := by
        rw [show (4 : ℝ) * ε ^ 2 = (2 * ε) ^ 2 by ring, Real.sqrt_sq (by linarith)]
        ring

/-- Non-asymptotic mixing-time lower bound on the hypercube for $1 \le n$ and
$\varepsilon \in (0, 1)$. -/
theorem le_mixingTime_hypercube_dirac {n : ℕ} (hn : 1 ≤ n) (x₀ : Fin n → Bool) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 / 4 : ℝ) * (Real.log (n : ℝ) + Real.log ((1 - ε) / 8)) ≤
      mixingTime (hypercubeSemigroup n) (hypercubeUniform n) (Measure.dirac x₀) ε := by
  rw [mixingTime_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hne : {t : ℝ | 0 ≤ t ∧
      probTvDist ((hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀)
        (hypercubeUniform n) ≤ ε}.Nonempty := by
    let δ : ℝ := Real.log (1 + 4 * ε ^ 2)
    have hδ : 0 < δ := Real.log_pos (by nlinarith)
    let t : ℝ := max 0 ((1 / 4 : ℝ) * (Real.log (n : ℝ) - Real.log δ))
    refine ⟨t, le_max_left _ _, ?_⟩
    have hexp_le : (n : ℝ) * Real.exp (-4 * t) ≤ δ := by
      have hle1 : -4 * t ≤ -(Real.log (n : ℝ) - Real.log δ) := by
        have := le_max_right 0 ((1 / 4 : ℝ) * (Real.log (n : ℝ) - Real.log δ)); linarith
      calc (n : ℝ) * Real.exp (-4 * t)
          ≤ (n : ℝ) * Real.exp (Real.log (δ / (n : ℝ))) := by
            rw [Real.log_div hδ.ne' hn_pos.ne']
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hn_pos.le
        _ = δ := by rw [Real.exp_log (div_pos hδ hn_pos), mul_div_cancel₀ δ hn_pos.ne']
    calc probTvDist ((hypercubeSemigroup n t) ∘ₘ Measure.dirac x₀) (hypercubeUniform n)
        ≤ (1 / 2 : ℝ) * √(Real.exp ((n : ℝ) * Real.exp (-4 * t)) - 1) :=
          probTvDist_hypercubeSemigroup_dirac_le n x₀ (le_max_left _ _)
      _ ≤ (1 / 2 : ℝ) * √(4 * ε ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
          have h1 := Real.exp_le_exp.mpr hexp_le
          rw [Real.exp_log (by positivity : 0 < 1 + 4 * ε ^ 2)] at h1; linarith
      _ = ε := by
          rw [show (4 : ℝ) * ε ^ 2 = (2 * ε) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring
  refine le_csInf hne fun t ⟨ht0, htv⟩ ↦ ?_
  have hlow := (one_sub_div_le_probTvDist_hypercubeSemigroup_dirac hn x₀ ht0).trans htv
  have hden_pos : 0 < (n : ℝ) * Real.exp (-4 * t) := mul_pos hn_pos (Real.exp_pos _)
  have h1 : 1 - ε ≤ 8 / ((n : ℝ) * Real.exp (-4 * t)) := by linarith
  have h2 : (1 - ε) * ((n : ℝ) * Real.exp (-4 * t)) ≤ 8 := (le_div_iff₀ hden_pos).mp h1
  have hexp_ge : (n : ℝ) * ((1 - ε) / 8) ≤ Real.exp (4 * t) := by
    have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ Real.exp (4 * t) / 8)
    have hprod : Real.exp (-4 * t) * Real.exp (4 * t) = 1 := by
      rw [← Real.exp_add]; simp
    have hlhs : (1 - ε) * ((n : ℝ) * Real.exp (-4 * t)) * (Real.exp (4 * t) / 8) =
        (n : ℝ) * ((1 - ε) / 8) * (Real.exp (-4 * t) * Real.exp (4 * t)) := by ring
    rw [hlhs, hprod, mul_one] at hmul
    linarith
  have hlog := Real.log_le_log (mul_pos hn_pos (div_pos h1ε (by norm_num))) hexp_ge
  rw [Real.log_mul hn_pos.ne' (div_pos h1ε (by norm_num)).ne', Real.log_exp] at hlog
  linarith

/-- **Sharp $\frac{1}{4} \log n$ mixing-time asymptotics on the hypercube**: for every
$\varepsilon \in (0, 1)$ and sequence of initial vertices $x_0 : \forall n, \mathrm{Fin}\ n \to
\mathrm{Bool}$,
`mixingTime (hypercubeSemigroup n) (hypercubeUniform n) (Measure.dirac (x₀ n)) ε / Real.log n →
1 / 4` as $n \to \infty$. -/
theorem tendsto_mixingTime_hypercube_div_log {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (x₀ : ∀ n, Fin n → Bool) :
    Tendsto (fun n : ℕ ↦
      mixingTime (hypercubeSemigroup n) (hypercubeUniform n) (Measure.dirac (x₀ n)) ε /
        Real.log (n : ℝ)) atTop (𝓝 (1 / 4)) := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_atTop
  let a : ℝ := (1 / 4 : ℝ) * Real.log ((1 - ε) / 8)
  let δ : ℝ := Real.log (1 + 4 * ε ^ 2)
  have hδ : 0 < δ := Real.log_pos (by linarith [sq_pos_of_pos hε.1])
  let b : ℝ := -(1 / 4 : ℝ) * Real.log δ
  have hlow_lim : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) + a * (Real.log (n : ℝ))⁻¹) atTop
      (𝓝 (1 / 4)) := by
    simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).add (hinv_log.const_mul a)
  have hupp_lim : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) + b * (Real.log (n : ℝ))⁻¹) atTop
      (𝓝 (1 / 4)) := by
    simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).add (hinv_log.const_mul b)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hupp_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := by omega
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hle := le_mixingTime_hypercube_dirac hn1 (x₀ n) hε.1 hε.2
    have hdiv := div_le_div_of_nonneg_right hle hlog_pos.le
    have hlhs : (1 / 4 : ℝ) * (Real.log (n : ℝ) + Real.log ((1 - ε) / 8)) / Real.log (n : ℝ) =
        (1 / 4 : ℝ) + a * (Real.log (n : ℝ))⁻¹ := by
      dsimp only [a]; field_simp [hlog_pos.ne']
    rwa [hlhs] at hdiv
  · filter_upwards [eventually_ge_atTop 2,
      hlog_atTop.eventually (eventually_ge_atTop (Real.log δ))] with n hn hlog_ge
    have hn1 : 1 ≤ n := by omega
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hle := mixingTime_hypercube_dirac_le hn1 (x₀ n) hε.1
    have hmax : max 0 ((1 / 4 : ℝ) * (Real.log (n : ℝ) - Real.log δ)) =
        (1 / 4 : ℝ) * (Real.log (n : ℝ) - Real.log δ) :=
      max_eq_right (by linarith)
    rw [hmax] at hle
    have hdiv := div_le_div_of_nonneg_right hle hlog_pos.le
    have hrhs : (1 / 4 : ℝ) * (Real.log (n : ℝ) - Real.log δ) / Real.log (n : ℝ) =
        (1 / 4 : ℝ) + b * (Real.log (n : ℝ))⁻¹ := by
      dsimp only [b]; field_simp [hlog_pos.ne']; ring
    rwa [hrhs] at hdiv

/-- **Divergence of the hypercube mixing time**: for every $\varepsilon \in (0, 1)$ and sequence of
initial vertices $x_0 : \forall n, \mathrm{Fin}\ n \to \mathrm{Bool}$,
`mixingTime (hypercubeSemigroup n) (hypercubeUniform n) (Measure.dirac (x₀ n)) ε → +∞` as
$n \to \infty$. -/
theorem tendsto_mixingTime_hypercube_atTop {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (x₀ : ∀ n, Fin n → Bool) :
    Tendsto (fun n : ℕ ↦
      mixingTime (hypercubeSemigroup n) (hypercubeUniform n) (Measure.dirac (x₀ n)) ε)
      atTop atTop := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlow_atTop : Tendsto
      (fun n : ℕ ↦ (1 / 4 : ℝ) * (Real.log (n : ℝ) + Real.log ((1 - ε) / 8))) atTop atTop :=
    (hlog_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hlow_atTop
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact le_mixingTime_hypercube_dirac hn (x₀ n) hε.1 hε.2

end MixingBoundsAndAsymptotics

end Papers.arxiv_2607_05345

end

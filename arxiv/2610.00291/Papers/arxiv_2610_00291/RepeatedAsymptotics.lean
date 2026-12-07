module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xuening Wu, "When Information Is Not Enough: Accuracy-Constrained Thermodynamic Costs of Binary
Classification", arXiv:2610.00291 (v1), https://arxiv.org/abs/2610.00291v1. Original paper copyright
(c) 2026 Xuening Wu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_00291.RepeatedObservations

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sample-Size Dependence and Asymptotics for Repeated Noisy Observations

Formalization of Section 6.3 (`Sample dependence and limiting behavior`) of *When Information Is Not
Enough: Accuracy-Constrained Thermodynamic Costs of Binary Classification* (`arXiv:2610.00291v1`).

## Main declarations

- Coordinate lifting (`Fin.init`): `liftInitEncoder`, `liftInitEncoder_def`,
  `isEncoder_liftInitEncoder`, `encoderMass_liftInitEncoder`, `encoderContrast_liftInitEncoder`.
- Sample-size monotonicity: `bayesFloor_repeatedBSCChannel_antitone`,
  `taskOptTransport_repeatedBSCChannel_antitone`, `infoOptTransport_repeatedBSCChannel_antitone`.
- Non-monotonicity of the representation gap at $\nu = 1/5$, $\varepsilon = 1/5$:
  `repeatedBSCChannel_gap_not_monotone_two_three` ($n = 2$ vs. $n = 3$ increase),
  `repeatedBSCChannel_gap_not_monotone_three_four` ($n = 3$ vs. $n = 4$ decrease), and
  `repeatedBSCChannel_gap_not_monotone` ($\neg\mathrm{Monotone} \wedge \neg\mathrm{Antitone}$).
- Majority-thinning comparison bounds and $n \to \infty$ convergence to direct-observation optima:
  `tendsto_bayesFloor_repeatedBSCChannel`, `half_sub_le_taskOptTransport`,
  `directInfoOptCost_le_infoOptTransport`, `one_sub_two_mul_bayesFloor_mul_le_confidenceFrontier`,
  `bscFrontier_bayesFloor_le_infoFrontier`, `taskOptTransport_le_half_sub_div`,
  `tendsto_taskOptTransport_repeatedBSCChannel`, `tendsto_infoOptTransport_repeatedBSCChannel`.

## Source correspondence

In `main.tex` (`arXiv:2610.00291v1`):

- Section 6.3 (`Sample dependence and limiting behavior`) and Section 11 (`Limitations`):
  monotonicity of $q_{T,n}$ and $q_{I,n}$ in $n$, non-monotonicity of $q_{T,n} - q_{I,n}$
  ($n = 2, 3, 4$ at $\nu = 0.2, \varepsilon = 0.2$), and convergence
  $q_{T,n}(\varepsilon) \to 1/2 - \varepsilon$ and $q_{I,n}(\varepsilon) \to q_\varepsilon$ as
  $n \to \infty$.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2610_00291

/-! ### Section 6.3: Sample-size monotonicity, non-monotone gap, and $n \to \infty$ limit -/

section SampleDependenceAndAsymptotics

private lemma sum_toReal_pmf_asymp {α : Type*} [Fintype α] (p : PMF α) :
    ∑ x : α, (p x).toReal = 1 := by
  have h1 : (∑ x : α, p x) = 1 := (tsum_fintype p).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), h1, ENNReal.toReal_one]

private lemma eq_allTrue_of_hammingCount_eq_asymp {n : ℕ} {x : Fin n → Bool}
    (h : hammingCount x = n) : x = fun _ ↦ true := by
  have hcard : (Finset.univ.filter fun i : Fin n ↦ x i = true) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [hammingCount_def] using h)
  funext i
  have hi : i ∈ Finset.univ.filter fun i : Fin n ↦ x i = true := hcard.symm ▸ Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

private lemma encoderMass_single_asymp {n : ℕ} (W : DiscreteChannel Bool (Fin n → Bool))
    (x₀ : Fin n → Bool) (c : ℝ) :
    encoderMass W (fun x ↦ if x = x₀ then c else 0) = obsWeight W x₀ * c := by
  rw [encoderMass_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀),
    Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1], add_zero]
  simp

private lemma encoderContrast_single_asymp {n : ℕ} (W : DiscreteChannel Bool (Fin n → Bool))
    (x₀ : Fin n → Bool) (c : ℝ) :
    encoderContrast W (fun x ↦ if x = x₀ then c else 0) =
      obsWeight W x₀ * postScore W x₀ * c := by
  rw [encoderContrast_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀),
    Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1], add_zero]
  simp

private lemma binEntropy_eq_neg_mul_log_asymp (p : ℝ) :
    Real.binEntropy p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; dsimp [Real.negMulLog]; ring

private lemma log_bounds_of_two_pow_sub_asymp {r x : ℝ} (k : ℤ)
    (hr : r = (2 : ℝ) ^ k * (1 - x) := by norm_num) (hx : |x| ≤ 1 / 3 := by norm_num) :
    min ((k : ℝ) * 0.6931471803) ((k : ℝ) * 0.6931471808) -
        (∑ i ∈ Finset.range 18, x ^ (i + 1) / ((i : ℝ) + 1)) - 1 / 774840978 ≤ Real.log r ∧
      Real.log r ≤ max ((k : ℝ) * 0.6931471803) ((k : ℝ) * 0.6931471808) -
        (∑ i ∈ Finset.range 18, x ^ (i + 1) / ((i : ℝ) + 1)) + 1 / 774840978 := by
  have hx_lt : |x| < 1 := lt_of_le_of_lt hx (by norm_num)
  have h1x : 0 < 1 - x := by have := (abs_le.mp hx).2; linarith
  have hlog : Real.log r = (k : ℝ) * Real.log 2 + Real.log (1 - x) := by
    rw [hr, Real.log_mul (zpow_ne_zero k (by norm_num)) h1x.ne', Real.log_zpow]
  have htaylor := Real.abs_log_sub_add_sum_range_le hx_lt 18
  have hrem : |x| ^ 19 / (1 - |x|) ≤ 1 / 774840978 := by
    calc |x| ^ 19 / (1 - |x|) ≤ (1 / 3 : ℝ) ^ 19 / (2 / 3) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg x) hx 19)
            (by norm_num) (by linarith)
      _ = 1 / 774840978 := by norm_num
  have habs := abs_le.mp (htaylor.trans hrem)
  have hlog2_lo : 0.6931471803 ≤ Real.log 2 := Real.log_two_gt_d9.le
  have hlog2_hi : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
  rcases le_total (0 : ℝ) k with hk | hk
  · have h1 := mul_le_mul_of_nonneg_left hlog2_lo hk
    have h2 := mul_le_mul_of_nonneg_left hlog2_hi hk
    have hmin := min_le_left ((k : ℝ) * 0.6931471803) ((k : ℝ) * 0.6931471808)
    have hmax := le_max_right ((k : ℝ) * 0.6931471803) ((k : ℝ) * 0.6931471808)
    refine ⟨?_, ?_⟩ <;> linarith
  · have h1 := mul_le_mul_of_nonpos_left hlog2_hi hk
    have h2 := mul_le_mul_of_nonpos_left hlog2_lo hk
    have hmin := min_le_right ((k : ℝ) * 0.6931471803) ((k : ℝ) * 0.6931471808)
    have hmax := le_max_left ((k : ℝ) * 0.6931471803) ((k : ℝ) * 0.6931471808)
    refine ⟨?_, ?_⟩ <;> linarith

private lemma rateDistortion_one_fifth_bounds_asymp :
    19274475 / 100000000 < rateDistortion (1 / 5) ∧
      rateDistortion (1 / 5) < 19274476 / 100000000 := by
  have hrd : rateDistortion (1 / 5) = (13 / 5 : ℝ) * Real.log 2 - Real.log 5 := by
    rw [rateDistortion_def, binEntropy_eq_neg_mul_log_asymp,
      show (1 : ℝ) / 5 = (5 : ℝ)⁻¹ by norm_num, show (1 : ℝ) - 5⁻¹ = 4 / 5 by norm_num,
      Real.log_inv, Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]; ring
  rw [hrd]; refine ⟨?_, ?_⟩ <;>
    linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma sum_filter_hammingCount_toReal_false_asymp {n : ℕ} {ν : ℝ} (hν0 : 0 ≤ ν)
    (hν1 : ν ≤ 1) (P : ℕ → Prop) [DecidablePred P] :
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ P (hammingCount x)),
        (repeatedBSCChannel n ν hν0 hν1 false x).toReal) =
      ∑ j ∈ (Finset.range (n + 1)).filter P,
        (Nat.choose n j : ℝ) * ν ^ j * (1 - ν) ^ (n - j) := by
  have hmap : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ P (hammingCount x)),
      hammingCount x ∈ (Finset.range (n + 1)).filter P := fun x hx ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
    exact ⟨Nat.lt_succ_of_le (hammingCount_le x), hx⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hf : ((Finset.univ.filter fun x : Fin n → Bool ↦ P (hammingCount x)).filter
      fun x ↦ hammingCount x = j) =
      Finset.univ.filter fun x : Fin n → Bool ↦ hammingCount x = j := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hj).2, h⟩⟩
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ hammingCount x = j),
      (repeatedBSCChannel n ν hν0 hν1 false x).toReal = ν ^ j * (1 - ν) ^ (n - j) := fun x hx ↦ by
    rw [toReal_repeatedBSCChannel_false, (Finset.mem_filter.mp hx).2]
  rw [hf, Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_hammingCount_eq,
    nsmul_eq_mul, mul_assoc]

/-- Lift an $n$-sample encoder $k : \{0, 1\}^n \to \mathbb{R}$ to $(n + 1)$ samples by ignoring
the last coordinate (`Fin.init`). -/
def liftInitEncoder {n : ℕ} (k : (Fin n → Bool) → ℝ) (x : Fin (n + 1) → Bool) : ℝ :=
  k (Fin.init x)

/-- Definitional expansion of `liftInitEncoder`. -/
lemma liftInitEncoder_def {n : ℕ} (k : (Fin n → Bool) → ℝ) (x : Fin (n + 1) → Bool) :
    liftInitEncoder k x = k (Fin.init x) := by rfl

/-- Lifting an encoder via `Fin.init` preserves `IsEncoder`. -/
theorem isEncoder_liftInitEncoder {n : ℕ} {k : (Fin n → Bool) → ℝ} (hk : IsEncoder k) :
    IsEncoder (liftInitEncoder k) := isEncoder_iff.mpr fun x ↦ isEncoder_iff.mp hk (Fin.init x)

private def snocBool {n : ℕ} (x₀ : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  Fin.snoc (α := fun _ ↦ Bool) x₀ b

private lemma init_snocBool {n : ℕ} (x₀ : Fin n → Bool) (b : Bool) :
    Fin.init (snocBool x₀ b) = x₀ := Fin.init_snoc (α := fun _ ↦ Bool) b x₀

private lemma snocBool_last {n : ℕ} (x₀ : Fin n → Bool) (b : Bool) :
    snocBool x₀ b (Fin.last n) = b := Fin.snoc_last (α := fun _ ↦ Bool) b x₀

private lemma snocBool_castSucc {n : ℕ} (x₀ : Fin n → Bool) (b : Bool) (i : Fin n) :
    snocBool x₀ b i.castSucc = x₀ i := Fin.snoc_castSucc (α := fun _ ↦ Bool) b x₀ i

private def snocBoolEquiv (n : ℕ) : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) where
  toFun p := snocBool p.1 p.2
  invFun x := (Fin.init x, x (Fin.last n))
  left_inv p := Prod.ext (init_snocBool p.1 p.2) (snocBool_last p.1 p.2)
  right_inv x := Fin.snoc_init_self x

private lemma snocBoolEquiv_apply (n : ℕ) (p : (Fin n → Bool) × Bool) :
    snocBoolEquiv n p = snocBool p.1 p.2 := by rfl

private lemma toReal_repeatedBSCChannel_snoc (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (y : Bool) (x₀ : Fin n → Bool) (b : Bool) :
    (repeatedBSCChannel (n + 1) ν hν0 hν1 y (snocBool x₀ b)).toReal =
      (repeatedBSCChannel n ν hν0 hν1 y x₀).toReal * (if b = y then 1 - ν else ν) := by
  rw [toReal_repeatedBSCChannel_apply, toReal_repeatedBSCChannel_apply, Fin.prod_univ_castSucc]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by rw [snocBool_castSucc]
  · rw [snocBool_last]

private lemma obsWeight_snoc_sum (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (x₀ : Fin n → Bool) :
    (∑ b : Bool, obsWeight (repeatedBSCChannel (n + 1) ν hν0 hν1) (snocBool x₀ b)) =
      obsWeight (repeatedBSCChannel n ν hν0 hν1) x₀ := by
  rw [Fintype.sum_bool]
  simp only [obsWeight_def, toReal_repeatedBSCChannel_snoc, ↓reduceIte, Bool.true_eq_false,
    Bool.false_eq_true]; ring

private lemma obsWeight_mul_postScore_snoc_sum (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (x₀ : Fin n → Bool) :
    (∑ b : Bool, obsWeight (repeatedBSCChannel (n + 1) ν hν0 hν1) (snocBool x₀ b) *
      postScore (repeatedBSCChannel (n + 1) ν hν0 hν1) (snocBool x₀ b)) =
      obsWeight (repeatedBSCChannel n ν hν0 hν1) x₀ *
        postScore (repeatedBSCChannel n ν hν0 hν1) x₀ := by
  rw [Fintype.sum_bool]
  simp only [obsWeight_mul_postScore, toReal_repeatedBSCChannel_snoc, ↓reduceIte,
    Bool.true_eq_false, Bool.false_eq_true]; ring

/-- Lifting an encoder via `Fin.init` preserves transported mass under `repeatedBSCChannel`. -/
theorem encoderMass_liftInitEncoder (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (k : (Fin n → Bool) → ℝ) :
    encoderMass (repeatedBSCChannel (n + 1) ν hν0 hν1) (liftInitEncoder k) =
      encoderMass (repeatedBSCChannel n ν hν0 hν1) k := by
  rw [encoderMass_def, ← (snocBoolEquiv n).sum_comp, Fintype.sum_prod_type, encoderMass_def]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  simp_rw [snocBoolEquiv_apply, liftInitEncoder_def, init_snocBool, ← Finset.sum_mul,
    obsWeight_snoc_sum]

/-- Lifting an encoder via `Fin.init` preserves posterior contrast under `repeatedBSCChannel`. -/
theorem encoderContrast_liftInitEncoder (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (k : (Fin n → Bool) → ℝ) :
    encoderContrast (repeatedBSCChannel (n + 1) ν hν0 hν1) (liftInitEncoder k) =
      encoderContrast (repeatedBSCChannel n ν hν0 hν1) k := by
  rw [encoderContrast_def, ← (snocBoolEquiv n).sum_comp, Fintype.sum_prod_type, encoderContrast_def]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  simp_rw [snocBoolEquiv_apply, liftInitEncoder_def, init_snocBool, ← Finset.sum_mul,
    obsWeight_mul_postScore_snoc_sum]

/-- The all-observation Bayes error floor $r_n$ is nonincreasing in the sample size $n$. -/
theorem bayesFloor_repeatedBSCChannel_antitone (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    Antitone (fun n : ℕ ↦ bayesFloor (repeatedBSCChannel n ν hν0 hν1)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  let Wn := repeatedBSCChannel n ν hν0 hν1; let Wn1 := repeatedBSCChannel (n + 1) ν hν0 hν1
  calc bayesFloor Wn1
      ≤ bayesRisk Wn1 (encoderChannel (liftInitEncoder (bayesOptimalEncoder Wn))
          (isEncoder_liftInitEncoder (isEncoder_bayesOptimalEncoder Wn))) :=
        bayesFloor_le_bayesRisk Wn1 _
    _ = bayesRisk Wn (encoderChannel (bayesOptimalEncoder Wn)
          (isEncoder_bayesOptimalEncoder Wn)) := by
        rw [bayesRisk_encoderChannel, bayesRisk_encoderChannel, bayesRiskKernel_def,
          bayesRiskKernel_def, encoderContrast_liftInitEncoder]
    _ = bayesFloor Wn := bayesRisk_bayesOptimalEncoder Wn

/-- **Section 6.3 sample-size monotonicity of $q_{T,n}$**: for any $n \ge 1$ and feasible target
$\varepsilon \in [r_n, 1/2]$, adding an observation cannot increase the optimal task transport cost:
$q_{T, n+1}(\varepsilon) \le q_{T, n}(\varepsilon)$. -/
theorem taskOptTransport_repeatedBSCChannel_antitone {n : ℕ} (hn : 0 < n) {ν ε : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1 / 2)
    (hε_lo : bayesFloor (repeatedBSCChannel n ν (by linarith) (by linarith)) ≤ ε)
    (hε_hi : ε ≤ 1 / 2) :
    taskOptTransport (repeatedBSCChannel (n + 1) ν (by linarith) (by linarith)) ε ≤
      taskOptTransport (repeatedBSCChannel n ν (by linarith) (by linarith)) ε := by
  let Wn := repeatedBSCChannel n ν (by linarith) (by linarith)
  let Wn1 := repeatedBSCChannel (n + 1) ν (by linarith) (by linarith)
  have hsymm_n := isSymmBinaryExperiment_repeatedBSCChannel hn hν0 hν1
  have hsymm_n1 := isSymmBinaryExperiment_repeatedBSCChannel (Nat.succ_pos n) hν0 hν1
  have hε_lo1 : bayesFloor Wn1 ≤ ε :=
    (bayesFloor_repeatedBSCChannel_antitone ν (by linarith) (by linarith)
      (Nat.le_succ n)).trans hε_lo
  obtain ⟨hqT_mem, hqT_eq⟩ := taskOptTransport_mem_and_eq hsymm_n hε_lo hε_hi
  let KLift := encoderChannel (liftInitEncoder (thresholdKernel Wn (scoreOrder Wn)
    (taskOptTransport Wn ε))) (isEncoder_liftInitEncoder (isEncoder_thresholdKernel _ _ _))
  have hKLift_feas : KLift ∈ taskFeasible Wn1 ε := by
    rw [mem_taskFeasible_iff, bayesRisk_encoderChannel, bayesRiskKernel_def,
      encoderContrast_liftInitEncoder, encoderContrast_thresholdKernel_scoreOrder, hqT_eq,
      abs_of_nonneg (sub_nonneg.mpr hε_hi)]; linarith
  have hKLift_mass : encoderMass Wn1 (encoderProb KLift) = taskOptTransport Wn ε := by
    rw [encoderProb_encoderChannel, encoderMass_liftInitEncoder,
      encoderMass_thresholdKernel Wn (scoreOrder Wn) hqT_mem.1 (hqT_mem.2.trans (by norm_num))]
  rw [taskOptTransport_eq_sInf_taskFeasible hsymm_n1 hε_lo1 hε_hi]
  refine csInf_le ⟨0, ?_⟩ ⟨KLift, hKLift_feas, hKLift_mass⟩
  rintro _ ⟨K, _, rfl⟩; exact encoderMass_nonneg Wn1 (isEncoder_encoderProb K)

/-- **Section 6.3 sample-size monotonicity of $q_{I,n}$**: for any $n \ge 1$ and feasible target
$\varepsilon \in [r_n, 1/2]$, adding an observation cannot increase the optimal information
transport cost: $q_{I, n+1}(\varepsilon) \le q_{I, n}(\varepsilon)$. -/
theorem infoOptTransport_repeatedBSCChannel_antitone {n : ℕ} (hn : 0 < n) {ν ε : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1 / 2)
    (hε_lo : bayesFloor (repeatedBSCChannel n ν (by linarith) (by linarith)) ≤ ε)
    (hε_hi : ε ≤ 1 / 2) :
    infoOptTransport (repeatedBSCChannel (n + 1) ν (by linarith) (by linarith)) ε ≤
      infoOptTransport (repeatedBSCChannel n ν (by linarith) (by linarith)) ε := by
  let Wn := repeatedBSCChannel n ν (by linarith) (by linarith)
  let Wn1 := repeatedBSCChannel (n + 1) ν (by linarith) (by linarith)
  have hsymm_n := isSymmBinaryExperiment_repeatedBSCChannel hn hν0 hν1
  have hsymm_n1 := isSymmBinaryExperiment_repeatedBSCChannel (Nat.succ_pos n) hν0 hν1
  have hε_lo1 : bayesFloor Wn1 ≤ ε :=
    (bayesFloor_repeatedBSCChannel_antitone ν (by linarith) (by linarith)
      (Nat.le_succ n)).trans hε_lo
  obtain ⟨hqI_mem, hqI_eq⟩ := infoOptTransport_mem_and_eq hsymm_n hε_lo hε_hi
  let kI := thresholdKernel Wn (scoreOrder Wn) (infoOptTransport Wn ε)
  have hkI := isEncoder_thresholdKernel Wn (scoreOrder Wn) (infoOptTransport Wn ε)
  let KLift := encoderChannel (liftInitEncoder kI) (isEncoder_liftInitEncoder hkI)
  have hKLift_feas : KLift ∈ infoFeasible Wn1 (minTargetInfo Wn1 ε) := by
    rw [mem_infoFeasible_iff, minTargetInfo_eq_rateDistortion hsymm_n1 hε_lo1 hε_hi,
      targetMI_encoderChannel, encoderMass_liftInitEncoder, encoderContrast_liftInitEncoder,
      ← targetMI_encoderChannel Wn hkI,
      targetMI_thresholdKernel_scoreOrder Wn hqI_mem.1 (hqI_mem.2.trans (by norm_num)), hqI_eq]
  have hKLift_mass : encoderMass Wn1 (encoderProb KLift) = infoOptTransport Wn ε := by
    rw [encoderProb_encoderChannel, encoderMass_liftInitEncoder,
      encoderMass_thresholdKernel Wn (scoreOrder Wn) hqI_mem.1 (hqI_mem.2.trans (by norm_num))]
  rw [infoOptTransport_eq_sInf_infoFeasible hsymm_n1 hε_lo1 hε_hi]
  refine csInf_le ⟨0, ?_⟩ ⟨KLift, hKLift_feas, hKLift_mass⟩
  rintro _ ⟨K, _, rfl⟩; exact encoderMass_nonneg Wn1 (isEncoder_encoderProb K)

private lemma three_point_two_allTrue_stats :
    let W₃ := repeatedBSCChannel 3 (1 / 5) (by norm_num) (by norm_num)
    let xTop : Fin 3 → Bool := fun _ ↦ true
    obsWeight W₃ xTop = 13 / 50 ∧ postScore W₃ xTop = 63 / 65 := by
  intro W₃ xTop
  have hcTop : hammingCount xTop = 3 := by simp [hammingCount_def, xTop]
  refine ⟨by rw [obsWeight_repeatedBSCChannel, hcTop]; norm_num, ?_⟩
  rw [postScore_repeatedBSCChannel (by norm_num) (by norm_num), hcTop, binomCountScore_def,
    binomLikeOne_def, binomLikeZero_def]; norm_num

private lemma psi_three_point_two_quarter_gt :
    rateDistortion (1 / 5) <
      infoFrontier (repeatedBSCChannel 3 (1 / 5) (by norm_num) (by norm_num)) (1 / 4) := by
  let W₃ := repeatedBSCChannel 3 (1 / 5) (by norm_num) (by norm_num)
  let xTop : Fin 3 → Bool := fun _ ↦ true
  obtain ⟨hwTop, hsTop⟩ := three_point_two_allTrue_stats
  let kQuarter : (Fin 3 → Bool) → ℝ := fun x ↦ if x = xTop then 25 / 26 else 0
  have hkQuarter : IsEncoder kQuarter := isEncoder_iff.mpr fun x ↦ by
    dsimp [kQuarter]; split_ifs <;> constructor <;> norm_num
  have hmass : encoderMass W₃ kQuarter = 1 / 4 := by
    rw [encoderMass_single_asymp, hwTop]; norm_num
  have hcontr : encoderContrast W₃ kQuarter = 63 / 260 := by
    rw [encoderContrast_single_asymp, hwTop, hsTop]; norm_num
  have hA_le := confidenceFrontier_le_self W₃ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have hmi_mono : miCurve (1 / 4) (63 / 260) ≤ infoFrontier W₃ (1 / 4) := by
    rw [infoFrontier_def]; refine miCurve_le_of_abs_le ?_ ?_
    · rw [abs_of_pos (by norm_num : (0 : ℝ) < 63 / 260),
        abs_of_nonneg (confidenceFrontier_nonneg W₃ (by norm_num) (by norm_num)), ← hcontr]
      exact encoderContrast_le_confidenceFrontier W₃ hkQuarter hmass
    · rw [abs_of_nonneg (confidenceFrontier_nonneg W₃ (by norm_num) (by norm_num))]
      exact le_min hA_le (hA_le.trans (by norm_num))
  have h3 := log_bounds_of_two_pow_sub_asymp (r := 3) (x := 1 / 4) 2
  have h13 := log_bounds_of_two_pow_sub_asymp (r := 13) (x := 3 / 16) 4
  have h129 := log_bounds_of_two_pow_sub_asymp (r := 129 / 130) (x := 1 / 130) 0
  have h64 := log_bounds_of_two_pow_sub_asymp (r := 64 / 65) (x := 1 / 65) 0
  have h66 := log_bounds_of_two_pow_sub_asymp (r := 66 / 65) (x := -1 / 65) 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h3 h13 h129 h64 h66
  norm_num at h3 h13 h129 h64 h66
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog130 : Real.log 130 = Real.log 2 + Real.log 5 + Real.log 13 := by
    rw [show (130 : ℝ) = (2 * 5) * 13 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have hmi_expand : miCurve (1 / 4) (63 / 260) =
      -(1 / 4 : ℝ) * Real.log (1 / 4) - (3 / 4 : ℝ) * Real.log (3 / 4) +
        (1 / 2 : ℝ) * ((1 / 130 : ℝ) * Real.log (1 / 130) + (129 / 130 : ℝ) * Real.log (129 / 130) +
          (32 / 65 : ℝ) * Real.log (32 / 65) + (33 / 65 : ℝ) * Real.log (33 / 65)) := by
    rw [miCurve_def, binEntropy_eq_neg_mul_log_asymp, binEntropy_eq_neg_mul_log_asymp,
      binEntropy_eq_neg_mul_log_asymp]; norm_num; ring
  rw [hmi_expand,
    show Real.log (1 / 4) = -2 * Real.log 2 by
      rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv, hlog4]; ring,
    show Real.log (3 / 4) = Real.log 3 - 2 * Real.log 2 by
      rw [Real.log_div (by norm_num) (by norm_num), hlog4],
    show Real.log (1 / 130) = -Real.log 130 by
      rw [show (1 / 130 : ℝ) = (130 : ℝ)⁻¹ by norm_num, Real.log_inv],
    hlog130,
    show Real.log (32 / 65) = Real.log (64 / 65) - Real.log 2 by
      rw [show (32 / 65 : ℝ) = (64 / 65) / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)],
    show Real.log (33 / 65) = Real.log (66 / 65) - Real.log 2 by
      rw [show (33 / 65 : ℝ) = (66 / 65) / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]]
    at hmi_mono
  linarith [hmi_mono, rateDistortion_one_fifth_bounds_asymp.2, Real.log_two_gt_d9,
    Real.log_two_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9,
    h3.1, h3.2, h13.1, h13.2, h129.1, h64.1, h66.1]

/-- **Section 6.3 non-monotonicity of the gap $q_{T,n} - q_{I,n}$**: at $\nu = 1/5$ and
$\varepsilon = 1/5$, the task cost stays flat between $n = 2$ and $n = 3$
($q_{T,2} = q_{T,3} = 17/50$) while the information cost strictly drops
($q_{I,3} < 1/4 < 300667/1000000 < q_{I,2}$), so $q_{T,2} - q_{I,2} < q_{T,3} - q_{I,3}$. -/
theorem repeatedBSCChannel_gap_not_monotone_two_three :
    let W₂ := repeatedBSCChannel 2 (1 / 5) (by norm_num) (by norm_num)
    let W₃ := repeatedBSCChannel 3 (1 / 5) (by norm_num) (by norm_num)
    taskOptTransport W₃ (1 / 5) = 17 / 50 ∧ infoOptTransport W₃ (1 / 5) < 1 / 4 ∧
      taskOptTransport W₂ (1 / 5) - infoOptTransport W₂ (1 / 5) <
        taskOptTransport W₃ (1 / 5) - infoOptTransport W₃ (1 / 5) := by
  intro W₂ W₃
  have h2 := repeatedBSCChannel_point_two_at_point_two
  have hsymm₃ := isSymmBinaryExperiment_repeatedBSCChannel (n := 3) (ν := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  have hr₃_le : bayesFloor W₃ ≤ 1 / 5 := by
    have hanti := bayesFloor_repeatedBSCChannel_antitone (1 / 5) (by norm_num) (by norm_num)
      (by norm_num : 2 ≤ 3); linarith [h2.2.2.2.1]
  let xTop : Fin 3 → Bool := fun _ ↦ true
  obtain ⟨hwTop, hsTop⟩ := three_point_two_allTrue_stats
  have hqT₃ : taskOptTransport W₃ (1 / 5) = 17 / 50 := by
    obtain ⟨hqT₃_mem, hqT₃_eq⟩ := taskOptTransport_mem_and_eq hsymm₃ hr₃_le (by norm_num)
    refine le_antisymm ?_ ?_
    · have hle := taskOptTransport_repeatedBSCChannel_antitone (n := 2) (by norm_num)
        (ν := 1 / 5) (ε := 1 / 5) (by norm_num) (by norm_num)
        (by linarith [h2.2.2.2.1]) (by norm_num); linarith [h2.2.2.2.2.1]
    · by_contra hlt; push Not at hlt
      let kStar := thresholdKernel W₃ (scoreOrder W₃) (taskOptTransport W₃ (1 / 5))
      have hkStar := isEncoder_thresholdKernel W₃ (scoreOrder W₃) (taskOptTransport W₃ (1 / 5))
      have hmass := encoderMass_thresholdKernel W₃ (scoreOrder W₃) hqT₃_mem.1
        (hqT₃_mem.2.trans (by norm_num))
      have hcontr : encoderContrast W₃ kStar = 3 / 10 := by
        rw [encoderContrast_thresholdKernel_scoreOrder, hqT₃_eq]; norm_num
      have hscore_le : ∀ x : Fin 3 → Bool, x ≠ xTop → postScore W₃ x ≤ 3 / 5 := fun x hx ↦ by
        have hj_lt : hammingCount x < 3 := lt_of_le_of_ne (hammingCount_le x) fun heq ↦
          hx (eq_allTrue_of_hammingCount_eq_asymp heq)
        rw [postScore_repeatedBSCChannel (by norm_num) (by norm_num), binomCountScore_def,
          binomLikeOne_def, binomLikeZero_def]
        generalize hammingCount x = j at hj_lt ⊢
        interval_cases j <;> norm_num
      have hcontr_ub : encoderContrast W₃ kStar ≤
          obsWeight W₃ xTop * postScore W₃ xTop * kStar xTop +
            (3 / 5) * (taskOptTransport W₃ (1 / 5) - obsWeight W₃ xTop * kStar xTop) := by
        rw [encoderContrast_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xTop)]
        have hrest_le : (∑ x ∈ Finset.univ.erase xTop, obsWeight W₃ x * postScore W₃ x * kStar x) ≤
            (3 / 5) * ∑ x ∈ Finset.univ.erase xTop, obsWeight W₃ x * kStar x := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x hx ↦ ?_
          calc obsWeight W₃ x * postScore W₃ x * kStar x
              = postScore W₃ x * (obsWeight W₃ x * kStar x) := by ring
            _ ≤ (3 / 5) * (obsWeight W₃ x * kStar x) :=
                mul_le_mul_of_nonneg_right (hscore_le x (Finset.mem_erase.mp hx).1)
                  (mul_nonneg (obsWeight_nonneg W₃ x) (hkStar.nonneg x))
        rw [encoderMass_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xTop)] at hmass
        linarith
      rw [hwTop, hsTop, hcontr] at hcontr_ub
      have hk_le : kStar xTop ≤ 1 := hkStar.le_one xTop; linarith
  have hqI₃_lt : infoOptTransport W₃ (1 / 5) < 1 / 4 := by
    have h0_le : infoFrontier W₃ 0 ≤ rateDistortion (1 / 5) := by
      rw [infoFrontier_zero]; exact (rateDistortion_pos ⟨by norm_num, by norm_num⟩).le
    obtain ⟨q', hq'_mem, hq'_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (continuous_infoFrontier W₃).continuousOn ⟨h0_le, psi_three_point_two_quarter_gt.le⟩
    have hq'_lt : q' < 1 / 4 := lt_of_le_of_ne hq'_mem.2 fun heq ↦ by
      rw [heq] at hq'_eq; linarith [psi_three_point_two_quarter_gt]
    have hle : infoOptTransport W₃ (1 / 5) ≤ q' := by
      rw [infoOptTransport_def]
      refine csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ ⟨⟨hq'_mem.1, hq'_mem.2.trans (by norm_num)⟩, ?_⟩
      rw [minTargetInfo_eq_rateDistortion hsymm₃ hr₃_le (by norm_num), hq'_eq]
    exact hle.trans_lt hq'_lt
  exact ⟨hqT₃, hqI₃_lt, by linarith [h2.2.2.2.2.1, h2.2.2.2.2.2.1]⟩

private lemma hammingCount_snoc {n : ℕ} (x₀ : Fin n → Bool) (b : Bool) :
    hammingCount (snocBool x₀ b) = hammingCount x₀ + if b = true then 1 else 0 := by
  have hbi : (Finset.univ.filter fun i : Fin (n + 1) ↦ snocBool x₀ b i = true) =
      ((Finset.univ.filter fun i : Fin n ↦ x₀ i = true).map
        ⟨Fin.castSucc, Fin.castSucc_injective n⟩) ∪ (if b = true then {Fin.last n} else ∅) := by
    ext i; refine Fin.lastCases ?_ ?_ i
    · cases b <;> simp [snocBool_last]
    · intro j; split_ifs <;> simp [snocBool_castSucc, Fin.castSucc_ne_last]
  have hdisj : Disjoint
      ((Finset.univ.filter fun i : Fin n ↦ x₀ i = true).map
        ⟨Fin.castSucc, Fin.castSucc_injective n⟩) (if b = true then {Fin.last n} else ∅) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    rcases Finset.mem_map.mp hi1 with ⟨j, _, rfl⟩
    split_ifs at hi2 with hb
    · exact Fin.castSucc_ne_last j (Finset.mem_singleton.mp hi2)
    · exact Finset.notMem_empty _ hi2
  rw [hammingCount_def, hammingCount_def, hbi, Finset.card_union_of_disjoint hdisj,
    Finset.card_map]; split_ifs <;> simp

private lemma binom_variance_identity (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    (∑ x : Fin n → Bool, (repeatedBSCChannel n ν hν0 hν1 false x).toReal *
      ((hammingCount x : ℝ) - (n : ℝ) * ν) ^ 2) = (n : ℝ) * ν * (1 - ν) := by
  have hmean : ∀ m : ℕ, (∑ x₀ : Fin m → Bool, (repeatedBSCChannel m ν hν0 hν1 false x₀).toReal *
      ((hammingCount x₀ : ℝ) - (m : ℝ) * ν)) = 0 := fun m ↦ by
    induction m with
    | zero => simp [hammingCount_def]
    | succ k ihk =>
        rw [← (snocBoolEquiv k).sum_comp, Fintype.sum_prod_type]
        refine (Finset.sum_congr rfl fun z _ ↦ ?_).trans ihk
        rw [Fintype.sum_bool]
        simp only [snocBoolEquiv_apply, toReal_repeatedBSCChannel_snoc, hammingCount_snoc,
          ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true, Nat.cast_add,
          Nat.cast_one, Nat.cast_zero]
        ring
  induction n with
  | zero => simp [hammingCount_def]
  | succ n ih =>
      rw [← (snocBoolEquiv n).sum_comp, Fintype.sum_prod_type]
      calc ∑ x₀ : Fin n → Bool, ∑ b : Bool,
            (repeatedBSCChannel (n + 1) ν hν0 hν1 false (snocBoolEquiv n (x₀, b))).toReal *
              ((hammingCount (snocBoolEquiv n (x₀, b)) : ℝ) - ((n + 1 : ℕ) : ℝ) * ν) ^ 2
          = ∑ x₀ : Fin n → Bool,
              ((repeatedBSCChannel n ν hν0 hν1 false x₀).toReal *
                ((hammingCount x₀ : ℝ) - (n : ℝ) * ν) ^ 2 +
              (repeatedBSCChannel n ν hν0 hν1 false x₀).toReal * (ν * (1 - ν))) := by
            refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
            rw [Fintype.sum_bool]
            simp only [snocBoolEquiv_apply, toReal_repeatedBSCChannel_snoc, hammingCount_snoc,
              ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true, Nat.cast_add,
              Nat.cast_one, Nat.cast_zero]
            ring
        _ = ((n + 1 : ℕ) : ℝ) * ν * (1 - ν) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul,
              sum_toReal_pmf_asymp (repeatedBSCChannel n ν hν0 hν1 false), one_mul, ih,
              Nat.cast_add, Nat.cast_one]
            ring

/-- **Section 6.3 asymptotic Bayes error convergence**: for fixed $0 < \nu < 1 / 2$, the
all-observation Bayes error floor $r_n$ converges to $0$ as $n \to \infty$ (via Chebyshev's
inequality on $\mathrm{Bin}(n, \nu)$). -/
theorem tendsto_bayesFloor_repeatedBSCChannel {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    Tendsto (fun n : ℕ ↦ bayesFloor (repeatedBSCChannel n ν (by linarith) (by linarith)))
      atTop (nhds 0) := by
  classical
  have hν_le : ν ≤ 1 := by linarith
  let c := ν * (1 - ν) / (1 / 2 - ν) ^ 2
  refine squeeze_zero' (g := fun n : ℕ ↦ c / (n : ℝ))
    (Eventually.of_forall fun _ ↦ bayesFloor_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with n hn
  let W := repeatedBSCChannel n ν hν0.le hν_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgap_pos : 0 < 1 / 2 - ν := sub_pos.mpr hν1
  have hr_le_tail : bayesFloor W ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ n ≤ 2 * hammingCount x),
        (W false x).toReal := by
    rw [bayesFloor_repeatedBSCChannel n hν0 hν1,
      ← sum_filter_hammingCount_toReal_false_asymp (P := fun j ↦ n < 2 * j) hν0.le hν_le,
      ← sum_filter_hammingCount_toReal_false_asymp (P := fun j ↦ 2 * j = n) hν0.le hν_le]
    have hunion : (Finset.univ.filter fun x : Fin n → Bool ↦ n ≤ 2 * hammingCount x) =
        (Finset.univ.filter fun x : Fin n → Bool ↦ n < 2 * hammingCount x) ∪
          (Finset.univ.filter fun x : Fin n → Bool ↦ 2 * hammingCount x = n) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.univ.filter fun x : Fin n → Bool ↦ n < 2 * hammingCount x)
        (Finset.univ.filter fun x : Fin n → Bool ↦ 2 * hammingCount x = n) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2; omega
    have hnonneg : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ 2 * hammingCount x = n),
        (W false x).toReal := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    rw [hunion, Finset.sum_union hdisj]; linarith
  have hcheb : ((n : ℝ) * (1 / 2 - ν)) ^ 2 *
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ n ≤ 2 * hammingCount x),
        (W false x).toReal) ≤ (n : ℝ) * ν * (1 - ν) := by
    rw [Finset.mul_sum, ← binom_variance_identity n ν hν0.le hν_le]
    calc ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ n ≤ 2 * hammingCount x),
          ((n : ℝ) * (1 / 2 - ν)) ^ 2 * (W false x).toReal
        ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ n ≤ 2 * hammingCount x),
            (W false x).toReal * ((hammingCount x : ℝ) - (n : ℝ) * ν) ^ 2 := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hcast : (n : ℝ) ≤ 2 * (hammingCount x : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hx).2
          have hsub_le : (n : ℝ) * (1 / 2 - ν) ≤ (hammingCount x : ℝ) - (n : ℝ) * ν := by linarith
          rw [mul_comm _ (W false x).toReal]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg hn_pos.le hgap_pos.le) hsub_le 2) ENNReal.toReal_nonneg
      _ ≤ ∑ x : Fin n → Bool,
            (W false x).toReal * ((hammingCount x : ℝ) - (n : ℝ) * ν) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun x _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hsq_pos : 0 < ((n : ℝ) * (1 / 2 - ν)) ^ 2 := sq_pos_of_pos (mul_pos hn_pos hgap_pos)
  have hdiv : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ n ≤ 2 * hammingCount x),
      (W false x).toReal) ≤ ((n : ℝ) * ν * (1 - ν)) / ((n : ℝ) * (1 / 2 - ν)) ^ 2 := by
    rw [le_div_iff₀' hsq_pos]; exact hcheb
  exact hr_le_tail.trans (hdiv.trans_eq (by dsimp [c]; field_simp))

/-- Universal task-transport lower bound $1 / 2 - \varepsilon \le q_T(\varepsilon)$ for any
informative symmetric experiment. -/
theorem half_sub_le_taskOptTransport {D : Type*} [Fintype D]
    {W : DiscreteChannel Bool D} {T : D → D} (h : IsSymmBinaryExperiment W T)
    {ε : ℝ} (hε_lo : bayesFloor W ≤ ε) :
    1 / 2 - ε ≤ taskOptTransport W ε := by
  have hne : {q ∈ Icc (0 : ℝ) (1 / 2) | 1 / 2 - ε ≤ confidenceFrontier W q}.Nonempty :=
    ⟨1 / 2, ⟨by norm_num, le_rfl⟩, by rw [confidenceFrontier_half h, bayesFloor_def] at *; linarith⟩
  rw [taskOptTransport_def]
  refine le_csInf hne fun q hq ↦ ?_
  have hle := confidenceFrontier_le_self W hq.1.1 (hq.1.2.trans (by norm_num)); linarith [hq.2]

/-- Universal information-transport lower bound $q_\varepsilon \le q_I(\varepsilon)$ for any
informative symmetric experiment. -/
theorem directInfoOptCost_le_infoOptTransport {D : Type*} [Fintype D]
    {W : DiscreteChannel Bool D} {T : D → D} (h : IsSymmBinaryExperiment W T)
    {ε : ℝ} (hε_lo : bayesFloor W ≤ ε) (hε_hi : ε ≤ 1 / 2) :
    directInfoOptCost ε ≤ infoOptTransport W ε := by
  obtain ⟨hqI_mem, hqI_eq⟩ := infoOptTransport_mem_and_eq h hε_lo hε_hi
  have hqI_le1 : infoOptTransport W ε ≤ 1 := hqI_mem.2.trans (by norm_num)
  have hA_le : |confidenceFrontier W (infoOptTransport W ε)| ≤ infoOptTransport W ε := by
    rw [abs_of_nonneg (confidenceFrontier_nonneg W hqI_mem.1 hqI_le1)]
    exact confidenceFrontier_le_self W hqI_mem.1 hqI_le1
  have hle : rateDistortion ε ≤ directInfoBoundary (infoOptTransport W ε) := by
    rw [← hqI_eq, infoFrontier_def]; exact miCurve_le_directInfoBoundary hqI_mem.2 hA_le
  exact directInfoOptCost_le_of_rateDistortion_le ⟨(bayesFloor_nonneg W).trans hε_lo, hε_hi⟩
    hqI_mem hle

private lemma directInfoBoundary_nine_fortieths_lt :
    directInfoBoundary (9 / 40) < rateDistortion (1 / 5) := by
  have h3 := log_bounds_of_two_pow_sub_asymp (r := 3) (x := 1 / 4) 2
  have h31 := log_bounds_of_two_pow_sub_asymp (r := 31 / 32) (x := 1 / 32) 0
  have h11 := log_bounds_of_two_pow_sub_asymp (r := 11 / 12) (x := 1 / 12) 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h3 h31 h11
  norm_num at h3 h31 h11
  have hlog9_40 : Real.log (9 / 40) = 2 * Real.log 3 - 3 * Real.log 2 - Real.log 5 := by
    rw [show (9 / 40 : ℝ) = (3 : ℝ) ^ (2 : ℕ) / ((2 : ℝ) ^ (3 : ℕ) * 5) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
      Real.log_pow, Real.log_pow]; norm_num; ring
  have hlog31_40 : Real.log (31 / 40) = Real.log (31 / 32) + 2 * Real.log 2 - Real.log 5 := by
    rw [show (31 / 40 : ℝ) = (31 / 32) * (2 : ℝ) ^ (2 : ℕ) / 5 by norm_num,
      Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]; norm_num
  have hlog9_20 : Real.log (9 / 20) = 2 * Real.log 3 - 2 * Real.log 2 - Real.log 5 := by
    rw [show (9 / 20 : ℝ) = (3 : ℝ) ^ (2 : ℕ) / ((2 : ℝ) ^ (2 : ℕ) * 5) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
      Real.log_pow, Real.log_pow]; norm_num; ring
  have hlog11_20 : Real.log (11 / 20) = Real.log (11 / 12) + Real.log 3 - Real.log 5 := by
    rw [show (11 / 20 : ℝ) = (11 / 12) * 3 / 5 by norm_num,
      Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hphi : directInfoBoundary (9 / 40) =
      -(9 / 40 : ℝ) * Real.log (9 / 40) - (31 / 40 : ℝ) * Real.log (31 / 40) +
        (1 / 2 : ℝ) * ((9 / 20 : ℝ) * Real.log (9 / 20) +
          (11 / 20 : ℝ) * Real.log (11 / 20)) := by
    rw [directInfoBoundary_def, binEntropy_eq_neg_mul_log_asymp, binEntropy_eq_neg_mul_log_asymp]
    norm_num; ring
  rw [hphi, hlog9_40, hlog31_40, hlog9_20, hlog11_20]
  linarith [rateDistortion_one_fifth_bounds_asymp.1, Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9, h3.1, h3.2, h31.1, h31.2, h11.1, h11.2]

private lemma sum_obsWeight_hammingCount_mul_asymp {n : ℕ} {ν : ℝ}
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (f : ℕ → ℝ) :
    (∑ x : Fin n → Bool, obsWeight (repeatedBSCChannel n ν hν0 hν1) x * f (hammingCount x)) =
      ∑ j ∈ Finset.range (n + 1), binomCountWeight n ν j * f j := by
  have hmap : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)),
      hammingCount x ∈ Finset.range (n + 1) :=
    fun x _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingCount_le x))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ hammingCount x = j),
      obsWeight (repeatedBSCChannel n ν hν0 hν1) x * f (hammingCount x) =
        obsWeight (repeatedBSCChannel n ν hν0 hν1) x * f j := fun x hx ↦ by
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, sum_obsWeight_hammingCount_eq]

private lemma sum_obsWeight_mul_postScore_hammingCount_mul_asymp {n : ℕ} {ν : ℝ}
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (f : ℕ → ℝ) :
    (∑ x : Fin n → Bool, obsWeight (repeatedBSCChannel n ν hν0 hν1) x *
        postScore (repeatedBSCChannel n ν hν0 hν1) x * f (hammingCount x)) =
      ∑ j ∈ Finset.range (n + 1),
        ((binomLikeOne n ν j - binomLikeZero n ν j) / 2) * f j := by
  have hmap : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)),
      hammingCount x ∈ Finset.range (n + 1) :=
    fun x _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingCount_le x))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ hammingCount x = j),
      obsWeight (repeatedBSCChannel n ν hν0 hν1) x *
          postScore (repeatedBSCChannel n ν hν0 hν1) x * f (hammingCount x) =
        (((1 - ν) ^ j * ν ^ (n - j) - ν ^ j * (1 - ν) ^ (n - j)) / 2) * f j := by
    intro x hx
    have hxj := (Finset.mem_filter.mp hx).2
    rw [obsWeight_mul_postScore, toReal_repeatedBSCChannel_true,
      toReal_repeatedBSCChannel_false, hxj]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_hammingCount_eq, nsmul_eq_mul,
    binomLikeOne_def, binomLikeZero_def]
  ring

/-- **Section 6.3 decrease of the representation gap between $n = 3$ and $n = 4$**:
at $\nu = 1/5$ and $\varepsilon = 1/5$, $q_{T,4} = 393/1250$ and
$9/40 < q_{1/5} \le q_{I,4}$, so $q_{T,4} - q_{I,4} < q_{T,3} - q_{I,3}$. -/
theorem repeatedBSCChannel_gap_not_monotone_three_four :
    let W₃ := repeatedBSCChannel 3 (1 / 5) (by norm_num) (by norm_num)
    let W₄ := repeatedBSCChannel 4 (1 / 5) (by norm_num) (by norm_num)
    taskOptTransport W₄ (1 / 5) = 393 / 1250 ∧ 9 / 40 < infoOptTransport W₄ (1 / 5) ∧
      taskOptTransport W₄ (1 / 5) - infoOptTransport W₄ (1 / 5) <
        taskOptTransport W₃ (1 / 5) - infoOptTransport W₃ (1 / 5) := by
  intro W₃ W₄
  have h23 := repeatedBSCChannel_gap_not_monotone_two_three
  have h2 := repeatedBSCChannel_point_two_at_point_two
  have hsymm₄ := isSymmBinaryExperiment_repeatedBSCChannel (n := 4) (ν := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  have hr₄_le : bayesFloor W₄ ≤ 1 / 5 := by
    have hanti := bayesFloor_repeatedBSCChannel_antitone (1 / 5) (by norm_num) (by norm_num)
      (by norm_num : 2 ≤ 4); linarith [h2.2.2.2.1]
  let f₄ : ℕ → ℝ := fun j ↦ if j = 4 then 1 else if j = 3 then 1 / 2 else 0
  let k₄ : (Fin 4 → Bool) → ℝ := fun x ↦ f₄ (hammingCount x)
  have hk₄ : IsEncoder k₄ := isEncoder_iff.mpr fun x ↦ by
    dsimp [k₄, f₄]; split_ifs <;> constructor <;> norm_num
  have hmass₄ : encoderMass W₄ k₄ = 393 / 1250 := by
    rw [encoderMass_def, sum_obsWeight_hammingCount_mul_asymp (by norm_num) (by norm_num) f₄]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, binomCountWeight_def,
      binomLikeOne_def, binomLikeZero_def, f₄]
    norm_num
  have hcontr₄ : encoderContrast W₄ k₄ = 3 / 10 := by
    rw [encoderContrast_def,
      sum_obsWeight_mul_postScore_hammingCount_mul_asymp (by norm_num) (by norm_num) f₄]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, binomLikeOne_def, binomLikeZero_def,
      f₄]
    norm_num
  let xTop : Fin 4 → Bool := fun _ ↦ true
  have hcTop : hammingCount xTop = 4 := by simp [hammingCount_def, xTop]
  have hwTop : obsWeight W₄ xTop = 257 / 1250 := by
    rw [obsWeight_repeatedBSCChannel, hcTop]; norm_num
  have hsTop : postScore W₄ xTop = 255 / 257 := by
    rw [postScore_repeatedBSCChannel (by norm_num) (by norm_num), hcTop, binomCountScore_def,
      binomLikeOne_def, binomLikeZero_def]; norm_num
  have hqT₄ : taskOptTransport W₄ (1 / 5) = 393 / 1250 := by
    obtain ⟨hqT₄_mem, hqT₄_eq⟩ :=
      taskOptTransport_mem_and_eq hsymm₄ hr₄_le (by norm_num)
    refine le_antisymm ?_ ?_
    · let K₄ := encoderChannel k₄ hk₄
      have hK₄_feas : K₄ ∈ taskFeasible W₄ (1 / 5) := by
        rw [mem_taskFeasible_iff, bayesRisk_encoderChannel, bayesRiskKernel_def, hcontr₄]
        norm_num
      rw [taskOptTransport_eq_sInf_taskFeasible hsymm₄ hr₄_le (by norm_num)]
      refine csInf_le ⟨0, ?_⟩
        ⟨K₄, hK₄_feas, by rw [encoderProb_encoderChannel, hmass₄]⟩
      rintro _ ⟨K, _, rfl⟩; exact encoderMass_nonneg W₄ (isEncoder_encoderProb K)
    · by_contra hlt; push Not at hlt
      let kStar := thresholdKernel W₄ (scoreOrder W₄) (taskOptTransport W₄ (1 / 5))
      have hkStar :=
        isEncoder_thresholdKernel W₄ (scoreOrder W₄) (taskOptTransport W₄ (1 / 5))
      have hmass := encoderMass_thresholdKernel W₄ (scoreOrder W₄) hqT₄_mem.1
        (hqT₄_mem.2.trans (by norm_num))
      have hcontr : encoderContrast W₄ kStar = 3 / 10 := by
        rw [encoderContrast_thresholdKernel_scoreOrder, hqT₄_eq]; norm_num
      have hscore_le :
          ∀ x : Fin 4 → Bool, x ≠ xTop → postScore W₄ x ≤ 15 / 17 := fun x hx ↦ by
        have hj_lt : hammingCount x < 4 := lt_of_le_of_ne (hammingCount_le x) fun heq ↦
          hx (eq_allTrue_of_hammingCount_eq_asymp heq)
        rw [postScore_repeatedBSCChannel (by norm_num) (by norm_num), binomCountScore_def,
          binomLikeOne_def, binomLikeZero_def]
        generalize hammingCount x = j at hj_lt ⊢
        interval_cases j <;> simp only [Nat.choose] <;> norm_num
      have hcontr_ub : encoderContrast W₄ kStar ≤
          obsWeight W₄ xTop * postScore W₄ xTop * kStar xTop +
            (15 / 17) * (taskOptTransport W₄ (1 / 5) - obsWeight W₄ xTop * kStar xTop) := by
        rw [encoderContrast_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xTop)]
        have hrest_le :
            (∑ x ∈ Finset.univ.erase xTop, obsWeight W₄ x * postScore W₄ x * kStar x) ≤
              (15 / 17) * ∑ x ∈ Finset.univ.erase xTop, obsWeight W₄ x * kStar x := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x hx ↦ ?_
          calc obsWeight W₄ x * postScore W₄ x * kStar x
              = postScore W₄ x * (obsWeight W₄ x * kStar x) := by ring
            _ ≤ (15 / 17) * (obsWeight W₄ x * kStar x) :=
                mul_le_mul_of_nonneg_right (hscore_le x (Finset.mem_erase.mp hx).1)
                  (mul_nonneg (obsWeight_nonneg W₄ x) (hkStar.nonneg x))
        rw [encoderMass_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xTop)] at hmass
        linarith
      rw [hwTop, hsTop, hcontr] at hcontr_ub
      have hk_le : kStar xTop ≤ 1 := hkStar.le_one xTop; linarith
  have hqI_dir_gt : 9 / 40 < directInfoOptCost (1 / 5) := by
    have hmem := directInfoOptCost_mem_Ioo (ε := 1 / 5) (by norm_num) (by norm_num)
    by_contra hle; push Not at hle
    have hmono := directInfoBoundary_strictMonoOn.monotoneOn
      ⟨hmem.1.le, hmem.2.le⟩ ⟨by norm_num, by norm_num⟩ hle
    rw [directInfoBoundary_directInfoOptCost ⟨by norm_num, by norm_num⟩] at hmono
    linarith [directInfoBoundary_nine_fortieths_lt]
  have hqI₄_gt : 9 / 40 < infoOptTransport W₄ (1 / 5) :=
    hqI_dir_gt.trans_le (directInfoOptCost_le_infoOptTransport hsymm₄ hr₄_le (by norm_num))
  exact ⟨hqT₄, hqI₄_gt, by linarith [h23.1, h23.2.1]⟩

/-- **Section 6.3 and Section 11 full non-monotonicity of the gap $q_{T,n} - q_{I,n}$**:
at $\nu = 1/5$ and $\varepsilon = 1/5$, the transport gap increases from $n = 2$ to $n = 3$
and decreases from $n = 3$ to $n = 4$; hence $n \mapsto q_{T,n}(1/5) - q_{I,n}(1/5)$ is neither
monotone nor antitone. -/
theorem repeatedBSCChannel_gap_not_monotone :
    let gap : ℕ → ℝ := fun n ↦
      taskOptTransport (repeatedBSCChannel n (1 / 5) (by norm_num) (by norm_num)) (1 / 5) -
        infoOptTransport (repeatedBSCChannel n (1 / 5) (by norm_num) (by norm_num)) (1 / 5)
    ¬ Monotone gap ∧ ¬ Antitone gap ∧ gap 2 < gap 3 ∧ gap 4 < gap 3 := by
  intro gap
  have h23 := repeatedBSCChannel_gap_not_monotone_two_three
  have h34 := repeatedBSCChannel_gap_not_monotone_three_four
  refine ⟨fun hmono ↦ ?_, fun hanti ↦ ?_, h23.2.2, h34.2.2⟩
  · have := hmono (by norm_num : 3 ≤ 4)
    linarith [h34.2.2]
  · have := hanti (by norm_num : 2 ≤ 3)
    linarith [h23.2.2]

/-- Majority-thinning lower bound on the contrast frontier for any informative symmetric experiment:
$A_*(q) \ge (1 - 2 r) q$ for $q \in [0, 1 / 2]$. -/
theorem one_sub_two_mul_bayesFloor_mul_le_confidenceFrontier {D : Type*} [Fintype D]
    {W : DiscreteChannel Bool D} {T : D → D} (h : IsSymmBinaryExperiment W T)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    (1 - 2 * bayesFloor W) * q ≤ confidenceFrontier W q := by
  let kThin : D → ℝ := fun d ↦ (2 * q) * bayesOptimalEncoder W d
  have hkThin : IsEncoder kThin := isEncoder_iff.mpr fun d ↦
    ⟨mul_nonneg (by linarith) ((isEncoder_bayesOptimalEncoder W).nonneg d), by
      calc (2 * q) * bayesOptimalEncoder W d ≤ 1 * 1 :=
            mul_le_mul (by linarith) ((isEncoder_bayesOptimalEncoder W).le_one d)
              ((isEncoder_bayesOptimalEncoder W).nonneg d) zero_le_one
        _ = 1 := one_mul 1⟩
  have hmass : encoderMass W kThin = q := by
    rw [encoderMass_def]; dsimp [kThin]
    simp_rw [show ∀ d : D, obsWeight W d * ((2 * q) * bayesOptimalEncoder W d) =
        (2 * q) * (obsWeight W d * bayesOptimalEncoder W d) from fun _ ↦ by ring,
      ← Finset.mul_sum, ← encoderMass_def, encoderMass_bayesOptimalEncoder_of_symm h]; ring
  have hcontr : encoderContrast W kThin = (1 - 2 * bayesFloor W) * q := by
    rw [encoderContrast_def]; dsimp [kThin]
    simp_rw [show ∀ d : D, obsWeight W d * postScore W d * ((2 * q) * bayesOptimalEncoder W d) =
        (2 * q) * (obsWeight W d * postScore W d * bayesOptimalEncoder W d) from fun _ ↦ by ring,
      ← Finset.mul_sum, ← encoderContrast_def, encoderContrast_bayesOptimalEncoder,
      bayesFloor_def]; ring
  rw [← hcontr]; exact encoderContrast_le_confidenceFrontier W hkThin hmass

/-- Majority-thinning lower bound on the information frontier for any informative symmetric
experiment: $\Psi(q) \ge \Psi_r(q)$ for $q \in [0, 1 / 2]$. -/
theorem bscFrontier_bayesFloor_le_infoFrontier {D : Type*} [Fintype D]
    {W : DiscreteChannel Bool D} {T : D → D} (h : IsSymmBinaryExperiment W T)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    bscFrontier (bayesFloor W) q ≤ infoFrontier W q := by
  rw [bscFrontier_eq_miCurve, infoFrontier_def]
  have hr0 : 0 ≤ bayesFloor W := bayesFloor_nonneg W
  have hr_lt : bayesFloor W < 1 / 2 := bayesFloor_lt_half h
  have h1 : 0 ≤ (1 - 2 * bayesFloor W) * q := mul_nonneg (by linarith) hq0
  have h2 := one_sub_two_mul_bayesFloor_mul_le_confidenceFrontier h hq0 hq1
  refine miCurve_le_of_abs_le ?_ ?_
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
  · rw [abs_of_nonneg (h1.trans h2)]
    exact le_min (confidenceFrontier_le_self W hq0 (hq1.trans (by norm_num)))
      (confidenceFrontier_le_one_sub h hq0 (hq1.trans (by norm_num)))

/-- Majority-thinning upper bound on `taskOptTransport W ε`: for $r < \varepsilon \le 1 / 2$,
$q_T(\varepsilon) \le \frac{1/2 - \varepsilon}{1 - 2r}$. -/
theorem taskOptTransport_le_half_sub_div {D : Type*} [Fintype D]
    {W : DiscreteChannel Bool D} {T : D → D} (h : IsSymmBinaryExperiment W T)
    {ε : ℝ} (hr : bayesFloor W < ε) (hε : ε ≤ 1 / 2) :
    taskOptTransport W ε ≤ (1 / 2 - ε) / (1 - 2 * bayesFloor W) := by
  have hr_lt : bayesFloor W < 1 / 2 := bayesFloor_lt_half h
  have hden : 0 < 1 - 2 * bayesFloor W := by linarith
  let q₀ := (1 / 2 - ε) / (1 - 2 * bayesFloor W)
  have hq₀0 : 0 ≤ q₀ := div_nonneg (sub_nonneg.mpr hε) hden.le
  have hq₀_half : q₀ ≤ 1 / 2 := by dsimp [q₀]; rw [div_le_iff₀ hden]; linarith
  have hA : 1 / 2 - ε ≤ confidenceFrontier W q₀ := by
    have hmul : (1 - 2 * bayesFloor W) * q₀ = 1 / 2 - ε := mul_div_cancel₀ _ hden.ne'
    linarith [one_sub_two_mul_bayesFloor_mul_le_confidenceFrontier h hq₀0 hq₀_half]
  rw [taskOptTransport_def]
  exact csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ ⟨⟨hq₀0, hq₀_half⟩, hA⟩

/-- **Section 6.3 asymptotic task-transport convergence**: for fixed $0 < \nu < 1 / 2$ and
$0 < \varepsilon < 1 / 2$, $q_{T,n}(\varepsilon) \to 1 / 2 - \varepsilon$ as $n \to \infty$. -/
theorem tendsto_taskOptTransport_repeatedBSCChannel {ν ε : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Tendsto (fun n : ℕ ↦
        taskOptTransport (repeatedBSCChannel n ν (by linarith) (by linarith)) ε)
      atTop (nhds (1 / 2 - ε)) := by
  have hν_le : ν ≤ 1 := by linarith
  have hr_tendsto := tendsto_bayesFloor_repeatedBSCChannel hν0 hν1
  have hden_tendsto : Tendsto
      (fun n : ℕ ↦ 1 - 2 * bayesFloor (repeatedBSCChannel n ν hν0.le hν_le)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hr_tendsto.const_mul 2)
  have hub_tendsto : Tendsto (fun n : ℕ ↦
      (1 / 2 - ε) / (1 - 2 * bayesFloor (repeatedBSCChannel n ν hν0.le hν_le)))
      atTop (nhds (1 / 2 - ε)) := by
    change Tendsto ((fun _ : ℕ ↦ 1 / 2 - ε) /
      fun n : ℕ ↦ 1 - 2 * bayesFloor (repeatedBSCChannel n ν hν0.le hν_le)) atTop (nhds (1 / 2 - ε))
    simpa using (tendsto_const_nhds (x := 1 / 2 - ε)).div hden_tendsto one_ne_zero
  have hev := hr_tendsto.eventually (gt_mem_nhds hε0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tendsto ?_ ?_
  · filter_upwards [hev, eventually_ge_atTop 1] with n hlt hn
    exact half_sub_le_taskOptTransport (isSymmBinaryExperiment_repeatedBSCChannel hn hν0 hν1) hlt.le
  · filter_upwards [hev, eventually_ge_atTop 1] with n hlt hn
    exact taskOptTransport_le_half_sub_div
      (isSymmBinaryExperiment_repeatedBSCChannel hn hν0 hν1) hlt hε1.le

/-- **Section 6.3 asymptotic information-transport convergence**: for fixed $0 < \nu < 1 / 2$ and
$0 < \varepsilon < 1 / 2$, $q_{I,n}(\varepsilon) \to q_\varepsilon$ as $n \to \infty$. -/
theorem tendsto_infoOptTransport_repeatedBSCChannel {ν ε : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Tendsto (fun n : ℕ ↦
        infoOptTransport (repeatedBSCChannel n ν (by linarith) (by linarith)) ε)
      atTop (nhds (directInfoOptCost ε)) := by
  have hν_le : ν ≤ 1 := by linarith
  have hr_tendsto := tendsto_bayesFloor_repeatedBSCChannel hν0 hν1
  let qε := directInfoOptCost ε; have hqε_mem := directInfoOptCost_mem_Ioo hε0 hε1
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [hr_tendsto.eventually (gt_mem_nhds hε0), eventually_ge_atTop 1] with n hlt hn
    exact ha.trans_le (directInfoOptCost_le_infoOptTransport
      (isSymmBinaryExperiment_repeatedBSCChannel hn hν0 hν1) hlt.le hε1.le)
  · let q' := (qε + min b (1 / 2)) / 2
    have hqε_lt_min : qε < min b (1 / 2) := lt_min hb hqε_mem.2
    have hqε_lt_q' : qε < q' := by dsimp [q']; linarith
    have hq'_lt_half : q' < 1 / 2 := by dsimp [q']; linarith [min_le_right b (1 / 2)]
    have hqε_Icc : qε ∈ Icc (0 : ℝ) (1 / 2) := ⟨hqε_mem.1.le, hqε_mem.2.le⟩
    have hq'_Icc : q' ∈ Icc (0 : ℝ) (1 / 2) := ⟨hqε_mem.1.le.trans hqε_lt_q'.le, hq'_lt_half.le⟩
    have hphi_lt : rateDistortion ε < bscFrontier 0 q' := by
      rw [← directInfoBoundary_directInfoOptCost ⟨hε0.le, hε1.le⟩, bscFrontier_zero_left]
      exact directInfoBoundary_strictMonoOn hqε_Icc hq'_Icc hqε_lt_q'
    have hcont := (continuous_bscFrontier_left q').continuousAt (x := 0)
    have hev_bsc := hr_tendsto.eventually (hcont.preimage_mem_nhds (lt_mem_nhds hphi_lt))
    filter_upwards [hev_bsc, hr_tendsto.eventually (gt_mem_nhds hε0),
      eventually_ge_atTop 1] with n hbsc hlt hn
    have hsymm := isSymmBinaryExperiment_repeatedBSCChannel hn hν0 hν1
    have hmin := minTargetInfo_eq_rateDistortion hsymm hlt.le hε1.le
    have hpsi_ge := bscFrontier_bayesFloor_le_infoFrontier hsymm hq'_Icc.1 hq'_Icc.2
    have hqI_le : infoOptTransport (repeatedBSCChannel n ν hν0.le hν_le) ε ≤ q' := by
      rw [infoOptTransport_def]
      exact csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ ⟨hq'_Icc, by linarith⟩
    exact hqI_le.trans_lt (by dsimp [q']; linarith [min_le_left b (1 / 2)])

end SampleDependenceAndAsymptotics

end Papers.arxiv_2610_00291

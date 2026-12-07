module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11523.CountMeanSketch
public import Papers.arxiv_2603_11523.OptimalityAchievability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_11523.AsymptoticRisk
import Papers.arxiv_2603_11523.ConstantSupportOptimality
import Papers.arxiv_2603_11523.SimplexLAN

/-!
# Explicit Counterexamples for Source Discrepancies (`arXiv:2603.11523v2`)

Genuine-carrier counterexamples proving falsity of every discrepancy recorded in `README.md`
(`## Formalization Notes`) under the paper's standing assumptions:

1. `erratum_prop1_missing_d_counterexample`, `erratum_thm_optimized_l1_l2_pi_denom_counterexample`,
   and `erratum_cor_l1_l2_kOne_pi_denom_counterexample`: `Proposition 1` (`usenix.tex:96, 99`)
   omits $d$ inside the radical of the $L_1$-to-$L_2$ identity, and `thm:optimized_l1_l2`
   (`usenix.tex:615`) / `cor:l1_l2_k=1` (`usenix.tex:643`) print $\pi$ instead of $\sqrt{\pi}$ in
   the denominator.
2. `erratum_thm_L2_fisher_plus_sign_counterexample`: `thm:L2_fisher` (`usenix.tex:458`) prints
   $+\theta\theta^T$ instead of $-\theta\theta^T$; violated at $d=2, n=1, \varepsilon=\ln 2$
   on uniform $\theta$.
3. `erratum_thm_constSupport_and_optRecon_asymmetry_counterexample`:
   `thm:constant_support_optimality` (`usenix.tex:560-563, 1057`) and
   `thm:optimized_urp_reconstruction` (`usenix.tex:573-578, 1074`) omit symmetry of $P^*$ (and
   `usenix.tex:1061` omits a factor of $d$ in $\overline{P}^{-1}$); violated by an asymmetric
   constant-support $k=2$ mechanism versus a mixed-support $k \in \{1, 3\}$ mechanism on $d = 4$,
   $\varepsilon = \ln 2$.
4. `erratum_lem_var_lb_plus_sign_counterexample`: `lem:var_lb` (`usenix.tex:607`) and Eq.
   `eq:l2_k` (`usenix.tex:1200`) print $+$ instead of $-$ before the linear term; violated at
   $d=3, k=1, n=1, \varepsilon=\ln 2$.
5. `erratum_cor_l1_l2_deviation_alphaPlus_counterexample`: `cor:l1_l2_deviation`
   (`usenix.tex:628-633`) asserts the nearest-integer bound with $\alpha_+$ rather than
   $\alpha_-$; violated at $d=10, n=1, \varepsilon=\ln(57/10)$ ($k^* = 100/67$).
6. `erratum_thm_cms_equivalence_and_var_weights_counterexample`: `thm:cms_equivalance`
   (`usenix.tex:697-698`) and `cor:cms_var` (`usenix.tex:709`) use prior weights $(d' \bmod B)/B$
   instead of conditional weights `ocmsHighWeight`; violated at $d'=5, B=3, n=1, \varepsilon=1$.
7. `erratum_cor_cms_deviation_rounded_B_counterexample`: `cor:cms_deviation` (`usenix.tex:717`)
   claims the $(1+\alpha)(1+\beta)$ bound for $B = \mathrm{round}(1 + e^\varepsilon)$; violated at
   $d=100, d'=101, B=4, \varepsilon=\ln(11/4), n=1$.
8. `erratum_prop1_nonintegral_kStar_counterexample`: `Proposition 1` (`usenix.tex:87-99`) claims
   strict equality `=` when $d \ge e^\varepsilon + 1$, which fails whenever
   $k^* = d / (e^\varepsilon + 1) \notin \mathbb{N}$; violated at $d=3, \varepsilon=\ln(3/2)$
   ($k^* = 6/5$).
9. `erratum_p_optimality_l1_asymmetric_counterexample`: `eq:urp_p_optimal` ($\mathcal{L}_1$ part,
   `usenix.tex:465`), `eq:urp_l1_optimal` (`usenix.tex:504`), and the asymptotic $\mathcal{L}_1$
   $P$-optimality theorems (`usenix.tex:507-509, 535-537`) fail for asymmetric $P$; violated on
   `pAsym3` at $d=m=3, \varepsilon=\ln 3$.

## Source correspondence
- `usenix.tex` lines 87–99, 439–441, 458, 465, 504, 507–509,
  535–537, 560–578, 607, 615, 628–633, 643, 697–698, 709, 717, 1057, 1061, 1074, 1200, and
  1222–1226 (`arXiv:2603.11523v2`).
-/

public section

open scoped BigOperators ENNReal NNReal Matrix Topology
open MeasureTheory ProbabilityTheory InformationTheory Filter Convexity

namespace Papers.arxiv_2603_11523

section PropositionOneAndL1Counterexamples

private lemma sqrt_pi_lt_pi : √Real.pi < Real.pi := by
  have hpi1 : 1 < Real.pi := by linarith [Real.two_le_pi]
  calc √Real.pi < √(Real.pi ^ 2) := Real.sqrt_lt_sqrt Real.pi_pos.le (by nlinarith)
    _ = Real.pi := Real.sqrt_sq Real.pi_pos.le

/-- Counterexample to `Proposition 1` (`usenix.tex:96, 99`): at $d = 4$, $\varepsilon = \ln 3$,
$k = 1 = \frac{d}{e^\varepsilon + 1}$, an $\varepsilon$-LDP mechanism achieves the exact asymptotic
worst-case frequency $L_1$ risk $\lim_{n \to \infty} \sqrt{n}\mathcal{L}_1^*(n) =
\sqrt{2 d (n \mathcal{L}_2^*(n)) / \pi}$, which strictly exceeds the source's missing-$d$ formula
$\sqrt{2 (n \mathcal{L}_2^*(n)) / \pi}$ (and similarly for distribution $L_1$ risk). -/
theorem erratum_prop1_missing_d_counterexample :
    let d : ℕ := 4
    let ε : ℝ := Real.log 3
    0 < ε ∧ (1 : ℝ) = (d : ℝ) / (Real.exp ε + 1) ∧
      ∃ (m : ℕ) (M : Fin d → Fin m → ℝ) (hM : IsLDPMechanism M ε)
        (est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ),
        let hP := (isLDPMechanism_iff.mp hM).1
        (∀ n, 1 ≤ n →
          worstFreqL2Loss (n := n) hP (est n) = optimalFreqL2Star d n ε ∧
          worstDistL2Loss (n := n) hP (est n) = optimalDistL2Star d n ε) ∧
        (∃ L : ℝ,
          Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstFreqL1Loss (n := n) hP (est n)) atTop (𝓝 L) ∧
          √(2 * ((1 : ℕ) : ℝ) * optimalFreqL2Star d 1 ε / Real.pi) < L ∧
          L = √(2 * (d : ℝ) * ((1 : ℕ) : ℝ) * optimalFreqL2Star d 1 ε / Real.pi)) ∧
        (∃ Ld : ℝ,
          Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstDistL1Loss (n := n) hP (est n)) atTop (𝓝 Ld) ∧
          √(2 * ((1 : ℕ) : ℝ) * optimalDistL2Star d 1 ε / Real.pi) < Ld ∧
          Ld = √(2 * (d : ℝ) * ((1 : ℕ) : ℝ) * optimalDistL2Star d 1 ε / Real.pi)) := by
  dsimp only
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hexp3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have hk_star : (1 : ℝ) = ((4 : ℕ) : ℝ) / (Real.exp (Real.log 3) + 1) := by
    rw [hexp3]; norm_num
  obtain ⟨m, M, hM, est, _, _, hL2, hL1f, hL1d⟩ :=
    strict_optimality_kStar_achievable (d := 4) (k := 1) (by decide) hlog3 (le_refl 1)
      (by decide) (by simpa using hk_star)
  have hdisc : (Real.exp (Real.log 3) + 1) ^ 2 ≤ 4 * ((4 : ℕ) : ℝ) * Real.exp (Real.log 3) := by
    rw [hexp3]; norm_num
  obtain ⟨hsqF, _⟩ :=
    sqrt_optimalFreqL2Star_eq (d := 4) (n := 1) (by decide) (le_refl 1) hlog3 hdisc
  have hsqD := (sqrt_optimalDistL2_eq (d := 4) (n := 1) (by decide) (le_refl 1) hlog3).1
  have hfreq_pos : 0 < optimalFreqL2Star 4 1 (Real.log 3) := by
    rw [optimalFreqL2Star_def, hexp3]; norm_num
  have hdist_pos : 0 < optimalDistL2Star 4 1 (Real.log 3) :=
    optimalDistL2Star_pos (d := 4) (n := 1) (by decide) (le_refl 1) hlog3
  have hpi : 0 < Real.pi := Real.pi_pos
  have hltF : √(2 * ((1 : ℕ) : ℝ) * optimalFreqL2Star 4 1 (Real.log 3) / Real.pi) <
      √(2 * ((4 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) * optimalFreqL2Star 4 1 (Real.log 3)) / Real.pi) :=
    Real.sqrt_lt_sqrt (by positivity) (by
      rw [Nat.cast_one, one_mul, mul_one]; norm_num
      exact div_lt_div_of_pos_right (by linarith) hpi)
  have hltD : √(2 * ((1 : ℕ) : ℝ) * optimalDistL2Star 4 1 (Real.log 3) / Real.pi) <
      √(2 * ((4 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) * optimalDistL2Star 4 1 (Real.log 3)) / Real.pi) :=
    Real.sqrt_lt_sqrt (by positivity) (by
      rw [Nat.cast_one, one_mul, mul_one]; norm_num
      exact div_lt_div_of_pos_right (by linarith) hpi)
  refine ⟨hlog3, hk_star, m, M, hM, est,
    fun n hn ↦ ⟨(hL2 n hn).2.2.1, (hL2 n hn).2.2.2⟩,
    ⟨_, hL1f, hltF.trans_eq hsqF, hsqF.symm.trans (by ring_nf)⟩,
    ⟨_, hL1d, hltD.trans_eq hsqD, hsqD.symm.trans (by ring_nf)⟩⟩

/-- Counterexample to the printed $\pi$-denominator in `thm:optimized_l1_l2` (`usenix.tex:615`):
at $d = 4, \varepsilon = \ln 3, k = 1$, the actual asymptotic limits of $\sqrt{n}\mathcal{L}_1$
strictly exceed the paper's expressions having $\pi$ rather than $\sqrt{\pi}$ in the denominator. -/
theorem erratum_thm_optimized_l1_l2_pi_denom_counterexample :
    let d : ℕ := 4
    let ε : ℝ := Real.log 3
    0 < ε ∧ (1 : ℝ) = (d : ℝ) / (Real.exp ε + 1) ∧
      ∃ (m : ℕ) (M : Fin d → Fin m → ℝ) (hM : IsLDPMechanism M ε)
        (est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ),
        let hP := (isLDPMechanism_iff.mp hM).1
        (∃ L : ℝ,
          Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstFreqL1Loss (n := n) hP (est n)) atTop (𝓝 L) ∧
          √(2 * ((d : ℝ) - 1) * (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2)) /
            (Real.pi * (Real.exp ε - 1)) < L) ∧
        (∃ Ld : ℝ,
          Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstDistL1Loss (n := n) hP (est n)) atTop (𝓝 Ld) ∧
          (2 * √(2 * Real.exp ε) * ((d : ℝ) - 1)) / (Real.pi * (Real.exp ε - 1)) < Ld) := by
  dsimp only
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hexp3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have hk_star : (1 : ℝ) = ((4 : ℕ) : ℝ) / (Real.exp (Real.log 3) + 1) := by
    rw [hexp3]; norm_num
  obtain ⟨m, M, hM, est, _, _, _, hL1f, hL1d⟩ :=
    strict_optimality_kStar_achievable (d := 4) (k := 1) (by decide) hlog3 (le_refl 1)
      (by decide) (by simpa using hk_star)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnumF : 0 < √(2 * (((4 : ℕ) : ℝ) - 1) *
      (4 * ((4 : ℕ) : ℝ) * Real.exp (Real.log 3) - (Real.exp (Real.log 3) + 1) ^ 2)) := by
    rw [hexp3]; norm_num
  have hnumD : 0 < 2 * √(2 * Real.exp (Real.log 3)) * (((4 : ℕ) : ℝ) - 1) := by
    rw [hexp3]; positivity
  refine ⟨hlog3, hk_star, m, M, hM, est, ⟨_, hL1f, ?_⟩, ⟨_, hL1d, ?_⟩⟩ <;>
    refine div_lt_div_of_pos_left (by assumption) (by rw [hexp3]; positivity) ?_ <;>
    exact mul_lt_mul_of_pos_right sqrt_pi_lt_pi (by rw [hexp3]; norm_num)

/-- Counterexample to the printed $\pi$-denominator in `cor:l1_l2_k=1` (`usenix.tex:643`):
at $d = 2, \varepsilon = \ln 3$ ($d \le e^\varepsilon + 1$), the actual asymptotic limits of
$\sqrt{n}\mathcal{L}_1$ for Subset Selection $k = 1$ strictly exceed the paper's expressions with
$\pi$ instead of $\sqrt{\pi}$ in the denominator. -/
theorem erratum_cor_l1_l2_kOne_pi_denom_counterexample :
    let d : ℕ := 2
    let ε : ℝ := Real.log 3
    let osc := subsetSelectionOSCMechanism (d := d) (k := 1) (by decide) (le_refl 1) (by decide)
      (Real.log_pos (x := 3) (by norm_num))
    let Q := symReconMatrix osc.toSymmetric.supportMat (oscSelfProb d ε 1) (oscCrossProb d ε 1)
    let hP := subsetSelectionMatrix_isDiscreteMarkovKernel (d := d) (k := 1) (le_refl 1)
      (by decide) (Real.log_pos (x := 3) (by norm_num)).le
    0 < ε ∧ (d : ℝ) ≤ Real.exp ε + 1 ∧
      (∃ L : ℝ,
        Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstFreqL1Loss (n := n) hP (linearEstimator Q))
          atTop (𝓝 L) ∧
        √(2 * (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) + 2 * Real.exp ε - 2)) /
          (Real.pi * (Real.exp ε - 1)) < L) ∧
      (∃ Ld : ℝ,
        Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstDistL1Loss (n := n) hP (linearEstimator Q))
          atTop (𝓝 Ld) ∧
        (√(2 * ((d : ℝ) - 1)) * (Real.exp ε + (d : ℝ) - 1)) /
          (Real.pi * (Real.exp ε - 1)) < Ld) := by
  dsimp only
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hexp3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have hd_le : ((2 : ℕ) : ℝ) ≤ Real.exp (Real.log 3) + 1 := by rw [hexp3]; norm_num
  have hspec := strict_optimality_kOne_achievable (d := 2) (by decide) hlog3 hd_le
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnumF : 0 < √(2 * ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) *
      (((2 : ℕ) : ℝ) + 2 * Real.exp (Real.log 3) - 2)) := by rw [hexp3]; norm_num
  have hnumD : 0 < √(2 * (((2 : ℕ) : ℝ) - 1)) * (Real.exp (Real.log 3) + ((2 : ℕ) : ℝ) - 1) := by
    rw [hexp3]; positivity
  refine ⟨hlog3, hd_le, ⟨_, hspec.2.2.2.1, ?_⟩, ⟨_, hspec.2.2.2.2, ?_⟩⟩ <;>
    refine div_lt_div_of_pos_left (by assumption) (by rw [hexp3]; positivity) ?_ <;>
    exact mul_lt_mul_of_pos_right sqrt_pi_lt_pi (by rw [hexp3]; norm_num)

end PropositionOneAndL1Counterexamples

section FisherSignAndVarSignCounterexamples

/-- Counterexample to the printed $+\theta\theta^T$ sign in `thm:L2_fisher` (`usenix.tex:458`):
at $d = 2, n = 1, \varepsilon = \ln 2$, `subsetSelectionMatrix 2 ε 1` is an $\varepsilon$-LDP
mechanism with injective `P.mulVec` and unbiased estimator attaining exact loss $9/2$ at the
uniform prior $\theta = \frac{1}{2}\mathbf{1}$, strictly below $\mathrm{Tr}(\mathscr{I}_U^{-1}
+ \theta\theta^T) = 11/2$. -/
theorem erratum_thm_L2_fisher_plus_sign_counterexample :
    let d : ℕ := 2
    let n : ℕ := 1
    let ε : ℝ := Real.log 2
    let M := kernelOfMatrix (subsetSelectionMatrix d ε 1)
    let P := perturbMatrix M
    let θ := uniformSimplex (d := d) (by decide)
    let θv : Fin d → ℝ := fun x ↦ (θ.weights x : ℝ)
    0 < ε ∧ IsLDPMechanism M ε ∧ Function.Injective P.mulVec ∧
      ∃ (hM : IsDiscreteMarkovKernel M) (est : (Fin n → Fin (Nat.choose d 1)) → Fin d → ℝ),
        IsUnbiasedDistEst hM n est ∧
        distL2Loss (n := n) hM est θ = 9 / 2 ∧
        Matrix.trace ((fisherUnconstrained P θv)⁻¹ + Matrix.vecMulVec θv θv) / (n : ℝ) = 11 / 2 ∧
        distL2Loss (n := n) hM est θ <
          Matrix.trace ((fisherUnconstrained P θv)⁻¹ + Matrix.vecMulVec θv θv) / (n : ℝ) := by
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hldp : IsLDPMechanism (kernelOfMatrix (subsetSelectionMatrix 2 (Real.log 2) 1))
      (Real.log 2) :=
    subsetSelection_isLDPMechanism (d := 2) (k := 1) (le_refl 1) (by decide) hlog2.le
  have hP := (isLDPMechanism_iff.mp hldp).1
  let osc := subsetSelectionOSCMechanism (d := 2) (k := 1) (by decide) (le_refl 1) (by decide) hlog2
  obtain ⟨hInj0, _, _, hw_urp, _⟩ :=
    osc_worstFreqL2Loss_eq_urp_optRecon osc (by decide) (le_refl 1) hlog2 (le_refl 1) (by decide) hP
  have hInj : Function.Injective (perturbMatrix (kernelOfMatrix (subsetSelectionMatrix 2
      (Real.log 2) 1))).mulVec := by simpa [perturbMatrix_kernelOfMatrix] using hInj0
  let θ := uniformSimplex (d := 2) (by decide)
  let θv : Fin 2 → ℝ := fun x ↦ (θ.weights x : ℝ)
  have hurp := urp_optRecon_worstDistL2Loss (d := 2) (n := 1) (by decide) (le_refl 1) hP hInj
  dsimp only at hurp
  simp only [Nat.cast_one] at hw_urp
  have hosc_val : oscFreqL2Loss 2 1 (Real.log 2) 1 + (1 - 1 / ((2 : ℕ) : ℝ)) / 1 =
      9 / 2 := by
    rw [oscFreqL2Loss_one_eq (d := 2) (n := 1) (by decide) (le_refl 1) hlog2, optimalFreqL2KOne_def,
      hexp2]
    norm_num
  have hdlb : distL2LowerBound (perturbMatrix (kernelOfMatrix (subsetSelectionMatrix 2
      (Real.log 2) 1))) θ 1 = 9 / 2 := by
    dsimp only [θ]
    rw [← hurp]
    simpa [perturbMatrix_kernelOfMatrix] using hw_urp.trans hosc_val
  have htr_θ : Matrix.trace (Matrix.vecMulVec θv θv) = 1 / 2 := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, θv, θ,
      uniformSimplex_weights, Fin.sum_univ_two]; norm_num
  have htr_plus : Matrix.trace ((fisherUnconstrained (perturbMatrix (kernelOfMatrix
      (subsetSelectionMatrix 2 (Real.log 2) 1))) θv)⁻¹ + Matrix.vecMulVec θv θv) /
      ((1 : ℕ) : ℝ) = 11 / 2 := by
    rw [distL2LowerBound_def, fisherConstrainedInv_def, Matrix.trace_sub, htr_θ, Nat.cast_one,
      div_one] at hdlb
    rw [Matrix.trace_add, htr_θ, Nat.cast_one, div_one]; linarith
  let Q := symReconMatrix osc.toSymmetric.supportMat (oscSelfProb 2 (Real.log 2) ((1 : ℕ) : ℝ))
    (oscCrossProb 2 (Real.log 2) ((1 : ℕ) : ℝ))
  have hpq := oscSelfProb_ne_oscCrossProb (d := 2) (k := ((1 : ℕ) : ℝ)) (by decide) hlog2
    (by norm_num) (by norm_num)
  have hQ_unb : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix (subsetSelectionMatrix 2
      (Real.log 2) 1))) Q := by
    rw [perturbMatrix_kernelOfMatrix]; exact osc.toSymmetric.isUnbiasedRecon_symReconMatrix hP hpq
  have hdist_Q : distL2Loss (n := 1) hP (linearEstimator Q) θ = 9 / 2 := by
    rw [(osc.worstDistL2Loss_eq (by decide) (le_refl 1) hlog2 (le_refl 1) (by decide) hP).1 θ]
    have hsum_θ : ∑ x : Fin 2, ((θ.weights x : ℝ)) ^ 2 = 1 / 2 := by
      simp only [θ, uniformSimplex_weights, Fin.sum_univ_two]; norm_num
    rw [hsum_θ, Nat.cast_one, oscFreqL2Loss_one_eq (d := 2) (n := 1) (by decide) (le_refl 1) hlog2,
      optimalFreqL2KOne_def, hexp2]
    norm_num
  refine ⟨hlog2, hldp, hInj, hP, linearEstimator Q,
    linearEstimator_isUnbiasedDistEst hP hQ_unb (le_refl 1), hdist_Q, htr_plus, by linarith⟩

/-- Counterexample to the printed `+` signs in `lem:var_lb` (`usenix.tex:607`) and Eq.
`eq:l2_k` (`usenix.tex:1200`): for `subsetSelectionOSCMechanism` at $d = 3, k = 1, n = 1,
\varepsilon = \ln 2$ and $X = (0)$, true variance at $x = 0$ is $4 \ne 2$ and true
$\mathcal{L}_2$ risk is $10 \ne 8$. -/
theorem erratum_lem_var_lb_plus_sign_counterexample :
    let d : ℕ := 3
    let k : ℕ := 1
    let n : ℕ := 1
    let ε : ℝ := Real.log 2
    let osc := subsetSelectionOSCMechanism (d := d) (k := k) (by decide) (le_refl 1)
      (by decide) (Real.log_pos (x := 2) (by norm_num))
    let Q := symReconMatrix osc.toSymmetric.supportMat (oscSelfProb d ε 1) (oscCrossProb d ε 1)
    let hP := subsetSelectionMatrix_isDiscreteMarkovKernel (d := d) (k := 1) (le_refl 1)
      (by decide) (Real.log_pos (x := 2) (by norm_num)).le
    let X : Fin n → Fin d := fun _ ↦ 0
    Var[fun O ↦ linearEstimator Q O 0; clientResponseMeasure hP X] = 4 ∧
      oscVarConst d n ε k + empiricalFreq X 0 * oscVarSlope d n ε k = 2 ∧
      worstFreqL2Loss (n := n) hP (linearEstimator Q) = 10 ∧
      (d : ℝ) * oscVarConst d n ε k + oscVarSlope d n ε k = 8 := by
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  let osc := subsetSelectionOSCMechanism (d := 3) (k := 1) (by decide) (le_refl 1) (by decide) hlog2
  let hP := subsetSelectionMatrix_isDiscreteMarkovKernel (d := 3) (k := 1) (le_refl 1)
    (by decide) hlog2.le
  let X : Fin 1 → Fin 3 := fun _ ↦ 0
  have hf0 : empiricalFreq X 0 = 1 := by simp [X, empiricalFreq_apply]
  have hvc : oscVarConst 3 1 (Real.log 2) 1 = 3 := by
    rw [oscVarConst_def, hexp2]; norm_num
  have hvs : oscVarSlope 3 1 (Real.log 2) 1 = -1 := by
    rw [oscVarSlope_def, hexp2]; norm_num
  have hvar := (osc.var_freq_eq (by decide) (le_refl 1) hlog2 (le_refl 1) (by decide) hP X 0).2
  have hl2 := (osc.worstFreqL2Loss_eq (by decide) (le_refl 1) hlog2 (le_refl 1) (by decide) hP).2
  simp only [Nat.cast_one] at hvar hl2
  rw [hf0, hvc, hvs] at hvar
  rw [oscFreqL2Loss_def, hvc, hvs] at hl2
  norm_num at hvar hl2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [X] using hvar
  · rw [hf0, Nat.cast_one, hvc, hvs]; norm_num
  · simpa using hl2
  · rw [Nat.cast_one, hvc, hvs]; norm_num

end FisherSignAndVarSignCounterexamples

section ConstantSupportAndOptReconAsymmetry

/-- Binary support matrix of the 6 unordered pairs of `Fin 4` used in the asymmetry
counterexample (`thm:constant_support_optimality` and `thm:optimized_urp_reconstruction`). -/
noncomputable def asymPairSupport : Matrix (Fin 6) (Fin 4) ℝ :=
  Matrix.of ![
    ![1, 1, 0, 0],
    ![1, 0, 1, 0],
    ![1, 0, 0, 1],
    ![0, 1, 1, 0],
    ![0, 1, 0, 1],
    ![0, 0, 1, 1]]

/-- Non-uniform base probabilities `asymBaseProb` balancing every column sum to 1 at
$\varepsilon = \ln 2$. -/
noncomputable def asymBaseProb : Fin 6 → ℝ := ![4 / 21, 2 / 21, 1 / 21, 1 / 21, 2 / 21, 4 / 21]

/-- Constant-support ($k_o = 2$) asymmetric $\varepsilon$-LDP perturbation matrix at
$d = 4, \varepsilon = \ln 2$. -/
noncomputable def asymPerturb : Matrix (Fin 6) (Fin 4) ℝ :=
  Matrix.diagonal asymBaseProb * ((Real.exp (Real.log 2) - 1) • asymPairSupport + allOnesMat 6 4)

/-- Mixed-support binary matrix ($4$ singletons and $4$ complements) on `Fin 4`. -/
noncomputable def mixSupport : Matrix (Fin 8) (Fin 4) ℝ :=
  Matrix.of ![
    ![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1],
    ![0, 1, 1, 1],
    ![1, 0, 1, 1],
    ![1, 1, 0, 1],
    ![1, 1, 1, 0]]

/-- Non-constant-support ($k_o \in \{1, 3\}$) extremal perturbation matrix at
$d = 4, \varepsilon = \ln 2$ with the same $\sum_o p_o = 2/3$ and $k_{\mathrm{avg}} = 2$. -/
noncomputable def mixPerturb : Matrix (Fin 8) (Fin 4) ℝ :=
  Matrix.diagonal (fun _ ↦ (1 / 12 : ℝ)) *
    ((Real.exp (Real.log 2) - 1) • mixSupport + allOnesMat 8 4)

/-- Extremal configuration structure for `asymPerturb`. -/
noncomputable def asymExtremal : ExtremalMechanism asymPerturb (Real.log 2) where
  baseProb := asymBaseProb
  supportMat := asymPairSupport
  baseProb_nonneg o := by fin_cases o <;> norm_num [asymBaseProb]
  supportMat_binary o x := by fin_cases o <;> fin_cases x <;> norm_num [asymPairSupport]
  matrix_eq := rfl

/-- Extremal configuration structure for `mixPerturb`. -/
noncomputable def mixExtremal : ExtremalMechanism mixPerturb (Real.log 2) where
  baseProb _ := 1 / 12
  supportMat := mixSupport
  baseProb_nonneg _ := by norm_num
  supportMat_binary o x := by fin_cases o <;> fin_cases x <;> norm_num [mixSupport]
  matrix_eq := rfl

private noncomputable def asymFisherMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![70 / 63, 64 / 63, 60 / 63, 58 / 63],
    ![64 / 63, 70 / 63, 58 / 63, 60 / 63],
    ![60 / 63, 58 / 63, 70 / 63, 64 / 63],
    ![58 / 63, 60 / 63, 64 / 63, 70 / 63]]

private noncomputable def asymFisherInvMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![445 / 64, -311 / 64, -185 / 64, 67 / 64],
    ![-311 / 64, 445 / 64, 67 / 64, -185 / 64],
    ![-185 / 64, 67 / 64, 445 / 64, -311 / 64],
    ![67 / 64, -185 / 64, -311 / 64, 445 / 64]]

private noncomputable def mixFisherMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![38 / 35, 34 / 35, 34 / 35, 34 / 35],
    ![34 / 35, 38 / 35, 34 / 35, 34 / 35],
    ![34 / 35, 34 / 35, 38 / 35, 34 / 35],
    ![34 / 35, 34 / 35, 34 / 35, 38 / 35]]

private noncomputable def mixFisherInvMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![53 / 8, -17 / 8, -17 / 8, -17 / 8],
    ![-17 / 8, 53 / 8, -17 / 8, -17 / 8],
    ![-17 / 8, -17 / 8, 53 / 8, -17 / 8],
    ![-17 / 8, -17 / 8, -17 / 8, 53 / 8]]

private lemma asymPerturb_apply (o : Fin 6) (x : Fin 4) :
    asymPerturb o x = asymBaseProb o * (asymPairSupport o x + 1) := by
  rw [asymPerturb, Matrix.diagonal_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), allOnesMat_apply]; ring

private lemma mixPerturb_apply (o : Fin 8) (x : Fin 4) :
    mixPerturb o x = (1 / 12 : ℝ) * (mixSupport o x + 1) := by
  rw [mixPerturb, Matrix.diagonal_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), allOnesMat_apply]; ring

private lemma transpose_mul_invDiag_mul_apply {m d : ℕ} (P : Matrix (Fin m) (Fin d) ℝ)
    (w : Fin m → ℝ) (x y : Fin d) :
    (Pᵀ * invDiag w * P) x y = ∑ o : Fin m, P o x * (w o)⁻¹ * P o y := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, invDiag_apply]

private lemma mul_transpose_mul_invDiag_apply {m d : ℕ} (Ainv : Matrix (Fin d) (Fin d) ℝ)
    (P : Matrix (Fin m) (Fin d) ℝ) (w : Fin m → ℝ) (x : Fin d) (o : Fin m) :
    (Ainv * Pᵀ * invDiag w) x o = ∑ y : Fin d, Ainv x y * P o y * (w o)⁻¹ := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, invDiag_apply, Finset.sum_mul]

private lemma injective_mulVec_of_fisher_inv {m : ℕ} (P : Matrix (Fin m) (Fin 4) ℝ)
    {A Ainv : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : fisherUnconstrained P (fun _ ↦ 1 / 4) = A) (hinv : A * Ainv = 1) :
    Function.Injective P.mulVec := by
  have hinvL : Ainv * A = 1 := mul_eq_one_comm.mp hinv
  have hA4 : fisherUnconstrained P (fun _ ↦ 1 / ((4 : ℕ) : ℝ)) = A := by
    simpa [Nat.cast_ofNat] using hA
  have hQ : (Ainv * Pᵀ * invDiag (avgRowVec P)) * P = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ,
      ← fisherUnconstrained_uniform_eq, hA4, hinvL]
  intro v₁ v₂ hv
  have h := congrArg ((Ainv * Pᵀ * invDiag (avgRowVec P)) *ᵥ ·) hv
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, Matrix.one_mulVec] at h

/-- Counterexample to `thm:constant_support_optimality` (`usenix.tex:560-563, 1057`),
`thm:optimized_urp_reconstruction` (`usenix.tex:573-578, 1074`), and the missing factor of $d$ in
$\overline{P}^{-1}$ (`usenix.tex:1061`): on $d = 4, \varepsilon = \ln 2$, `asymPerturb` has
constant support $k_o = 2$, $\sum_o p_o = 2/3$, and strictly larger Fisher trace $40/9 > 152/35$
than `mixPerturb` ($k_o \in \{1, 3\}$, same $\sum_o p_o = 2/3$ and $k_{\mathrm{avg}} = 2$), yet
strictly worse $\mathrm{URP}(P, Q^*)$ risk ($429/16 > 408/16$), and its optimal reconstruction
`optReconMatrix asymPerturb` takes distinct values $25/16 \ne 88/16$ on equal-support entries
`asymPairSupport 0 0 = 1 = asymPairSupport 2 0`. -/
theorem erratum_thm_constSupport_and_optRecon_asymmetry_counterexample :
    IsLDPMechanism (kernelOfMatrix asymPerturb) (Real.log 2) ∧
      IsLDPMechanism (kernelOfMatrix mixPerturb) (Real.log 2) ∧
      (∀ o : Fin 6, asymExtremal.supportSize o = 2) ∧
      (∑ o : Fin 6, asymExtremal.baseProb o = 2 / 3) ∧
      (∑ o : Fin 8, mixExtremal.baseProb o = 2 / 3) ∧
      ((∑ o : Fin 8, mixExtremal.baseProb o * mixExtremal.supportSize o) /
        ∑ o : Fin 8, mixExtremal.baseProb o = 2) ∧
      Function.Injective asymPerturb.mulVec ∧ Function.Injective mixPerturb.mulVec ∧
      Matrix.trace (fisherUnconstrained mixPerturb (fun _ ↦ 1 / 4)) = 152 / 35 ∧
      Matrix.trace (fisherUnconstrained asymPerturb (fun _ ↦ 1 / 4)) = 40 / 9 ∧
      (∃ (hPa : IsDiscreteMarkovKernel (kernelOfMatrix asymPerturb))
          (hPm : IsDiscreteMarkovKernel (kernelOfMatrix mixPerturb)),
        let hMUa := urpPerturb_isDiscreteMarkovKernel hPa
        let hMUm := urpPerturb_isDiscreteMarkovKernel hPm
        worstFreqL2Loss (n := 1) hMUm
            (linearEstimator (urpRecon (optReconMatrix mixPerturb))) = 408 / 16 ∧
          worstFreqL2Loss (n := 1) hMUa
            (linearEstimator (urpRecon (optReconMatrix asymPerturb))) = 429 / 16 ∧
          worstFreqL2Loss (n := 1) hMUm
              (linearEstimator (urpRecon (optReconMatrix mixPerturb))) <
            worstFreqL2Loss (n := 1) hMUa
              (linearEstimator (urpRecon (optReconMatrix asymPerturb)))) ∧
      (asymPairSupport 0 0 = 1 ∧ asymPairSupport 2 0 = 1 ∧
        optReconMatrix asymPerturb 0 0 = 25 / 16 ∧
        optReconMatrix asymPerturb 0 2 = 88 / 16 ∧
        (∀ p q : ℝ, optReconMatrix asymPerturb ≠ symReconMatrix asymPairSupport p q)) ∧
      (avgRowVec asymPerturb 0)⁻¹ ≠
        1 / (asymExtremal.baseProb 0 * ((Real.exp (Real.log 2) - 1) * 2 + 4)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hcol_a : ∀ x : Fin 4, ∑ o : Fin 6, asymPerturb o x = 1 := fun x ↦ by
    simp_rw [asymPerturb_apply]
    fin_cases x <;> simp [Fin.sum_univ_six, asymBaseProb, asymPairSupport] <;> norm_num
  have hcol_m : ∀ x : Fin 4, ∑ o : Fin 8, mixPerturb o x = 1 := fun x ↦ by
    simp_rw [mixPerturb_apply]
    fin_cases x <;> simp [Fin.sum_univ_eight, mixSupport] <;> norm_num
  have hldp_a := asymExtremal.isLDPMechanism hcol_a hlog2.le
  have hldp_m := mixExtremal.isLDPMechanism hcol_m hlog2.le
  have hPa := (isLDPMechanism_iff.mp hldp_a).1
  have hPm := (isLDPMechanism_iff.mp hldp_m).1
  have havg_a : ∀ o : Fin 6, avgRowVec asymPerturb o = (3 / 2 : ℝ) * asymBaseProb o := fun o ↦ by
    simp_rw [avgRowVec_apply, asymPerturb_apply]
    fin_cases o <;> simp [Fin.sum_univ_four, asymBaseProb, asymPairSupport] <;> norm_num
  have havg_m : ∀ o : Fin 8, avgRowVec mixPerturb o =
      if o.1 < 4 then (5 / 48 : ℝ) else (7 / 48 : ℝ) := fun o ↦ by
    simp_rw [avgRowVec_apply, mixPerturb_apply]
    fin_cases o <;> simp [Fin.sum_univ_four, mixSupport] <;> norm_num
  have hAa : fisherUnconstrained asymPerturb (fun _ ↦ 1 / 4) = asymFisherMat := by
    rw [show (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) = fun _ ↦ 1 / ((4 : ℕ) : ℝ) by norm_num,
      fisherUnconstrained_uniform_eq]
    ext x y; rw [transpose_mul_invDiag_mul_apply]
    simp only [havg_a, asymPerturb_apply]
    fin_cases x <;> fin_cases y <;>
      simp [Fin.sum_univ_six, asymBaseProb, asymPairSupport, asymFisherMat] <;> norm_num
  have hAm : fisherUnconstrained mixPerturb (fun _ ↦ 1 / 4) = mixFisherMat := by
    rw [show (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) = fun _ ↦ 1 / ((4 : ℕ) : ℝ) by norm_num,
      fisherUnconstrained_uniform_eq]
    ext x y; rw [transpose_mul_invDiag_mul_apply]
    simp only [havg_m, mixPerturb_apply]
    fin_cases x <;> fin_cases y <;>
      simp [Fin.sum_univ_eight, mixSupport, mixFisherMat] <;> norm_num
  have hmul_a : asymFisherMat * asymFisherInvMat = 1 := by
    ext x y; fin_cases x <;> fin_cases y <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, asymFisherMat, asymFisherInvMat] <;> norm_num
  have hmul_m : mixFisherMat * mixFisherInvMat = 1 := by
    ext x y; fin_cases x <;> fin_cases y <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, mixFisherMat, mixFisherInvMat] <;> norm_num
  have hinv_a : asymFisherMat⁻¹ = asymFisherInvMat := Matrix.inv_eq_right_inv hmul_a
  have hinv_m : mixFisherMat⁻¹ = mixFisherInvMat := Matrix.inv_eq_right_inv hmul_m
  have hInj_a := injective_mulVec_of_fisher_inv asymPerturb hAa hmul_a
  have hInj_m := injective_mulVec_of_fisher_inv mixPerturb hAm hmul_m
  have hInja' : Function.Injective (perturbMatrix (kernelOfMatrix asymPerturb)).mulVec := by
    simpa [perturbMatrix_kernelOfMatrix] using hInj_a
  have hInjm' : Function.Injective (perturbMatrix (kernelOfMatrix mixPerturb)).mulVec := by
    simpa [perturbMatrix_kernelOfMatrix] using hInj_m
  have hw_a := urp_optRecon_worstFreqL2Loss (d := 4) (n := 1) (by decide) (le_refl 1) hPa hInja'
  have hw_m := urp_optRecon_worstFreqL2Loss (d := 4) (n := 1) (by decide) (le_refl 1) hPm hInjm'
  simp only [perturbMatrix_kernelOfMatrix,
    show (fun _ : Fin 4 ↦ 1 / ((4 : ℕ) : ℝ)) = fun _ ↦ 1 / 4 by norm_num] at hw_a hw_m
  rw [hAa, hinv_a] at hw_a; rw [hAm, hinv_m] at hw_m
  have hw_a_val : worstFreqL2Loss (n := 1) (urpPerturb_isDiscreteMarkovKernel hPa)
      (linearEstimator (urpRecon (optReconMatrix asymPerturb))) = 429 / 16 := by
    rw [hw_a, Matrix.trace]; simp [Fin.sum_univ_four, asymFisherInvMat]; norm_num
  have hw_m_val : worstFreqL2Loss (n := 1) (urpPerturb_isDiscreteMarkovKernel hPm)
      (linearEstimator (urpRecon (optReconMatrix mixPerturb))) = 408 / 16 := by
    rw [hw_m, Matrix.trace]; simp [Fin.sum_univ_four, mixFisherInvMat]; norm_num
  have hopt_00 : optReconMatrix asymPerturb 0 0 = 25 / 16 := by
    rw [optReconMatrix_def, show (fun _ : Fin 4 ↦ 1 / ((4 : ℕ) : ℝ)) = fun _ ↦ 1 / 4 by norm_num,
      hAa, hinv_a, mul_transpose_mul_invDiag_apply]
    simp only [havg_a, asymPerturb_apply]
    simp [Fin.sum_univ_four, asymFisherInvMat, asymBaseProb, asymPairSupport]; norm_num
  have hopt_02 : optReconMatrix asymPerturb 0 2 = 88 / 16 := by
    rw [optReconMatrix_def, show (fun _ : Fin 4 ↦ 1 / ((4 : ℕ) : ℝ)) = fun _ ↦ 1 / 4 by norm_num,
      hAa, hinv_a, mul_transpose_mul_invDiag_apply]
    simp only [havg_a, asymPerturb_apply]
    simp [Fin.sum_univ_four, asymFisherInvMat, asymBaseProb, asymPairSupport]; norm_num
  have hS00 : asymPairSupport 0 0 = 1 := by simp [asymPairSupport]
  have hS20 : asymPairSupport 2 0 = 1 := by simp [asymPairSupport]
  refine ⟨hldp_a, hldp_m, fun o ↦ ?_, ?_, ?_, ?_, hInj_a, hInj_m, ?_, ?_,
    ⟨hPa, hPm, hw_m_val, hw_a_val, by linarith⟩,
    ⟨hS00, hS20, hopt_00, hopt_02, fun p q heq ↦ ?_⟩, ?_⟩
  · fin_cases o <;>
      simp [ExtremalMechanism.supportSize_def, asymExtremal, asymPairSupport, Fin.sum_univ_four] <;>
      norm_num
  · simp [asymExtremal, asymBaseProb, Fin.sum_univ_six]; norm_num
  · simp [mixExtremal]; norm_num
  · simp [mixExtremal, ExtremalMechanism.supportSize_def, mixSupport, Fin.sum_univ_eight,
      Fin.sum_univ_four]; norm_num
  · rw [hAm, Matrix.trace]; simp [mixFisherMat, Fin.sum_univ_four]; norm_num
  · rw [hAa, Matrix.trace]; simp [asymFisherMat, Fin.sum_univ_four]; norm_num
  · have h00 := congr_fun (congr_fun heq 0) 0
    have h02 := congr_fun (congr_fun heq 0) 2
    rw [symReconMatrix_apply, hS00] at h00
    rw [symReconMatrix_apply, hS20] at h02
    linarith [hopt_00, hopt_02, h00.trans h02.symm]
  · rw [havg_a 0]; simp [asymExtremal, asymBaseProb, hexp2]; norm_num

end ConstantSupportAndOptReconAsymmetry

section DeviationAndCMSCounterexamples

/-- Counterexample to the printed $\alpha_+$ bound in `cor:l1_l2_deviation` (`usenix.tex:628-633`):
at $d = 10, n = 1, \varepsilon = \ln(57/10)$, $e^\varepsilon + 1 = 67/10 \le 10$ and $k = 1$ is the
unique nearest integer to $k^* = 100/67$ ($|1 - k^*| = 33/67 < 1/2$), yet both
`oscFreqL2Loss 10 1 ε 1` (attained by Subset Selection $k = 1$) and `min (L₂(1)) (L₂(2))`
strictly exceed $\mathcal{L}_2^*(1)(1 + \alpha_+)$. -/
theorem erratum_cor_l1_l2_deviation_alphaPlus_counterexample :
    let d : ℕ := 10
    let n : ℕ := 1
    let ε : ℝ := Real.log (57 / 10)
    let hP := subsetSelectionMatrix_isDiscreteMarkovKernel (d := d) (k := 1) (le_refl 1)
      (by decide) (Real.log_pos (x := 57 / 10) (by norm_num)).le
    let osc := subsetSelectionOSCMechanism (d := d) (k := 1) (by decide) (le_refl 1)
      (by decide) (Real.log_pos (x := 57 / 10) (by norm_num))
    let Q := symReconMatrix osc.toSymmetric.supportMat (oscSelfProb d ε 1) (oscCrossProb d ε 1)
    0 < ε ∧ Real.exp ε + 1 ≤ (d : ℝ) ∧
      |((1 : ℕ) : ℝ) - (d : ℝ) / (Real.exp ε + 1)| ≤ 1 / 2 ∧
      optimalFreqL2Star d n ε * (1 + oscDeviationAlphaPlus d ε) < oscFreqL2Loss d n ε 1 ∧
      optimalFreqL2Star d n ε * (1 + oscDeviationAlphaPlus d ε) <
        min (oscFreqL2Loss d n ε 1) (oscFreqL2Loss d n ε 2) ∧
      optimalFreqL2Star d n ε * (1 + oscDeviationAlphaPlus d ε) <
        worstFreqL2Loss (n := n) hP (linearEstimator Q) := by
  dsimp only
  have hlog : 0 < Real.log (57 / 10) := Real.log_pos (by norm_num)
  have hexp : Real.exp (Real.log (57 / 10)) = 57 / 10 := Real.exp_log (by norm_num)
  have hlt1 : optimalFreqL2Star 10 1 (Real.log (57 / 10)) *
      (1 + oscDeviationAlphaPlus 10 (Real.log (57 / 10))) <
      oscFreqL2Loss 10 1 (Real.log (57 / 10)) 1 := by
    rw [optimalFreqL2Star_def, oscDeviationAlphaPlus_def, oscFreqL2Loss_def, oscVarConst_def,
      oscVarSlope_def, hexp]
    norm_num
  have hlt2 : optimalFreqL2Star 10 1 (Real.log (57 / 10)) *
      (1 + oscDeviationAlphaPlus 10 (Real.log (57 / 10))) <
      oscFreqL2Loss 10 1 (Real.log (57 / 10)) 2 := by
    rw [optimalFreqL2Star_def, oscDeviationAlphaPlus_def, oscFreqL2Loss_def, oscVarConst_def,
      oscVarSlope_def, hexp]
    norm_num
  let osc := subsetSelectionOSCMechanism (d := 10) (k := 1) (by decide) (le_refl 1) (by decide) hlog
  let hP := subsetSelectionMatrix_isDiscreteMarkovKernel (d := 10) (k := 1) (le_refl 1)
    (by decide) hlog.le
  have hl2 := (osc.worstFreqL2Loss_eq (by decide) (le_refl 1) hlog (le_refl 1) (by decide) hP).2
  simp only [Nat.cast_one] at hl2
  refine ⟨hlog, by rw [hexp]; norm_num, by rw [hexp]; norm_num, hlt1, lt_min hlt1 hlt2, ?_⟩
  have hl2' : worstFreqL2Loss (n := 1) hP (linearEstimator (symReconMatrix
      osc.toSymmetric.supportMat (oscSelfProb 10 (Real.log (57 / 10)) 1)
      (oscCrossProb 10 (Real.log (57 / 10)) 1))) = oscFreqL2Loss 10 1 (Real.log (57 / 10)) 1 := by
    simpa [Nat.cast_one] using hl2
  linarith

/-- Counterexample to the naive `(d' % B) / B` conditional mixture weights in `thm:cms_equivalance`
(`usenix.tex:697-698`) and `cor:cms_var` (`usenix.tex:709`): at $d'=5, B=3, n=1, \varepsilon=1$,
`ocmsHighWeight 5 3 1 ≠ (5 % 3 : ℝ) / 3` and the true `ocmsSplitRecon` variance at $X = (0)$
differs strictly from the `(5 % 3 : ℝ) / 3` mixture of the $k_1 = 2$ and $k_2 = 1$ OSC variances. -/
theorem erratum_thm_cms_equivalence_and_var_weights_counterexample :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hM := ocmsPerturb_isDiscreteMarkovKernel (dp := 5) (B := 3) (ε := 1) (by decide) zero_le_one
    let hM₁ := ocmsHighBucket_isDiscreteMarkovKernel (dp := 5) (B := 3) (ε := 1)
      (by decide) zero_le_one (by decide)
    let hM₂ := ocmsLowBucket_isDiscreteMarkovKernel (dp := 5) (B := 3) (ε := 1)
      (by decide) zero_le_one
    let osc₁ := ocmsHighBucket_oscMechanism (dp := 5) (B := 3) (ε := 1)
      (by decide) zero_le_one (by decide)
    let osc₂ := ocmsLowBucket_oscMechanism (dp := 5) (B := 3) (ε := 1) (by decide) zero_le_one
    let Q := ocmsSplitRecon 5 3 (by decide) 1
    let Q₁ := symReconMatrix osc₁.toSymmetric.supportMat
      (oscSelfProb 5 1 ((5 / 3 + 1 : ℕ) : ℝ)) (oscCrossProb 5 1 ((5 / 3 + 1 : ℕ) : ℝ))
    let Q₂ := symReconMatrix osc₂.toSymmetric.supportMat
      (oscSelfProb 5 1 ((5 / 3 : ℕ) : ℝ)) (oscCrossProb 5 1 ((5 / 3 : ℕ) : ℝ))
    let X : Fin 1 → Fin 5 := fun _ ↦ 0
    let wNaive : ℝ := ((5 % 3 : ℕ) : ℝ) / (3 : ℝ)
    ocmsHighWeight 5 3 1 ≠ wNaive ∧ wNaive < ocmsHighWeight 5 3 1 ∧
      Var[fun O ↦ linearEstimator Q O 0; clientResponseMeasure hM X] ≠
        wNaive * Var[fun O₁ ↦ linearEstimator Q₁ O₁ 0; clientResponseMeasure hM₁ X] +
          (1 - wNaive) * Var[fun O₂ ↦ linearEstimator Q₂ O₂ 0; clientResponseMeasure hM₂ X] := by
  intro inst hM hM₁ hM₂ osc₁ osc₂ Q Q₁ Q₂ X wNaive
  have : Fact (Nat.Prime 5) := inst
  have hne : ocmsHighWeight 5 3 1 ≠ wNaive := by
    dsimp only [wNaive]
    rw [ne_eq, show (3 : ℝ) = ((3 : ℕ) : ℝ) from by norm_num,
      ocmsHighWeight_eq_mod_div_iff (dp := 5) (B := 3) (by decide) (by decide) zero_le_one]
    norm_num
  have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have he_sub : 0 < Real.exp 1 - 1 := sub_pos.mpr hexp1
  have hlt : wNaive < ocmsHighWeight 5 3 1 := by
    dsimp only [wNaive]; rw [ocmsHighWeight_def]
    norm_num only
    have hpos : 0 < (5 : ℝ) * (Real.exp 1 + 3 - 1) := by linarith
    rw [div_lt_div_iff₀ (by norm_num) hpos]
    nlinarith
  have hmix := ocmsSplitEst_var_eq_osc_mixture (dp := 5) (B := 3) (n := 1)
    (by decide) (by decide) (le_refl 1) zero_lt_one (by decide) X 0
  dsimp only at hmix
  have hv₁ := (osc₁.var_freq_eq (by decide) (le_refl 1) zero_lt_one (by decide) (by decide)
    hM₁ X 0).2
  have hv₂ := (osc₂.var_freq_eq (by decide) (le_refl 1) zero_lt_one (by decide) (by decide)
    hM₂ X 0).2
  have hf0 : empiricalFreq X 0 = 1 := by simp [X, empiricalFreq_apply]
  have hv1_eq : Var[fun O₁ ↦ linearEstimator Q₁ O₁ 0; clientResponseMeasure hM₁ X] =
      (8 * Real.exp 1) / (3 * (Real.exp 1 - 1) ^ 2) := by
    rw [hv₁, hf0, oscVarConst_def, oscVarSlope_def]
    have hk : ((5 / 3 + 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [hk, Nat.cast_one, one_mul]
    field_simp [he_sub.ne']; ring
  have hv2_eq : Var[fun O₂ ↦ linearEstimator Q₂ O₂ 0; clientResponseMeasure hM₂ X] =
      (4 * Real.exp 1) / (Real.exp 1 - 1) ^ 2 := by
    rw [hv₂, hf0, oscVarConst_def, oscVarSlope_def]
    have hk : ((5 / 3 : ℕ) : ℝ) = 1 := by norm_num
    rw [hk, one_mul]
    field_simp [he_sub.ne']; ring
  dsimp only [hM, hM₁, hM₂, osc₁, osc₂, Q, Q₁, Q₂] at hv1_eq hv2_eq
  have hv_lt : (8 * Real.exp 1) / (3 * (Real.exp 1 - 1) ^ 2) <
      (4 * Real.exp 1) / (Real.exp 1 - 1) ^ 2 := by
    rw [← sub_pos]
    have hdiff : (4 * Real.exp 1) / (Real.exp 1 - 1) ^ 2 -
        (8 * Real.exp 1) / (3 * (Real.exp 1 - 1) ^ 2) =
        (4 * Real.exp 1) / (3 * (Real.exp 1 - 1) ^ 2) := by
      field_simp [he_sub.ne']; ring
    rw [hdiff]; positivity
  refine ⟨hne, hlt, ?_⟩
  dsimp only [hM, hM₁, hM₂, osc₁, osc₂, Q, Q₁, Q₂]
  rw [hmix, hv1_eq, hv2_eq]
  exact ne_of_lt (by nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hv_lt)])

/-- Counterexample to applying `cor:cms_deviation` (`usenix.tex:717`) with $(1 + \alpha)(1 + \beta)$
at rounded hash range $B = \mathrm{round}(1 + e^\varepsilon)$: at $d = 100, d' = 101, B = 4,
\varepsilon = \ln(11/4), n = 1$, we have $|4 - (1 + e^\varepsilon)| = 1/4 \le 1/2$, yet the exact
OCMS risk strictly exceeds $\mathcal{L}_2^*(1)(1 + \alpha)(1 + \beta)$. -/
theorem erratum_cor_cms_deviation_rounded_B_counterexample :
    have : Fact (Nat.Prime 101) := ⟨by decide⟩
    let d : ℕ := 100
    let dp : ℕ := 101
    let B : ℕ := 4
    let n : ℕ := 1
    let ε : ℝ := Real.log (11 / 4)
    let hMd := ocmsRestrictKernel_isDiscreteMarkovKernel (d := d) (dp := dp) (B := B)
      (by decide) (by decide) (Real.log_pos (x := 11 / 4) (by norm_num)).le
    let Qd := ocmsRestrictRecon (d := d) (dp := dp) (B := B) (by decide) (by decide) ε
    0 < ε ∧ Real.exp ε + 1 < (d : ℝ) ∧ |(B : ℝ) - (Real.exp ε + 1)| ≤ 1 / 2 ∧
      optimalFreqL2Star d n ε * (1 + ocmsAlpha d ε) * (1 + ocmsBeta d dp ε) <
        worstFreqL2Loss (n := n) hMd (linearEstimator Qd) := by
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  have hlog : 0 < Real.log (11 / 4) := Real.log_pos (by norm_num)
  have hexp : Real.exp (Real.log (11 / 4)) = 11 / 4 := Real.exp_log (by norm_num)
  have hloss := (ocms_worstFreqL2Loss_eq (d := 100) (dp := 101) (B := 4) (n := 1)
    (by decide) (by decide) (by decide) (by decide) (le_refl 1) hlog).2
  refine ⟨hlog, by rw [hexp]; norm_num, by rw [hexp]; norm_num, ?_⟩
  rw [hloss, ocmsHighWeight_def, oscExtendedFreqL2Loss_def, oscExtendedFreqL2Loss_def,
    oscVarConst_def, oscVarConst_def, oscVarSlope_def, oscVarSlope_def,
    optimalFreqL2Star_def, ocmsAlpha_def, ocmsBeta_def, hexp]
  norm_num

end DeviationAndCMSCounterexamples

section Prop1NonIntegralAndL1POptimalityCounterexamples

private lemma prop1_d3_trace_le {m : ℕ} {P : Matrix (Fin m) (Fin 3) ℝ}
    (E : ExtremalMechanism P (Real.log (3 / 2)))
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) :
    Matrix.trace (fisherUnconstrained P (fun _ ↦ 1 / 3)) ≤ 153 / 49 := by
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hexp : Real.exp (Real.log (3 / 2)) = 3 / 2 := Real.exp_log (by norm_num)
  have htr := trace_fisherUnconstrained_extremal_eq E (by decide : 1 ≤ 3) hlog
  rw [show (fun _ : Fin 3 ↦ (1 : ℝ) / ((3 : ℕ) : ℝ)) = fun _ ↦ 1 / 3 by norm_num] at htr
  have hrow_sum : ∀ o : Fin m, ∑ x : Fin 3, P o x =
      E.baseProb o * ((Real.exp (Real.log (3 / 2)) - 1) * E.supportSize o + 3) := fun o ↦ by
    simp_rw [E.entry_eq o, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, ← E.supportSize_def o]
    norm_num
  have hsum_row : ∑ o : Fin m,
      E.baseProb o * ((Real.exp (Real.log (3 / 2)) - 1) * E.supportSize o + 3) = 3 := by
    calc ∑ o : Fin m, E.baseProb o * ((Real.exp (Real.log (3 / 2)) - 1) * E.supportSize o + 3)
        = ∑ o : Fin m, ∑ x : Fin 3, P o x := Finset.sum_congr rfl fun o _ ↦ (hrow_sum o).symm
      _ = ∑ x : Fin 3, ∑ o : Fin m, P o x := Finset.sum_comm
      _ = 3 := by
        have hcol : ∀ x : Fin 3, ∑ o : Fin m, P o x = 1 := fun x ↦ by simpa using hP.sum_eq_one x
        simp_rw [hcol, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]; norm_num
  have hterm : ∀ o : Fin m, E.baseProb o *
      (((Real.exp (Real.log (3 / 2)) ^ 2 - 1) * E.supportSize o + 3) /
        ((Real.exp (Real.log (3 / 2)) - 1) * E.supportSize o + 3)) ≤
      (17 / 49 : ℝ) * (E.baseProb o *
        ((Real.exp (Real.log (3 / 2)) - 1) * E.supportSize o + 3)) := fun o ↦ by
    have hk : E.supportSize o = 0 ∨ E.supportSize o = 1 ∨ E.supportSize o = 2 ∨
        E.supportSize o = 3 := by
      rw [E.supportSize_def, Fin.sum_univ_three]
      rcases E.supportMat_binary o 0 with h0 | h0 <;>
        rcases E.supportMat_binary o 1 with h1 | h1 <;>
        rcases E.supportMat_binary o 2 with h2 | h2 <;>
        simp [h0, h1, h2] <;> norm_num
    have hp := E.baseProb_nonneg o
    rcases hk with hk0 | hk1 | hk2 | hk3
    · rw [hk0, hexp]; norm_num; linarith
    · rw [hk1, hexp]; norm_num; linarith
    · rw [hk2, hexp]; norm_num; linarith
    · rw [hk3, hexp]; norm_num; linarith
  rw [htr]
  calc ((3 : ℕ) : ℝ) * ∑ o : Fin m, E.baseProb o *
        (((Real.exp (Real.log (3 / 2)) ^ 2 - 1) * E.supportSize o + 3) /
          ((Real.exp (Real.log (3 / 2)) - 1) * E.supportSize o + 3))
      ≤ ((3 : ℕ) : ℝ) * ∑ o : Fin m, (17 / 49 : ℝ) * (E.baseProb o *
          ((Real.exp (Real.log (3 / 2)) - 1) * E.supportSize o + 3)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ ↦ hterm o) (by norm_num)
    _ = 153 / 49 := by rw [← Finset.mul_sum, hsum_row]; norm_num

private lemma prop1_d3_ext_fisher_props {m : ℕ} {M : Fin 3 → Fin m → ℝ}
    (hM : IsLDPMechanism M (Real.log (3 / 2)))
    (hInj_ext : Function.Injective (perturbMatrix
      (kernelOfMatrix (extremalizePerturb (by decide : 1 ≤ 3) M (Real.log (3 / 2))))).mulVec) :
    let Pext := extremalizePerturb (by decide : 1 ≤ 3) M (Real.log (3 / 2))
    let A := fisherUnconstrained Pext (fun _ ↦ 1 / 3)
    98 / 3 ≤ Matrix.trace A⁻¹ - 1 / 3 ∧ 32 ≤ Matrix.trace A⁻¹ - 1 ∧
      3 * (((3 : ℝ) - 1) ^ 2 / (Matrix.trace A - 3)) ≥ 98 := by
  intro Pext A
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  let E := Classical.choice (extremalization_exists (by decide : 1 ≤ 3) hM hlog.le).1
  let hPext := (isLDPMechanism_iff.mp
    (extremalization_exists (by decide : 1 ≤ 3) hM hlog.le).2.1).1
  have hA_pd : A.PosDef := by
    have h := fisherUnconstrained_posDef hPext
      (by simpa [perturbMatrix_kernelOfMatrix] using hInj_ext)
      (θ := fun _ : Fin 3 ↦ 1 / 3) (fun _ ↦ by norm_num)
    rwa [perturbMatrix_kernelOfMatrix] at h
  have hA1 : A *ᵥ allOnesVec 3 = (3 : ℝ) • allOnesVec 3 := by
    have hmul := fisherUnconstrained_mulVec_theta hPext
      (θ := fun _ : Fin 3 ↦ 1 / 3) (fun _ ↦ by norm_num)
    rw [perturbMatrix_kernelOfMatrix] at hmul
    have hvec : ((1 / (3 : ℝ)) • allOnesVec 3) = (fun _ : Fin 3 ↦ 1 / 3) :=
      funext fun _ ↦ by simp [allOnesVec_apply]
    have hmul1 : A *ᵥ ((1 / (3 : ℝ)) • allOnesVec 3) = allOnesVec 3 := by rw [hvec]; exact hmul
    rw [Matrix.mulVec_smul] at hmul1
    have hmul' := congrArg ((3 : ℝ) • ·) hmul1
    rwa [smul_smul, show (3 : ℝ) * (1 / 3) = 1 by norm_num, one_smul] at hmul'
  obtain ⟨htr_pos, htr_inv⟩ := trace_inv_ge_of_posDef_mulVec_allOnes (by decide : 2 ≤ 3) hA_pd hA1
  have hT := prop1_d3_trace_le E hPext
  have hdiv : (98 / 3 : ℝ) ≤ ((3 : ℝ) - 1) ^ 2 / (Matrix.trace A - 3) := by
    rw [show (98 / 3 : ℝ) = ((3 : ℝ) - 1) ^ 2 / ((153 / 49 : ℝ) - 3) by norm_num]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by simpa using htr_pos) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have htr_inv' : 1 / (3 : ℝ) + ((3 : ℝ) - 1) ^ 2 / (Matrix.trace A - 3) ≤ Matrix.trace A⁻¹ := by
      simpa using htr_inv
    linarith
  · have htr_inv' : 1 / (3 : ℝ) + ((3 : ℝ) - 1) ^ 2 / (Matrix.trace A - 3) ≤ Matrix.trace A⁻¹ := by
      simpa using htr_inv
    linarith
  · linarith

/-- Counterexample to strict equality `=` in the $d \ge e^\varepsilon + 1$ branch of
`Proposition 1` (`usenix.tex:87-99`) when $k^* = d / (e^\varepsilon + 1) \notin \mathbb{N}$:
at $d = 3, \varepsilon = \ln(3/2)$, $e^\varepsilon + 1 = 5/2 \le 3$ and
$k^* = 6/5 \notin \mathbb{N}$, giving $\mathcal{L}_2^*(n) = 94/(3n)$ (freq) and $32/n$ (dist),
yet every $\varepsilon$-LDP mechanism and unbiased estimator has `worstFreqL2Loss ≥ 32 / n` and
`worstDistL2Loss ≥ (98/3)/n`, and every arbitrary estimator sequence satisfies
`liminf √n * worstDistL1Loss ≥ 14 / √π > √(192 / π)`, achieved by $k = 1$ Subset Selection. -/
theorem erratum_prop1_nonintegral_kStar_counterexample :
    let d : ℕ := 3
    let ε : ℝ := Real.log (3 / 2)
    0 < ε ∧ Real.exp ε + 1 ≤ (d : ℝ) ∧
      (∀ k : ℕ, (k : ℝ) ≠ (d : ℝ) / (Real.exp ε + 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        optimalFreqL2Star d n ε = 94 / (3 * (n : ℝ)) ∧
        optimalDistL2Star d n ε = 32 / (n : ℝ) ∧
        optimalFreqL2Star d n ε < 32 / (n : ℝ) ∧
        optimalDistL2Star d n ε < (98 / 3) / (n : ℝ) ∧
        (∀ (m : ℕ) (M : Fin d → Fin m → ℝ) (hM : IsLDPMechanism M ε)
          (est : (Fin n → Fin m) → Fin d → ℝ),
            IsUnbiasedFreqEst (isLDPMechanism_iff.mp hM).1 est →
              32 / (n : ℝ) ≤ worstFreqL2Loss (isLDPMechanism_iff.mp hM).1 est) ∧
        (∀ (m : ℕ) (M : Fin d → Fin m → ℝ) (hM : IsLDPMechanism M ε)
          (est : (Fin n → Fin m) → Fin d → ℝ),
            IsUnbiasedDistEst (isLDPMechanism_iff.mp hM).1 n est →
              (98 / 3) / (n : ℝ) ≤ worstDistL2Loss (isLDPMechanism_iff.mp hM).1 est)) ∧
      (∀ (m : ℕ) (M : Fin d → Fin m → ℝ) (hM : IsLDPMechanism M ε)
        (est : (n' : ℕ) → (Fin n' → Fin m) → Fin d → ℝ),
          √(2 * (d : ℝ) * ((1 : ℝ) * optimalDistL2Star d 1 ε) / Real.pi) < 14 / √Real.pi ∧
            ENNReal.ofReal (14 / √Real.pi) ≤ Filter.atTop.liminf fun n' : ℕ ↦
              ENNReal.ofReal (√(n' : ℝ) * worstDistL1Loss (isLDPMechanism_iff.mp hM).1 (est n'))) ∧
      (let osc := subsetSelectionOSCMechanism (d := d) (k := 1) (by decide) (le_refl 1)
        (by decide) (Real.log_pos (x := 3 / 2) (by norm_num))
       let Q := symReconMatrix osc.toSymmetric.supportMat (oscSelfProb d ε 1) (oscCrossProb d ε 1)
       let hP := subsetSelectionMatrix_isDiscreteMarkovKernel (d := d) (k := 1) (le_refl 1)
         (by decide) (Real.log_pos (x := 3 / 2) (by norm_num)).le
       (∀ n : ℕ, 1 ≤ n →
         worstFreqL2Loss (n := n) hP (linearEstimator Q) = 32 / (n : ℝ) ∧
         worstDistL2Loss (n := n) hP (linearEstimator Q) = (98 / 3) / (n : ℝ)) ∧
       Tendsto (fun n' : ℕ ↦ √(n' : ℝ) * worstDistL1Loss (n := n') hP (linearEstimator Q))
         atTop (𝓝 (14 / √Real.pi))) := by
  dsimp only
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hexp : Real.exp (Real.log (3 / 2)) = 3 / 2 := Real.exp_log (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨hlog, by rw [hexp]; norm_num, fun k hk ↦ ?_, fun n hn ↦ ?_,
    fun m M hM est ↦ ?_, ?_⟩
  · rw [hexp] at hk
    have hmul : (5 : ℝ) * (k : ℝ) = 6 := by linarith
    have hnat : 5 * k = 6 := by exact_mod_cast hmul
    omega
  · have hn_pos : (0 : ℝ) < n := by positivity
    have hF : optimalFreqL2Star 3 n (Real.log (3 / 2)) = 94 / (3 * (n : ℝ)) := by
      rw [optimalFreqL2Star_def, hexp]; field_simp [hn_pos.ne']; norm_num
    have hD : optimalDistL2Star 3 n (Real.log (3 / 2)) = 32 / (n : ℝ) := by
      rw [optimalDistL2Star_def, hF]; field_simp [hn_pos.ne']; norm_num
    refine ⟨hF, hD, by rw [hF, div_lt_div_iff₀ (by positivity) hn_pos]; linarith,
      by rw [hD]; exact div_lt_div_of_pos_right (by norm_num) hn_pos,
      fun m M hM est hunb ↦ ?_, fun m M hM est hunb ↦ ?_⟩
    · let Pext := extremalizePerturb (by decide : 1 ≤ 3) M (Real.log (3 / 2))
      let hPext := (isLDPMechanism_iff.mp
        (extremalization_exists (by decide : 1 ≤ 3) hM hlog.le).2.1).1
      have hpres := extremalizeEstimator_preserves_risks (by decide : 1 ≤ 3) hM hlog.le est
      have hunb_ext : IsUnbiasedFreqEst hPext (extremalizeEstimator est) :=
        isUnbiasedFreqEst_iff.mpr fun X x ↦
          (hpres.1 X x).trans ((isUnbiasedFreqEst_iff.mp hunb) X x)
      have hInj_ext := injective_perturbMatrix_mulVec_of_isUnbiasedFreqEst hPext hn hunb_ext
      have hpopt := (isPOptimalFreqL2_iff.mp
        (urp_optRecon_pOptimal_freq (by decide : 2 ≤ 3) hn hPext hInj_ext)).2
        (extremalizeEstimator est) hunb_ext
      have hloss := urp_optRecon_worstFreqL2Loss (by decide : 2 ≤ 3) hn hPext hInj_ext
      simp only [perturbMatrix_kernelOfMatrix,
        show (fun _ : Fin 3 ↦ (1 : ℝ) / ((3 : ℕ) : ℝ)) = fun _ ↦ 1 / 3 by norm_num] at hloss hpopt
      rw [hloss, hpres.2.2.2.2.2.1] at hpopt
      have hge := (prop1_d3_ext_fisher_props hM hInj_ext).2.1
      exact (div_le_div_of_nonneg_right hge hn_pos.le).trans hpopt
    · let Pext := extremalizePerturb (by decide : 1 ≤ 3) M (Real.log (3 / 2))
      let hPext := (isLDPMechanism_iff.mp
        (extremalization_exists (by decide : 1 ≤ 3) hM hlog.le).2.1).1
      have hpres := extremalizeEstimator_preserves_risks (by decide : 1 ≤ 3) hM hlog.le est
      have hunb_ext : IsUnbiasedDistEst hPext n (extremalizeEstimator est) :=
        isUnbiasedDistEst_iff.mpr fun θ x ↦
          (hpres.2.2.1 θ x).trans ((isUnbiasedDistEst_iff.mp hunb) θ x)
      have hInj_ext := injective_perturbMatrix_mulVec_of_isUnbiasedDistEst hPext hn hunb_ext
      let θu := uniformSimplex (by decide : 1 ≤ 3)
      have hcr := cramerRao_distL2_lower_bound hPext hInj_ext hn θu
        (fun x ↦ by rw [uniformSimplex_weights]; positivity) hunb_ext
      rw [perturbMatrix_kernelOfMatrix] at hcr
      have hvec : (fun x : Fin 3 ↦ (θu.weights x : ℝ)) = fun _ ↦ 1 / 3 :=
        funext fun x ↦ by rw [uniformSimplex_weights]; norm_num
      have htr : Matrix.trace (Matrix.vecMulVec (fun _ : Fin 3 ↦ (1 / 3 : ℝ))
          (fun _ : Fin 3 ↦ 1 / 3)) = 1 / 3 := by
        simp [Matrix.trace, Matrix.vecMulVec_apply]
      rw [distL2LowerBound_def, fisherConstrainedInv_def, Matrix.trace_sub, hvec, htr] at hcr
      have hle_w : distL2Loss hPext (extremalizeEstimator est) θu ≤
          worstDistL2Loss (isLDPMechanism_iff.mp hM).1 est := by
        rw [← hpres.2.2.2.2.2.2.2, worstDistL2Loss_def]
        exact le_csSup (bddAbove_range_distL2Loss hPext (extremalizeEstimator est)) ⟨θu, rfl⟩
      have hge := (prop1_d3_ext_fisher_props hM hInj_ext).1
      exact (div_le_div_of_nonneg_right hge hn_pos.le).trans (hcr.trans hle_w)
  · have hD1 : optimalDistL2Star 3 1 (Real.log (3 / 2)) = 32 := by
      rw [optimalDistL2Star_def, optimalFreqL2Star_def, hexp]; norm_num
    have hlt : √(2 * ((3 : ℕ) : ℝ) * ((1 : ℝ) * optimalDistL2Star 3 1 (Real.log (3 / 2))) /
        Real.pi) < 14 / √Real.pi := by
      rw [hD1, show (14 : ℝ) / √Real.pi = √(196 / Real.pi) by
        rw [Real.sqrt_div (by norm_num), show (196 : ℝ) = 14 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      norm_num; exact div_lt_div_of_pos_right (by norm_num) hpi
    refine ⟨hlt, ?_⟩
    rcases simplexLAN_worstDistL1Loss_lower_bound (d := 3) (by decide) hlog hM est with
      ⟨_, htop⟩ | ⟨hInj_P, hlim⟩
    · rw [htop]; exact le_top
    · let Pext := extremalizePerturb (by decide : 1 ≤ 3) M (Real.log (3 / 2))
      let hPext := (isLDPMechanism_iff.mp
        (extremalization_exists (by decide : 1 ≤ 3) hM hlog.le).2.1).1
      have hInj_ext : Function.Injective (perturbMatrix (kernelOfMatrix Pext)).mulVec := by
        simpa [perturbMatrix_kernelOfMatrix] using hInj_P
      have hdiag := sum_sqrt_fisherConstrainedInv_diag_ge (by decide : 2 ≤ 3) hPext hInj_ext
      simp only [perturbMatrix_kernelOfMatrix] at hdiag
      have h14 : (14 : ℝ) / √Real.pi = √(2 * ((3 : ℝ) * (98 / 3)) / Real.pi) := by
        rw [show (2 : ℝ) * (3 * (98 / 3)) = 14 ^ 2 by norm_num,
          Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
      have hsqrt_le : √(2 * ((3 : ℝ) * (98 / 3)) / Real.pi) ≤
          ∑ x : Fin 3, √(2 * fisherConstrainedInv Pext (fun _ ↦ 1 / 3) x x / Real.pi) := by
        have hge := (prop1_d3_ext_fisher_props hM hInj_ext).2.2
        have hge' : (3 : ℝ) * (98 / 3) ≤ (3 : ℝ) * (((3 : ℝ) - 1) ^ 2 /
            (Matrix.trace (fisherUnconstrained Pext (fun _ ↦ 1 / 3)) - 3)) :=
          (show (3 : ℝ) * (98 / 3) = 98 by norm_num).symm ▸ hge
        have hdiag' : √((3 : ℝ) * (((3 : ℝ) - 1) ^ 2 /
            (Matrix.trace (fisherUnconstrained Pext (fun _ ↦ 1 / 3)) - 3))) ≤
            ∑ x : Fin 3, √(fisherConstrainedInv Pext (fun _ ↦ 1 / 3) x x) := by
          simpa only [show (1 : ℝ) / ((3 : ℕ) : ℝ) = 1 / 3 by norm_num, Nat.cast_ofNat] using hdiag
        have hA_ge : √((3 : ℝ) * (98 / 3)) ≤
            ∑ x : Fin 3, √(fisherConstrainedInv Pext (fun _ ↦ 1 / 3) x x) :=
          (Real.sqrt_le_sqrt hge').trans hdiag'
        have hc := mul_le_mul_of_nonneg_left hA_ge (Real.sqrt_nonneg (2 / Real.pi))
        rw [← Real.sqrt_mul (div_nonneg zero_le_two hpi.le)] at hc
        have hrhs : √(2 / Real.pi) *
              ∑ x : Fin 3, √(fisherConstrainedInv Pext (fun _ ↦ 1 / 3) x x) =
            ∑ x : Fin 3, √(2 * fisherConstrainedInv Pext (fun _ ↦ 1 / 3) x x / Real.pi) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Real.sqrt_mul (div_nonneg zero_le_two hpi.le)]; congr 1; ring
        rw [hrhs] at hc
        exact hc.trans_eq' (congrArg Real.sqrt (by ring))
      rw [h14]
      exact (ENNReal.ofReal_le_ofReal hsqrt_le).trans hlim
  · let osc := subsetSelectionOSCMechanism (d := 3) (k := 1) (by decide) (le_refl 1)
      (by decide) hlog
    let hP := subsetSelectionMatrix_isDiscreteMarkovKernel (d := 3) (k := 1) (le_refl 1)
      (by decide) hlog.le
    refine ⟨fun n hn ↦ ?_, ?_⟩
    · have h1 := (osc.worstFreqL2Loss_eq (by decide) hn hlog (le_refl 1) (by decide) hP).2
      have h2 := (osc.worstDistL2Loss_eq (by decide) hn hlog (le_refl 1) (by decide) hP).2
      simp only [Nat.cast_one] at h1 h2
      rw [oscFreqL2Loss_one_eq (by decide) hn hlog, optimalFreqL2KOne_def, hexp] at h1 h2
      have hn_pos : (0 : ℝ) < n := by positivity
      refine ⟨?_, ?_⟩
      · rw [h1]; field_simp [hn_pos.ne']; norm_num
      · rw [h2]; field_simp [hn_pos.ne']; norm_num
    · have hlim := osc.tendsto_sqrt_mul_worstDistL1Loss (by decide) hlog (le_refl 1) (by decide) hP
      dsimp only at hlim
      simp only [Nat.cast_one] at hlim
      rwa [oscFreqL2Loss_one_eq (by decide) (le_refl 1) hlog, optimalFreqL2KOne_def, hexp,
        show (2 : ℝ) * (3 : ℕ) * (((((3 : ℕ) : ℝ) - 1) * (((3 : ℕ) : ℝ) + 2 * (3 / 2) - 2)) /
          (((1 : ℕ) : ℝ) * (3 / 2 - 1) ^ 2) + (1 - 1 / ((3 : ℕ) : ℝ))) / Real.pi =
          196 / Real.pi by norm_num,
        Real.sqrt_div (by norm_num), show (196 : ℝ) = 14 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)] at hlim

/-- Asymmetric $3 \times 3$ doubly-stochastic $\ln 3$-LDP matrix refuting all $\mathcal{L}_1$
$P$-optimality claims (`eq:urp_p_optimal` ($\mathcal{L}_1$), `eq:urp_l1_optimal`, and `usenix.tex`
lines 507–509, 535–537). -/
noncomputable def pAsym3 : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 25 : ℝ) • Matrix.of ![![15, 5, 5], ![5, 11, 9], ![5, 9, 11]]

/-- Exact inverse `qAsym3 = pAsym3⁻¹`. -/
noncomputable def qAsym3 : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • Matrix.of ![![4, -1, -1], ![-1, 14, -11], ![-1, -11, 14]]

private lemma pAsym3_sqrt_sum_le {a₀ a₁ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h0 : a₀ ≤ 25 / 16) (h12 : a₁ + a₂ ≤ 127 / 2) :
    ∑ x : Fin 3, √(2 * ![a₀, a₁, a₂] x / Real.pi) ≤ √(63001 / 200 / Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs0 : √a₀ ≤ 5 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hsq12 : (√a₁ + √a₂) ^ 2 ≤ 127 := by
    have hmul : 2 * √a₁ * √a₂ ≤ a₁ + a₂ := by
      nlinarith [Real.mul_self_sqrt ha₁, Real.mul_self_sqrt ha₂, sq_nonneg (√a₁ - √a₂)]
    nlinarith [Real.mul_self_sqrt ha₁, Real.mul_self_sqrt ha₂]
  have hs12 : √a₁ + √a₂ ≤ 113 / 10 := by
    have h := (sq_le_sq₀ (by positivity) (by norm_num)).mp
      (hsq12.trans (by norm_num : (127 : ℝ) ≤ (113 / 10) ^ 2))
    exact h
  have hsum_s : √a₀ + √a₁ + √a₂ ≤ 251 / 20 := by linarith
  have hsum_eq : ∑ x : Fin 3, √(2 * ![a₀, a₁, a₂] x / Real.pi) =
      √(2 / Real.pi) * (√a₀ + √a₁ + √a₂) := by
    have hv0 : ![a₀, a₁, a₂] 0 = a₀ := rfl
    have hv1 : ![a₀, a₁, a₂] 1 = a₁ := rfl
    have hv2 : ![a₀, a₁, a₂] 2 = a₂ := rfl
    rw [Fin.sum_univ_three, hv0, hv1, hv2]
    have hfac : ∀ a, 0 ≤ a → √(2 * a / Real.pi) = √(2 / Real.pi) * √a := fun a ha ↦ by
      rw [← Real.sqrt_mul (div_nonneg zero_le_two hpi.le)]; congr 1; ring
    rw [hfac a₀ ha₀, hfac a₁ ha₁, hfac a₂ ha₂]; ring
  rw [hsum_eq]
  refine (mul_le_mul_of_nonneg_left hsum_s (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 251 / 20),
    ← Real.sqrt_mul (div_nonneg zero_le_two hpi.le)]
  congr 1; ring

private lemma pAsym3_var_bound_eq :
    hadamardSq qAsym3 * pAsym3 =
      Matrix.of ![![5 / 2, 1, 1], ![16, 65 / 2, 31], ![16, 31, 65 / 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, hadamardSq_apply, pAsym3, qAsym3, Fin.sum_univ_three] <;> norm_num

private lemma pAsym3_dist_vec_bound {v : Fin 3 → ℝ} (hv_nn : ∀ x, 0 ≤ v x) (hv_sum : ∑ x, v x = 1) :
    let w : Fin 3 → ℝ := fun x ↦
      Matrix.mulVec (hadamardSq qAsym3 * pAsym3) v x - (v x) ^ 2
    w 0 ≤ 25 / 16 ∧ w 1 + w 2 ≤ 127 / 2 := by
  intro w
  rw [Fin.sum_univ_three] at hv_sum
  have hw0 : w 0 = 1 + (3 / 2 : ℝ) * v 0 - (v 0) ^ 2 := by
    dsimp only [w]; rw [pAsym3_var_bound_eq, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
    simp; linarith
  have hw1 : w 1 = 16 * v 0 + (65 / 2 : ℝ) * v 1 + 31 * v 2 - (v 1) ^ 2 := by
    dsimp only [w]; rw [pAsym3_var_bound_eq, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
    simp
  have hw2 : w 2 = 16 * v 0 + 31 * v 1 + (65 / 2 : ℝ) * v 2 - (v 2) ^ 2 := by
    dsimp only [w]; rw [pAsym3_var_bound_eq, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
    simp
  refine ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (v 0 - 3 / 4)]
  · nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), hv_nn 0]

private lemma pAsym3_freq_vec_bound {v : Fin 3 → ℝ} (hv_nn : ∀ x, 0 ≤ v x) (hv_sum : ∑ x, v x = 1) :
    let w : Fin 3 → ℝ := fun x ↦ Matrix.mulVec (hadamardSq qAsym3 * pAsym3) v x - v x
    w 0 ≤ 25 / 16 ∧ w 1 + w 2 ≤ 127 / 2 := by
  intro w
  rw [Fin.sum_univ_three] at hv_sum
  have h0_le : v 0 ≤ 1 := by linarith [hv_nn 0, hv_nn 1, hv_nn 2]
  have h12_le : v 1 + v 2 ≤ 1 := by linarith [hv_nn 0, hv_nn 1, hv_nn 2]
  have hw0 : w 0 = 1 + (1 / 2 : ℝ) * v 0 := by
    dsimp only [w]; rw [pAsym3_var_bound_eq, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
    simp; linarith
  have hw1 : w 1 = 16 * v 0 + (63 / 2 : ℝ) * v 1 + 31 * v 2 := by
    dsimp only [w]; rw [pAsym3_var_bound_eq, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
    simp; ring
  have hw2 : w 2 = 16 * v 0 + 31 * v 1 + (63 / 2 : ℝ) * v 2 := by
    dsimp only [w]; rw [pAsym3_var_bound_eq, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
    simp; ring
  exact ⟨by linarith, by nlinarith [hv_nn 0]⟩

/-- Counterexample refuting all asymptotic $\mathcal{L}_1$ $P$-optimality claims
(`eq:urp_p_optimal` ($\mathcal{L}_1$), `eq:urp_l1_optimal`, and `usenix.tex` lines 507–509,
535–537): for `pAsym3` at $d = m = 3, \varepsilon = \ln 3$, `URP(pAsym3, Q*)` strictly violates
`eq:urp_l1_optimal` ($\sqrt{325/\pi} > (5 + 10\sqrt{19})/(3\sqrt{\pi})$) and is strictly beaten in
both asymptotic $\mathcal{L}_1$ distribution and frequency estimation by the unpermuted linear
estimator `linearEstimator qAsym3` (yielding `¬ IsAsymptoticPOptimalDistL1` and
`¬ IsAsymptoticPOptimalFreqL1`). -/
theorem erratum_p_optimality_l1_asymmetric_counterexample :
    let ε : ℝ := Real.log 3
    let θu := uniformSimplex (d := 3) (by decide)
    IsLDPMechanism (kernelOfMatrix pAsym3) ε ∧
      IsUnbiasedRecon pAsym3 qAsym3 ∧
      Function.Injective pAsym3.mulVec ∧
      optReconMatrix pAsym3 = qAsym3 ∧
      (∀ (hP : IsDiscreteMarkovKernel (kernelOfMatrix pAsym3)),
        let hMU := urpPerturb_isDiscreteMarkovKernel (P := pAsym3) hP
        (Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstDistL1Loss (n := n) hMU
            (linearEstimator (urpRecon (optReconMatrix pAsym3)))) atTop (𝓝 √(325 / Real.pi)) ∧
          √(1 : ℝ) * distL1LowerBound pAsym3 θu 1 = (5 + 10 * √19) / (3 * √Real.pi) ∧
          √(1 : ℝ) * distL1LowerBound pAsym3 θu 1 < √(325 / Real.pi)) ∧
        (Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstFreqL1Loss (n := n) hMU
            (linearEstimator (urpRecon (optReconMatrix pAsym3)))) atTop (𝓝 √(321 / Real.pi))) ∧
        (∀ᶠ n : ℕ in atTop,
          √(n : ℝ) * worstDistL1Loss (n := n) hP (linearEstimator qAsym3) ≤ √(316 / Real.pi)) ∧
        (∀ᶠ n : ℕ in atTop,
          √(n : ℝ) * worstFreqL1Loss (n := n) hP (linearEstimator qAsym3) ≤ √(316 / Real.pi)) ∧
        √(316 / Real.pi) < √(321 / Real.pi) ∧ √(316 / Real.pi) < √(325 / Real.pi) ∧
        ¬ IsAsymptoticPOptimalDistL1 hMU hP
            (fun _ ↦ linearEstimator (urpRecon (optReconMatrix pAsym3))) ∧
        ¬ IsAsymptoticPOptimalFreqL1 hMU hP
            (fun _ ↦ linearEstimator (urpRecon (optReconMatrix pAsym3)))) := by
  dsimp only
  have hexp3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcol : ∀ x : Fin 3, ∑ o : Fin 3, kernelOfMatrix pAsym3 x o = 1 := fun x ↦ by
    fin_cases x <;> simp [kernelOfMatrix_apply, pAsym3, Fin.sum_univ_three] <;> norm_num
  have hnn : ∀ x o : Fin 3, 0 ≤ kernelOfMatrix pAsym3 x o := fun x o ↦ by
    fin_cases x <;> fin_cases o <;> simp [kernelOfMatrix_apply, pAsym3]
  have hKer : IsDiscreteMarkovKernel (kernelOfMatrix pAsym3) :=
    isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one.mpr ⟨hnn, hcol⟩
  have hldp : IsLDPMechanism (kernelOfMatrix pAsym3) (Real.log 3) := by
    rw [isLDPMechanism_iff]; refine ⟨hKer, fun x x' o ↦ ?_⟩
    rw [hexp3]
    fin_cases x <;> fin_cases x' <;> fin_cases o <;>
      simp [kernelOfMatrix_apply, pAsym3] <;> norm_num
  have hQ_eq : qAsym3 * pAsym3 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, qAsym3, pAsym3, Fin.sum_univ_three] <;> norm_num
  have hPQ_eq : pAsym3 * qAsym3 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, qAsym3, pAsym3, Fin.sum_univ_three] <;> norm_num
  have hQ_unb : IsUnbiasedRecon pAsym3 qAsym3 := isUnbiasedRecon_iff.mpr hQ_eq
  have hInj : Function.Injective pAsym3.mulVec := fun v₁ v₂ hv ↦ by
    have h := congrArg (qAsym3 *ᵥ ·) hv
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ_eq, Matrix.one_mulVec,
      Matrix.one_mulVec] at h
  have havg : ∀ o : Fin 3, avgRowVec pAsym3 o = 1 / 3 := fun o ↦ by
    fin_cases o <;> simp [avgRowVec_apply, pAsym3, Fin.sum_univ_three] <;> norm_num
  have hPT : pAsym3ᵀ = pAsym3 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply, pAsym3]
  have hQT : qAsym3ᵀ = qAsym3 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply, qAsym3]
  have hinvD : invDiag (avgRowVec pAsym3) = (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    rw [invDiag_apply, havg i, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> norm_num
  have hU_eq : fisherUnconstrained pAsym3 (fun _ ↦ 1 / 3) = (3 : ℝ) • (pAsym3 * pAsym3) := by
    rw [show (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) = fun _ ↦ 1 / ((3 : ℕ) : ℝ) by norm_num,
      fisherUnconstrained_uniform_eq, hPT, hinvD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hU_mul : fisherUnconstrained pAsym3 (fun _ ↦ 1 / 3) *
      ((1 / 3 : ℝ) • (qAsym3 * qAsym3)) = 1 := by
    rw [hU_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, one_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc pAsym3 qAsym3 qAsym3, hPQ_eq, Matrix.one_mul, hPQ_eq]
  have hU_inv : (fisherUnconstrained pAsym3 (fun _ ↦ 1 / 3))⁻¹ =
      (1 / 3 : ℝ) • (qAsym3 * qAsym3) := Matrix.inv_eq_right_inv hU_mul
  have hopt_eq : optReconMatrix pAsym3 = qAsym3 := by
    rw [optReconMatrix_def, show (fun _ : Fin 3 ↦ (1 : ℝ) / ((3 : ℕ) : ℝ)) = fun _ ↦ 1 / 3 by
      norm_num, hU_inv, hPT, hinvD, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_smul, Matrix.mul_one, Matrix.mul_assoc, hQ_eq,
      Matrix.mul_one]
  refine ⟨hldp, hQ_unb, hInj, hopt_eq, fun hP ↦ ?_⟩
  let hMU := urpPerturb_isDiscreteMarkovKernel (P := pAsym3) hP
  have hP_eq : perturbMatrix (kernelOfMatrix pAsym3) = pAsym3 := perturbMatrix_kernelOfMatrix pAsym3
  have hQ_unb' : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix pAsym3)) qAsym3 := by
    rwa [hP_eq]
  have htr_Q : Matrix.trace (qAsym3 * avgDiag pAsym3 * qAsym3ᵀ) = 109 / 2 := by
    have havgD : avgDiag pAsym3 = (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      rw [avgDiag_def, Matrix.diagonal_apply, havg i, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs <;> norm_num
    rw [havgD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQT, Matrix.trace_smul,
      Matrix.trace]
    simp [qAsym3, Fin.sum_univ_three]; norm_num
  have hlim_dist : Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstDistL1Loss (n := n) hMU
      (linearEstimator (urpRecon (optReconMatrix pAsym3)))) atTop (𝓝 √(325 / Real.pi)) := by
    have h := tendsto_sqrt_mul_worstDistL1Loss_urp (by decide : 2 ≤ 3) hP hQ_unb'
    dsimp only at h; simp only [hP_eq, htr_Q] at h; rw [hopt_eq]
    rwa [show 2 * ((3 : ℕ) : ℝ) * (109 / 2 - 1 / ((3 : ℕ) : ℝ)) / Real.pi = 325 / Real.pi by
      norm_num] at h
  have hlim_freq : Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstFreqL1Loss (n := n) hMU
      (linearEstimator (urpRecon (optReconMatrix pAsym3)))) atTop (𝓝 √(321 / Real.pi)) := by
    have h := tendsto_sqrt_mul_worstFreqL1Loss_urp (by decide : 2 ≤ 3) hP hQ_unb'
    dsimp only at h; simp only [hP_eq, htr_Q] at h; rw [hopt_eq]
    rwa [show 2 * ((3 : ℕ) : ℝ) * (109 / 2 - 1) / Real.pi = 321 / Real.pi by norm_num] at h
  have hlb_val : √(1 : ℝ) * distL1LowerBound pAsym3 (uniformSimplex (by decide)) 1 =
      (5 + 10 * √19) / (3 * √Real.pi) := by
    have hdiag_val : ∀ x : Fin 3, fisherConstrainedInv pAsym3
        (fun y ↦ ((uniformSimplex (by decide : 1 ≤ 3)).weights y : ℝ)) x x =
        ![25 / 18, 475 / 18, 475 / 18] x := fun x ↦ by
      rw [fisherConstrainedInv_apply,
        show (fun y : Fin 3 ↦ ((uniformSimplex (by decide : 1 ≤ 3)).weights y : ℝ)) =
          fun _ ↦ 1 / 3 from funext fun _ ↦ by rw [uniformSimplex_weights]; norm_num,
        hU_inv]
      fin_cases x <;> simp [qAsym3] <;> norm_num
    rw [Real.sqrt_one, one_mul, distL1LowerBound_def, Fin.sum_univ_three,
      hdiag_val 0, hdiag_val 1, hdiag_val 2]
    have hv0 : (![25 / 18, 475 / 18, 475 / 18] : Fin 3 → ℝ) 0 = 25 / 18 := rfl
    have hv1 : (![25 / 18, 475 / 18, 475 / 18] : Fin 3 → ℝ) 1 = 475 / 18 := rfl
    have hv2 : (![25 / 18, 475 / 18, 475 / 18] : Fin 3 → ℝ) 2 = 475 / 18 := rfl
    rw [hv0, hv1, hv2]
    simp only [Nat.cast_one, one_mul]
    rw [show 2 * (25 / 18 : ℝ) / Real.pi = (5 / 3) ^ 2 / Real.pi by norm_num,
      show 2 * (475 / 18 : ℝ) / Real.pi = ((5 / 3) ^ 2 * 19) / Real.pi by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num),
      Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hlb_lt : √(1 : ℝ) * distL1LowerBound pAsym3 (uniformSimplex (by decide)) 1 <
      √(325 / Real.pi) := by
    rw [hlb_val]
    have h19 : √(19 : ℝ) < 9 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hnum : (5 + 10 * √19) / (3 * √Real.pi) < 50 / (3 * √Real.pi) :=
      div_lt_div_of_pos_right (by linarith) (by positivity)
    have h50 : (50 : ℝ) / (3 * √Real.pi) = √((2500 / 9) / Real.pi) := by
      rw [Real.sqrt_div (by norm_num), show (2500 / 9 : ℝ) = (50 / 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; ring
    have hcmp : √((2500 / 9 : ℝ) / Real.pi) < √(325 / Real.pi) :=
      Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by norm_num) hpi)
    linarith [hnum, h50, hcmp]
  have hmid_lt : √(63001 / 200 / Real.pi) < √(316 / Real.pi) :=
    Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by norm_num) hpi)
  have hev_dist : ∀ᶠ n : ℕ in atTop,
      √(n : ℝ) * worstDistL1Loss (n := n) hP (linearEstimator qAsym3) ≤ √(316 / Real.pi) := by
    by_contra hnot
    obtain ⟨φ, hφ_mono, hφ_ge⟩ := Filter.extraction_of_frequently_atTop (by
      rw [Filter.not_eventually] at hnot; exact hnot.mono fun n hn ↦ lt_of_not_ge hn)
    have hφ_ge1 : ∀ j, 1 ≤ φ (j + 1) := fun j ↦
      Nat.succ_le_of_lt ((Nat.zero_le (φ 0)).trans_lt (hφ_mono (Nat.zero_lt_succ j)))
    let Mval : ℝ := (√(316 / Real.pi) + √(63001 / 200 / Real.pi)) / 2
    have hM_lt : Mval < √(316 / Real.pi) := by dsimp only [Mval]; linarith
    have hM_gt : √(63001 / 200 / Real.pi) < Mval := by dsimp only [Mval]; linarith
    have hex : ∀ j, ∃ θ : StdSimplex NNReal (Fin 3),
        Mval < √((φ (j + 1) : ℕ) : ℝ) *
          distL1Loss (n := φ (j + 1)) hP (linearEstimator qAsym3) θ := fun j ↦ by
      have hpos : 0 < √((φ (j + 1) : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hφ_ge1 j))
      have hlt : Mval / √((φ (j + 1) : ℕ) : ℝ) <
          worstDistL1Loss (n := φ (j + 1)) hP (linearEstimator qAsym3) := by
        rw [div_lt_iff₀' hpos]; linarith [hM_lt, hφ_ge (j + 1)]
      rw [worstDistL1Loss_def] at hlt
      obtain ⟨_, ⟨θ, rfl⟩, hy⟩ :=
        (lt_csSup_iff (bddAbove_range_distL1Loss_est hP (linearEstimator qAsym3))
          ⟨_, ⟨uniformSimplex (by decide), rfl⟩⟩).mp hlt
      exact ⟨θ, (div_lt_iff₀' hpos).mp hy⟩
    choose θ_seq hθ_gt using hex
    have hu : ∀ j x, x ∈ Set.univ → ((θ_seq j).weights x : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      fun j x _ ↦ ⟨((θ_seq j).weights x).coe_nonneg,
        (Finset.single_le_sum (fun x' _ ↦ ((θ_seq j).weights x').coe_nonneg)
          (Finset.mem_univ x)).trans_eq (by exact_mod_cast (θ_seq j).total_of_fintype)⟩
    obtain ⟨θ_lim, _, ψ, hψ_mono, hθ_lim⟩ :=
      (isCompact_univ_pi fun _ : Fin 3 ↦ isCompact_Icc).tendsto_subseq hu
    let nseq : ℕ → ℕ := fun j ↦ φ (ψ j + 1)
    have hθ_coord : ∀ x : Fin 3,
        Tendsto (fun j ↦ ((θ_seq (ψ j)).weights x : ℝ)) atTop (𝓝 (θ_lim x)) :=
      fun x ↦ (tendsto_pi_nhds.mp hθ_lim) x
    have hclt := tendsto_sqrt_mul_distL1Loss_linearEstimator_subseq hP hQ_unb' nseq
      ((hφ_mono.comp (hψ_mono.add_const 1)).tendsto_atTop) (fun j ↦ θ_seq (ψ j)) θ_lim hθ_coord
    have hθ_nn : ∀ x : Fin 3, 0 ≤ θ_lim x := fun x ↦
      ge_of_tendsto (hθ_coord x) (Eventually.of_forall fun j ↦ ((θ_seq (ψ j)).weights x).coe_nonneg)
    have hθ_sum : ∑ x : Fin 3, θ_lim x = 1 := by
      have hs := tendsto_finsetSum Finset.univ fun x _ ↦ hθ_coord x
      rw [show (fun j ↦ ∑ x : Fin 3, ((θ_seq (ψ j)).weights x : ℝ)) = fun _ ↦ 1 from
        funext fun j ↦ by exact_mod_cast (θ_seq (ψ j)).total_of_fintype] at hs
      exact tendsto_nhds_unique hs tendsto_const_nhds
    let w : Fin 3 → ℝ := fun x ↦ Matrix.mulVec (hadamardSq qAsym3 * pAsym3) θ_lim x -
      (θ_lim x) ^ 2
    have hw_nn : ∀ x : Fin 3, 0 ≤ w x := fun x ↦ by
      have hw_lim : Tendsto (fun j ↦ Matrix.mulVec (hadamardSq qAsym3 * pAsym3)
          (fun x' ↦ ((θ_seq (ψ j)).weights x' : ℝ)) x - ((θ_seq (ψ j)).weights x : ℝ) ^ 2)
          atTop (𝓝 (w x)) := by
        dsimp only [w]; simp_rw [Matrix.mulVec_apply_eq_sum]
        exact (tendsto_finsetSum Finset.univ fun x' _ ↦
          (hθ_coord x').const_mul _).sub ((hθ_coord x).pow 2)
      refine ge_of_tendsto hw_lim (Eventually.of_forall fun j ↦ ?_)
      have hv := (expectation_and_var_linearEstimator_dist hP hQ_unb'
        (θ_seq (ψ j)) (le_refl 1) x).2
      simp only [Nat.cast_one, div_one, hP_eq] at hv
      rw [← hv]; exact variance_nonneg _ _
    have hw_bd := pAsym3_dist_vec_bound hθ_nn hθ_sum
    have hsum_le : ∑ x : Fin 3, √(2 * w x / Real.pi) ≤ √(63001 / 200 / Real.pi) := by
      simpa only [show ![w 0, w 1, w 2] = w by ext i; fin_cases i <;> rfl] using
        pAsym3_sqrt_sum_le (hw_nn 0) (hw_nn 1) (hw_nn 2) hw_bd.1 hw_bd.2
    rw [hP_eq] at hclt
    have hev : ∀ᶠ j in atTop,
        √(nseq j : ℝ) * distL1Loss (n := nseq j) hP
          (linearEstimator qAsym3) (θ_seq (ψ j)) < Mval :=
      hclt (Iio_mem_nhds (hsum_le.trans_lt hM_gt))
    obtain ⟨j, hj⟩ := hev.exists
    exact not_lt_of_ge (hθ_gt (ψ j)).le hj
  have hev_freq : ∀ᶠ n : ℕ in atTop,
      √(n : ℝ) * worstFreqL1Loss (n := n) hP (linearEstimator qAsym3) ≤ √(316 / Real.pi) := by
    have hmax : ∀ n : ℕ, ∃ X : Fin n → Fin 3,
        freqL1Loss (n := n) hP (linearEstimator qAsym3) X =
          worstFreqL1Loss (n := n) hP (linearEstimator qAsym3) := fun n ↦ by
      obtain ⟨X₀, _, hmax_X⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n → Fin 3))
        (fun X ↦ freqL1Loss (n := n) hP (linearEstimator qAsym3) X)
        ⟨fun _ ↦ 0, Finset.mem_univ _⟩
      rw [worstFreqL1Loss_def]
      exact ⟨X₀, le_antisymm
        (le_csSup (bddAbove_range_freqL1Loss hP (linearEstimator qAsym3)) ⟨X₀, rfl⟩)
        (csSup_le ⟨_, ⟨X₀, rfl⟩⟩ fun _ ⟨X, hy⟩ ↦ hy ▸ hmax_X X (Finset.mem_univ X))⟩
    choose Xmax hXmax using hmax
    have hdiff := tendsto_freqL1Loss_sub_sqrt_var hP hQ_unb' Xmax
    let δ : ℝ := √(316 / Real.pi) - √(63001 / 200 / Real.pi)
    have hδ : 0 < δ := sub_pos.mpr hmid_lt
    filter_upwards [Ici_mem_atTop 1, hdiff (Metric.ball_mem_nhds 0 hδ)] with n (hn : 1 ≤ n) hdn
    let w : Fin 3 → ℝ := fun x ↦ (n : ℝ) *
      Var[fun O ↦ linearEstimator qAsym3 O x; clientResponseMeasure hP (Xmax n)]
    have hw_eq : ∀ x : Fin 3, w x =
        Matrix.mulVec (hadamardSq qAsym3 * pAsym3) (empiricalFreq (Xmax n)) x -
          empiricalFreq (Xmax n) x := fun x ↦ by
      have hn_pos : (0 : ℝ) < n := by positivity
      dsimp only [w]; rw [var_linearEstimator_freq hP hQ_unb' (Xmax n) hn x, hP_eq]
      field_simp [hn_pos.ne']
    have hf_nn : ∀ x : Fin 3, 0 ≤ empiricalFreq (Xmax n) x := fun x ↦ by
      rw [empiricalFreq_apply]; positivity
    have hf_sum : ∑ x : Fin 3, empiricalFreq (Xmax n) x = 1 := by
      have hn_pos : (0 : ℝ) < n := by positivity
      simp_rw [empiricalFreq_apply, ← Finset.sum_div]
      rw [show ∑ x : Fin 3, ((Finset.univ.filter fun i : Fin n ↦ Xmax n i = x).card : ℝ) = n by
        exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := Xmax n)
          (t := (Finset.univ : Finset (Fin 3))) fun i _ ↦ Finset.mem_univ _).symm.trans (by simp),
        div_self hn_pos.ne']
    have hw_nn : ∀ x : Fin 3, 0 ≤ w x := fun x ↦
      mul_nonneg (Nat.cast_nonneg n) (variance_nonneg _ _)
    have hw_bd := pAsym3_freq_vec_bound hf_nn hf_sum
    have hw_bd0 : w 0 ≤ 25 / 16 := by rw [hw_eq 0]; exact hw_bd.1
    have hw_bd12 : w 1 + w 2 ≤ 127 / 2 := by rw [hw_eq 1, hw_eq 2]; exact hw_bd.2
    have hsum_le : ∑ x : Fin 3, √(2 * w x / Real.pi) ≤ √(63001 / 200 / Real.pi) := by
      simpa only [show ![w 0, w 1, w 2] = w by ext i; fin_cases i <;> rfl] using
        pAsym3_sqrt_sum_le (hw_nn 0) (hw_nn 1) (hw_nn 2) hw_bd0 hw_bd12
    have hlt_eps : √(n : ℝ) * freqL1Loss (n := n) hP (linearEstimator qAsym3) (Xmax n) -
        ∑ x : Fin 3, √(2 * w x / Real.pi) < δ := by
      have hsub :=
        (le_abs_self _).trans_lt (by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hdn)
      simpa [w, mul_assoc] using hsub
    rw [← hXmax n]; linarith
  have h316_321 : √(316 / Real.pi) < √(321 / Real.pi) :=
    Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by norm_num) hpi)
  have h316_325 : √(316 / Real.pi) < √(325 / Real.pi) :=
    Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by norm_num) hpi)
  refine ⟨⟨hlim_dist, hlb_val, hlb_lt⟩, hlim_freq, hev_dist, hev_freq, h316_321, h316_325,
    ?_, ?_⟩
  · intro hpopt
    have hle := (isAsymptoticPOptimalDistL1_iff.mp hpopt).2 (fun _ ↦ linearEstimator qAsym3)
      fun n hn ↦ linearEstimator_isUnbiasedDistEst hP hQ_unb' hn
    have hlim_urp : Filter.atTop.limsup (fun n : ℕ ↦ ENNReal.ofReal (√(n : ℝ) *
        worstDistL1Loss (n := n) hMU (linearEstimator (urpRecon (optReconMatrix pAsym3))))) =
        ENNReal.ofReal √(325 / Real.pi) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_dist).limsup_eq
    have hlim_lin : Filter.atTop.liminf (fun n : ℕ ↦ ENNReal.ofReal (√(n : ℝ) *
        worstDistL1Loss (n := n) hP (linearEstimator qAsym3))) ≤
        ENNReal.ofReal √(316 / Real.pi) :=
      (Filter.liminf_le_liminf (hev_dist.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h)).trans_eq
        (Filter.liminf_const _)
    rw [hlim_urp] at hle
    exact not_le_of_gt (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr
      (div_pos (by norm_num) hpi)) |>.mpr h316_325) (hle.trans hlim_lin)
  · intro hpopt
    have hle := (isAsymptoticPOptimalFreqL1_iff.mp hpopt).2 (fun _ ↦ linearEstimator qAsym3)
      fun n hn ↦ linearEstimator_isUnbiasedFreqEst hP hQ_unb' hn
    have hlim_urp : Filter.atTop.limsup (fun n : ℕ ↦ ENNReal.ofReal (√(n : ℝ) *
        worstFreqL1Loss (n := n) hMU (linearEstimator (urpRecon (optReconMatrix pAsym3))))) =
        ENNReal.ofReal √(321 / Real.pi) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_freq).limsup_eq
    have hlim_lin : Filter.atTop.liminf (fun n : ℕ ↦ ENNReal.ofReal (√(n : ℝ) *
        worstFreqL1Loss (n := n) hP (linearEstimator qAsym3))) ≤
        ENNReal.ofReal √(316 / Real.pi) :=
      (Filter.liminf_le_liminf (hev_freq.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h)).trans_eq
        (Filter.liminf_const _)
    rw [hlim_urp] at hle
    exact not_le_of_gt (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr
      (div_pos (by norm_num) hpi)) |>.mpr h316_321) (hle.trans hlim_lin)

end Prop1NonIntegralAndL1POptimalityCounterexamples

end Papers.arxiv_2603_11523

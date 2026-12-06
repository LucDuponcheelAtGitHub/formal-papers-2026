module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Young, "Hierarchical Solomonoff
   Induction: An Unbounded Machine Learning Model", arXiv:2608.01005 (v1),
   https://arxiv.org/abs/2608.01005v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_01005.Equivalence
public import Papers.arxiv_2608_01005.Hierarchical
public import Papers.arxiv_2608_01005.MonotoneTM
public import Papers.arxiv_2608_01005.Semimeasure
public import Papers.arxiv_2608_01005.Universality

/-!
# Expected Excess Log-Loss Convergence for Hierarchical Solomonoff Induction

This module formalizes Equation 9 in Section 3.3 of Nathan Young,
*"Hierarchical Solomonoff Induction: An Unbounded Machine Learning Model"* (`arXiv:2608.01005v1`),
together with the normalized dataset-conditioned hyperprior connecting Equations 4–6 and Equation 9:

- **Normalized dataset-conditioned hyperprior**: `normCondHyperpriorDataset` ($\Eta_{\mathrm{norm}}
  (U_j \mid X)$) and `normHsiCondPriorDataset` ($P_{\Eta(\cdot \mid X)}(x)$), proving exact
  equality with `hsiPredictiveProb` (`normHsiCondPriorDataset_eq_hsiPredictiveProb`) and
  sub-probability over any prefix-free set (`tsum_hsiPredictiveProb_le_one_of_isPrefixFree`).
- **General countable prefix-free convergence (Equation 9)**: for any prefix-free set
  `S : Set (List Bool)` (finite or countably infinite) on which a generator $U_{j_0}$ in the
  hyperprior domain defines a complete distribution $\sum_{x \in S} P_{U_{j_0}}(x) = 1$,
  - `expectedNextExcessLogLossOn` and its nonnegativity (`expectedNextExcessLogLossOn_nonneg`) via
    Gibbs' inequality,
  - `datasetExpectedNextExcessLogLossOn` (expected excess log-loss on a newly sampled sequence
    $x_\nu \sim P_{U_{j_0}}$ given an i.i.d. dataset $X$ of size $n$ drawn from $P_{U_{j_0}}$),
  - telescoping cumulative KL bound `sum_datasetExpectedNextExcessLogLossOn_le`
    ($\sum_{k=0}^{N-1} E_k \le -\log_2 \Eta(U_{j_0})$),
  - summability `summable_datasetExpectedNextExcessLogLossOn` and vanishing limit
    `tendsto_datasetExpectedNextExcessLogLossOn_zero`,
  - countably infinite non-vacuity witness
    `exists_identityTM_tendsto_datasetExpectedNextExcessLogLossOn_zero` on `enumMonotoneTM`,
    `geomWeight`, and `Set.range unaryPrefixCode`.
- **Target-generator (`M : MonotoneTM`) and out-of-domain extensions**:
  `expectedNextExcessLogLossTM`, `datasetExpectedNextExcessLogLossTM`, direct convergence for any
  machine `M` in `enumMonotoneTM` (`tendsto_datasetExpectedNextExcessLogLossTM_zero_enumMonotoneTM`)
  or agreeing on nonempty strings with a domain machine
  (`tendsto_datasetExpectedNextExcessLogLossTM_zero_of_exists_eqOnNonempty`), Cesàro average
  convergence for arbitrary (possibly out-of-domain) `M` over any `ContainsAllUTMs U`
  (`tendsto_cesaro_datasetExpectedNextExcessLogLossTM_zero_of_containsAllUTMs`), and divergence of
  the unnormalized Eq. 6 likelihood ratio (`unnormalized_expectedNextExcessLogLoss_identityTM_ge`).
- **Finite prefix-free specialization**: `expectedNextExcessLogLoss`, `wordsOver`,
  `datasetExpectedNextExcessLogLoss`, `sum_datasetExpectedNextExcessLogLoss_le`,
  `tendsto_datasetExpectedNextExcessLogLoss_zero`, and the finite witness
  `exists_identityTM_tendsto_datasetExpectedNextExcessLogLoss_zero` on `bitSingletonFinset`,
  derived directly from the general countable theorem without requiring strict positivity on `S`.

## Main declarations

- `Papers.arxiv_2608_01005.normCondHyperpriorDataset`,
  `Papers.arxiv_2608_01005.normHsiCondPriorDataset`,
  `Papers.arxiv_2608_01005.normHsiCondPriorDataset_eq_hsiPredictiveProb`,
  `Papers.arxiv_2608_01005.tsum_hsiPredictiveProb_le_one_of_isPrefixFree`.
- `Papers.arxiv_2608_01005.expectedNextExcessLogLossOn`,
  `Papers.arxiv_2608_01005.expectedNextExcessLogLossOn_nonneg`,
  `Papers.arxiv_2608_01005.datasetExpectedNextExcessLogLossOn`,
  `Papers.arxiv_2608_01005.sum_datasetExpectedNextExcessLogLossOn_le`,
  `Papers.arxiv_2608_01005.tendsto_datasetExpectedNextExcessLogLossOn_zero`,
  `Papers.arxiv_2608_01005.exists_identityTM_tendsto_datasetExpectedNextExcessLogLossOn_zero`.
- `Papers.arxiv_2608_01005.expectedNextExcessLogLossTM`,
  `Papers.arxiv_2608_01005.datasetExpectedNextExcessLogLossTM`,
  `Papers.arxiv_2608_01005.tendsto_datasetExpectedNextExcessLogLossTM_zero_enumMonotoneTM`,
  `Papers.arxiv_2608_01005.unnormalized_expectedNextExcessLogLoss_identityTM_ge`, and
`Papers.arxiv_2608_01005.tendsto_cesaro_datasetExpectedNextExcessLogLossTM_zero_of_containsAllUTMs`.
- `Papers.arxiv_2608_01005.expectedNextExcessLogLoss`,
  `Papers.arxiv_2608_01005.wordsOver`,
  `Papers.arxiv_2608_01005.datasetExpectedNextExcessLogLoss`,
  `Papers.arxiv_2608_01005.sum_datasetExpectedNextExcessLogLoss_le`,
  `Papers.arxiv_2608_01005.tendsto_datasetExpectedNextExcessLogLoss_zero`,
  `Papers.arxiv_2608_01005.bitSingletonFinset`,
  `Papers.arxiv_2608_01005.exists_identityTM_tendsto_datasetExpectedNextExcessLogLoss_zero`.

## Source correspondence

Corresponds to `arXiv_version_1.tex`, Section 3.3 (lines 392–397, Equation 9).

## Formalization Notes

Three mathematical clarifications are made explicit in the formalization of Equation 9
(`arXiv_version_1.tex`, lines 392–397):
1. **Normalized predictive distribution**: Equation 9 uses `hsiPredictiveProb`
   (`= normHsiCondPriorDataset`, cf. Equation 4) rather than the unnormalized joint likelihood
   `hsiCondPriorDataset` from Equation 6 (whose expected log-ratio diverges to $+\infty$ as
   $|X| \to \infty$; see `unnormalized_expectedNextExcessLogLoss_identityTM_ge`).
2. **Complete prefix-free sample space**: The expectation $E_\mu(\cdot)$ ranges over a prefix-free
   set `S` on which $P_{U_\mu}$ sums to `1`, ensuring Gibbs' inequality ($\ge 0$).
3. **In-domain generators vs. UTM-only domains**: The finite cumulative KL bound requires $U_\mu$ to
   be represented in the hyperprior domain (which holds for every `M : MonotoneTM` on
   `enumMonotoneTM`, `tendsto_datasetExpectedNextExcessLogLossTM_zero_enumMonotoneTM`); for possibly
   out-of-domain `M` over any `ContainsAllUTMs U` (such as `canonicalUTMEnum`), the Cesàro average
   still converges to `0`
   (`tendsto_cesaro_datasetExpectedNextExcessLogLossTM_zero_of_containsAllUTMs`).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_01005

/-! ### Normalized Dataset-Conditioned Hyperprior and Sub-Probability Bounds -/

/-- Renormalized dataset-conditioned hyperprior
$\Eta_{\mathrm{norm}}(U_i \mid X) := \Eta(U_i \mid X) / P_\Eta(X)$. -/
@[nolint defsWithUnderscore]
noncomputable def normCondHyperpriorDataset (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (X : List (List Bool)) (i : ℕ) : ℝ :=
  condHyperpriorDataset U η X i / hsiDatasetProb U η X

/-- Definitional unfolding of `normCondHyperpriorDataset`. -/
lemma normCondHyperpriorDataset_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (X : List (List Bool))
    (i : ℕ) :
    normCondHyperpriorDataset U η X i = condHyperpriorDataset U η X i / hsiDatasetProb U η X := by
  rfl

/-- On a singleton dataset `[x]`, `normCondHyperpriorDataset U η [x]` agrees with
`normCondHyperpriorSeq U η x`. -/
@[simp, grind =] theorem normCondHyperpriorDataset_singleton (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (x : List Bool) (i : ℕ) :
    normCondHyperpriorDataset U η [x] i = normCondHyperpriorSeq U η x i := by
  rw [normCondHyperpriorDataset_def, normCondHyperpriorSeq_def, condHyperpriorDataset_singleton,
    condHyperpriorSeq_def, hsiDatasetProb_singleton, mul_div_assoc']

/-- Whenever `0 < hsiDatasetProb U η X`, the renormalized dataset-conditioned hyperprior weights
sum to `1`. -/
theorem tsum_normCondHyperpriorDataset_eq_one (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (X : List (List Bool)) (hpos : 0 < hsiDatasetProb U η X) :
    (∑' i : ℕ, normCondHyperpriorDataset U η X i) = 1 := by
  rw [show (fun i : ℕ ↦ normCondHyperpriorDataset U η X i) =
      fun i ↦ condHyperpriorDataset U η X i / hsiDatasetProb U η X from rfl,
    tsum_div_const, tsum_condHyperpriorDataset_eq_hsiDatasetProb, div_self hpos.ne']

/-- Predictive distribution induced by the renormalized dataset-conditioned hyperprior:
$P_{\Eta_{\mathrm{norm}}(\cdot \mid X)}(x) := \sum_j \Eta_{\mathrm{norm}}(U_j \mid X) P_{U_j}(x)$.
-/
@[nolint defsWithUnderscore]
noncomputable def normHsiCondPriorDataset (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (X : List (List Bool)) (x : List Bool) : ℝ :=
  ∑' j : ℕ, normCondHyperpriorDataset U η X j * solomonoffSemimeasure (U j) x

/-- Definitional unfolding of `normHsiCondPriorDataset`. -/
lemma normHsiCondPriorDataset_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (X : List (List Bool))
    (x : List Bool) :
    normHsiCondPriorDataset U η X x =
      ∑' j : ℕ, normCondHyperpriorDataset U η X j * solomonoffSemimeasure (U j) x := by rfl

/-- The predictive distribution `normHsiCondPriorDataset U η X` induced by the normalized
dataset-conditioned hyperprior coincides pointwise with `hsiPredictiveProb U η X`. -/
theorem normHsiCondPriorDataset_eq_hsiPredictiveProb (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (X : List (List Bool)) (x : List Bool) :
    normHsiCondPriorDataset U η X x = hsiPredictiveProb U η X x := by
  rw [normHsiCondPriorDataset_def, hsiPredictiveProb_def, hsiCondPriorDataset_def]
  have hEq : (fun j : ℕ ↦ normCondHyperpriorDataset U η X j * solomonoffSemimeasure (U j) x) =
      fun j : ℕ ↦ (condHyperpriorDataset U η X j * solomonoffSemimeasure (U j) x) /
        hsiDatasetProb U η X := by
    funext j; rw [normCondHyperpriorDataset_def, div_mul_eq_mul_div]
  rw [hEq, tsum_div_const]

/-- For nonnegative hyperprior weights `η`, `hsiPredictiveProb U η X x` is nonnegative. -/
theorem hsiPredictiveProb_nonneg (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : ∀ i : ℕ, 0 ≤ η i)
    (X : List (List Bool)) (x : List Bool) : 0 ≤ hsiPredictiveProb U η X x := by
  rw [hsiPredictiveProb_def]
  exact div_nonneg (hsiCondPriorDataset_eq_hsiDatasetProb_append U η X x ▸
    hsiDatasetProb_nonneg U hη (X ++ [x])) (hsiDatasetProb_nonneg U hη X)

/-- For any mixture weight `η` and prefix-free set `S : Set (List Bool)`, `hsiPredictiveProb` is
summable over `S`. -/
theorem summable_hsiPredictiveProb_of_isPrefixFree (U : ℕ → MonotoneTM) {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) (X : List (List Bool)) {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S) :
    Summable (fun x : S ↦ hsiPredictiveProb U η X x.1) := by
  simpa [hsiPredictiveProb_def] using
    ((isSemimeasure_hsiCondPriorDataset U hη X).summable_of_isPrefixFree hS).div_const
      (hsiDatasetProb U η X)

/-- For any mixture weight `η` and prefix-free set `S : Set (List Bool)`, the sum of
`hsiPredictiveProb U η X` over `S` is at most `1`. -/
theorem tsum_hsiPredictiveProb_le_one_of_isPrefixFree (U : ℕ → MonotoneTM) {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) (X : List (List Bool)) {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S) :
    (∑' x : S, hsiPredictiveProb U η X x.1) ≤ 1 := by
  rw [show (fun x : S ↦ hsiPredictiveProb U η X x.1) =
      fun x : S ↦ hsiCondPriorDataset U η X x.1 / hsiDatasetProb U η X from by
        funext x; rw [hsiPredictiveProb_def], tsum_div_const]
  have hle : (∑' x : S, hsiCondPriorDataset U η X x.1) ≤ hsiDatasetProb U η X := by
    simpa [hsiCondPriorDataset_nil_right] using
      (isSemimeasure_hsiCondPriorDataset U hη X).tsum_le_nil_of_isPrefixFree hS
  rcases (hsiDatasetProb_nonneg U hη.nonneg X).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr hle

/-! ### General Countable Prefix-Free Convergence (Equation 9) -/

/-- Pointwise Gibbs inequality in base 2: for `p ≥ 0`, `q ≥ 0` with `p > 0 → q > 0`,
`(p - q) / Real.log 2 ≤ p * (-Real.logb 2 (q / p))`. -/
private lemma gibbs_term_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpos : 0 < p → 0 < q) :
    (p - q) / Real.log 2 ≤ p * (-Real.logb 2 (q / p)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp only [zero_sub, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hlog2.le
  · have hq_pos : 0 < q := hpos hp_pos
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
    have hneg : 1 - q / p ≤ -Real.log (q / p) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hneg (div_pos hp_pos hlog2).le
    have hlhs : p / Real.log 2 * (1 - q / p) = (p - q) / Real.log 2 := by
      field_simp [hp_pos.ne', hlog2.ne']
    have hrhs : p / Real.log 2 * (-Real.log (q / p)) = p * (-Real.logb 2 (q / p)) := by
      rw [Real.logb]; ring
    linarith

/-- Pointwise upper bound on the KL integrand: if `0 < c`, `0 ≤ p`, and `c * p ≤ q`, then
`p * (-Real.logb 2 (q / p)) ≤ p * (-Real.logb 2 c)`. -/
private lemma kl_term_le_of_mul_le {p q c : ℝ} (hc : 0 < c) (hp : 0 ≤ p) (hle : c * p ≤ q) :
    p * (-Real.logb 2 (q / p)) ≤ p * (-Real.logb 2 c) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  · have hdiv : c ≤ q / p := (le_div_iff₀ hp_pos).mpr hle
    exact mul_le_mul_of_nonneg_left
      (neg_le_neg (Real.logb_le_logb_of_le one_lt_two hc hdiv)) hp_pos.le

/-- Summability by sandwiching between two summable real functions. -/
private lemma summable_of_le_of_le {ι : Type*} {f g h : ι → ℝ} (hf : Summable f) (hh : Summable h)
    (hfg : ∀ i, f i ≤ g i) (hgh : ∀ i, g i ≤ h i) : Summable g := by
  have hsub : Summable (fun i ↦ g i - f i) :=
    Summable.of_nonneg_of_le (fun i ↦ sub_nonneg.mpr (hfg i))
      (fun i ↦ sub_le_sub_right (hgh i) (f i)) (hh.sub hf)
  simpa using hsub.add hf

/-- Expected next-sequence excess log-loss of HSI relative to $U_{j_0}$ over an arbitrary
(finite or countably infinite) prefix-free support `S : Set (List Bool)` after dataset `X`:
$$\mathbb{E}_{x_\nu \sim P_{U_{j_0}}|_S}\!\left[-\log_2 \frac{P_{\Eta(\cdot \mid X)}(x_\nu)}
{P_{U_{j_0}}(x_\nu)}\right].$$ -/
@[nolint defsWithUnderscore]
noncomputable def expectedNextExcessLogLossOn (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Set (List Bool)) (X : List (List Bool)) : ℝ :=
  ∑' x : S, solomonoffSemimeasure (U j₀) x.1 *
    (-Real.logb 2 (hsiPredictiveProb U η X x.1 / solomonoffSemimeasure (U j₀) x.1))

/-- Definitional unfolding of `expectedNextExcessLogLossOn`. -/
lemma expectedNextExcessLogLossOn_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Set (List Bool)) (X : List (List Bool)) :
    expectedNextExcessLogLossOn U η j₀ S X =
      ∑' x : S, solomonoffSemimeasure (U j₀) x.1 *
        (-Real.logb 2 (hsiPredictiveProb U η X x.1 / solomonoffSemimeasure (U j₀) x.1)) := by rfl

/-- For any mixture weight `η`, prefix-free support `S`, and dataset `X` with
`0 < tmDatasetProb (U j₀) X`, the KL series defining `expectedNextExcessLogLossOn` is summable. -/
theorem summable_expectedNextExcessLogLossOn {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S) {X : List (List Bool)}
    (hXpos : 0 < tmDatasetProb (U j₀) X) :
    Summable (fun x : S ↦ solomonoffSemimeasure (U j₀) x.1 *
      (-Real.logb 2 (hsiPredictiveProb U η X x.1 / solomonoffSemimeasure (U j₀) x.1))) := by
  have hp_sum := (isSemimeasure_solomonoffSemimeasure (U j₀)).summable_of_isPrefixFree hS
  have hq_sum := summable_hsiPredictiveProb_of_isPrefixFree U hη X hS
  have hXη_pos : 0 < hsiDatasetProb U η X :=
    (mul_pos (hη.pos j₀) hXpos).trans_le (hsiDatasetProb_ge_of_mem_domain U hη X j₀)
  have hc_pos : 0 < η j₀ * tmDatasetProb (U j₀) X / hsiDatasetProb U η X :=
    div_pos (mul_pos (hη.pos j₀) hXpos) hXη_pos
  have hlow_sum : Summable (fun x : S ↦
      (solomonoffSemimeasure (U j₀) x.1 - hsiPredictiveProb U η X x.1) / Real.log 2) :=
    (hp_sum.sub hq_sum).div_const (Real.log 2)
  have hhigh_sum : Summable (fun x : S ↦
      solomonoffSemimeasure (U j₀) x.1 *
        (-Real.logb 2 (η j₀ * tmDatasetProb (U j₀) X / hsiDatasetProb U η X))) :=
    hp_sum.mul_right _
  have hbound : ∀ x : S,
      (η j₀ * tmDatasetProb (U j₀) X / hsiDatasetProb U η X) * solomonoffSemimeasure (U j₀) x.1 ≤
        hsiPredictiveProb U η X x.1 := fun x ↦ by
    rw [div_mul_eq_mul_div, hsiPredictiveProb_eq_div_append]
    refine div_le_div_of_nonneg_right ?_ hXη_pos.le
    calc η j₀ * tmDatasetProb (U j₀) X * solomonoffSemimeasure (U j₀) x.1
        = η j₀ * tmDatasetProb (U j₀) (X ++ [x.1]) := by
            rw [tmDatasetProb_append, tmDatasetProb_singleton, mul_assoc]
      _ ≤ hsiDatasetProb U η (X ++ [x.1]) := hsiDatasetProb_ge_of_mem_domain U hη (X ++ [x.1]) j₀
  refine summable_of_le_of_le hlow_sum hhigh_sum (fun x ↦ ?_) (fun x ↦ ?_)
  · exact gibbs_term_le (solomonoffSemimeasure_nonneg (U j₀) x.1)
      (hsiPredictiveProb_nonneg U hη.nonneg X x.1)
      fun hpx ↦ (mul_pos hc_pos hpx).trans_le (hbound x)
  · exact kl_term_le_of_mul_le hc_pos (solomonoffSemimeasure_nonneg (U j₀) x.1) (hbound x)

/-- Gibbs' inequality on an arbitrary prefix-free support `S`: if `∑' x : S, P_{U_{j₀}}(x) = 1`
and `0 < tmDatasetProb (U j₀) X`, then `0 ≤ expectedNextExcessLogLossOn U η j₀ S X`. -/
theorem expectedNextExcessLogLossOn_nonneg {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S)
    (hsum : (∑' x : S, solomonoffSemimeasure (U j₀) x.1) = 1) {X : List (List Bool)}
    (hXpos : 0 < tmDatasetProb (U j₀) X) :
    0 ≤ expectedNextExcessLogLossOn U η j₀ S X := by
  have hp_sum := (isSemimeasure_solomonoffSemimeasure (U j₀)).summable_of_isPrefixFree hS
  have hq_sum := summable_hsiPredictiveProb_of_isPrefixFree U hη X hS
  have hXη_pos : 0 < hsiDatasetProb U η X :=
    (mul_pos (hη.pos j₀) hXpos).trans_le (hsiDatasetProb_ge_of_mem_domain U hη X j₀)
  have hlow_sum : Summable (fun x : S ↦
      (solomonoffSemimeasure (U j₀) x.1 - hsiPredictiveProb U η X x.1) / Real.log 2) :=
    (hp_sum.sub hq_sum).div_const (Real.log 2)
  have hle : (∑' x : S,
      (solomonoffSemimeasure (U j₀) x.1 - hsiPredictiveProb U η X x.1) / Real.log 2) ≤
      expectedNextExcessLogLossOn U η j₀ S X := by
    refine hlow_sum.tsum_le_tsum (fun x ↦ ?_)
      (summable_expectedNextExcessLogLossOn hη hS hXpos)
    refine gibbs_term_le (solomonoffSemimeasure_nonneg (U j₀) x.1)
      (hsiPredictiveProb_nonneg U hη.nonneg X x.1) fun hpx ↦ ?_
    rw [hsiPredictiveProb_eq_div_append]
    refine div_pos ((mul_pos (hη.pos j₀) ?_).trans_le
      (hsiDatasetProb_ge_of_mem_domain U hη (X ++ [x.1]) j₀)) hXη_pos
    rw [tmDatasetProb_append, tmDatasetProb_singleton]
    exact mul_pos hXpos hpx
  have hq_le : (∑' x : S, hsiPredictiveProb U η X x.1) ≤ 1 :=
    tsum_hsiPredictiveProb_le_one_of_isPrefixFree U hη X hS
  have hlow_nonneg : 0 ≤ ∑' x : S,
      (solomonoffSemimeasure (U j₀) x.1 - hsiPredictiveProb U η X x.1) / Real.log 2 := by
    rw [tsum_div_const, hp_sum.tsum_sub hq_sum, hsum]
    exact div_nonneg (sub_nonneg.mpr hq_le) (Real.log_pos one_lt_two).le
  exact hlow_nonneg.trans hle

/-- Expected next-sequence excess log-loss averaged over all length-`n` datasets drawn i.i.d. from
$P_{U_{j_0}}$ on a prefix-free support `S : Set (List Bool)` (finite or countably infinite). -/
@[nolint defsWithUnderscore]
noncomputable def datasetExpectedNextExcessLogLossOn (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Set (List Bool)) (n : ℕ) : ℝ :=
  ∑' X : Fin n → S, tmDatasetProb (U j₀) (List.ofFn fun k ↦ (X k).1) *
    expectedNextExcessLogLossOn U η j₀ S (List.ofFn fun k ↦ (X k).1)

/-- Definitional unfolding of `datasetExpectedNextExcessLogLossOn`. -/
lemma datasetExpectedNextExcessLogLossOn_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Set (List Bool)) (n : ℕ) :
    datasetExpectedNextExcessLogLossOn U η j₀ S n =
      ∑' X : Fin n → S, tmDatasetProb (U j₀) (List.ofFn fun k ↦ (X k).1) *
        expectedNextExcessLogLossOn U η j₀ S (List.ofFn fun k ↦ (X k).1) := by rfl

/-- Nonnegativity of `datasetExpectedNextExcessLogLossOn` for every dataset size `n`. -/
theorem datasetExpectedNextExcessLogLossOn_nonneg {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S)
    (hsum : (∑' x : S, solomonoffSemimeasure (U j₀) x.1) = 1) (n : ℕ) :
    0 ≤ datasetExpectedNextExcessLogLossOn U η j₀ S n := by
  refine tsum_nonneg fun X ↦ ?_
  rcases (tmDatasetProb_nonneg (U j₀) (List.ofFn fun k ↦ (X k).1)).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
  · exact mul_nonneg hpos.le (expectedNextExcessLogLossOn_nonneg hη hS hsum hpos)

private def finSnocEquiv {α : Type*} (n : ℕ) : ((Fin n → α) × α) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc (α := fun _ ↦ α) p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv p := Prod.ext (by funext i; simp [Fin.init]) (by simp)
  right_inv f := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp [Fin.init]

private lemma list_ofFn_finSnocEquiv {S : Set (List Bool)} {n : ℕ} (p : (Fin n → S) × S) :
    (List.ofFn fun k : Fin (n + 1) ↦ (finSnocEquiv n p k).1) =
      (List.ofFn fun k : Fin n ↦ (p.1 k).1) ++ [p.2.1] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp [finSnocEquiv]

private lemma tsum_finZero {α : Type*} (f : (Fin 0 → α) → ℝ) :
    (∑' X : Fin 0 → α, f X) = f Fin.elim0 := by
  rw [tsum_fintype, Fintype.sum_unique, Subsingleton.elim default Fin.elim0]

private lemma summable_tmDatasetProb_ofFn {M : MonotoneTM} {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S) (n : ℕ) :
    Summable (fun X : Fin n → S ↦ tmDatasetProb M (List.ofFn fun k ↦ (X k).1)) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    rw [← (finSnocEquiv n).summable_iff]
    have hEq : (fun X : Fin (n + 1) → S ↦ tmDatasetProb M (List.ofFn fun k ↦ (X k).1)) ∘
        finSnocEquiv n = fun p : (Fin n → S) × S ↦
          tmDatasetProb M (List.ofFn fun k ↦ (p.1 k).1) * solomonoffSemimeasure M p.2.1 := by
      funext p
      simp only [Function.comp_apply, list_ofFn_finSnocEquiv, tmDatasetProb_append,
        tmDatasetProb_singleton]
    rw [hEq]
    exact ih.mul_of_nonneg ((isSemimeasure_solomonoffSemimeasure M).summable_of_isPrefixFree hS)
      (fun _ ↦ tmDatasetProb_nonneg M _) (fun _ ↦ solomonoffSemimeasure_nonneg M _)

private lemma tsum_tmDatasetProb_ofFn_eq_one {M : MonotoneTM} {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S) (hsum : (∑' x : S, solomonoffSemimeasure M x.1) = 1)
    (n : ℕ) :
    (∑' X : Fin n → S, tmDatasetProb M (List.ofFn fun k ↦ (X k).1)) = 1 := by
  induction n with
  | zero =>
    rw [tsum_finZero]
    simp
  | succ n ih =>
    rw [← (finSnocEquiv n).tsum_eq]
    have hEq : (fun p : (Fin n → S) × S ↦
        tmDatasetProb M (List.ofFn fun k ↦ (finSnocEquiv n p k).1)) =
        fun p : (Fin n → S) × S ↦
          tmDatasetProb M (List.ofFn fun k ↦ (p.1 k).1) * solomonoffSemimeasure M p.2.1 := by
      funext p
      rw [list_ofFn_finSnocEquiv, tmDatasetProb_append, tmDatasetProb_singleton]
    rw [hEq]
    have hsum_p := (isSemimeasure_solomonoffSemimeasure M).summable_of_isPrefixFree hS
    have hsum_prod := (summable_tmDatasetProb_ofFn hS n).mul_of_nonneg hsum_p
      (fun _ ↦ tmDatasetProb_nonneg M _) (fun _ ↦ solomonoffSemimeasure_nonneg M _)
    rw [hsum_prod.tsum_prod'
      (fun X ↦ hsum_p.mul_left (tmDatasetProb M (List.ofFn fun k ↦ (X k).1)))]
    simp_rw [tsum_mul_left, hsum, mul_one, ih]

private lemma summable_and_tsum_le_one_hsiDatasetProb_div {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {S : Set (List Bool)} (hS : InformationTheory.IsPrefixFree S)
    (n : ℕ) :
    Summable (fun X : Fin n → S ↦
      hsiDatasetProb U η (List.ofFn fun k ↦ (X k).1) / hsiDatasetProb U η []) ∧
      (∑' X : Fin n → S,
        hsiDatasetProb U η (List.ofFn fun k ↦ (X k).1) / hsiDatasetProb U η []) ≤ 1 := by
  have hnil_pos : 0 < hsiDatasetProb U η [] := by
    rw [hsiDatasetProb_nil]
    exact (hη.pos 0).trans_le (hη.summable.le_tsum 0 fun j _ ↦ hη.nonneg j)
  induction n with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_finZero, List.ofFn_zero, div_self hnil_pos.ne']
  | succ n ih =>
    let f : (Fin n → S) × S → ℝ := fun p ↦
      hsiDatasetProb U η (List.ofFn fun k ↦ (finSnocEquiv n p k).1) / hsiDatasetProb U η []
    have hf_eq : ∀ X x, f (X, x) =
        hsiCondPriorDataset U η (List.ofFn fun k ↦ (X k).1) x.1 / hsiDatasetProb U η [] := by
      intro X x
      dsimp only [f]
      rw [list_ofFn_finSnocEquiv, ← hsiCondPriorDataset_eq_hsiDatasetProb_append]
    have hf_nonneg : 0 ≤ f := fun ⟨X, x⟩ ↦
      div_nonneg (hsiDatasetProb_nonneg U hη.nonneg _) hnil_pos.le
    have hf_row_sum : ∀ X : Fin n → S, Summable (fun x : S ↦ f (X, x)) := fun X ↦ by
      simp_rw [hf_eq]
      exact ((isSemimeasure_hsiCondPriorDataset U hη _).summable_of_isPrefixFree hS).div_const _
    have hf_row_le : ∀ X : Fin n → S, (∑' x : S, f (X, x)) ≤
        hsiDatasetProb U η (List.ofFn fun k ↦ (X k).1) / hsiDatasetProb U η [] := fun X ↦ by
      simp_rw [hf_eq]
      rw [tsum_div_const]
      refine div_le_div_of_nonneg_right ?_ hnil_pos.le
      simpa [hsiCondPriorDataset_nil_right] using
        (isSemimeasure_hsiCondPriorDataset U hη _).tsum_le_nil_of_isPrefixFree hS
    have hf_outer_sum : Summable (fun X : Fin n → S ↦ ∑' x : S, f (X, x)) :=
      Summable.of_nonneg_of_le (fun X ↦ tsum_nonneg fun x ↦ hf_nonneg (X, x)) hf_row_le ih.1
    have hf_prod_sum : Summable f :=
      (summable_prod_of_nonneg hf_nonneg).mpr ⟨hf_row_sum, hf_outer_sum⟩
    refine ⟨(finSnocEquiv n).summable_iff.mp hf_prod_sum, ?_⟩
    rw [← (finSnocEquiv n).tsum_eq, hf_prod_sum.tsum_prod' hf_row_sum]
    exact (hf_outer_sum.tsum_le_tsum hf_row_le ih.1).trans ih.2

/-- **Cumulative expected excess log-loss bound (general countable prefix-free support)**: for any
mixture weight `η`, generator $U_{j_0}$ in the hyperprior domain, and prefix-free support
`S : Set (List Bool)` with $\sum_{x \in S} P_{U_{j_0}}(x) = 1$,
$$\sum_{n=0}^{N-1} \mathbb{E}_{X \sim P_{U_{j_0}}^{\otimes n}}
  \mathbb{E}_{x_\nu \sim P_{U_{j_0}}}\!\left[
    -\log_2 \frac{P_{\Eta(\cdot \mid X)}(x_\nu)}{P_{U_{j_0}}(x_\nu)}
  \right] \le -\log_2 \Eta(U_{j_0}).$$ -/
theorem sum_datasetExpectedNextExcessLogLossOn_le {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S)
    (hsum : (∑' x : S, solomonoffSemimeasure (U j₀) x.1) = 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, datasetExpectedNextExcessLogLossOn U η j₀ S n) ≤
      -Real.logb 2 (η j₀) := by
  let P₀ : (n : ℕ) → (Fin n → S) → ℝ := fun n X ↦
    tmDatasetProb (U j₀) (List.ofFn fun k ↦ (X k).1)
  let Q : (n : ℕ) → (Fin n → S) → ℝ := fun n X ↦
    hsiDatasetProb U η (List.ofFn fun k ↦ (X k).1) / hsiDatasetProb U η []
  let d : (n : ℕ) → (Fin n → S) → ℝ := fun n X ↦
    P₀ n X * (-Real.logb 2 (Q n X / P₀ n X))
  let D : ℕ → ℝ := fun n ↦ ∑' X : Fin n → S, d n X
  have hnil_pos : 0 < hsiDatasetProb U η [] := by
    rw [hsiDatasetProb_nil]
    exact (hη.pos j₀).trans_le (hη.summable.le_tsum j₀ fun j _ ↦ hη.nonneg j)
  have hnil_le_one : hsiDatasetProb U η [] ≤ 1 := by
    rw [hsiDatasetProb_nil]; exact hη.tsum_le_one
  have hQ_ge : ∀ n (X : Fin n → S), η j₀ * P₀ n X ≤ Q n X := fun n X ↦ by
    dsimp only [P₀, Q]
    calc η j₀ * tmDatasetProb (U j₀) (List.ofFn fun k ↦ (X k).1)
        ≤ hsiDatasetProb U η (List.ofFn fun k ↦ (X k).1) :=
          hsiDatasetProb_ge_of_mem_domain U hη _ j₀
      _ ≤ hsiDatasetProb U η (List.ofFn fun k ↦ (X k).1) / hsiDatasetProb U η [] :=
          le_div_self (hsiDatasetProb_nonneg U hη.nonneg _) hnil_pos hnil_le_one
  have hd_sum : ∀ n, Summable (d n) := fun n ↦ by
    have hP_sum := summable_tmDatasetProb_ofFn (M := U j₀) hS n
    have hQ_sum := (summable_and_tsum_le_one_hsiDatasetProb_div (U := U) hη hS n).1
    refine summable_of_le_of_le ((hP_sum.sub hQ_sum).div_const (Real.log 2))
      (hP_sum.mul_right (-Real.logb 2 (η j₀))) (fun X ↦ ?_) (fun X ↦ ?_)
    · exact gibbs_term_le (tmDatasetProb_nonneg (U j₀) _)
        (div_nonneg (hsiDatasetProb_nonneg U hη.nonneg _) hnil_pos.le)
        fun hPpos ↦ (mul_pos (hη.pos j₀) hPpos).trans_le (hQ_ge n X)
    · exact kl_term_le_of_mul_le (hη.pos j₀) (tmDatasetProb_nonneg (U j₀) _) (hQ_ge n X)
  have hD_zero : D 0 = 0 := by
    dsimp only [D, d, P₀, Q]
    rw [tsum_finZero, List.ofFn_zero, tmDatasetProb_nil, div_self hnil_pos.ne', div_one,
      Real.logb_one, neg_zero, mul_zero]
  have hD_le : ∀ n, D n ≤ -Real.logb 2 (η j₀) := fun n ↦ by
    have hP_sum := summable_tmDatasetProb_ofFn (M := U j₀) hS n
    calc D n ≤ ∑' X : Fin n → S, P₀ n X * (-Real.logb 2 (η j₀)) :=
          (hd_sum n).tsum_le_tsum
            (fun X ↦ kl_term_le_of_mul_le (hη.pos j₀) (tmDatasetProb_nonneg (U j₀) _) (hQ_ge n X))
            (hP_sum.mul_right _)
      _ = (∑' X : Fin n → S, P₀ n X) * (-Real.logb 2 (η j₀)) := tsum_mul_right
      _ = -Real.logb 2 (η j₀) := by rw [tsum_tmDatasetProb_ofFn_eq_one hS hsum n, one_mul]
  have hD_step : ∀ n, D (n + 1) = D n + datasetExpectedNextExcessLogLossOn U η j₀ S n := fun n ↦ by
    let p : S → ℝ := fun x ↦ solomonoffSemimeasure (U j₀) x.1
    let g₁ : (Fin n → S) × S → ℝ := fun q ↦ d (n + 1) (finSnocEquiv n q)
    let g₂ : (Fin n → S) × S → ℝ := fun q ↦ d n q.1 * p q.2
    let g₃ : (Fin n → S) × S → ℝ := fun q ↦
      P₀ n q.1 * (p q.2 *
        (-Real.logb 2 (hsiPredictiveProb U η (List.ofFn fun k ↦ (q.1 k).1) q.2.1 / p q.2)))
    have hg_id : ∀ q : (Fin n → S) × S, g₁ q = g₂ q + g₃ q := fun ⟨X, x⟩ ↦ by
      dsimp only [g₁, g₂, g₃, d, P₀, Q, p]
      rw [list_ofFn_finSnocEquiv, tmDatasetProb_append, tmDatasetProb_singleton]
      set L := List.ofFn fun k : Fin n ↦ (X k).1
      rcases (tmDatasetProb_nonneg (U j₀) L).eq_or_lt with hL0 | hLpos
      · rw [← hL0]; simp
      · rcases (solomonoffSemimeasure_nonneg (U j₀) x.1).eq_or_lt with hx0 | hxpos
        · rw [← hx0]; simp
        · have hXη_pos : 0 < hsiDatasetProb U η L :=
            (mul_pos (hη.pos j₀) hLpos).trans_le (hsiDatasetProb_ge_of_mem_domain U hη L j₀)
          have hXxη_pos : 0 < hsiDatasetProb U η (L ++ [x.1]) := by
            have hprod : 0 < tmDatasetProb (U j₀) (L ++ [x.1]) := by
              rw [tmDatasetProb_append, tmDatasetProb_singleton]; exact mul_pos hLpos hxpos
            exact (mul_pos (hη.pos j₀) hprod).trans_le
              (hsiDatasetProb_ge_of_mem_domain U hη (L ++ [x.1]) j₀)
          have hr₁_pos : 0 < (hsiDatasetProb U η L / hsiDatasetProb U η []) /
              tmDatasetProb (U j₀) L := div_pos (div_pos hXη_pos hnil_pos) hLpos
          have hr₂_pos : 0 < hsiPredictiveProb U η L x.1 / solomonoffSemimeasure (U j₀) x.1 := by
            rw [hsiPredictiveProb_eq_div_append]
            exact div_pos (div_pos hXxη_pos hXη_pos) hxpos
          have hratio : (hsiDatasetProb U η (L ++ [x.1]) / hsiDatasetProb U η []) /
              (tmDatasetProb (U j₀) L * solomonoffSemimeasure (U j₀) x.1) =
              ((hsiDatasetProb U η L / hsiDatasetProb U η []) / tmDatasetProb (U j₀) L) *
              (hsiPredictiveProb U η L x.1 / solomonoffSemimeasure (U j₀) x.1) := by
            rw [hsiPredictiveProb_eq_div_append]
            field_simp [hnil_pos.ne', hLpos.ne', hxpos.ne', hXη_pos.ne']
          rw [hratio, Real.logb_mul hr₁_pos.ne' hr₂_pos.ne']
          ring
    have hg₁_sum : Summable g₁ := (finSnocEquiv n).summable_iff.mpr (hd_sum (n + 1))
    have hp_sum : Summable p :=
      (isSemimeasure_solomonoffSemimeasure (U j₀)).summable_of_isPrefixFree hS
    have hg₂_sum : Summable g₂ := by
      have habs : Summable (fun q : (Fin n → S) × S ↦ |d n q.1| * p q.2) :=
        (hd_sum n).abs.mul_of_nonneg hp_sum (fun _ ↦ abs_nonneg _)
          (fun _ ↦ solomonoffSemimeasure_nonneg (U j₀) _)
      refine Summable.of_abs (habs.congr fun ⟨X, x⟩ ↦ ?_)
      change |d n X| * p x = |d n X * p x|
      rw [abs_mul (d n X) (p x), abs_of_nonneg (solomonoffSemimeasure_nonneg (U j₀) x.1)]
    have hg₃_sum : Summable g₃ :=
      (hg₁_sum.sub hg₂_sum).congr fun q ↦ by linarith [hg_id q]
    have hg₂_tsum : (∑' q : (Fin n → S) × S, g₂ q) = D n := by
      rw [hg₂_sum.tsum_prod' (fun X ↦ hp_sum.mul_left (d n X))]
      dsimp only [g₂, D]
      simp_rw [tsum_mul_left, show (∑' x : S, p x) = 1 from hsum, mul_one]
    have hg₃_row_sum : ∀ X : Fin n → S, Summable (fun x : S ↦ g₃ (X, x)) := fun X ↦ by
      rcases (tmDatasetProb_nonneg (U j₀) (List.ofFn fun k ↦ (X k).1)).eq_or_lt with h0 | hpos
      · have hzero : (fun x : S ↦ g₃ (X, x)) = fun _ ↦ 0 := by
          funext x; dsimp only [g₃, P₀]; rw [← h0, zero_mul]
        rw [hzero]; exact summable_zero
      · exact (summable_expectedNextExcessLogLossOn hη hS hpos).mul_left (P₀ n X)
    have hg₃_tsum : (∑' q : (Fin n → S) × S, g₃ q) =
        datasetExpectedNextExcessLogLossOn U η j₀ S n := by
      rw [hg₃_sum.tsum_prod' hg₃_row_sum, datasetExpectedNextExcessLogLossOn_def]
      refine tsum_congr fun X ↦ ?_
      dsimp only [g₃, P₀, p]
      rw [tsum_mul_left, expectedNextExcessLogLossOn_def]
    calc D (n + 1) = ∑' q : (Fin n → S) × S, g₁ q := ((finSnocEquiv n).tsum_eq (d (n + 1))).symm
      _ = ∑' q : (Fin n → S) × S, (g₂ q + g₃ q) := tsum_congr hg_id
      _ = (∑' q, g₂ q) + (∑' q, g₃ q) := hg₂_sum.tsum_add hg₃_sum
      _ = D n + datasetExpectedNextExcessLogLossOn U η j₀ S n := by rw [hg₂_tsum, hg₃_tsum]
  have htel : ∀ k, (∑ n ∈ Finset.range k, datasetExpectedNextExcessLogLossOn U η j₀ S n) = D k := by
    intro k
    induction k with
    | zero => rw [Finset.sum_range_zero, hD_zero]
    | succ k ih => rw [Finset.sum_range_succ, ih, hD_step k]
  rw [htel N]
  exact hD_le N

/-- Summability of `n ↦ datasetExpectedNextExcessLogLossOn U η j₀ S n` over all dataset sizes. -/
theorem summable_datasetExpectedNextExcessLogLossOn {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S)
    (hsum : (∑' x : S, solomonoffSemimeasure (U j₀) x.1) = 1) :
    Summable (datasetExpectedNextExcessLogLossOn U η j₀ S) :=
  summable_of_sum_range_le
    (datasetExpectedNextExcessLogLossOn_nonneg hη hS hsum)
    (sum_datasetExpectedNextExcessLogLossOn_le hη hS hsum)

/-- **Equation 9 (general countable prefix-free form)**: for any
hyperprior `(U, η)`, generator $U_{j_0}$ in `U`, and (finite or countably infinite) prefix-free
support `S : Set (List Bool)` on which $P_{U_{j_0}}$ sums to `1`, the expected excess log-loss on
a newly sampled sequence $x_\nu$ given a length-`n` i.i.d. dataset converges to `0` as `n → ∞`. -/
theorem tendsto_datasetExpectedNextExcessLogLossOn_zero {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S)
    (hsum : (∑' x : S, solomonoffSemimeasure (U j₀) x.1) = 1) :
    Filter.Tendsto (datasetExpectedNextExcessLogLossOn U η j₀ S) Filter.atTop (nhds 0) :=
  (summable_datasetExpectedNextExcessLogLossOn hη hS hsum).tendsto_atTop_zero

/-- Concrete **countably infinite** non-vacuity witness for Equation 9: on `enumMonotoneTM` with
hyperprior `geomWeight`, there is an index `j₀` coding `identityTM` whose Solomonoff semimeasure
sums to `1` over the countably infinite prefix-free code `Set.range unaryPrefixCode`, and the
expected next-sequence excess log-loss converges to `0`. -/
theorem exists_identityTM_tendsto_datasetExpectedNextExcessLogLossOn_zero :
    ∃ j₀ : ℕ, (enumMonotoneTM j₀).CodingEquiv identityTM ∧
      InformationTheory.IsPrefixFree (Set.range unaryPrefixCode) ∧
      (∑' x : Set.range unaryPrefixCode, solomonoffSemimeasure (enumMonotoneTM j₀) x.1) = 1 ∧
      Filter.Tendsto
        (datasetExpectedNextExcessLogLossOn enumMonotoneTM geomWeight j₀
          (Set.range unaryPrefixCode))
        Filter.atTop (nhds 0) := by
  obtain ⟨j₀, hj₀⟩ := exists_enumMonotoneTM_codingEquiv identityTM
  have hpf := isPrefixFreeEncoding_unaryPrefixCode.2
  have hsum : (∑' x : Set.range unaryPrefixCode,
      solomonoffSemimeasure (enumMonotoneTM j₀) x.1) = 1 := by
    let e := Equiv.ofInjective unaryPrefixCode isPrefixFreeEncoding_unaryPrefixCode.1
    rw [← e.tsum_eq]
    have hEq : (fun i : ℕ ↦ solomonoffSemimeasure (enumMonotoneTM j₀) (e i).1) = geomWeight := by
      funext i
      change solomonoffSemimeasure (enumMonotoneTM j₀) (unaryPrefixCode i) = geomWeight i
      rw [solomonoffSemimeasure_eq_of_codingEquiv hj₀, solomonoffSemimeasure_identityTM,
        length_unaryPrefixCode, geomWeight_def]
    rw [hEq, tsum_geomWeight]
  exact ⟨j₀, hj₀, hpf, hsum,
    tendsto_datasetExpectedNextExcessLogLossOn_zero isMixtureWeight_geomWeight hpf hsum⟩

/-! ### Finite Prefix-Free Support Specialization -/

private lemma tsum_coe_finset_eq_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑' x : (S : Set α), f x.1) = ∑ x ∈ S, f x := by
  rw [tsum_fintype]
  exact Finset.sum_coe_sort S f

/-- For any semimeasure `μ` and finite prefix-free `Finset` `S`, `∑ x ∈ S, μ x ≤ μ []`. -/
theorem IsSemimeasure.sum_le_nil_of_isPrefixFree {μ : List Bool → ℝ} (hμ : IsSemimeasure μ)
    {S : Finset (List Bool)} (hS : InformationTheory.IsPrefixFree (S : Set (List Bool))) :
    (∑ x ∈ S, μ x) ≤ μ [] := by
  rw [← tsum_coe_finset_eq_sum]
  exact hμ.tsum_le_nil_of_isPrefixFree hS

/-- For any semimeasure `μ` and finite prefix-free `Finset` `S`, `∑ x ∈ S, μ x ≤ 1`. -/
theorem IsSemimeasure.sum_le_one_of_isPrefixFree {μ : List Bool → ℝ} (hμ : IsSemimeasure μ)
    {S : Finset (List Bool)} (hS : InformationTheory.IsPrefixFree (S : Set (List Bool))) :
    (∑ x ∈ S, μ x) ≤ 1 :=
  (hμ.sum_le_nil_of_isPrefixFree hS).trans hμ.nil_le_one

/-- For any monotone TM `M` and finite prefix-free `Finset` `S`,
`∑ x ∈ S, solomonoffSemimeasure M x ≤ 1`. -/
theorem sum_solomonoffSemimeasure_le_one_of_isPrefixFree (M : MonotoneTM)
    {S : Finset (List Bool)} (hS : InformationTheory.IsPrefixFree (S : Set (List Bool))) :
    (∑ x ∈ S, solomonoffSemimeasure M x) ≤ 1 :=
  (isSemimeasure_solomonoffSemimeasure M).sum_le_one_of_isPrefixFree hS

/-- For any mixture weight `η` and finite prefix-free `Finset` `S`,
`∑ x ∈ S, hsiPredictiveProb U η X x ≤ 1`. -/
theorem sum_hsiPredictiveProb_le_one_of_isPrefixFree (U : ℕ → MonotoneTM) {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) (X : List (List Bool)) {S : Finset (List Bool)}
    (hS : InformationTheory.IsPrefixFree (S : Set (List Bool))) :
    (∑ x ∈ S, hsiPredictiveProb U η X x) ≤ 1 := by
  rw [← tsum_coe_finset_eq_sum]
  exact tsum_hsiPredictiveProb_le_one_of_isPrefixFree U hη X hS

/-- Finite-support expected next-sequence excess log-loss of HSI relative to $U_{j_0}$ on a
prefix-free `Finset` `S` after observing dataset `X`. -/
@[nolint defsWithUnderscore]
noncomputable def expectedNextExcessLogLoss (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Finset (List Bool)) (X : List (List Bool)) : ℝ :=
  ∑ x ∈ S, solomonoffSemimeasure (U j₀) x *
    (-Real.logb 2 (hsiPredictiveProb U η X x / solomonoffSemimeasure (U j₀) x))

/-- Definitional unfolding of `expectedNextExcessLogLoss`. -/
lemma expectedNextExcessLogLoss_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Finset (List Bool)) (X : List (List Bool)) :
    expectedNextExcessLogLoss U η j₀ S X =
      ∑ x ∈ S, solomonoffSemimeasure (U j₀) x *
        (-Real.logb 2 (hsiPredictiveProb U η X x / solomonoffSemimeasure (U j₀) x)) := by rfl

/-- On a finite set `S : Finset (List Bool)`, `expectedNextExcessLogLoss` agrees with
`expectedNextExcessLogLossOn` on `(S : Set (List Bool))`. -/
theorem expectedNextExcessLogLoss_eq_on (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Finset (List Bool)) (X : List (List Bool)) :
    expectedNextExcessLogLoss U η j₀ S X =
      expectedNextExcessLogLossOn U η j₀ (S : Set (List Bool)) X := by
  rw [expectedNextExcessLogLoss_def, expectedNextExcessLogLossOn_def]
  exact (tsum_coe_finset_eq_sum S fun x ↦ solomonoffSemimeasure (U j₀) x *
    (-Real.logb 2 (hsiPredictiveProb U η X x / solomonoffSemimeasure (U j₀) x))).symm

/-- The `Finset` of all length-`n` datasets whose entries belong to `S : Finset (List Bool)`. -/
@[nolint defsWithUnderscore]
def wordsOver (S : Finset (List Bool)) : ℕ → Finset (List (List Bool))
  | 0 => {[]}
  | n + 1 => (wordsOver S n).biUnion fun X ↦ S.image fun x ↦ X ++ [x]

/-- Base case `wordsOver S 0 = {[]}`. -/
@[simp, grind =] lemma wordsOver_zero (S : Finset (List Bool)) : wordsOver S 0 = {[]} := by rfl

/-- Recursive step for `wordsOver S (n + 1)`. -/
lemma wordsOver_succ (S : Finset (List Bool)) (n : ℕ) :
    wordsOver S (n + 1) = (wordsOver S n).biUnion fun X ↦ S.image fun x ↦ X ++ [x] := by rfl

/-- Every sequence occurring in a dataset `X ∈ wordsOver S n` belongs to `S`. -/
lemma mem_of_mem_wordsOver {S : Finset (List Bool)} {n : ℕ} {X : List (List Bool)}
    (hX : X ∈ wordsOver S n) {x : List Bool} (hx : x ∈ X) : x ∈ S := by
  induction n generalizing X with
  | zero =>
    rw [wordsOver_zero, Finset.mem_singleton] at hX
    subst hX; exact absurd hx (by simp)
  | succ n ih =>
    rw [wordsOver_succ, Finset.mem_biUnion] at hX
    rcases hX with ⟨Y, hY, hXY⟩
    rw [Finset.mem_image] at hXY
    rcases hXY with ⟨y, hy, rfl⟩
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hxY | rfl
    · exact ih hY hxY
    · exact hy

private lemma sum_wordsOver_eq_tsum_ofFn (S : Finset (List Bool)) (n : ℕ)
    (f : List (List Bool) → ℝ) :
    (∑ X ∈ wordsOver S n, f X) =
      ∑' X : Fin n → (S : Set (List Bool)), f (List.ofFn fun k ↦ (X k).1) := by
  induction n generalizing f with
  | zero =>
    rw [wordsOver_zero, Finset.sum_singleton, tsum_finZero]
    simp
  | succ n ih =>
    have hdisj : Set.PairwiseDisjoint (wordsOver S n : Set (List (List Bool)))
        (fun X ↦ S.image fun x ↦ X ++ [x]) := by
      intro X₁ _ X₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro Z hZ₁ hZ₂
      rw [Finset.mem_image] at hZ₁ hZ₂
      rcases hZ₁ with ⟨x₁, _, rfl⟩
      rcases hZ₂ with ⟨x₂, _, hEq⟩
      exact hne ((List.append_inj_left' hEq rfl).symm)
    rw [wordsOver_succ, Finset.sum_biUnion hdisj]
    have hinner : ∀ X ∈ wordsOver S n,
        (∑ Z ∈ S.image (fun x ↦ X ++ [x]), f Z) = ∑ x ∈ S, f (X ++ [x]) := fun X _ ↦
      Finset.sum_image fun _ _ _ _ hEq ↦ List.singleton_injective (List.append_cancel_left hEq)
    rw [Finset.sum_congr rfl hinner, ih (fun X ↦ ∑ x ∈ S, f (X ++ [x]))]
    rw [← (finSnocEquiv n).tsum_eq]
    have hprod_sum : Summable (fun p : (Fin n → (S : Set (List Bool))) × (S : Set (List Bool)) ↦
        f (List.ofFn fun k ↦ (finSnocEquiv n p k).1)) := (hasSum_fintype _).summable
    rw [hprod_sum.tsum_prod' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun X ↦ ?_
    rw [← tsum_coe_finset_eq_sum S (fun x ↦ f ((List.ofFn fun k ↦ (X k).1) ++ [x]))]
    refine tsum_congr fun x ↦ ?_
    rw [list_ofFn_finSnocEquiv]

/-- Finite-support expected next-sequence excess log-loss averaged over all datasets `X` of length
`n` drawn i.i.d. from $P_{U_{j_0}}$ on `S : Finset (List Bool)`. -/
@[nolint defsWithUnderscore]
noncomputable def datasetExpectedNextExcessLogLoss (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Finset (List Bool)) (n : ℕ) : ℝ :=
  ∑ X ∈ wordsOver S n, tmDatasetProb (U j₀) X * expectedNextExcessLogLoss U η j₀ S X

/-- Definitional unfolding of `datasetExpectedNextExcessLogLoss`. -/
lemma datasetExpectedNextExcessLogLoss_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Finset (List Bool)) (n : ℕ) :
    datasetExpectedNextExcessLogLoss U η j₀ S n =
      ∑ X ∈ wordsOver S n, tmDatasetProb (U j₀) X * expectedNextExcessLogLoss U η j₀ S X := by rfl

/-- On a finite set `S : Finset (List Bool)`, `datasetExpectedNextExcessLogLoss` agrees with
`datasetExpectedNextExcessLogLossOn` on `(S : Set (List Bool))`. -/
theorem datasetExpectedNextExcessLogLoss_eq_on (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Finset (List Bool)) (n : ℕ) :
    datasetExpectedNextExcessLogLoss U η j₀ S n =
      datasetExpectedNextExcessLogLossOn U η j₀ (S : Set (List Bool)) n := by
  rw [datasetExpectedNextExcessLogLoss_def, sum_wordsOver_eq_tsum_ofFn,
    datasetExpectedNextExcessLogLossOn_def]
  refine tsum_congr fun X ↦ ?_
  rw [expectedNextExcessLogLoss_eq_on]

/-- Nonnegativity of `expectedNextExcessLogLoss` on any finite prefix-free support `S` with
`∑ x ∈ S, P_{U_{j₀}}(x) = 1` and `0 < tmDatasetProb (U j₀) X`. -/
theorem expectedNextExcessLogLoss_nonneg {U : ℕ → MonotoneTM} {η : ℕ → ℝ} (hη : IsMixtureWeight η)
    {j₀ : ℕ} {S : Finset (List Bool)} (hS : InformationTheory.IsPrefixFree (S : Set (List Bool)))
    (hsum : (∑ x ∈ S, solomonoffSemimeasure (U j₀) x) = 1) {X : List (List Bool)}
    (hXpos : 0 < tmDatasetProb (U j₀) X) :
    0 ≤ expectedNextExcessLogLoss U η j₀ S X := by
  rw [expectedNextExcessLogLoss_eq_on]
  exact expectedNextExcessLogLossOn_nonneg hη hS
    ((tsum_coe_finset_eq_sum S (solomonoffSemimeasure (U j₀))).trans hsum) hXpos

/-- Nonnegativity of `datasetExpectedNextExcessLogLoss` for every dataset size `n`. -/
theorem datasetExpectedNextExcessLogLoss_nonneg {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Finset (List Bool)}
    (hS : InformationTheory.IsPrefixFree (S : Set (List Bool)))
    (hsum : (∑ x ∈ S, solomonoffSemimeasure (U j₀) x) = 1) (n : ℕ) :
    0 ≤ datasetExpectedNextExcessLogLoss U η j₀ S n := by
  rw [datasetExpectedNextExcessLogLoss_eq_on]
  exact datasetExpectedNextExcessLogLossOn_nonneg hη hS
    ((tsum_coe_finset_eq_sum S (solomonoffSemimeasure (U j₀))).trans hsum) n

/-- Cumulative expected excess log-loss bound on a finite prefix-free support `S`. -/
theorem sum_datasetExpectedNextExcessLogLoss_le {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Finset (List Bool)}
    (hS : InformationTheory.IsPrefixFree (S : Set (List Bool)))
    (hsum : (∑ x ∈ S, solomonoffSemimeasure (U j₀) x) = 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, datasetExpectedNextExcessLogLoss U η j₀ S n) ≤
      -Real.logb 2 (η j₀) := by
  simp_rw [datasetExpectedNextExcessLogLoss_eq_on]
  exact sum_datasetExpectedNextExcessLogLossOn_le hη hS
    ((tsum_coe_finset_eq_sum S (solomonoffSemimeasure (U j₀))).trans hsum) N

/-- **Equation 9 (finite prefix-free support specialization)**:
expected next-sequence excess log-loss converges to `0` as the dataset size `n → ∞`. -/
theorem tendsto_datasetExpectedNextExcessLogLoss_zero {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {j₀ : ℕ} {S : Finset (List Bool)}
    (hS : InformationTheory.IsPrefixFree (S : Set (List Bool)))
    (hsum : (∑ x ∈ S, solomonoffSemimeasure (U j₀) x) = 1) :
    Filter.Tendsto (datasetExpectedNextExcessLogLoss U η j₀ S) Filter.atTop (nhds 0) := by
  have hEq : datasetExpectedNextExcessLogLoss U η j₀ S =
      datasetExpectedNextExcessLogLossOn U η j₀ (S : Set (List Bool)) :=
    funext (datasetExpectedNextExcessLogLoss_eq_on U η j₀ S)
  rw [hEq]
  exact tendsto_datasetExpectedNextExcessLogLossOn_zero hη hS
    ((tsum_coe_finset_eq_sum S (solomonoffSemimeasure (U j₀))).trans hsum)

/-- The two-element prefix-free alphabet `{[false], [true]}` of 1-bit binary strings. -/
@[nolint defsWithUnderscore] def bitSingletonFinset : Finset (List Bool) :=
  {[false], [true]}

/-- Definitional unfolding of `bitSingletonFinset`. -/
lemma bitSingletonFinset_def : bitSingletonFinset = {[false], [true]} := by rfl

/-- `bitSingletonFinset` is prefix-free. -/
theorem isPrefixFree_bitSingletonFinset :
    InformationTheory.IsPrefixFree (bitSingletonFinset : Set (List Bool)) := by
  intro x hx y hy hpre
  simp only [bitSingletonFinset_def, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | rfl | exact absurd hpre (by decide)

/-- Concrete finite-support non-vacuity witness for Equation 9: on `enumMonotoneTM` with
`geomWeight`, an index `j₀` coding `identityTM` satisfies all hypotheses of
`tendsto_datasetExpectedNextExcessLogLoss_zero` on `bitSingletonFinset`. -/
theorem exists_identityTM_tendsto_datasetExpectedNextExcessLogLoss_zero :
    ∃ j₀ : ℕ, (enumMonotoneTM j₀).CodingEquiv identityTM ∧
      (∑ x ∈ bitSingletonFinset, solomonoffSemimeasure (enumMonotoneTM j₀) x) = 1 ∧
      Filter.Tendsto
        (datasetExpectedNextExcessLogLoss enumMonotoneTM geomWeight j₀ bitSingletonFinset)
        Filter.atTop (nhds 0) := by
  obtain ⟨j₀, hj₀⟩ := exists_enumMonotoneTM_codingEquiv identityTM
  have hsum : (∑ x ∈ bitSingletonFinset, solomonoffSemimeasure (enumMonotoneTM j₀) x) = 1 := by
    rw [bitSingletonFinset_def, Finset.sum_pair (by decide),
      solomonoffSemimeasure_eq_of_codingEquiv hj₀, solomonoffSemimeasure_identityTM,
      solomonoffSemimeasure_identityTM]
    norm_num
  exact ⟨j₀, hj₀, hsum,
    tendsto_datasetExpectedNextExcessLogLoss_zero isMixtureWeight_geomWeight
      isPrefixFree_bitSingletonFinset hsum⟩

/-! ### Target-Generator (`M : MonotoneTM`), Out-of-Domain Cesàro, and Unnormalized Divergence -/

/-- Expected next-sequence excess log-loss of HSI relative to an arbitrary target machine
`M : MonotoneTM` over a prefix-free support `S : Set (List Bool)` after dataset `X`. -/
@[nolint defsWithUnderscore]
noncomputable def expectedNextExcessLogLossTM (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (M : MonotoneTM)
    (S : Set (List Bool)) (X : List (List Bool)) : ℝ :=
  ∑' x : S, solomonoffSemimeasure M x.1 *
    (-Real.logb 2 (hsiPredictiveProb U η X x.1 / solomonoffSemimeasure M x.1))

/-- Definitional unfolding of `expectedNextExcessLogLossTM`. -/
lemma expectedNextExcessLogLossTM_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (M : MonotoneTM)
    (S : Set (List Bool)) (X : List (List Bool)) :
    expectedNextExcessLogLossTM U η M S X =
      ∑' x : S, solomonoffSemimeasure M x.1 *
        (-Real.logb 2 (hsiPredictiveProb U η X x.1 / solomonoffSemimeasure M x.1)) := by rfl

/-- When `M = U j₀`, `expectedNextExcessLogLossTM` coincides with `expectedNextExcessLogLossOn`.
-/
@[simp] lemma expectedNextExcessLogLossTM_self (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Set (List Bool)) (X : List (List Bool)) :
    expectedNextExcessLogLossTM U η (U j₀) S X = expectedNextExcessLogLossOn U η j₀ S X := by rfl

/-- Expected next-sequence excess log-loss relative to `M : MonotoneTM`, averaged over length-`n`
datasets drawn i.i.d. from $P_M$ on a prefix-free support `S : Set (List Bool)`. -/
@[nolint defsWithUnderscore]
noncomputable def datasetExpectedNextExcessLogLossTM (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (M : MonotoneTM) (S : Set (List Bool)) (n : ℕ) : ℝ :=
  ∑' X : Fin n → S, tmDatasetProb M (List.ofFn fun k ↦ (X k).1) *
    expectedNextExcessLogLossTM U η M S (List.ofFn fun k ↦ (X k).1)

/-- Definitional unfolding of `datasetExpectedNextExcessLogLossTM`. -/
lemma datasetExpectedNextExcessLogLossTM_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (M : MonotoneTM)
    (S : Set (List Bool)) (n : ℕ) :
    datasetExpectedNextExcessLogLossTM U η M S n =
      ∑' X : Fin n → S, tmDatasetProb M (List.ofFn fun k ↦ (X k).1) *
        expectedNextExcessLogLossTM U η M S (List.ofFn fun k ↦ (X k).1) := by rfl

/-- When `M = U j₀`, `datasetExpectedNextExcessLogLossTM` coincides with
`datasetExpectedNextExcessLogLossOn`. -/
@[simp] lemma datasetExpectedNextExcessLogLossTM_self (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (j₀ : ℕ)
    (S : Set (List Bool)) (n : ℕ) :
    datasetExpectedNextExcessLogLossTM U η (U j₀) S n =
      datasetExpectedNextExcessLogLossOn U η j₀ S n := by rfl

private lemma tmDatasetProb_ofFn_dom_le {M₁ M₂ : MonotoneTM} {S : Set (List Bool)} {c : ℝ}
    (hc : 0 ≤ c) (hdom : ∀ x ∈ S, c * solomonoffSemimeasure M₁ x ≤ solomonoffSemimeasure M₂ x)
    {n : ℕ} (X : Fin n → S) :
    c ^ n * tmDatasetProb M₁ (List.ofFn fun k ↦ (X k).1) ≤
      tmDatasetProb M₂ (List.ofFn fun k ↦ (X k).1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (finSnocEquiv n).apply_symm_apply X]
    set p := (finSnocEquiv n).symm X
    rw [list_ofFn_finSnocEquiv, tmDatasetProb_append, tmDatasetProb_append,
      tmDatasetProb_singleton, tmDatasetProb_singleton, pow_succ]
    have hp1 := ih p.1
    have hp2 := hdom p.2.1 p.2.2
    calc (c ^ n * c) * (tmDatasetProb M₁ (List.ofFn fun k ↦ (p.1 k).1) *
            solomonoffSemimeasure M₁ p.2.1)
        = (c ^ n * tmDatasetProb M₁ (List.ofFn fun k ↦ (p.1 k).1)) *
            (c * solomonoffSemimeasure M₁ p.2.1) := by ring
      _ ≤ tmDatasetProb M₂ (List.ofFn fun k ↦ (p.1 k).1) * solomonoffSemimeasure M₂ p.2.1 :=
          mul_le_mul hp1 hp2 (mul_nonneg hc (solomonoffSemimeasure_nonneg M₁ _))
            (tmDatasetProb_nonneg M₂ _)

private lemma tmDatasetProb_dom_le_of_all {M₁ M₂ : MonotoneTM} {c : ℝ} (hc : 0 ≤ c)
    (hdom : ∀ x : List Bool, c * solomonoffSemimeasure M₁ x ≤ solomonoffSemimeasure M₂ x)
    (L : List (List Bool)) :
    c ^ L.length * tmDatasetProb M₁ L ≤ tmDatasetProb M₂ L := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.length_cons, pow_succ', tmDatasetProb_cons, tmDatasetProb_cons]
    calc (c * c ^ L.length) * (solomonoffSemimeasure M₁ x * tmDatasetProb M₁ L)
        = (c * solomonoffSemimeasure M₁ x) * (c ^ L.length * tmDatasetProb M₁ L) := by ring
      _ ≤ solomonoffSemimeasure M₂ x * tmDatasetProb M₂ L :=
          mul_le_mul (hdom x) ih (mul_nonneg (pow_nonneg hc _) (tmDatasetProb_nonneg M₁ L))
            (solomonoffSemimeasure_nonneg M₂ x)

/-- Summability of `expectedNextExcessLogLossTM` under multiplicative domination on `X` and `S`.
-/
theorem summable_expectedNextExcessLogLossTM_of_dom {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {M : MonotoneTM} {j₀ : ℕ} {c : ℝ} (hc : 0 < c)
    {S : Set (List Bool)} (hS : InformationTheory.IsPrefixFree S)
    (hdom : ∀ x : List Bool, c * solomonoffSemimeasure M x ≤ solomonoffSemimeasure (U j₀) x)
    {X : List (List Bool)} (hXpos : 0 < tmDatasetProb M X) :
    Summable (fun x : S ↦ solomonoffSemimeasure M x.1 *
      (-Real.logb 2 (hsiPredictiveProb U η X x.1 / solomonoffSemimeasure M x.1))) := by
  have hp_sum := (isSemimeasure_solomonoffSemimeasure M).summable_of_isPrefixFree hS
  have hq_sum := summable_hsiPredictiveProb_of_isPrefixFree U hη X hS
  have hX₀ : 0 < tmDatasetProb (U j₀) X :=
    (mul_pos (pow_pos hc _) hXpos).trans_le (tmDatasetProb_dom_le_of_all hc.le hdom X)
  have hXη_pos : 0 < hsiDatasetProb U η X :=
    (mul_pos (hη.pos j₀) hX₀).trans_le (hsiDatasetProb_ge_of_mem_domain U hη X j₀)
  have hc_pos : 0 < η j₀ * c ^ (X.length + 1) * tmDatasetProb M X / hsiDatasetProb U η X :=
    div_pos (mul_pos (mul_pos (hη.pos j₀) (pow_pos hc _)) hXpos) hXη_pos
  have hlow_sum : Summable (fun x : S ↦
      (solomonoffSemimeasure M x.1 - hsiPredictiveProb U η X x.1) / Real.log 2) :=
    (hp_sum.sub hq_sum).div_const (Real.log 2)
  have hhigh_sum : Summable (fun x : S ↦
      solomonoffSemimeasure M x.1 *
        (-Real.logb 2 (η j₀ * c ^ (X.length + 1) * tmDatasetProb M X / hsiDatasetProb U η X))) :=
    hp_sum.mul_right _
  have hbound : ∀ x : S,
      (η j₀ * c ^ (X.length + 1) * tmDatasetProb M X / hsiDatasetProb U η X) *
          solomonoffSemimeasure M x.1 ≤
        hsiPredictiveProb U η X x.1 := fun x ↦ by
    rw [div_mul_eq_mul_div, hsiPredictiveProb_eq_div_append]
    refine div_le_div_of_nonneg_right ?_ hXη_pos.le
    calc η j₀ * c ^ (X.length + 1) * tmDatasetProb M X * solomonoffSemimeasure M x.1
        = η j₀ * (c ^ (X ++ [x.1]).length * tmDatasetProb M (X ++ [x.1])) := by
            rw [List.length_append, List.length_singleton, tmDatasetProb_append,
              tmDatasetProb_singleton]; ring
      _ ≤ η j₀ * tmDatasetProb (U j₀) (X ++ [x.1]) :=
            mul_le_mul_of_nonneg_left (tmDatasetProb_dom_le_of_all hc.le hdom _) (hη.nonneg j₀)
      _ ≤ hsiDatasetProb U η (X ++ [x.1]) :=
            hsiDatasetProb_ge_of_mem_domain U hη (X ++ [x.1]) j₀
  refine summable_of_le_of_le hlow_sum hhigh_sum (fun x ↦ ?_) (fun x ↦ ?_)
  · exact gibbs_term_le (solomonoffSemimeasure_nonneg M x.1)
      (hsiPredictiveProb_nonneg U hη.nonneg X x.1)
      fun hpx ↦ (mul_pos hc_pos hpx).trans_le (hbound x)
  · exact kl_term_le_of_mul_le hc_pos (solomonoffSemimeasure_nonneg M x.1) (hbound x)

/-- Nonnegativity of `expectedNextExcessLogLossTM` on any complete prefix-free support `S` under
multiplicative domination by some machine in `U`. -/
theorem expectedNextExcessLogLossTM_nonneg_of_dom {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {M : MonotoneTM} {j₀ : ℕ} {c : ℝ} (hc : 0 < c)
    {S : Set (List Bool)} (hS : InformationTheory.IsPrefixFree S)
    (hdom : ∀ x : List Bool, c * solomonoffSemimeasure M x ≤ solomonoffSemimeasure (U j₀) x)
    (hsum : (∑' x : S, solomonoffSemimeasure M x.1) = 1) {X : List (List Bool)}
    (hXpos : 0 < tmDatasetProb M X) :
    0 ≤ expectedNextExcessLogLossTM U η M S X := by
  have hp_sum := (isSemimeasure_solomonoffSemimeasure M).summable_of_isPrefixFree hS
  have hq_sum := summable_hsiPredictiveProb_of_isPrefixFree U hη X hS
  have hX₀ : 0 < tmDatasetProb (U j₀) X :=
    (mul_pos (pow_pos hc _) hXpos).trans_le (tmDatasetProb_dom_le_of_all hc.le hdom X)
  have hXη_pos : 0 < hsiDatasetProb U η X :=
    (mul_pos (hη.pos j₀) hX₀).trans_le (hsiDatasetProb_ge_of_mem_domain U hη X j₀)
  have hlow_sum : Summable (fun x : S ↦
      (solomonoffSemimeasure M x.1 - hsiPredictiveProb U η X x.1) / Real.log 2) :=
    (hp_sum.sub hq_sum).div_const (Real.log 2)
  have hle : (∑' x : S,
      (solomonoffSemimeasure M x.1 - hsiPredictiveProb U η X x.1) / Real.log 2) ≤
      expectedNextExcessLogLossTM U η M S X := by
    refine hlow_sum.tsum_le_tsum (fun x ↦ ?_)
      (summable_expectedNextExcessLogLossTM_of_dom hη hc hS hdom hXpos)
    refine gibbs_term_le (solomonoffSemimeasure_nonneg M x.1)
      (hsiPredictiveProb_nonneg U hη.nonneg X x.1) fun hpx ↦ ?_
    rw [hsiPredictiveProb_eq_div_append]
    have hprod : 0 < tmDatasetProb (U j₀) (X ++ [x.1]) := by
      have hM : 0 < tmDatasetProb M (X ++ [x.1]) := by
        rw [tmDatasetProb_append, tmDatasetProb_singleton]; exact mul_pos hXpos hpx
      exact (mul_pos (pow_pos hc _) hM).trans_le (tmDatasetProb_dom_le_of_all hc.le hdom _)
    exact div_pos ((mul_pos (hη.pos j₀) hprod).trans_le
      (hsiDatasetProb_ge_of_mem_domain U hη (X ++ [x.1]) j₀)) hXη_pos
  have hq_le : (∑' x : S, hsiPredictiveProb U η X x.1) ≤ 1 :=
    tsum_hsiPredictiveProb_le_one_of_isPrefixFree U hη X hS
  have hlow_nonneg : 0 ≤ ∑' x : S,
      (solomonoffSemimeasure M x.1 - hsiPredictiveProb U η X x.1) / Real.log 2 := by
    rw [tsum_div_const, hp_sum.tsum_sub hq_sum, hsum]
    exact div_nonneg (sub_nonneg.mpr hq_le) (Real.log_pos one_lt_two).le
  exact hlow_nonneg.trans hle

/-- Nonnegativity of `datasetExpectedNextExcessLogLossTM` under multiplicative domination. -/
theorem datasetExpectedNextExcessLogLossTM_nonneg_of_dom {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {M : MonotoneTM} {j₀ : ℕ} {c : ℝ} (hc : 0 < c)
    {S : Set (List Bool)} (hS : InformationTheory.IsPrefixFree S)
    (hdom : ∀ x : List Bool, c * solomonoffSemimeasure M x ≤ solomonoffSemimeasure (U j₀) x)
    (hsum : (∑' x : S, solomonoffSemimeasure M x.1) = 1) (n : ℕ) :
    0 ≤ datasetExpectedNextExcessLogLossTM U η M S n := by
  refine tsum_nonneg fun X ↦ ?_
  rcases (tmDatasetProb_nonneg M (List.ofFn fun k ↦ (X k).1)).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
  · exact mul_nonneg hpos.le (expectedNextExcessLogLossTM_nonneg_of_dom hη hc hS hdom hsum hpos)

/-- Cumulative expected excess log-loss bound relative to `M : MonotoneTM` under multiplicative
domination `c * P_M(x) ≤ P_{U_{j₀}}(x)`:
$$\sum_{n=0}^{N-1} E_n(M) \le -\log_2 \Eta(U_{j_0}) + N \cdot (-\log_2 c).$$ -/
theorem sum_datasetExpectedNextExcessLogLossTM_le_of_dom {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {M : MonotoneTM} {j₀ : ℕ} {c : ℝ} (hc : 0 < c)
    {S : Set (List Bool)} (hS : InformationTheory.IsPrefixFree S)
    (hdom : ∀ x : List Bool, c * solomonoffSemimeasure M x ≤ solomonoffSemimeasure (U j₀) x)
    (hsum : (∑' x : S, solomonoffSemimeasure M x.1) = 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, datasetExpectedNextExcessLogLossTM U η M S n) ≤
      -Real.logb 2 (η j₀) + (N : ℝ) * (-Real.logb 2 c) := by
  let P₀ : (n : ℕ) → (Fin n → S) → ℝ := fun n X ↦
    tmDatasetProb M (List.ofFn fun k ↦ (X k).1)
  let Q : (n : ℕ) → (Fin n → S) → ℝ := fun n X ↦
    hsiDatasetProb U η (List.ofFn fun k ↦ (X k).1) / hsiDatasetProb U η []
  let d : (n : ℕ) → (Fin n → S) → ℝ := fun n X ↦
    P₀ n X * (-Real.logb 2 (Q n X / P₀ n X))
  let D : ℕ → ℝ := fun n ↦ ∑' X : Fin n → S, d n X
  have hnil_pos : 0 < hsiDatasetProb U η [] := by
    rw [hsiDatasetProb_nil]
    exact (hη.pos j₀).trans_le (hη.summable.le_tsum j₀ fun j _ ↦ hη.nonneg j)
  have hnil_le_one : hsiDatasetProb U η [] ≤ 1 := by
    rw [hsiDatasetProb_nil]; exact hη.tsum_le_one
  have hQ_ge : ∀ n (X : Fin n → S), η j₀ * c ^ n * P₀ n X ≤ Q n X := fun n X ↦ by
    dsimp only [P₀, Q]
    calc η j₀ * c ^ n * tmDatasetProb M (List.ofFn fun k ↦ (X k).1)
        = η j₀ * (c ^ n * tmDatasetProb M (List.ofFn fun k ↦ (X k).1)) := by ring
      _ ≤ η j₀ * tmDatasetProb (U j₀) (List.ofFn fun k ↦ (X k).1) :=
          mul_le_mul_of_nonneg_left
            (tmDatasetProb_ofFn_dom_le hc.le (fun x _ ↦ hdom x) X) (hη.nonneg j₀)
      _ ≤ hsiDatasetProb U η (List.ofFn fun k ↦ (X k).1) :=
          hsiDatasetProb_ge_of_mem_domain U hη _ j₀
      _ ≤ hsiDatasetProb U η (List.ofFn fun k ↦ (X k).1) / hsiDatasetProb U η [] :=
          le_div_self (hsiDatasetProb_nonneg U hη.nonneg _) hnil_pos hnil_le_one
  have hd_sum : ∀ n, Summable (d n) := fun n ↦ by
    have hP_sum := summable_tmDatasetProb_ofFn (M := M) hS n
    have hQ_sum := (summable_and_tsum_le_one_hsiDatasetProb_div (U := U) hη hS n).1
    have hconst_pos : 0 < η j₀ * c ^ n := mul_pos (hη.pos j₀) (pow_pos hc n)
    refine summable_of_le_of_le ((hP_sum.sub hQ_sum).div_const (Real.log 2))
      (hP_sum.mul_right (-Real.logb 2 (η j₀ * c ^ n))) (fun X ↦ ?_) (fun X ↦ ?_)
    · exact gibbs_term_le (tmDatasetProb_nonneg M _)
        (div_nonneg (hsiDatasetProb_nonneg U hη.nonneg _) hnil_pos.le)
        fun hPpos ↦ (mul_pos hconst_pos hPpos).trans_le (hQ_ge n X)
    · exact kl_term_le_of_mul_le hconst_pos (tmDatasetProb_nonneg M _) (hQ_ge n X)
  have hD_zero : D 0 = 0 := by
    dsimp only [D, d, P₀, Q]
    rw [tsum_finZero, List.ofFn_zero, tmDatasetProb_nil, div_self hnil_pos.ne', div_one,
      Real.logb_one, neg_zero, mul_zero]
  have hD_le : ∀ n, D n ≤ -Real.logb 2 (η j₀) + (n : ℝ) * (-Real.logb 2 c) := fun n ↦ by
    have hP_sum := summable_tmDatasetProb_ofFn (M := M) hS n
    have hconst_pos : 0 < η j₀ * c ^ n := mul_pos (hη.pos j₀) (pow_pos hc n)
    have hlog_split : -Real.logb 2 (η j₀ * c ^ n) =
        -Real.logb 2 (η j₀) + (n : ℝ) * (-Real.logb 2 c) := by
      rw [Real.logb_mul (hη.pos j₀).ne' (pow_pos hc n).ne', Real.logb_pow]
      ring
    calc D n ≤ ∑' X : Fin n → S, P₀ n X * (-Real.logb 2 (η j₀ * c ^ n)) :=
          (hd_sum n).tsum_le_tsum
            (fun X ↦ kl_term_le_of_mul_le hconst_pos (tmDatasetProb_nonneg M _) (hQ_ge n X))
            (hP_sum.mul_right _)
      _ = (∑' X : Fin n → S, P₀ n X) * (-Real.logb 2 (η j₀ * c ^ n)) := tsum_mul_right
      _ = -Real.logb 2 (η j₀) + (n : ℝ) * (-Real.logb 2 c) := by
          rw [tsum_tmDatasetProb_ofFn_eq_one hS hsum n, one_mul, hlog_split]
  have hD_step : ∀ n, D (n + 1) = D n + datasetExpectedNextExcessLogLossTM U η M S n := fun n ↦ by
    let p : S → ℝ := fun x ↦ solomonoffSemimeasure M x.1
    let g₁ : (Fin n → S) × S → ℝ := fun q ↦ d (n + 1) (finSnocEquiv n q)
    let g₂ : (Fin n → S) × S → ℝ := fun q ↦ d n q.1 * p q.2
    let g₃ : (Fin n → S) × S → ℝ := fun q ↦
      P₀ n q.1 * (p q.2 *
        (-Real.logb 2 (hsiPredictiveProb U η (List.ofFn fun k ↦ (q.1 k).1) q.2.1 / p q.2)))
    have hg_id : ∀ q : (Fin n → S) × S, g₁ q = g₂ q + g₃ q := fun ⟨X, x⟩ ↦ by
      dsimp only [g₁, g₂, g₃, d, P₀, Q, p]
      rw [list_ofFn_finSnocEquiv, tmDatasetProb_append, tmDatasetProb_singleton]
      set L := List.ofFn fun k : Fin n ↦ (X k).1
      rcases (tmDatasetProb_nonneg M L).eq_or_lt with hL0 | hLpos
      · rw [← hL0]; simp
      · rcases (solomonoffSemimeasure_nonneg M x.1).eq_or_lt with hx0 | hxpos
        · rw [← hx0]; simp
        · have hL₀ : 0 < tmDatasetProb (U j₀) L :=
            (mul_pos (pow_pos hc _) hLpos).trans_le (tmDatasetProb_dom_le_of_all hc.le hdom L)
          have hx₀ : 0 < solomonoffSemimeasure (U j₀) x.1 :=
            (mul_pos hc hxpos).trans_le (hdom x.1)
          have hXη_pos : 0 < hsiDatasetProb U η L :=
            (mul_pos (hη.pos j₀) hL₀).trans_le (hsiDatasetProb_ge_of_mem_domain U hη L j₀)
          have hXxη_pos : 0 < hsiDatasetProb U η (L ++ [x.1]) := by
            have hprod : 0 < tmDatasetProb (U j₀) (L ++ [x.1]) := by
              rw [tmDatasetProb_append, tmDatasetProb_singleton]; exact mul_pos hL₀ hx₀
            exact (mul_pos (hη.pos j₀) hprod).trans_le
              (hsiDatasetProb_ge_of_mem_domain U hη (L ++ [x.1]) j₀)
          have hr₁_pos : 0 < (hsiDatasetProb U η L / hsiDatasetProb U η []) /
              tmDatasetProb M L := div_pos (div_pos hXη_pos hnil_pos) hLpos
          have hr₂_pos : 0 < hsiPredictiveProb U η L x.1 / solomonoffSemimeasure M x.1 := by
            rw [hsiPredictiveProb_eq_div_append]
            exact div_pos (div_pos hXxη_pos hXη_pos) hxpos
          have hratio : (hsiDatasetProb U η (L ++ [x.1]) / hsiDatasetProb U η []) /
              (tmDatasetProb M L * solomonoffSemimeasure M x.1) =
              ((hsiDatasetProb U η L / hsiDatasetProb U η []) / tmDatasetProb M L) *
              (hsiPredictiveProb U η L x.1 / solomonoffSemimeasure M x.1) := by
            rw [hsiPredictiveProb_eq_div_append]
            field_simp [hnil_pos.ne', hLpos.ne', hxpos.ne', hXη_pos.ne']
          rw [hratio, Real.logb_mul hr₁_pos.ne' hr₂_pos.ne']
          ring
    have hg₁_sum : Summable g₁ := (finSnocEquiv n).summable_iff.mpr (hd_sum (n + 1))
    have hp_sum : Summable p :=
      (isSemimeasure_solomonoffSemimeasure M).summable_of_isPrefixFree hS
    have hg₂_sum : Summable g₂ := by
      have habs : Summable (fun q : (Fin n → S) × S ↦ |d n q.1| * p q.2) :=
        (hd_sum n).abs.mul_of_nonneg hp_sum (fun _ ↦ abs_nonneg _)
          (fun _ ↦ solomonoffSemimeasure_nonneg M _)
      refine Summable.of_abs (habs.congr fun ⟨X, x⟩ ↦ ?_)
      change |d n X| * p x = |d n X * p x|
      rw [abs_mul (d n X) (p x), abs_of_nonneg (solomonoffSemimeasure_nonneg M x.1)]
    have hg₃_sum : Summable g₃ :=
      (hg₁_sum.sub hg₂_sum).congr fun q ↦ by linarith [hg_id q]
    have hg₂_tsum : (∑' q : (Fin n → S) × S, g₂ q) = D n := by
      rw [hg₂_sum.tsum_prod' (fun X ↦ hp_sum.mul_left (d n X))]
      dsimp only [g₂, D]
      simp_rw [tsum_mul_left, show (∑' x : S, p x) = 1 from hsum, mul_one]
    have hg₃_row_sum : ∀ X : Fin n → S, Summable (fun x : S ↦ g₃ (X, x)) := fun X ↦ by
      rcases (tmDatasetProb_nonneg M (List.ofFn fun k ↦ (X k).1)).eq_or_lt with h0 | hpos
      · have hzero : (fun x : S ↦ g₃ (X, x)) = fun _ ↦ 0 := by
          funext x; dsimp only [g₃, P₀]; rw [← h0, zero_mul]
        rw [hzero]; exact summable_zero
      · exact (summable_expectedNextExcessLogLossTM_of_dom hη hc hS hdom hpos).mul_left (P₀ n X)
    have hg₃_tsum : (∑' q : (Fin n → S) × S, g₃ q) =
        datasetExpectedNextExcessLogLossTM U η M S n := by
      rw [hg₃_sum.tsum_prod' hg₃_row_sum, datasetExpectedNextExcessLogLossTM_def]
      refine tsum_congr fun X ↦ ?_
      dsimp only [g₃, P₀, p]
      rw [tsum_mul_left, expectedNextExcessLogLossTM_def]
    calc D (n + 1) = ∑' q : (Fin n → S) × S, g₁ q := ((finSnocEquiv n).tsum_eq (d (n + 1))).symm
      _ = ∑' q : (Fin n → S) × S, (g₂ q + g₃ q) := tsum_congr hg_id
      _ = (∑' q, g₂ q) + (∑' q, g₃ q) := hg₂_sum.tsum_add hg₃_sum
      _ = D n + datasetExpectedNextExcessLogLossTM U η M S n := by rw [hg₂_tsum, hg₃_tsum]
  have htel : ∀ k, (∑ n ∈ Finset.range k, datasetExpectedNextExcessLogLossTM U η M S n) = D k := by
    intro k
    induction k with
    | zero => rw [Finset.sum_range_zero, hD_zero]
    | succ k ih => rw [Finset.sum_range_succ, ih, hD_step k]
  rw [htel N]
  exact hD_le N

/-- **Equation 9 for arbitrary target `M : MonotoneTM` agreeing on nonempty strings with a domain
machine**: when `∃ j₀, EqOnNonempty (solomonoffSemimeasure (U j₀)) (solomonoffSemimeasure M)`,
`datasetExpectedNextExcessLogLossTM U η M S n → 0` as `n → ∞`. -/
theorem tendsto_datasetExpectedNextExcessLogLossTM_zero_of_exists_eqOnNonempty
    {U : ℕ → MonotoneTM} {η : ℕ → ℝ} (hη : IsMixtureWeight η) {M : MonotoneTM}
    (hM : ∃ j₀ : ℕ, EqOnNonempty (solomonoffSemimeasure (U j₀)) (solomonoffSemimeasure M))
    {S : Set (List Bool)} (hS : InformationTheory.IsPrefixFree S)
    (hsum : (∑' x : S, solomonoffSemimeasure M x.1) = 1) :
    Filter.Tendsto (datasetExpectedNextExcessLogLossTM U η M S) Filter.atTop (nhds 0) := by
  obtain ⟨j₀, hj₀⟩ := hM
  have hdom : ∀ x : List Bool,
      (1 : ℝ) * solomonoffSemimeasure M x ≤ solomonoffSemimeasure (U j₀) x := fun x ↦ by
    rw [one_mul]
    by_cases hx : x = []
    · subst hx; simp
    · exact (hj₀ x hx).ge
  have hnonneg := datasetExpectedNextExcessLogLossTM_nonneg_of_dom hη zero_lt_one hS hdom hsum
  have hle : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, datasetExpectedNextExcessLogLossTM U η M S n) ≤
        -Real.logb 2 (η j₀) := fun N ↦ by
    simpa using sum_datasetExpectedNextExcessLogLossTM_le_of_dom hη zero_lt_one hS hdom hsum N
  exact (summable_of_sum_range_le hnonneg hle).tendsto_atTop_zero

/-- **Equation 9 for every monotone TM `M` on `enumMonotoneTM`**: when $\Eta$ is defined over the
canonical all-TMs enumeration `enumMonotoneTM` (Section 3.1, line 247), expected next-sequence
excess log-loss relative to **any** generator `M : MonotoneTM` (universal or not) converges to `0`
on any complete prefix-free support `S`. -/
theorem tendsto_datasetExpectedNextExcessLogLossTM_zero_enumMonotoneTM {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) (M : MonotoneTM) {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S)
    (hsum : (∑' x : S, solomonoffSemimeasure M x.1) = 1) :
    Filter.Tendsto (datasetExpectedNextExcessLogLossTM enumMonotoneTM η M S)
      Filter.atTop (nhds 0) := by
  refine tendsto_datasetExpectedNextExcessLogLossTM_zero_of_exists_eqOnNonempty hη ?_ hS hsum
  obtain ⟨j₀, hj₀⟩ := exists_enumMonotoneTM_codingEquiv M
  exact ⟨j₀, fun x _ ↦ congr_fun (solomonoffSemimeasure_eq_of_codingEquiv hj₀) x⟩

/-- **Cesàro convergence of Equation 9 for arbitrary (possibly out-of-domain) `M` over any
`ContainsAllUTMs U` domain** (e.g., `canonicalUTMEnum`): the running average
$\frac{1}{N} \sum_{n=0}^{N-1} E_n(M)$ converges to `0` as `N → ∞`. -/
theorem tendsto_cesaro_datasetExpectedNextExcessLogLossTM_zero_of_containsAllUTMs
    {U : ℕ → MonotoneTM} {η : ℕ → ℝ} (hU : ContainsAllUTMs U) (hη : IsMixtureWeight η)
    (M : MonotoneTM) {S : Set (List Bool)} (hS : InformationTheory.IsPrefixFree S)
    (hsum : (∑' x : S, solomonoffSemimeasure M x.1) = 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.range N, datasetExpectedNextExcessLogLossTM U η M S n) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend_pow : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 1)
  have htend_log : Filter.Tendsto (fun k : ℕ ↦ -Real.logb 2 (1 - (2 : ℝ)⁻¹ ^ (k + 1)))
      Filter.atTop (nhds 0) := by
    have hsub :
        Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - (2 : ℝ)⁻¹ ^ (k + 1)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub htend_pow
    have hlog :=
      ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).div_const (Real.log 2)).neg.tendsto.comp
        hsub
    simpa only [Real.logb, Function.comp_def, Pi.neg_apply, Real.log_one, zero_div, neg_zero]
      using hlog
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp
    (htend_pow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.mp (htend_log.eventually (gt_mem_nhds (half_pos hε)))
  set k := max k₁ k₂
  set c : ℝ := 1 - (2 : ℝ)⁻¹ ^ (k + 1)
  have hc_pos : 0 < c := by dsimp only [c]; linarith [hk₁ k (le_max_left k₁ k₂)]
  have hlogc_lt : -Real.logb 2 c < ε / 2 := hk₂ k (le_max_right k₁ k₂)
  obtain ⟨e, he⟩ := exists_enumMonotoneTM_codingEquiv M
  let V := canonicalUTMEnum (Nat.pair e k)
  obtain ⟨j₀, hj₀⟩ := hU.2 V (isUniversalByAdjunction_canonicalUTMEnum _)
  have hdom : ∀ x : List Bool, c * solomonoffSemimeasure M x ≤ solomonoffSemimeasure (U j₀) x := by
    intro x
    by_cases hx : x = []
    · subst hx; simp [c]
    · rw [hj₀ x hx, solomonoffSemimeasure_canonicalUTMEnum_of_ne_nil _ hx, Nat.unpair_pair,
        congr_fun (solomonoffSemimeasure_eq_of_codingEquiv he) x]
      have hterm₂ : 0 ≤ (2 : ℝ)⁻¹ ^ (k + 1) *
          semimeasureMixture (fun i ↦ solomonoffSemimeasure (enumMonotoneTM i)) geomWeight x :=
        mul_nonneg (by positivity)
          ((isSemimeasure_semimeasureMixture
            (fun i ↦ isSemimeasure_solomonoffSemimeasure (enumMonotoneTM i))
            isMixtureWeight_geomWeight).nonneg x)
      dsimp only [c]
      linarith
  have hnonneg := datasetExpectedNextExcessLogLossTM_nonneg_of_dom hη hc_pos hS hdom hsum
  have hB : ∃ N₀ : ℕ, 0 < N₀ ∧ |-Real.logb 2 (η j₀)| / (N₀ : ℝ) < ε / 2 := by
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Filter.Tendsto (fun n : ℕ ↦ |-Real.logb 2 (η j₀)| / (n : ℝ)) Filter.atTop
          (nhds 0)).eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨N₀ + 1, Nat.succ_pos N₀, hN₀ (N₀ + 1) (Nat.le_succ N₀)⟩
  obtain ⟨N₀, hN₀_pos, hN₀_lt⟩ := hB
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hN₀_pos.trans_le hN)
  have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range N, datasetExpectedNextExcessLogLossTM U η M S n :=
    Finset.sum_nonneg fun n _ ↦ hnonneg n
  have havg_nonneg :
      0 ≤ (∑ n ∈ Finset.range N, datasetExpectedNextExcessLogLossTM U η M S n) / (N : ℝ) :=
    div_nonneg hsum_nonneg hN_pos.le
  have hsum_le := sum_datasetExpectedNextExcessLogLossTM_le_of_dom hη hc_pos hS hdom hsum N
  have havg_lt :
      (∑ n ∈ Finset.range N, datasetExpectedNextExcessLogLossTM U η M S n) / (N : ℝ) < ε := by
    have hdiv1 : (-Real.logb 2 (η j₀)) / (N : ℝ) < ε / 2 := by
      have h1 : (-Real.logb 2 (η j₀)) / (N : ℝ) ≤ |-Real.logb 2 (η j₀)| / (N : ℝ) :=
        div_le_div_of_nonneg_right (le_abs_self _) hN_pos.le
      have h2 : |-Real.logb 2 (η j₀)| / (N : ℝ) ≤ |-Real.logb 2 (η j₀)| / (N₀ : ℝ) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (Nat.cast_pos.mpr hN₀_pos) (Nat.cast_le.mpr hN)
      linarith
    calc (∑ n ∈ Finset.range N, datasetExpectedNextExcessLogLossTM U η M S n) / (N : ℝ)
        ≤ (-Real.logb 2 (η j₀) + (N : ℝ) * (-Real.logb 2 c)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hsum_le hN_pos.le
      _ = (-Real.logb 2 (η j₀)) / (N : ℝ) + (-Real.logb 2 c) := by
          rw [add_div, mul_div_cancel_left₀ _ hN_pos.ne']
      _ < ε / 2 + ε / 2 := add_lt_add hdiv1 hlogc_lt
      _ = ε := add_halves ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg havg_nonneg]
  exact havg_lt

private lemma sum_wordsOver_bitSingletonFinset_hsiDatasetProb_le {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) (n : ℕ) :
    (∑ X ∈ wordsOver bitSingletonFinset n, hsiDatasetProb U η X) ≤ 1 := by
  have h := (summable_and_tsum_le_one_hsiDatasetProb_div (U := U) hη
    isPrefixFree_bitSingletonFinset n).2
  rw [← sum_wordsOver_eq_tsum_ofFn bitSingletonFinset n
    (fun X ↦ hsiDatasetProb U η X / hsiDatasetProb U η []), ← Finset.sum_div] at h
  have hnil_pos : 0 < hsiDatasetProb U η [] := by
    rw [hsiDatasetProb_nil]; exact (hη.pos 0).trans_le (hη.summable.le_tsum 0 fun j _ ↦ hη.nonneg j)
  have hnil_le : hsiDatasetProb U η [] ≤ 1 := by rw [hsiDatasetProb_nil]; exact hη.tsum_le_one
  exact ((div_le_one hnil_pos).mp h).trans hnil_le

private lemma tmDatasetProb_identityTM_of_mem_wordsOver {n : ℕ} {X : List (List Bool)}
    (hX : X ∈ wordsOver bitSingletonFinset n) :
    tmDatasetProb identityTM X = (2 : ℝ)⁻¹ ^ n := by
  induction n generalizing X with
  | zero =>
    rw [wordsOver_zero, Finset.mem_singleton] at hX
    subst hX; simp
  | succ n ih =>
    rw [wordsOver_succ, Finset.mem_biUnion] at hX
    rcases hX with ⟨Y, hY, hXY⟩
    rw [Finset.mem_image] at hXY
    rcases hXY with ⟨y, hy, rfl⟩
    rw [tmDatasetProb_append, tmDatasetProb_singleton, ih hY, pow_succ]
    simp only [bitSingletonFinset_def, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;>
      · rw [solomonoffSemimeasure_identityTM]; simp

private lemma sum_wordsOver_bitSingletonFinset_tmDatasetProb_identityTM (n : ℕ) :
    (∑ X ∈ wordsOver bitSingletonFinset n, tmDatasetProb identityTM X) = 1 := by
  have h := tsum_tmDatasetProb_ofFn_eq_one (M := identityTM) isPrefixFree_bitSingletonFinset
    (by
      rw [tsum_coe_finset_eq_sum, bitSingletonFinset_def, Finset.sum_pair (by decide),
        solomonoffSemimeasure_identityTM, solomonoffSemimeasure_identityTM]
      norm_num) n
  rwa [← sum_wordsOver_eq_tsum_ofFn bitSingletonFinset n (tmDatasetProb identityTM)] at h

/-- **Necessity of normalization in Equation 9**: replacing the normalized predictive distribution
`hsiPredictiveProb` (Equation 4) with the unnormalized joint likelihood `hsiCondPriorDataset`
(Equation 6) causes the expected log-ratio on `identityTM` and `bitSingletonFinset` to be at least
`n` for every dataset size `n`, diverging to `+∞` instead of converging to `0`. -/
theorem unnormalized_expectedNextExcessLogLoss_identityTM_ge {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hU : ContainsAllUTMs U) (hη : IsMixtureWeight η) (n : ℕ) :
    (n : ℝ) ≤
      ∑ X ∈ wordsOver bitSingletonFinset n, tmDatasetProb identityTM X *
        (∑ x ∈ bitSingletonFinset, solomonoffSemimeasure identityTM x *
          (-Real.logb 2 (hsiCondPriorDataset U η X x / solomonoffSemimeasure identityTM x))) := by
  obtain ⟨j₀, hj₀⟩ := hU.2 canonicalUTM isUniversalByAdjunction_canonicalUTM
  have hsurj₀ : IsSurjectiveTM (U j₀) := by
    rw [isSurjectiveTM_iff_solomonoffSemimeasure_pos]
    intro x
    by_cases hx : x = []
    · subst hx; simp
    · rw [hj₀ x hx]
      exact isSurjectiveTM_iff_solomonoffSemimeasure_pos.mp
        isUniversalByAdjunction_canonicalUTM.isOptimalTM.isSurjectiveTM x
  have htm_pos : ∀ Y : List (List Bool), 0 < tmDatasetProb (U j₀) Y := fun Y ↦ by
    rw [tmDatasetProb_def]
    exact dataset_prod_solomonoffSemimeasure_pos_of_isSurjectiveTM hsurj₀ Y
  have hsum_id : (∑ x ∈ bitSingletonFinset, solomonoffSemimeasure identityTM x) = 1 := by
    rw [bitSingletonFinset_def, Finset.sum_pair (by decide),
      solomonoffSemimeasure_identityTM, solomonoffSemimeasure_identityTM]
    norm_num
  have hsplit : ∀ X ∈ wordsOver bitSingletonFinset n,
      (∑ x ∈ bitSingletonFinset, solomonoffSemimeasure identityTM x *
        (-Real.logb 2 (hsiCondPriorDataset U η X x / solomonoffSemimeasure identityTM x))) =
      -Real.logb 2 (hsiDatasetProb U η X) +
        (∑ x ∈ bitSingletonFinset, solomonoffSemimeasure identityTM x *
          (-Real.logb 2 (hsiPredictiveProb U η X x / solomonoffSemimeasure identityTM x))) := by
    intro X _
    have hXη_pos : 0 < hsiDatasetProb U η X :=
      (mul_pos (hη.pos j₀) (htm_pos X)).trans_le (hsiDatasetProb_ge_of_mem_domain U hη X j₀)
    have hterm : ∀ x ∈ bitSingletonFinset,
        solomonoffSemimeasure identityTM x *
          (-Real.logb 2 (hsiCondPriorDataset U η X x / solomonoffSemimeasure identityTM x)) =
        solomonoffSemimeasure identityTM x * (-Real.logb 2 (hsiDatasetProb U η X)) +
          solomonoffSemimeasure identityTM x *
            (-Real.logb 2 (hsiPredictiveProb U η X x / solomonoffSemimeasure identityTM x)) := by
      intro x hx
      have hx_id : 0 < solomonoffSemimeasure identityTM x :=
        isSurjectiveTM_iff_solomonoffSemimeasure_pos.mp isSurjectiveTM_identityTM x
      have hXxη_pos : 0 < hsiDatasetProb U η (X ++ [x]) :=
        (mul_pos (hη.pos j₀) (htm_pos (X ++ [x]))).trans_le
          (hsiDatasetProb_ge_of_mem_domain U hη (X ++ [x]) j₀)
      have hpred_pos : 0 < hsiPredictiveProb U η X x := by
        rw [hsiPredictiveProb_eq_div_append]; exact div_pos hXxη_pos hXη_pos
      have hcond_eq : hsiCondPriorDataset U η X x / solomonoffSemimeasure identityTM x =
          hsiDatasetProb U η X *
            (hsiPredictiveProb U η X x / solomonoffSemimeasure identityTM x) := by
        rw [hsiPredictiveProb_def]; field_simp [hXη_pos.ne', hx_id.ne']
      rw [hcond_eq, Real.logb_mul hXη_pos.ne' (div_pos hpred_pos hx_id).ne']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_id, one_mul]
  have hgibbs_x : ∀ X ∈ wordsOver bitSingletonFinset n,
      0 ≤ ∑ x ∈ bitSingletonFinset, solomonoffSemimeasure identityTM x *
        (-Real.logb 2 (hsiPredictiveProb U η X x / solomonoffSemimeasure identityTM x)) := by
    intro X _
    have hXη_pos : 0 < hsiDatasetProb U η X :=
      (mul_pos (hη.pos j₀) (htm_pos X)).trans_le (hsiDatasetProb_ge_of_mem_domain U hη X j₀)
    have hlow : (∑ x ∈ bitSingletonFinset,
        (solomonoffSemimeasure identityTM x - hsiPredictiveProb U η X x) / Real.log 2) ≤
        ∑ x ∈ bitSingletonFinset, solomonoffSemimeasure identityTM x *
          (-Real.logb 2 (hsiPredictiveProb U η X x / solomonoffSemimeasure identityTM x)) := by
      refine Finset.sum_le_sum fun x _ ↦ gibbs_term_le
        (solomonoffSemimeasure_nonneg identityTM x) (hsiPredictiveProb_nonneg U hη.nonneg X x)
        fun _ ↦ by
          rw [hsiPredictiveProb_eq_div_append]
          exact div_pos ((mul_pos (hη.pos j₀) (htm_pos (X ++ [x]))).trans_le
            (hsiDatasetProb_ge_of_mem_domain U hη (X ++ [x]) j₀)) hXη_pos
    have hlow_nonneg : 0 ≤ ∑ x ∈ bitSingletonFinset,
        (solomonoffSemimeasure identityTM x - hsiPredictiveProb U η X x) / Real.log 2 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum_id]
      exact div_nonneg (sub_nonneg.mpr (sum_hsiPredictiveProb_le_one_of_isPrefixFree U hη X
        isPrefixFree_bitSingletonFinset)) (Real.log_pos one_lt_two).le
    exact hlow_nonneg.trans hlow
  have hgibbs_X : 0 ≤ ∑ X ∈ wordsOver bitSingletonFinset n,
      tmDatasetProb identityTM X *
        (-Real.logb 2 (hsiDatasetProb U η X / tmDatasetProb identityTM X)) := by
    have hlow : (∑ X ∈ wordsOver bitSingletonFinset n,
        (tmDatasetProb identityTM X - hsiDatasetProb U η X) / Real.log 2) ≤
        ∑ X ∈ wordsOver bitSingletonFinset n, tmDatasetProb identityTM X *
          (-Real.logb 2 (hsiDatasetProb U η X / tmDatasetProb identityTM X)) := by
      refine Finset.sum_le_sum fun X _ ↦ gibbs_term_le
        (tmDatasetProb_nonneg identityTM X) (hsiDatasetProb_nonneg U hη.nonneg X)
        fun _ ↦ (mul_pos (hη.pos j₀) (htm_pos X)).trans_le
          (hsiDatasetProb_ge_of_mem_domain U hη X j₀)
    have hlow_nonneg : 0 ≤ ∑ X ∈ wordsOver bitSingletonFinset n,
        (tmDatasetProb identityTM X - hsiDatasetProb U η X) / Real.log 2 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib,
        sum_wordsOver_bitSingletonFinset_tmDatasetProb_identityTM]
      exact div_nonneg (sub_nonneg.mpr (sum_wordsOver_bitSingletonFinset_hsiDatasetProb_le hη n))
        (Real.log_pos one_lt_two).le
    exact hlow_nonneg.trans hlow
  have hdiv_split : (∑ X ∈ wordsOver bitSingletonFinset n,
      tmDatasetProb identityTM X *
        (-Real.logb 2 (hsiDatasetProb U η X / tmDatasetProb identityTM X))) =
      (∑ X ∈ wordsOver bitSingletonFinset n,
        tmDatasetProb identityTM X * (-Real.logb 2 (hsiDatasetProb U η X))) - (n : ℝ) := by
    have hterm : ∀ X ∈ wordsOver bitSingletonFinset n,
        tmDatasetProb identityTM X *
          (-Real.logb 2 (hsiDatasetProb U η X / tmDatasetProb identityTM X)) =
        tmDatasetProb identityTM X * (-Real.logb 2 (hsiDatasetProb U η X)) -
          tmDatasetProb identityTM X * (n : ℝ) := by
      intro X hX
      have hXη_pos : 0 < hsiDatasetProb U η X :=
        (mul_pos (hη.pos j₀) (htm_pos X)).trans_le (hsiDatasetProb_ge_of_mem_domain U hη X j₀)
      have hXid_pos : 0 < tmDatasetProb identityTM X := by
        rw [tmDatasetProb_identityTM_of_mem_wordsOver hX]; positivity
      have hlog_id : Real.logb 2 (tmDatasetProb identityTM X) = -(n : ℝ) := by
        rw [tmDatasetProb_identityTM_of_mem_wordsOver hX, inv_pow, Real.logb_inv,
          ← Real.rpow_natCast, Real.logb_rpow zero_lt_two one_lt_two.ne']
      rw [Real.logb_div hXη_pos.ne' hXid_pos.ne', hlog_id]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_wordsOver_bitSingletonFinset_tmDatasetProb_identityTM, one_mul]
  have hmain_ge : (n : ℝ) ≤ ∑ X ∈ wordsOver bitSingletonFinset n,
      tmDatasetProb identityTM X * (-Real.logb 2 (hsiDatasetProb U η X)) := by linarith
  calc (n : ℝ) ≤ ∑ X ∈ wordsOver bitSingletonFinset n,
        tmDatasetProb identityTM X * (-Real.logb 2 (hsiDatasetProb U η X)) := hmain_ge
    _ ≤ ∑ X ∈ wordsOver bitSingletonFinset n, tmDatasetProb identityTM X *
          (-Real.logb 2 (hsiDatasetProb U η X) +
            ∑ x ∈ bitSingletonFinset, solomonoffSemimeasure identityTM x *
              (-Real.logb 2 (hsiPredictiveProb U η X x / solomonoffSemimeasure identityTM x))) := by
        refine Finset.sum_le_sum fun X hX ↦ mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (hgibbs_x X hX)) (tmDatasetProb_nonneg identityTM X)
    _ = ∑ X ∈ wordsOver bitSingletonFinset n, tmDatasetProb identityTM X *
          (∑ x ∈ bitSingletonFinset, solomonoffSemimeasure identityTM x *
            (-Real.logb 2 (hsiCondPriorDataset U η X x / solomonoffSemimeasure identityTM x))) := by
        refine Finset.sum_congr rfl fun X hX ↦ by rw [hsplit X hX]

end Papers.arxiv_2608_01005

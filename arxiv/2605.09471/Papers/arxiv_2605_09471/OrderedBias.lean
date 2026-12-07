module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09471.Setup

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Adaptation Under Ordered Biases and the Intersection Estimator

Formalizes Section 4.1 of `JMLR-sections/adaptable-config.tex` and `JMLR-supp/supp-sec-4.tex`:

1. **Ordered bias configurations**: `orderedBiasClass`, monotonicity of `padBias`, reduction of
   `oracleRate` to prefix sets `Finset.Iic r`, and specialization to `m = 1`.
2. **Prefix estimators and calibrated confidence balls**: `prefixEstimator`, `rawConfidenceRadius`,
   `intersectionCalibConst`, `intersectionRadius`.
3. **Measurable intersection index and estimator**: `intersectionBall`, `intersectionIndex`,
   `measurable_intersectionIndex` (via compactness in `EuclideanSpace ℝ (Fin d)`),
   `intersectionEstimator`, `measurable_intersectionEstimator`.
4. **Oracle index lemma**: `oracleIndexMax`, `oracleIndexMax_spec`.
5. **Oracle high-probability and adaptation-cost bounds**: `intersectionEstimator_highProb_le`,
   `intersectionEstimator_transferSqRisk_le`, `intersectionEstimator_adaptationCost_le`,
   `intersectionEstimator_adaptationCost_le_of_two_le`,
   `intersectionEstimator_adaptationCost_fin_one_le`, `intrinsicCost_fin_one_le`.

See `Papers.arxiv_2605_09471.OrderedBiasKNN` for adaptive $k$-NN regression, the uncalibrated
$C_0 = 1$ counterexample, and the multivariate Gaussian non-vacuity witness.

## Main declarations

- `orderedBiasClass`, `mem_orderedBiasClass_iff`, `orderedBiasClass_fin_one_eq`,
  `oracleRate_eq_inf'_Iic_of_mem_orderedBiasClass`
- `prefixEstimator`, `measurable_prefixEstimator`, `rawConfidenceRadius`,
  `intersectionCalibConst`, `intersectionRadius`
- `intersectionBall`, `intersectionIndex`, `measurable_intersectionIndex`,
  `intersectionEstimator`, `measurable_intersectionEstimator`
- `oracleIndexMax`, `oracleIndexMax_spec`
- `intersectionEstimator_highProb_le`, `intersectionEstimator_transferSqRisk_le`,
  `intersectionEstimator_adaptationCost_le`, `intersectionEstimator_adaptationCost_le_of_two_le`,
  `intersectionEstimator_adaptationCost_fin_one_le`, `intrinsicCost_fin_one_le`

## Source correspondence

- `JMLR-sections/adaptable-config.tex`:
  - Assumption 14: `orderedBiasClass`, `orderedBiasClass_def`, `mem_orderedBiasClass_iff`.
  - Eq. (4.1)–(4.3): `prefixEstimator`, `measurable_prefixEstimator`, `rawConfidenceRadius`,
    `intersectionCalibConst`, `intersectionRadius`, `intersectionBall`, `intersectionIndex`,
    `measurable_intersectionIndex`, `intersectionEstimator`, `measurable_intersectionEstimator`.
  - Theorem 15 & Remark 16: `intersectionEstimator_highProb_le`,
    `intersectionEstimator_transferSqRisk_le`, `intersectionEstimator_adaptationCost_le`,
    `intersectionEstimator_adaptationCost_le_of_two_le`, `orderedBiasClass_fin_one_eq`,
    `intersectionEstimator_adaptationCost_fin_one_le`, `intrinsicCost_fin_one_le`.
- `JMLR-supp/supp-sec-4.tex`:
  - Lemma 33 & Appendix C.2: `oracleIndexMax`, `oracleIndexMax_spec`,
    `intersectionEstimator_highProb_le`.

## Formalization notes

1. In `adaptable-config.tex` (Eq. (4.2), lines 84–97), $\rho_r$ has unit prefactor $C_0 = 1$
   independent of $C_\tau$, whereas `supp-sec-4.tex:78` invokes "$C_0$ large enough in Eq. (4.2)".
   `OrderedBiasKNN.rawConfidenceRadius_uncalibrated_counterexample` exhibits `P ∈ transferClass`
   at `d = 1`, `m = 1`, `n = ![1, 1]`, `τ = 1`, `Cτ = 10 ^ 6`, `δ = 1 / 2` where coverage failure
   probability at `r = 0` with `2 * rawConfidenceRadius` is `1 > 1 / 2`. `intersectionRadius`
   restores validity using `intersectionCalibConst Cτ = 24 * √(1 + 2 * Cτ)`.
2. In `supp-sec-4.tex:68-74` (Theorem 15 proof, Step 1), the triangle inequality omits the middle
   bias term $\|\theta_0^\star - \mathbb{E}[\widehat{\theta}^{(r)}]\|_2 \le h_r \le h_{r^\star}$,
   writing $h_{r^\star} + \rho_r$ for $2 h_{r^\star} + \rho_r$; with
   `intersectionCalibConst Cτ ≥ 24`, $2 h_{r^\star} \le 2 \sigma_r \le \rho_r$ still gives
   $2\rho_r$. In Step 2 (`supp-sec-4.tex:102-105`), choosing $\theta \in
   \bigcap_{r \le \hat t} \mathcal{B}_r \subseteq \mathcal{B}_{\hat t} \cap \mathcal{B}_{r^\star}$
   gives $\|\widehat{\theta}^{(\hat t)} - \widehat{\theta}^{(r^\star)}\|_2 \le 4\rho_{r^\star}$.
3. In `adaptable-config.tex:124-127` (Theorem 15), setting $\delta = d\tau^2 / N_{\mathrm{total}}$
   (valid in $(0, 1)$ for $m \ge 1$ under $d\tau^2 / n_0 \le 1$ from `setup_v3.tex:69`) yields
   $\log(m N_{\mathrm{total}} / (d\tau^2))$. `intersectionEstimator_adaptationCost_le` uses exact
   $\delta = d\tau^2 / N_{\mathrm{total}}$ (via $\mathcal{B}_0 \cap \mathcal{B}_{\hat t} \neq
   \varnothing$ and sub-Gaussian tail integration) with $\log((m + 1) N_{\mathrm{total}} /
   (d\tau^2))$ so the log stays $\ge \log 2$ when $m = 1, d\tau^2 = n_0, n_1 \ll n_0$, and
   `intersectionEstimator_adaptationCost_le_of_two_le` recovers $\log(m N_{\mathrm{total}} /
   (d\tau^2))$ for $m \ge 2$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2605_09471

/-! ### 1. Ordered Bias Configurations -/

section OrderedBiasClass

/-- Ordered bias configuration set $\mathcal{H}_{\mathrm{ordered}} :=
\{\mathbf{h} \in [0, 1]^m : h_0 \le \dots \le h_{m-1}\}$. -/
@[expose] def orderedBiasClass (m : ℕ) : Set (Fin m → ℝ) :=
  {h | (∀ k, 0 ≤ h k ∧ h k ≤ 1) ∧ Monotone h}

lemma orderedBiasClass_def (m : ℕ) :
    orderedBiasClass m = {h | (∀ k, 0 ≤ h k ∧ h k ≤ 1) ∧ Monotone h} := rfl

@[simp, grind =]
theorem mem_orderedBiasClass_iff (m : ℕ) (h : Fin m → ℝ) :
    h ∈ orderedBiasClass m ↔ (∀ k, 0 ≤ h k ∧ h k ≤ 1) ∧ Monotone h := Iff.rfl

/-- Extending `h ∈ orderedBiasClass m` by `0` at index `0` preserves monotonicity (`padBias h`). -/
theorem monotone_padBias_of_mem_orderedBiasClass {m : ℕ} {h : Fin m → ℝ}
    (hh : h ∈ orderedBiasClass m) : Monotone (padBias h) := by
  intro i j hij
  cases i using Fin.cases with
  | zero => cases j using Fin.cases with
    | zero => rfl
    | succ k => rw [padBias_zero, padBias_succ]; exact (hh.1 k).1
  | succ a => cases j using Fin.cases with
    | zero => exact absurd hij (Fin.succ_pos a).not_ge
    | succ b => rw [padBias_succ, padBias_succ]; exact hh.2 (Fin.succ_le_succ_iff.mp hij)

/-- When $m = 1$, every bias vector in $[0, 1]^1$ is ordered. -/
theorem orderedBiasClass_fin_one_eq :
    orderedBiasClass 1 = {h : Fin 1 → ℝ | ∀ k, 0 ≤ h k ∧ h k ≤ 1} := by
  ext h; simp only [mem_orderedBiasClass_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro _; exact Subsingleton.monotone h

/-- Single-source inclusion `{h : Fin 1 → ℝ | ∀ k, 0 ≤ h k ∧ h k ≤ 1} ⊆ orderedBiasClass 1`. -/
theorem subset_orderedBiasClass_fin_one :
    {h : Fin 1 → ℝ | ∀ k, 0 ≤ h k ∧ h k ≤ 1} ⊆ orderedBiasClass 1 := by
  rw [← orderedBiasClass_fin_one_eq]

/-- Evaluation of `oracleRateTerm` on a prefix set `Finset.Iic r` for `h ∈ orderedBiasClass m`. -/
theorem oracleRateTerm_Iic_eq {d m : ℕ} {h : Fin m → ℝ} (hh : h ∈ orderedBiasClass m)
    (n : Fin (m + 1) → ℕ) (τ : ℝ) (r : Fin (m + 1)) :
    oracleRateTerm d m h n τ (Finset.Iic r) =
      (d : ℝ) * τ ^ 2 / (∑ j ∈ Finset.Iic r, (n j : ℝ)) + (padBias h r) ^ 2 := by
  rw [oracleRateTerm_def]
  have hsup : (insert (0 : Fin (m + 1)) (Finset.Iic r)).sup'
      (Finset.insert_nonempty 0 (Finset.Iic r)) (padBias h) = padBias h r := by
    refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_)
      (Finset.le_sup' (padBias h) (Finset.mem_insert_of_mem (Finset.mem_Iic.mpr le_rfl)))
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact monotone_padBias_of_mem_orderedBiasClass hh (Fin.zero_le r)
    · exact monotone_padBias_of_mem_orderedBiasClass hh (Finset.mem_Iic.mp hk')
  rw [hsup]

/-- Under `h ∈ orderedBiasClass m` and `1 ≤ n 0`, `oracleRate` reduces to minimizing
`oracleRateTerm` over the `m + 1` prefix sets `Finset.Iic r`. -/
theorem oracleRate_eq_inf'_Iic_of_mem_orderedBiasClass {d m : ℕ} {h : Fin m → ℝ}
    (hh : h ∈ orderedBiasClass m) {n : Fin (m + 1) → ℕ} (hn0 : 1 ≤ n 0) (τ : ℝ) :
    oracleRate d m h n τ =
      (Finset.univ : Finset (Fin (m + 1))).inf' Finset.univ_nonempty
        (fun r ↦ oracleRateTerm d m h n τ (Finset.Iic r)) := by
  apply le_antisymm
  · exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun r _ ↦ oracleRate_le d m h n τ
      ((mem_sourceSubsets_iff m (Finset.Iic r)).mpr (Finset.mem_Iic.mpr (Fin.zero_le r)))
  · refine le_oracleRate d m h n τ fun S hS ↦ ?_
    have h0S : (0 : Fin (m + 1)) ∈ S := (mem_sourceSubsets_iff m S).mp hS
    let r : Fin (m + 1) := S.max' ⟨0, h0S⟩
    have hsum_le : ∑ k ∈ S, (n k : ℝ) ≤ ∑ k ∈ Finset.Iic r, (n k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_Iic.mpr (Finset.le_max' S k hk))
        fun _ _ _ ↦ Nat.cast_nonneg _
    have hS_pos : 0 < ∑ k ∈ S, (n k : ℝ) := lt_of_lt_of_le (by exact_mod_cast hn0)
      (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) h0S)
    have hpad_r_le : padBias h r ≤ (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h) :=
      Finset.le_sup' (padBias h) (Finset.mem_insert_of_mem (Finset.max'_mem S ⟨0, h0S⟩))
    refine (Finset.inf'_le (f := fun j ↦ oracleRateTerm d m h n τ (Finset.Iic j))
      (Finset.mem_univ r)).trans ?_
    rw [oracleRateTerm_Iic_eq hh, oracleRateTerm_def]
    exact add_le_add (div_le_div_of_nonneg_left (by positivity) hS_pos hsum_le)
      (pow_le_pow_left₀ (padBias_nonneg (fun k ↦ (hh.1 k).1) r) hpad_r_le 2)

end OrderedBiasClass

/-! ### 2. Prefix Estimators and Calibrated Confidence Radii -/

section PrefixAndRadius

/-- Sample-size-weighted prefix estimator
$\widehat{\theta}^{(r)} := (\sum_{j=0}^r n_j)^{-1} \sum_{k=0}^r n_k \widetilde{\theta}_k$. -/
@[expose] def prefixEstimator {d m : ℕ} (n : Fin (m + 1) → ℕ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (r : Fin (m + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  (∑ j ∈ Finset.Iic r, (n j : ℝ))⁻¹ • ∑ k ∈ Finset.Iic r, (n k : ℝ) • ω k

lemma prefixEstimator_def {d m : ℕ} (n : Fin (m + 1) → ℕ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (r : Fin (m + 1)) :
    prefixEstimator n ω r =
      (∑ j ∈ Finset.Iic r, (n j : ℝ))⁻¹ • ∑ k ∈ Finset.Iic r, (n k : ℝ) • ω k := rfl

@[simp, grind =]
theorem prefixEstimator_apply {d m : ℕ} (n : Fin (m + 1) → ℕ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (r : Fin (m + 1)) :
    prefixEstimator n ω r =
      (∑ j ∈ Finset.Iic r, (n j : ℝ))⁻¹ • ∑ k ∈ Finset.Iic r, (n k : ℝ) • ω k := rfl

/-- Continuity of `prefixEstimator n · r` on `Fin (m + 1) → EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_prefixEstimator {d m : ℕ} (n : Fin (m + 1) → ℕ) (r : Fin (m + 1)) :
    Continuous (fun ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦ prefixEstimator n ω r) := by
  simp only [prefixEstimator_def]; fun_prop

/-- Measurability of `prefixEstimator n · r`. -/
@[fun_prop]
theorem measurable_prefixEstimator {d m : ℕ} (n : Fin (m + 1) → ℕ) (r : Fin (m + 1)) :
    Measurable (fun ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦ prefixEstimator n ω r) :=
  (continuous_prefixEstimator n r).measurable

/-- At `r = 0`, `prefixEstimator n ω 0 = ω 0` whenever `1 ≤ n 0`. -/
theorem prefixEstimator_zero {d m : ℕ} {n : Fin (m + 1) → ℕ} (hn0 : 1 ≤ n 0)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : prefixEstimator n ω 0 = ω 0 := by
  have hn0_ne : (n 0 : ℝ) ≠ 0 := by positivity
  have hIic : Finset.Iic (0 : Fin (m + 1)) = {0} := by ext k; simp
  rw [prefixEstimator_def, hIic, Finset.sum_singleton, Finset.sum_singleton, smul_smul,
    inv_mul_cancel₀ hn0_ne, one_smul]

/-- Raw (uncalibrated) confidence radius $\rho_r := \frac{\tau}{\sqrt{\sum_{j=0}^r n_j}}
(\sqrt{d} + \sqrt{\log((m + 1) / \delta)})$ from Eq. (4.2). -/
@[expose] def rawConfidenceRadius (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ δ : ℝ) (r : Fin (m + 1)) : ℝ :=
  (τ / Real.sqrt (∑ j ∈ Finset.Iic r, (n j : ℝ))) *
    (Real.sqrt d + Real.sqrt (Real.log ((m + 1 : ℝ) / δ)))

lemma rawConfidenceRadius_def (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ δ : ℝ) (r : Fin (m + 1)) :
    rawConfidenceRadius d m n τ δ r =
      (τ / Real.sqrt (∑ j ∈ Finset.Iic r, (n j : ℝ))) *
        (Real.sqrt d + Real.sqrt (Real.log ((m + 1 : ℝ) / δ))) := rfl

@[simp, grind =]
theorem rawConfidenceRadius_apply (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ δ : ℝ) (r : Fin (m + 1)) :
    rawConfidenceRadius d m n τ δ r =
      (τ / Real.sqrt (∑ j ∈ Finset.Iic r, (n j : ℝ))) *
        (Real.sqrt d + Real.sqrt (Real.log ((m + 1 : ℝ) / δ))) := rfl

/-- Explicit calibration constant $C_0(C_\tau) := 24 \sqrt{1 + 2 C_\tau}$ ensuring uniform
high-probability coverage across all $m + 1$ prefix confidence balls. -/
@[expose] def intersectionCalibConst (Cτ : ℝ) : ℝ := 24 * Real.sqrt (1 + 2 * Cτ)

lemma intersectionCalibConst_def (Cτ : ℝ) :
    intersectionCalibConst Cτ = 24 * Real.sqrt (1 + 2 * Cτ) := rfl

/-- Positivity of `intersectionCalibConst Cτ` for `0 < Cτ`. -/
theorem intersectionCalibConst_pos {Cτ : ℝ} (hCτ : 0 < Cτ) : 0 < intersectionCalibConst Cτ := by
  rw [intersectionCalibConst_def]; positivity

/-- `24 ≤ intersectionCalibConst Cτ` whenever `0 ≤ Cτ`. -/
theorem twentyFour_le_intersectionCalibConst {Cτ : ℝ} (hCτ : 0 ≤ Cτ) :
    24 ≤ intersectionCalibConst Cτ := by
  rw [intersectionCalibConst_def]; linarith [Real.one_le_sqrt.mpr (by linarith : 1 ≤ 1 + 2 * Cτ)]

/-- Calibrated prefix confidence radius $C_0(C_\tau) \rho_r$ (Eq. (4.2) with
`supp-sec-4.tex:78`). -/
@[expose]
def intersectionRadius (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ Cτ δ : ℝ) (r : Fin (m + 1)) : ℝ :=
  intersectionCalibConst Cτ * rawConfidenceRadius d m n τ δ r

lemma intersectionRadius_def (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ Cτ δ : ℝ) (r : Fin (m + 1)) :
    intersectionRadius d m n τ Cτ δ r =
      intersectionCalibConst Cτ * rawConfidenceRadius d m n τ δ r := rfl

@[simp, grind =]
theorem intersectionRadius_apply (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ Cτ δ : ℝ) (r : Fin (m + 1)) :
    intersectionRadius d m n τ Cτ δ r =
      intersectionCalibConst Cτ * rawConfidenceRadius d m n τ δ r := rfl

/-- `intersectionRadius` is nonnegative whenever `0 ≤ τ`. -/
theorem intersectionRadius_nonneg (d m : ℕ) (n : Fin (m + 1) → ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (Cτ δ : ℝ) (r : Fin (m + 1)) : 0 ≤ intersectionRadius d m n τ Cτ δ r := by
  rw [intersectionRadius_def, intersectionCalibConst_def, rawConfidenceRadius_def]; positivity

/-- `intersectionRadius` is strictly positive when `1 ≤ d`, `∀ k, 1 ≤ n k`, `0 < τ`, and
`0 < Cτ`. -/
theorem intersectionRadius_pos {d m : ℕ} (hd : 1 ≤ d) {n : Fin (m + 1) → ℕ}
    (hn : ∀ k, 1 ≤ n k) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 0 < Cτ) (δ : ℝ) (r : Fin (m + 1)) :
    0 < intersectionRadius d m n τ Cτ δ r := by
  have hNr : 0 < ∑ j ∈ Finset.Iic r, (n j : ℝ) := lt_of_lt_of_le (by exact_mod_cast hn 0)
    (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_Iic.mpr (Fin.zero_le r)))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [intersectionRadius_def, rawConfidenceRadius_def]
  exact mul_pos (intersectionCalibConst_pos hCτ) (mul_pos (div_pos hτ (Real.sqrt_pos.mpr hNr))
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hd_pos)
      (Real.sqrt_nonneg (Real.log ((m + 1 : ℝ) / δ)))))

/-- `intersectionRadius` is antitone in `r` whenever `1 ≤ n 0` and `0 ≤ τ`. -/
theorem intersectionRadius_antitone (d m : ℕ) {n : Fin (m + 1) → ℕ} (hn0 : 1 ≤ n 0)
    {τ : ℝ} (hτ : 0 ≤ τ) (Cτ δ : ℝ) : Antitone (intersectionRadius d m n τ Cτ δ) := by
  intro r₁ r₂ hr
  have hN1 : 0 < ∑ j ∈ Finset.Iic r₁, (n j : ℝ) := lt_of_lt_of_le (by exact_mod_cast hn0)
    (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_Iic.mpr (Fin.zero_le r₁)))
  have hN_le : ∑ j ∈ Finset.Iic r₁, (n j : ℝ) ≤ ∑ j ∈ Finset.Iic r₂, (n j : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hr)
      fun _ _ _ ↦ Nat.cast_nonneg _
  rw [intersectionRadius_def, intersectionRadius_def, rawConfidenceRadius_def,
    rawConfidenceRadius_def]
  have hC0 : 0 ≤ intersectionCalibConst Cτ := by rw [intersectionCalibConst_def]; positivity
  have hlog : 0 ≤ Real.sqrt (d : ℝ) + Real.sqrt (Real.log ((m + 1 : ℝ) / δ)) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hτ (Real.sqrt_pos.mpr hN1) (Real.sqrt_le_sqrt hN_le))
    hlog) hC0

end PrefixAndRadius

/-! ### 3. Measurable Intersection Index and Estimator -/

section IntersectionEstimator

/-- Prefix confidence ball $\mathcal{B}_r := \{\theta \in \mathbb{R}^d :
\|\theta - \widehat{\theta}^{(r)}\|_2 \le 2 \rho_r\}$. -/
@[expose] def intersectionBall {d m : ℕ} (n : Fin (m + 1) → ℕ) (τ Cτ δ : ℝ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (r : Fin (m + 1)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall (prefixEstimator n ω r) (2 * intersectionRadius d m n τ Cτ δ r)

lemma intersectionBall_def {d m : ℕ} (n : Fin (m + 1) → ℕ) (τ Cτ δ : ℝ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (r : Fin (m + 1)) :
    intersectionBall n τ Cτ δ ω r =
      Metric.closedBall (prefixEstimator n ω r) (2 * intersectionRadius d m n τ Cτ δ r) := rfl

@[simp, grind =]
theorem mem_intersectionBall_iff {d m : ℕ} (n : Fin (m + 1) → ℕ) (τ Cτ δ : ℝ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (r : Fin (m + 1))
    (θ : EuclideanSpace ℝ (Fin d)) :
    θ ∈ intersectionBall n τ Cτ δ ω r ↔
      ‖θ - prefixEstimator n ω r‖ ≤ 2 * intersectionRadius d m n τ Cτ δ r :=
  Metric.mem_closedBall.trans (by rw [dist_eq_norm])

/-- Largest prefix index $\hat t := \max \{t : \bigcap_{r=0}^t \mathcal{B}_r \neq
\varnothing\}$, inserting `0` as a totalizing fallback when `τ < 0`. -/
@[expose] def intersectionIndex (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ Cτ δ : ℝ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : Fin (m + 1) :=
  (insert 0 (@Finset.filter (Fin (m + 1))
    (fun t ↦ (⋂ r ∈ Finset.Iic t, intersectionBall n τ Cτ δ ω r).Nonempty)
    (fun _ ↦ Classical.propDecidable _) Finset.univ)).max'
    (Finset.insert_nonempty 0 _)

lemma intersectionIndex_def (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ Cτ δ : ℝ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    intersectionIndex d m n τ Cτ δ ω =
      (insert 0 (@Finset.filter (Fin (m + 1))
        (fun t ↦ (⋂ r ∈ Finset.Iic t, intersectionBall n τ Cτ δ ω r).Nonempty)
        (fun _ ↦ Classical.propDecidable _) Finset.univ)).max'
        (Finset.insert_nonempty 0 _) := rfl

/-- Any prefix index `t` whose cumulative ball intersection is nonempty satisfies
`t ≤ intersectionIndex d m n τ Cτ δ ω`. -/
theorem le_intersectionIndex_of_nonempty {d m : ℕ} {n : Fin (m + 1) → ℕ} {τ Cτ δ : ℝ}
    {ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} {t : Fin (m + 1)}
    (ht : (⋂ r ∈ Finset.Iic t, intersectionBall n τ Cτ δ ω r).Nonempty) :
    t ≤ intersectionIndex d m n τ Cτ δ ω := by
  rw [intersectionIndex_def]
  exact Finset.le_max' _ t (Finset.mem_insert_of_mem
    (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) Finset.univ t
      |>.mpr ⟨Finset.mem_univ _, ht⟩))

/-- Whenever `0 ≤ τ`, the cumulative intersection of confidence balls up to
`intersectionIndex d m n τ Cτ δ ω` is nonempty. -/
theorem nonempty_iInter_intersectionBall_le_intersectionIndex {d m : ℕ} (n : Fin (m + 1) → ℕ)
    {τ : ℝ} (hτ : 0 ≤ τ) (Cτ δ : ℝ) (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    (⋂ r ∈ Finset.Iic (intersectionIndex d m n τ Cτ δ ω),
      intersectionBall n τ Cτ δ ω r).Nonempty := by
  have hmem := Finset.max'_mem
    (insert 0 (@Finset.filter (Fin (m + 1))
      (fun t ↦ (⋂ r ∈ Finset.Iic t, intersectionBall n τ Cτ δ ω r).Nonempty)
      (fun _ ↦ Classical.propDecidable _) Finset.univ))
    (Finset.insert_nonempty 0 _)
  rw [← intersectionIndex_def] at hmem
  rcases Finset.mem_insert.mp hmem with h0 | hfilt
  · rw [h0]
    refine ⟨prefixEstimator n ω 0, Set.mem_iInter₂.mpr fun r hr ↦ ?_⟩
    obtain rfl : r = 0 := Fin.le_zero_iff.mp (Finset.mem_Iic.mp hr)
    rw [mem_intersectionBall_iff, sub_self, norm_zero]
    exact mul_nonneg zero_le_two (intersectionRadius_nonneg d m n hτ Cτ δ 0)
  · exact (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _ |>.mp hfilt).2

/-- Closedness of the nonemptiness condition for finitely many closed balls around
`prefixEstimator n ω r`, using compactness of closed balls in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_nonempty_iInter_closedBall_prefixEstimator (d m : ℕ) (n : Fin (m + 1) → ℕ)
    (R : Fin (m + 1) → ℝ) (t : Fin (m + 1)) :
    IsClosed {ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
      (⋂ r ∈ Finset.Iic t, Metric.closedBall (prefixEstimator n ω r) (R r)).Nonempty} := by
  by_cases hR0 : R 0 < 0
  · have hempty : {ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
        (⋂ r ∈ Finset.Iic t, Metric.closedBall (prefixEstimator n ω r) (R r)).Nonempty} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨θ, hθ⟩
      have h0 := Metric.mem_closedBall.mp
        ((Set.mem_iInter₂.mp hθ) 0 (Finset.mem_Iic.mpr (Fin.zero_le t)))
      linarith [dist_nonneg (x := θ) (y := prefixEstimator n ω 0)]
    rw [hempty]; exact isClosed_empty
  · push Not at hR0
    let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R 0)
    have hKc : IsCompact K := isCompact_closedBall 0 (R 0)
    have _ : CompactSpace K := isCompact_iff_compactSpace.mp hKc
    let A : Set ((Fin (m + 1) → EuclideanSpace ℝ (Fin d)) × K) :=
      ⋂ r ∈ Finset.Iic t, {p | dist (prefixEstimator n p.1 0 + p.2.1)
        (prefixEstimator n p.1 r) ≤ R r}
    have hA_closed : IsClosed A := isClosed_biInter fun r _ ↦ isClosed_le
      (((continuous_prefixEstimator n 0).comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd) |>.dist
        ((continuous_prefixEstimator n r).comp continuous_fst)) continuous_const
    have heq : {ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
        (⋂ r ∈ Finset.Iic t, Metric.closedBall (prefixEstimator n ω r) (R r)).Nonempty} =
        Prod.fst '' A := by
      ext ω; constructor
      · rintro ⟨θ, hθ⟩
        have hθ' := fun r hr ↦ Metric.mem_closedBall.mp (Set.mem_iInter₂.mp hθ r hr)
        have h0 : θ - prefixEstimator n ω 0 ∈ K := by
          simpa [K, Metric.mem_closedBall, dist_eq_norm] using
            hθ' 0 (Finset.mem_Iic.mpr (Fin.zero_le t))
        refine ⟨(ω, ⟨θ - prefixEstimator n ω 0, h0⟩), Set.mem_iInter₂.mpr fun r hr ↦ ?_, rfl⟩
        simpa [add_sub_cancel] using hθ' r hr
      · rintro ⟨⟨ω', u⟩, hu, rfl⟩
        exact ⟨prefixEstimator n ω' 0 + u.1,
          Set.mem_iInter₂.mpr fun r hr ↦ Metric.mem_closedBall.mpr (Set.mem_iInter₂.mp hu r hr)⟩
    rw [heq]; exact isClosedMap_fst_of_compactSpace _ hA_closed

/-- Measurability of `intersectionIndex d m n τ Cτ δ`. -/
@[fun_prop]
theorem measurable_intersectionIndex (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ Cτ δ : ℝ) :
    Measurable (intersectionIndex d m n τ Cτ δ) := by
  classical
  refine measurable_to_countable' fun t ↦ ?_
  let A : Fin (m + 1) → Set (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) := fun r ↦
    {ω | (⋂ j ∈ Finset.Iic r, intersectionBall n τ Cτ δ ω j).Nonempty}
  have hA_meas : ∀ r, MeasurableSet (A r) := fun r ↦ by
    simpa only [A, intersectionBall_def] using
      (isClosed_nonempty_iInter_closedBall_prefixEstimator d m n
        (fun j ↦ 2 * intersectionRadius d m n τ Cτ δ j) r).measurableSet
  let B : Fin (m + 1) → Set (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) := fun r ↦
    if r = 0 then Set.univ else A r
  have hB_meas : ∀ r, MeasurableSet (B r) := fun r ↦ by
    by_cases hr : r = 0 <;> simp [B, hr, hA_meas r]
  have hpre : intersectionIndex d m n τ Cτ δ ⁻¹' {t} =
      B t ∩ ⋂ s ∈ (Finset.univ.filter (t < ·)), (B s)ᶜ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff]
    let S := insert 0 (@Finset.filter (Fin (m + 1))
      (fun r ↦ (⋂ j ∈ Finset.Iic r, intersectionBall n τ Cτ δ ω j).Nonempty)
      (fun _ ↦ Classical.propDecidable _) Finset.univ)
    have hmem_iff : ∀ r, ω ∈ B r ↔ r ∈ S := fun r ↦ by
      by_cases hr : r = 0
      · subst hr; simp [B, S]
      · simp [B, A, S, hr]
    rw [hmem_iff t]; simp_rw [hmem_iff]
    constructor
    · intro h; rw [← h]
      exact ⟨Finset.max'_mem S _, fun s hs hmem ↦ (Finset.le_max' S s hmem).not_gt hs⟩
    · rintro ⟨htS, hmax⟩
      refine le_antisymm ?_ (Finset.le_max' S t htS)
      by_contra hlt; push Not at hlt; exact hmax _ hlt (Finset.max'_mem S _)
  rw [hpre]; exact (hB_meas t).inter (Finset.measurableSet_biInter _ fun s _ ↦ (hB_meas s).compl)

/-- Intersection-based adaptive estimator
$\widehat{\theta}_0 := \widehat{\theta}^{(\hat t)}$. -/
@[expose] def intersectionEstimator (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ Cτ δ : ℝ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  prefixEstimator n ω (intersectionIndex d m n τ Cτ δ ω)

lemma intersectionEstimator_def (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ Cτ δ : ℝ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    intersectionEstimator d m n τ Cτ δ ω =
      prefixEstimator n ω (intersectionIndex d m n τ Cτ δ ω) := rfl

@[simp, grind =]
theorem intersectionEstimator_apply (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ Cτ δ : ℝ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    intersectionEstimator d m n τ Cτ δ ω =
      prefixEstimator n ω (intersectionIndex d m n τ Cτ δ ω) := rfl

/-- Measurability of `intersectionEstimator d m n τ Cτ δ`. -/
@[fun_prop]
theorem measurable_intersectionEstimator (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ Cτ δ : ℝ) :
    Measurable (intersectionEstimator d m n τ Cτ δ) := by
  have heq : intersectionEstimator d m n τ Cτ δ =
      fun ω ↦ ∑ t : Fin (m + 1),
        if intersectionIndex d m n τ Cτ δ ω = t then prefixEstimator n ω t else 0 := by
    ext ω; rw [intersectionEstimator_def, Finset.sum_eq_single (intersectionIndex d m n τ Cτ δ ω)]
    · simp
    · intro t _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [heq]
  exact Finset.measurable_sum _ fun t _ ↦ Measurable.ite
    ((measurable_intersectionIndex d m n τ Cτ δ) (MeasurableSet.singleton t))
    (measurable_prefixEstimator n t) measurable_const

end IntersectionEstimator

/-! ### 4. Oracle Index Lemma -/

section OracleIndex

/-- Largest feasible index $r^\star := \max \{0 \le r \le m : \sigma_{r-1} \ge h_r\}$ with the
convention $\sigma_{-1} = +\infty$. -/
@[expose] def oracleIndexMax {m : ℕ} (h σ : Fin (m + 1) → ℝ) : Fin (m + 1) :=
  (Finset.univ.filter fun r : Fin (m + 1) ↦
    r = 0 ∨ h r ≤ σ ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩

lemma oracleIndexMax_def {m : ℕ} (h σ : Fin (m + 1) → ℝ) :
    oracleIndexMax h σ =
      (Finset.univ.filter fun r : Fin (m + 1) ↦
        r = 0 ∨ h r ≤ σ ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩ := rfl

/-- **Oracle index optimality**: for any monotone nonnegative
sequence `0 ≤ h 0 ≤ ... ≤ h m` and antitone nonnegative sequence `σ 0 ≥ ... ≥ σ m ≥ 0`,
`rStar := oracleIndexMax h σ` minimizes `r ↦ max (h r ^ 2) (σ r ^ 2)` over `Fin (m + 1)` and
satisfies `h rStar ≤ σ r` for every `r < rStar`. -/
theorem oracleIndexMax_spec {m : ℕ} {h σ : Fin (m + 1) → ℝ}
    (hh0 : 0 ≤ h 0) (hh_mono : Monotone h)
    (hσ_anti : Antitone σ) (hσ_nn : ∀ k, 0 ≤ σ k) :
    (max (h (oracleIndexMax h σ) ^ 2) (σ (oracleIndexMax h σ) ^ 2) =
      (Finset.univ : Finset (Fin (m + 1))).inf' Finset.univ_nonempty
        (fun r ↦ max (h r ^ 2) (σ r ^ 2))) ∧
    (∀ r : Fin (m + 1), r < oracleIndexMax h σ → h (oracleIndexMax h σ) ≤ σ r) := by
  let S := Finset.univ.filter fun r : Fin (m + 1) ↦
    r = 0 ∨ h r ≤ σ ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩
  set rStar : Fin (m + 1) := oracleIndexMax h σ
  let R : Fin (m + 1) → ℝ := fun r ↦ max (h r ^ 2) (σ r ^ 2)
  have hS_mem : rStar ∈ S := Finset.max'_mem S _
  have hr_ge : ∀ r : Fin (m + 1), 0 ≤ h r := fun r ↦ hh0.trans (hh_mono (Fin.zero_le r))
  have hcase1 : ∀ r : Fin (m + 1), rStar < r →
      R ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩ ≤ R r := fun r hr ↦ by
    have hr0 : r ≠ 0 := (lt_of_le_of_lt (Fin.zero_le rStar) hr).ne'
    have hnot : r ∉ S := fun hmem ↦ (Finset.le_max' S r hmem).not_gt hr
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hr0, false_or, not_le] at hnot
    let rprev : Fin (m + 1) := ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩
    exact (max_le (pow_le_pow_left₀ (hr_ge rprev) (hh_mono (Fin.mk_le_mk.mpr (Nat.sub_le _ _))) 2)
      (pow_le_pow_left₀ (hσ_nn rprev) hnot.le 2)).trans (le_max_left _ _)
  have hcase2 : ∀ r : Fin (m + 1), 0 < r.1 → r ≤ rStar →
      R r ≤ R ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩ := fun r hrpos hrle ↦ by
    have hrStar_ne0 : rStar ≠ 0 := Fin.ne_of_val_ne (lt_of_lt_of_le hrpos hrle).ne'
    have hfeas : h rStar ≤ σ ⟨rStar.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) rStar.2⟩ := by
      simpa [S, hrStar_ne0] using Finset.mem_filter.mp hS_mem
    let rprev : Fin (m + 1) := ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩
    have hchain : h r ≤ σ rprev := (hh_mono hrle).trans (hfeas.trans (hσ_anti
      (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hrle 1))))
    exact (max_le (pow_le_pow_left₀ (hr_ge r) hchain 2) (pow_le_pow_left₀ (hσ_nn r)
      (hσ_anti (Fin.mk_le_mk.mpr (Nat.sub_le _ _))) 2)).trans (le_max_right _ _)
  have hmin_ge : ∀ k : ℕ, ∀ r : Fin (m + 1), rStar ≤ r → r.1 - rStar.1 = k → R rStar ≤ R r := by
    intro k; induction k with
    | zero => intro r hr hk; have : r = rStar := Fin.ext (by omega); subst this; rfl
    | succ k ih =>
        intro r hr hk
        have hr_lt : rStar.1 < r.1 := by have : rStar.1 ≤ r.1 := hr; omega
        let rprev : Fin (m + 1) := ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩
        have hrStar_le : rStar ≤ rprev := Fin.mk_le_mk.mpr (by
          change rStar.1 ≤ r.1 - 1; have h1 : rStar.1 < r.1 := hr_lt; omega)
        exact (ih rprev hrStar_le (by dsimp [rprev]; omega)).trans
          (hcase1 r (Fin.mk_lt_mk.mpr hr_lt))
  have hmin_le : ∀ k : ℕ, ∀ r : Fin (m + 1), r ≤ rStar → rStar.1 - r.1 = k → R rStar ≤ R r := by
    intro k; induction k with
    | zero => intro r hr hk; have : r = rStar := Fin.ext (by omega); subst this; rfl
    | succ k ih =>
        intro r hr hk
        have hr_lt : r.1 < rStar.1 := by have : r.1 ≤ rStar.1 := hr; omega
        let rnext : Fin (m + 1) := ⟨r.1 + 1, Nat.lt_of_le_of_lt hr_lt rStar.isLt⟩
        have hrnext_le : rnext ≤ rStar := Fin.mk_le_mk.mpr hr_lt
        have hstep := hcase2 rnext (by simp [rnext]) hrnext_le
        have hr_eq : r = ⟨rnext.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) rnext.2⟩ :=
          Fin.ext (by simp [rnext])
        rw [← hr_eq] at hstep
        exact (ih rnext hrnext_le (by dsimp [rnext]; omega)).trans hstep
  refine ⟨le_antisymm ((Finset.le_inf'_iff Finset.univ_nonempty R).mpr fun r _ ↦ ?_)
      (Finset.inf'_le R (Finset.mem_univ rStar)), fun r hr ↦ ?_⟩
  · rcases le_total rStar r with hle | hle
    · exact hmin_ge (r.1 - rStar.1) r hle rfl
    · exact hmin_le (rStar.1 - r.1) r hle rfl
  · have hrStar_ne0 : rStar ≠ 0 := Fin.ne_of_val_ne (lt_of_le_of_lt (Nat.zero_le _) hr).ne'
    have hfeas : h rStar ≤ σ ⟨rStar.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) rStar.2⟩ := by
      simpa [S, hrStar_ne0] using Finset.mem_filter.mp hS_mem
    exact hfeas.trans (hσ_anti (Fin.mk_le_mk.mpr (by have : r.1 < rStar.1 := hr; omega)))

end OracleIndex

/-! ### 5. Oracle Concentration, High-Probability Bound, and Adaptation Cost -/

section MainTheorems

lemma log_div_ge_half_of_two_le {a : ℝ} (ha : 2 ≤ a) : 1 / 2 ≤ Real.log a := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_three.le.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact ((Real.log_exp (1 / 2 : ℝ)).symm.le.trans
    (Real.log_le_log (Real.exp_pos _) hexp_half)).trans (Real.log_le_log (by norm_num) ha)

private lemma five_mul_exp_neg_two_le_one : (5 : ℝ) * Real.exp (-2 : ℝ) ≤ 1 := by
  have h5_le : (5 : ℝ) ≤ Real.exp 2 := by
    have : (2.7 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
    rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 2)]; exact h5_le

private lemma sum_Iic_pos {m : ℕ} {n : Fin (m + 1) → ℕ} (hn0 : 1 ≤ n 0) (r : Fin (m + 1)) :
    0 < ∑ j ∈ Finset.Iic r, (n j : ℝ) := lt_of_lt_of_le (by exact_mod_cast hn0)
  (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_Iic.mpr (Fin.zero_le r)))

private lemma prefixMean_eq {d m : ℕ} (n : Fin (m + 1) → ℕ)
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))} (hint : ∀ k, Integrable (fun ω ↦ ω k) P)
    (r : Fin (m + 1)) :
    ∫ ω', prefixEstimator n ω' r ∂P = prefixEstimator n (fun k ↦ ∫ ω', ω' k ∂P) r := by
  simp_rw [prefixEstimator_def]
  have hint_s : ∀ k, Integrable (fun ω' ↦ (n k : ℝ) • ω' k) P := fun k ↦ (hint k).smul (n k : ℝ)
  rw [integral_smul, integral_finsetSum (Finset.Iic r) fun k _ ↦ hint_s k]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp_rw [integral_smul]

private lemma prefixMean_bias_le {d m : ℕ} {n : Fin (m + 1) → ℕ} (hn0 : 1 ≤ n 0)
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))} (hint : ∀ k, Integrable (fun ω ↦ ω k) P)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (r : Fin (m + 1)) {B : ℝ}
    (hbias : ∀ k ∈ Finset.Iic r, ‖(∫ ω', ω' k ∂P) - θ₀‖ ≤ B) :
    ‖(∫ ω', prefixEstimator n ω' r ∂P) - θ₀‖ ≤ B := by
  let N_r : ℝ := ∑ j ∈ Finset.Iic r, (n j : ℝ); have hNr_pos := sum_Iic_pos hn0 r
  rw [prefixMean_eq n hint r, prefixEstimator_def]
  have hdiff : N_r⁻¹ • (∑ k ∈ Finset.Iic r, (n k : ℝ) • ∫ ω', ω' k ∂P) - θ₀ =
      N_r⁻¹ • ∑ k ∈ Finset.Iic r, (n k : ℝ) • ((∫ ω', ω' k ∂P) - θ₀) := by
    have h1 : θ₀ = N_r⁻¹ • ∑ k ∈ Finset.Iic r, (n k : ℝ) • θ₀ := by
      rw [← Finset.sum_smul, smul_smul, inv_mul_cancel₀ hNr_pos.ne', one_smul]
    conv_lhs => rhs; rw [h1]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNr_pos.le)]
  calc N_r⁻¹ * ‖∑ k ∈ Finset.Iic r, (n k : ℝ) • ((∫ ω', ω' k ∂P) - θ₀)‖
      ≤ N_r⁻¹ * ∑ k ∈ Finset.Iic r, ‖(n k : ℝ) • ((∫ ω', ω' k ∂P) - θ₀)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNr_pos.le)
    _ ≤ N_r⁻¹ * ∑ k ∈ Finset.Iic r, (n k : ℝ) * B := by
        gcongr with k hk; rw [norm_smul, Real.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hbias k hk) (Nat.cast_nonneg _)
    _ = B := by rw [← Finset.sum_mul, ← mul_assoc, inv_mul_cancel₀ hNr_pos.ne', one_mul]

private lemma setIntegral_le_sqrt_measureReal_mul_sqrt_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) {g : Ω → ℝ}
    (hg_int : Integrable g P) (hg2_int : Integrable (fun ω ↦ g ω ^ 2) P) :
    ∫ ω in E, g ω ∂P ≤ Real.sqrt (P.real E) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  set p : ℝ := P.real E; set M : ℝ := ∫ ω, g ω ^ 2 ∂P; set I : ℝ := ∫ ω in E, g ω ∂P
  have hp_nn : 0 ≤ p := measureReal_nonneg
  rcases hp_nn.eq_or_lt with hp0 | hp_pos
  · have hP0 : P E = 0 := by_contra fun hne ↦ by
      linarith [ENNReal.toReal_pos hne (measure_ne_top P E), show (P E).toReal = 0 from hp0.symm]
    have hI0 : I = 0 := by
      dsimp only [I]
      rw [← integral_indicator hE, integral_congr_ae ((ae_iff.mpr (by simpa)).mono fun ω hω ↦
        Set.indicator_of_notMem hω g), integral_zero]
    rw [hI0, ← hp0, Real.sqrt_zero, zero_mul]
  have hI2 : I ^ 2 ≤ p * M := by
    have hpt : ∀ ω, (E.indicator (fun _ ↦ I / p) ω - g ω) ^ 2 =
        (I / p) ^ 2 * E.indicator (fun _ ↦ (1 : ℝ)) ω -
          2 * (I / p) * E.indicator g ω + g ω ^ 2 := fun ω ↦ by
      by_cases hω : ω ∈ E <;> simp [hω]; ring
    have hnn := integral_nonneg (μ := P) fun ω ↦ sq_nonneg (E.indicator (fun _ ↦ I / p) ω - g ω)
    simp_rw [hpt] at hnn
    have hint1 : Integrable (fun ω ↦ (I / p) ^ 2 * E.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      ((integrable_const (1 : ℝ)).indicator hE).const_mul _
    have hint2 : Integrable (fun ω ↦ 2 * (I / p) * E.indicator g ω) P :=
      (hg_int.indicator hE).const_mul _
    have hint12 : Integrable (fun ω ↦ (I / p) ^ 2 * E.indicator (fun _ ↦ (1 : ℝ)) ω -
        2 * (I / p) * E.indicator g ω) P := hint1.sub hint2
    rw [integral_add hint12 hg2_int, integral_sub hint1 hint2,
      integral_const_mul, integral_const_mul,
      show (∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) = p from integral_indicator_one hE,
      integral_indicator hE] at hnn
    rw [show (I / p) ^ 2 * p - 2 * (I / p) * I + M = (p * M - I ^ 2) / p by
      field_simp [hp_pos.ne']; ring] at hnn
    linarith [(div_nonneg_iff.mp hnn).elim (fun h ↦ h.1)
      fun h ↦ absurd h.2 (not_le_of_gt hp_pos)]
  rcases le_or_gt I 0 with hI0 | hI_pos
  · exact hI0.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · exact (Real.sqrt_sq hI_pos.le).symm.trans_le
      ((Real.sqrt_le_sqrt hI2).trans_eq (Real.sqrt_mul hp_nn M))

private lemma prefixEstimator_concentration_core {d m : ℕ} (hd : 1 ≤ d)
    {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ Cτ δ : ℝ}
    (hτ : 0 < τ) (hCτ : 0 < Cτ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun k (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦ ω k) P)
    (hint : ∀ k, Integrable (fun ω ↦ ω k) P)
    (htail : ∀ (k : Fin (m + 1)) (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, ω k - ∫ ω', ω' k ∂P⟫_ℝ) Cτ
        (τ / Real.sqrt (n k)) P) :
    P.real {ω | ∃ r : Fin (m + 1),
      intersectionRadius d m n τ Cτ δ r <
        ‖prefixEstimator n ω r - ∫ ω', prefixEstimator n ω' r ∂P‖} ≤ δ := by
  have hsingle : ∀ r : Fin (m + 1),
      P.real {ω | intersectionRadius d m n τ Cτ δ r <
        ‖prefixEstimator n ω r - ∫ ω', prefixEstimator n ω' r ∂P‖} ≤ δ / (m + 1 : ℝ) := fun r ↦ by
    let N_r : ℝ := ∑ j ∈ Finset.Iic r, (n j : ℝ); have hNr_pos := sum_Iic_pos (hn 0) r
    let θ_mean : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := fun k ↦ ∫ ω', ω' k ∂P
    have hdiff_eq : ∀ ω, prefixEstimator n ω r - ∫ ω', prefixEstimator n ω' r ∂P =
        ∑ k ∈ Finset.Iic r, ((n k : ℝ) / N_r) • (ω k - θ_mean k) := fun ω ↦ by
      rw [prefixMean_eq n hint r, prefixEstimator_def, prefixEstimator_def, ← smul_sub,
        ← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_sub, smul_smul, div_eq_inv_mul]
    let σ_r : ℝ := 6 * Real.sqrt (1 + 2 * Cτ) * τ / Real.sqrt N_r
    have hσ_pos : 0 < σ_r := by positivity
    have hσ_sq : σ_r ^ 2 = 36 * (1 + 2 * Cτ) * τ ^ 2 / N_r := by
      dsimp only [σ_r]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
        Real.sq_sqrt hNr_pos.le]; ring
    have hdir : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t : ℝ, 0 < t →
        P.real {ω | t < ⟪a, prefixEstimator n ω r - ∫ ω', prefixEstimator n ω' r ∂P⟫_ℝ} ≤
          (1 : ℝ) * Real.exp (-t ^ 2 / (2 * σ_r ^ 2)) := fun a ha t ht ↦ by
      let Y : Fin (m + 1) → (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → ℝ := fun k ω ↦
        ((n k : ℝ) / N_r) * ⟪a, ω k - θ_mean k⟫_ℝ
      have hY_indep := hindep.comp (fun k x ↦ ((n k : ℝ) / N_r) * ⟪a, x - θ_mean k⟫_ℝ)
        fun k ↦ by fun_prop
      let c_k : Fin (m + 1) → ℝ≥0 := fun k ↦ ⟨36 * (1 + 2 * Cτ) * τ ^ 2 / (n k : ℝ), by positivity⟩
      let w_k : Fin (m + 1) → ℝ≥0 := fun k ↦ ⟨((n k : ℝ) / N_r) ^ 2, sq_nonneg _⟩
      have hY_mgf : ∀ k ∈ Finset.Iic r, HasSubgaussianMGF (Y k) (w_k k * c_k k) P := fun k _ ↦ by
        have hmgf := (htail k a ha).hasSubgaussianMGF
        have hck : ⟨18 * (1 + 2 * Cτ) * (2 * (τ / Real.sqrt (n k)) ^ 2),
            mul_nonneg (mul_nonneg (by norm_num) (by linarith))
              (mul_nonneg zero_le_two (sq_nonneg _))⟩ = c_k k := by
          apply NNReal.eq; have hnk_pos : (0 : ℝ) < n k := by exact_mod_cast hn k
          change 18 * (1 + 2 * Cτ) * (2 * (τ / Real.sqrt (n k)) ^ 2) =
            36 * (1 + 2 * Cτ) * τ ^ 2 / (n k : ℝ)
          rw [div_pow, Real.sq_sqrt hnk_pos.le]; field_simp [hnk_pos.ne']; ring
        rw [hck] at hmgf; exact hmgf.const_mul ((n k : ℝ) / N_r)
      have hsum_mgf := HasSubgaussianMGF.sum_of_iIndepFun hY_indep hY_mgf
      have hsum_eq : (fun ω ↦ ∑ i ∈ Finset.Iic r, ((fun x ↦ ↑(n i) / N_r *
            ⟪a, x - θ_mean i⟫_ℝ) ∘ fun ω ↦ ω i) ω) =
          fun ω ↦ ⟪a, prefixEstimator n ω r - ∫ ω', prefixEstimator n ω' r ∂P⟫_ℝ := by
        ext ω; rw [hdiff_eq ω, inner_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [real_inner_smul_right]
      have hproxy_eq : ((∑ k ∈ Finset.Iic r, w_k k * c_k k : ℝ≥0) : ℝ) = σ_r ^ 2 := by
        push_cast
        have hterm : ∀ k ∈ Finset.Iic r,
            ((w_k k : ℝ) * (c_k k : ℝ)) = 36 * (1 + 2 * Cτ) * τ ^ 2 * (n k : ℝ) / N_r ^ 2 := by
          intro k _; have hnk_pos : (0 : ℝ) < n k := by exact_mod_cast hn k
          change ((n k : ℝ) / N_r) ^ 2 * (36 * (1 + 2 * Cτ) * τ ^ 2 / (n k : ℝ)) = _
          field_simp [hnk_pos.ne', hNr_pos.ne']
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum, hσ_sq]
        change 36 * (1 + 2 * Cτ) * τ ^ 2 * N_r / N_r ^ 2 = _; field_simp [hNr_pos.ne']
      rw [hsum_eq] at hsum_mgf
      have htail_le := hsum_mgf.measure_ge_le ht.le
      rw [hproxy_eq] at htail_le; rw [one_mul]
      exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)
        (measure_ne_top P _)).trans htail_le
    have hnorm := measureReal_norm_gt_le_euclideanSpace hd
      (Z := fun ω ↦ prefixEstimator n ω r - ∫ ω', prefixEstimator n ω' r ∂P)
      zero_lt_one hdir (ε := 1 / 2) (by norm_num) (by norm_num)
      (intersectionRadius_pos hd hn hτ hCτ δ r)
    refine hnorm.trans ?_; rw [show (1 : ℝ) * (1 + 2 / (1 / 2 : ℝ)) ^ d = 5 ^ d by norm_num]
    let L : ℝ := Real.log ((m + 1 : ℝ) / δ)
    have hL_pos : 0 < L :=
      Real.log_pos ((one_lt_div hδ0).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    have hrad_sq : intersectionRadius d m n τ Cτ δ r ^ 2 =
        16 * σ_r ^ 2 * (Real.sqrt d + Real.sqrt L) ^ 2 := by
      rw [intersectionRadius_def, intersectionCalibConst_def, rawConfidenceRadius_def,
        show 24 * Real.sqrt (1 + 2 * Cτ) * ((τ / Real.sqrt N_r) * (Real.sqrt d + Real.sqrt L)) =
          4 * σ_r * (Real.sqrt d + Real.sqrt L) by dsimp [σ_r, N_r]; ring, mul_pow, mul_pow]
      norm_num
    have hexp_le : -(1 - 1 / 2 : ℝ) ^ 2 * intersectionRadius d m n τ Cτ δ r ^ 2 / (2 * σ_r ^ 2) ≤
        -2 * d - 2 * L := by
      rw [hrad_sq, show -(1 - 1 / 2 : ℝ) ^ 2 * (16 * σ_r ^ 2 * (Real.sqrt d + Real.sqrt L) ^ 2) /
          (2 * σ_r ^ 2) = -2 * (Real.sqrt d + Real.sqrt L) ^ 2 by field_simp [hσ_pos.ne']; ring]
      have hsq_ge : (d : ℝ) + L ≤ (Real.sqrt d + Real.sqrt L) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt hL_pos.le]
        linarith [mul_nonneg (Real.sqrt_nonneg d) (Real.sqrt_nonneg L)]
      linarith
    have hpow_le : (5 : ℝ) ^ d * Real.exp (-2 * d) ≤ 1 := by
      rw [show Real.exp (-2 * (d : ℝ)) = (Real.exp (-2 : ℝ)) ^ d by
        rw [← Real.exp_nat_mul]; congr 1; ring, ← mul_pow]
      exact pow_le_one₀ (by positivity) five_mul_exp_neg_two_le_one
    have hexp_L : Real.exp (-2 * L) ≤ δ / (m + 1 : ℝ) := by
      rw [show Real.exp (-2 * L) = (Real.exp (-L)) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; ring,
        show Real.exp (-L) = δ / (m + 1 : ℝ) by rw [Real.exp_neg, Real.exp_log (by positivity),
          inv_div]]
      have hδm_le : δ / (m + 1 : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
      nlinarith [div_nonneg hδ0.le (by positivity : (0 : ℝ) ≤ m + 1)]
    calc 5 ^ d * Real.exp (-(1 - 1 / 2 : ℝ) ^ 2 *
          intersectionRadius d m n τ Cτ δ r ^ 2 / (2 * σ_r ^ 2))
        ≤ 5 ^ d * Real.exp (-2 * d - 2 * L) := by gcongr
      _ = (5 ^ d * Real.exp (-2 * d)) * Real.exp (-2 * L) := by
          rw [sub_eq_add_neg, Real.exp_add, mul_assoc]; simp only [neg_mul]
      _ ≤ 1 * (δ / (m + 1 : ℝ)) := mul_le_mul hpow_le hexp_L (Real.exp_nonneg _) zero_le_one
      _ = δ / (m + 1 : ℝ) := one_mul _
  rw [show {ω | ∃ r : Fin (m + 1), intersectionRadius d m n τ Cτ δ r <
        ‖prefixEstimator n ω r - ∫ ω', prefixEstimator n ω' r ∂P‖} =
      ⋃ r ∈ (Finset.univ : Finset (Fin (m + 1))),
        {ω | intersectionRadius d m n τ Cτ δ r <
          ‖prefixEstimator n ω r - ∫ ω', prefixEstimator n ω' r ∂P‖} by ext ω; simp]
  exact (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun r _ ↦ hsingle r).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]; exact mul_div_cancel₀ δ (by positivity)))

private lemma intersectionEstimator_goodEvent_bound {d m : ℕ} (hd : 1 ≤ d)
    {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ Cτ δ : ℝ}
    (hτ : 0 < τ) (hCτ : 0 < Cτ) (hlog : 2 ≤ (m + 1 : ℝ) / δ)
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hint : ∀ k, Integrable (fun ω ↦ ω k) P)
    (θ₀ : EuclideanSpace ℝ (Fin d)) {b : Fin (m + 1) → ℝ} (hb0 : 0 ≤ b 0) (hb_mono : Monotone b)
    (hbias : ∀ k, ‖(∫ ω', ω' k ∂P) - θ₀‖ ≤ b k)
    {ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hω : ∀ r : Fin (m + 1),
      ‖prefixEstimator n ω r - ∫ ω', prefixEstimator n ω' r ∂P‖ ≤
        intersectionRadius d m n τ Cτ δ r) :
    ‖intersectionEstimator d m n τ Cτ δ ω - θ₀‖ ^ 2 ≤
      172804 * (1 + 2 * Cτ) *
        ((Finset.univ : Finset (Fin (m + 1))).inf' Finset.univ_nonempty
          (fun r ↦ max (b r ^ 2) ((d : ℝ) * τ ^ 2 / (∑ j ∈ Finset.Iic r, (n j : ℝ))))) *
        Real.log ((m + 1 : ℝ) / δ) := by
  let μ : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := fun r ↦ ∫ ω', prefixEstimator n ω' r ∂P
  have hμ_bias : ∀ r, ‖μ r - θ₀‖ ≤ b r := fun r ↦
    prefixMean_bias_le (hn 0) hint θ₀ r fun k hk ↦ (hbias k).trans (hb_mono (Finset.mem_Iic.mp hk))
  let σVec : Fin (m + 1) → ℝ := fun r ↦
    τ * Real.sqrt ((d : ℝ) / (∑ j ∈ Finset.Iic r, (n j : ℝ)))
  have hσ_nn : ∀ r, 0 ≤ σVec r := fun r ↦ by dsimp only [σVec]; positivity
  have hσ_anti : Antitone σVec := fun r₁ r₂ hr ↦ mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (Nat.cast_nonneg d) (sum_Iic_pos (hn 0) r₁)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hr)
        fun _ _ _ ↦ Nat.cast_nonneg _))) hτ.le
  have hσ_sq : ∀ r, σVec r ^ 2 = (d : ℝ) * τ ^ 2 / (∑ j ∈ Finset.Iic r, (n j : ℝ)) := fun r ↦ by
    dsimp only [σVec]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  let rStar := oracleIndexMax b σVec
  obtain ⟨horacle_min, horacle_lt⟩ := oracleIndexMax_spec hb0 hb_mono hσ_anti hσ_nn
  have hσ_le_rad : ∀ r, 2 * σVec r ≤ intersectionRadius d m n τ Cτ δ r := fun r ↦ by
    have hC0 := twentyFour_le_intersectionCalibConst hCτ.le
    have hσ_eq : σVec r = (τ / Real.sqrt (∑ j ∈ Finset.Iic r, (n j : ℝ))) * Real.sqrt d := by
      dsimp only [σVec]; rw [Real.sqrt_div (Nat.cast_nonneg d)]; ring
    rw [intersectionRadius_def, rawConfidenceRadius_def, hσ_eq]
    have hraw_nn : 0 ≤ (τ / Real.sqrt (∑ j ∈ Finset.Iic r, (n j : ℝ))) * Real.sqrt d := by
      positivity
    calc 2 * ((τ / Real.sqrt (∑ j ∈ Finset.Iic r, (n j : ℝ))) * Real.sqrt d)
        ≤ 24 * ((τ / Real.sqrt (∑ j ∈ Finset.Iic r, (n j : ℝ))) * Real.sqrt d) := by linarith
      _ ≤ intersectionCalibConst Cτ * ((τ / Real.sqrt (∑ j ∈ Finset.Iic r, (n j : ℝ))) *
            Real.sqrt d) := mul_le_mul_of_nonneg_right hC0 hraw_nn
      _ ≤ intersectionCalibConst Cτ * ((τ / Real.sqrt (∑ j ∈ Finset.Iic r, (n j : ℝ))) *
            (Real.sqrt d + Real.sqrt (Real.log ((m + 1 : ℝ) / δ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (by positivity)) (by linarith)
  have hθsharp_mem : μ rStar ∈ ⋂ r ∈ Finset.Iic rStar, intersectionBall n τ Cτ δ ω r := by
    rw [Set.mem_iInter₂]; intro r hr; rw [mem_intersectionBall_iff]
    rcases (Finset.mem_Iic.mp hr).eq_or_lt with rfl | hlt
    · rw [norm_sub_rev]
      exact (hω rStar).trans (le_mul_of_one_le_left
        (intersectionRadius_nonneg d m n hτ.le Cτ δ rStar) one_le_two)
    · have hb_le := horacle_lt r hlt; have hb_r_le := hb_mono hlt.le
      calc ‖μ rStar - prefixEstimator n ω r‖
          = ‖(μ rStar - θ₀) + (θ₀ - μ r) + (μ r - prefixEstimator n ω r)‖ := by congr 1; abel
        _ ≤ ‖μ rStar - θ₀‖ + ‖θ₀ - μ r‖ + ‖μ r - prefixEstimator n ω r‖ :=
            (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ b rStar + b r + intersectionRadius d m n τ Cτ δ r := by
            rw [norm_sub_rev θ₀ (μ r), norm_sub_rev (μ r) (prefixEstimator n ω r)]
            exact add_le_add (add_le_add (hμ_bias rStar) (hμ_bias r)) (hω r)
        _ ≤ 2 * intersectionRadius d m n τ Cτ δ r := by linarith [hσ_le_rad r]
  have hrStar_le_tHat : rStar ≤ intersectionIndex d m n τ Cτ δ ω :=
    le_intersectionIndex_of_nonempty ⟨μ rStar, hθsharp_mem⟩
  obtain ⟨θ_mid, hθ_mid⟩ := nonempty_iInter_intersectionBall_le_intersectionIndex n hτ.le Cτ δ ω
  have hθ_tHat := Set.mem_iInter₂.mp hθ_mid _ (Finset.mem_Iic.mpr le_rfl)
  have hθ_rStar := Set.mem_iInter₂.mp hθ_mid _ (Finset.mem_Iic.mpr hrStar_le_tHat)
  have hrad_tHat_le := intersectionRadius_antitone d m (hn 0) hτ.le Cτ δ hrStar_le_tHat
  have hdist_est_rStar : ‖intersectionEstimator d m n τ Cτ δ ω - prefixEstimator n ω rStar‖ ≤
      4 * intersectionRadius d m n τ Cτ δ rStar := by
    rw [intersectionEstimator_def]
    calc ‖prefixEstimator n ω (intersectionIndex d m n τ Cτ δ ω) - prefixEstimator n ω rStar‖
        = ‖(prefixEstimator n ω (intersectionIndex d m n τ Cτ δ ω) - θ_mid) +
            (θ_mid - prefixEstimator n ω rStar)‖ := by congr 1; abel
      _ ≤ ‖prefixEstimator n ω (intersectionIndex d m n τ Cτ δ ω) - θ_mid‖ +
            ‖θ_mid - prefixEstimator n ω rStar‖ := norm_add_le _ _
      _ ≤ 2 * intersectionRadius d m n τ Cτ δ (intersectionIndex d m n τ Cτ δ ω) +
            2 * intersectionRadius d m n τ Cτ δ rStar := by
          rw [norm_sub_rev (prefixEstimator n ω _) θ_mid]
          exact add_le_add ((mem_intersectionBall_iff _ _ _ _ _ _ _).mp hθ_tHat)
            ((mem_intersectionBall_iff _ _ _ _ _ _ _).mp hθ_rStar)
      _ ≤ 4 * intersectionRadius d m n τ Cτ δ rStar := by linarith
  have hdist_tot : ‖intersectionEstimator d m n τ Cτ δ ω - θ₀‖ ≤
      b rStar + 5 * intersectionRadius d m n τ Cτ δ rStar := by
    calc ‖intersectionEstimator d m n τ Cτ δ ω - θ₀‖
        = ‖(intersectionEstimator d m n τ Cτ δ ω - prefixEstimator n ω rStar) +
            (prefixEstimator n ω rStar - μ rStar) + (μ rStar - θ₀)‖ := by congr 1; abel
      _ ≤ ‖intersectionEstimator d m n τ Cτ δ ω - prefixEstimator n ω rStar‖ +
            ‖prefixEstimator n ω rStar - μ rStar‖ + ‖μ rStar - θ₀‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 4 * intersectionRadius d m n τ Cτ δ rStar + intersectionRadius d m n τ Cτ δ rStar +
            b rStar := add_le_add (add_le_add hdist_est_rStar (hω rStar)) (hμ_bias rStar)
      _ = b rStar + 5 * intersectionRadius d m n τ Cτ δ rStar := by ring
  let L : ℝ := Real.log ((m + 1 : ℝ) / δ)
  have hL_ge : 1 / 2 ≤ L := log_div_ge_half_of_two_le hlog
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL_ge
  let N_r : ℝ := ∑ j ∈ Finset.Iic rStar, (n j : ℝ); have hNr_pos := sum_Iic_pos (hn 0) rStar
  have hrad_sq : intersectionRadius d m n τ Cτ δ rStar ^ 2 ≤
      1152 * (1 + 2 * Cτ) * (τ ^ 2 / N_r) * (d + L) := by
    rw [intersectionRadius_def, intersectionCalibConst_def, rawConfidenceRadius_def, mul_pow,
      mul_pow, mul_pow, Real.sq_sqrt (by linarith), div_pow, Real.sq_sqrt hNr_pos.le]
    have hsq_add : (Real.sqrt d + Real.sqrt L) ^ 2 ≤ 2 * (d + L) := by
      have h1 : (Real.sqrt d + Real.sqrt L) ^ 2 ≤ 2 * (Real.sqrt d ^ 2 + Real.sqrt L ^ 2) := by
        nlinarith [sq_nonneg (Real.sqrt d - Real.sqrt L)]
      rwa [Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt hL_pos.le] at h1
    calc (24 ^ 2 * (1 + 2 * Cτ)) * ((τ ^ 2 / N_r) * (Real.sqrt d + Real.sqrt L) ^ 2)
        ≤ (24 ^ 2 * (1 + 2 * Cτ)) * ((τ ^ 2 / N_r) * (2 * (d + L))) := by gcongr
      _ = 1152 * (1 + 2 * Cτ) * (τ ^ 2 / N_r) * (d + L) := by ring
  have hrad_bound : intersectionRadius d m n τ Cτ δ rStar ^ 2 ≤
      3456 * (1 + 2 * Cτ) * σVec rStar ^ 2 * L := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdL : (d : ℝ) + L ≤ 3 * (d : ℝ) * L := by nlinarith [Nat.cast_nonneg (α := ℝ) d, hL_pos.le]
    calc intersectionRadius d m n τ Cτ δ rStar ^ 2
        ≤ 1152 * (1 + 2 * Cτ) * (τ ^ 2 / N_r) * (3 * (d : ℝ) * L) :=
          hrad_sq.trans (mul_le_mul_of_nonneg_left hdL (by positivity))
      _ = 3456 * (1 + 2 * Cτ) * σVec rStar ^ 2 * L := by rw [hσ_sq]; ring
  have hsq_tot : ‖intersectionEstimator d m n τ Cτ δ ω - θ₀‖ ^ 2 ≤
      2 * b rStar ^ 2 + 50 * intersectionRadius d m n τ Cτ δ rStar ^ 2 := by
    have hnn : 0 ≤ b rStar + 5 * intersectionRadius d m n τ Cτ δ rStar := by
      have := hb0.trans (hb_mono (Fin.zero_le rStar))
      have := intersectionRadius_nonneg d m n hτ.le Cτ δ rStar; positivity
    calc ‖intersectionEstimator d m n τ Cτ δ ω - θ₀‖ ^ 2
        ≤ (b rStar + 5 * intersectionRadius d m n τ Cτ δ rStar) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdist_tot 2
      _ ≤ 2 * (b rStar ^ 2 + (5 * intersectionRadius d m n τ Cτ δ rStar) ^ 2) := by
          nlinarith [sq_nonneg (b rStar - 5 * intersectionRadius d m n τ Cτ δ rStar)]
      _ = 2 * b rStar ^ 2 + 50 * intersectionRadius d m n τ Cτ δ rStar ^ 2 := by ring
  let Rmin := (Finset.univ : Finset (Fin (m + 1))).inf' Finset.univ_nonempty
    (fun r ↦ max (b r ^ 2) ((d : ℝ) * τ ^ 2 / (∑ j ∈ Finset.Iic r, (n j : ℝ))))
  have hR_eq : max (b rStar ^ 2) (σVec rStar ^ 2) = Rmin := by
    simpa only [hσ_sq] using horacle_min
  have hb_le_R : b rStar ^ 2 ≤ Rmin := hR_eq ▸ le_max_left _ _
  have hσ_le_R : σVec rStar ^ 2 ≤ Rmin := hR_eq ▸ le_max_right _ _
  have hRnn : 0 ≤ Rmin := le_trans (sq_nonneg _) hb_le_R
  have h2b_le : 2 * b rStar ^ 2 ≤ 4 * (1 + 2 * Cτ) * Rmin * L := by
    have h1 : (1 : ℝ) ≤ 2 * L := by linarith
    have hC : 1 ≤ 1 + 2 * Cτ := by linarith
    calc 2 * b rStar ^ 2 ≤ 2 * Rmin := by gcongr
      _ ≤ 2 * Rmin * (2 * L) := le_mul_of_one_le_right (by positivity) h1
      _ = 4 * 1 * Rmin * L := by ring
      _ ≤ 4 * (1 + 2 * Cτ) * Rmin * L := by gcongr
  have h50_le : 50 * intersectionRadius d m n τ Cτ δ rStar ^ 2 ≤
      172800 * (1 + 2 * Cτ) * Rmin * L := by
    calc 50 * intersectionRadius d m n τ Cτ δ rStar ^ 2
        ≤ 50 * (3456 * (1 + 2 * Cτ) * σVec rStar ^ 2 * L) :=
          mul_le_mul_of_nonneg_left hrad_bound (by norm_num)
      _ = 172800 * (1 + 2 * Cτ) * σVec rStar ^ 2 * L := by ring
      _ ≤ 172800 * (1 + 2 * Cτ) * Rmin * L := by gcongr
  linarith

lemma intersectionEstimator_highProb_le_core {d m : ℕ} (hd : 1 ≤ d)
    {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ Cτ δ : ℝ}
    (hτ : 0 < τ) (hCτ : 0 < Cτ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlog : 2 ≤ (m + 1 : ℝ) / δ)
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun k (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦ ω k) P)
    (hint : ∀ k, Integrable (fun ω ↦ ω k) P)
    (htail : ∀ (k : Fin (m + 1)) (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, ω k - ∫ ω', ω' k ∂P⟫_ℝ) Cτ
        (τ / Real.sqrt (n k)) P)
    (θ₀ : EuclideanSpace ℝ (Fin d)) {b : Fin (m + 1) → ℝ} (hb0 : 0 ≤ b 0) (hb_mono : Monotone b)
    (hbias : ∀ k, ‖(∫ ω', ω' k ∂P) - θ₀‖ ≤ b k) :
    P {ω | 172804 * (1 + 2 * Cτ) *
        ((Finset.univ : Finset (Fin (m + 1))).inf' Finset.univ_nonempty
          (fun r ↦ max (b r ^ 2) ((d : ℝ) * τ ^ 2 / (∑ j ∈ Finset.Iic r, (n j : ℝ))))) *
        Real.log ((m + 1 : ℝ) / δ) <
        ‖intersectionEstimator d m n τ Cτ δ ω - θ₀‖ ^ 2} ≤ ENNReal.ofReal δ := by
  let bad := {ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
    ∃ r : Fin (m + 1), intersectionRadius d m n τ Cτ δ r <
      ‖prefixEstimator n ω r - ∫ ω', prefixEstimator n ω' r ∂P‖}
  have hsub : {ω | 172804 * (1 + 2 * Cτ) *
      ((Finset.univ : Finset (Fin (m + 1))).inf' Finset.univ_nonempty
        (fun r ↦ max (b r ^ 2) ((d : ℝ) * τ ^ 2 / (∑ j ∈ Finset.Iic r, (n j : ℝ))))) *
      Real.log ((m + 1 : ℝ) / δ) < ‖intersectionEstimator d m n τ Cτ δ ω - θ₀‖ ^ 2} ⊆ bad := by
    intro ω hω; by_contra hnot
    simp only [bad, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    exact hω.not_ge (intersectionEstimator_goodEvent_bound hd hn hτ hCτ hlog hint θ₀ hb0
      hb_mono hbias hnot)
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) hδ0.le).mpr
    ((measureReal_mono hsub (measure_ne_top P _)).trans
      (prefixEstimator_concentration_core hd hn hτ hCτ hδ0 hδ1 hindep hint htail))

private lemma prefixEstimator_moment_four_bound {d m : ℕ}
    {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ Cτ : ℝ} (hCτ : 0 < Cτ)
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hint : ∀ k, Integrable (fun ω ↦ ω k) P)
    (hint4 : ∀ k, Integrable (fun ω ↦ ‖ω k - ∫ ω', ω' k ∂P‖ ^ 4) P)
    (hmom4 : ∀ k, ∫ ω, ‖ω k - ∫ ω', ω' k ∂P‖ ^ 4 ∂P ≤
      32 * Cτ * (d : ℝ) ^ 2 * (τ ^ 2 / (n k : ℝ)) ^ 2)
    (θ₀ : EuclideanSpace ℝ (Fin d)) {B : ℝ} (hB : 0 ≤ B)
    (hbiasB : ∀ k, ‖(∫ ω', ω' k ∂P) - θ₀‖ ≤ B) (r : Fin (m + 1)) :
    Integrable (fun ω ↦ ‖prefixEstimator n ω r - θ₀‖ ^ 4) P ∧
      ∫ ω, ‖prefixEstimator n ω r - θ₀‖ ^ 4 ∂P ≤
        (m + 1 : ℝ) ^ 4 * 256 * Cτ * (d : ℝ) ^ 2 * (τ ^ 2 / (n 0 : ℝ)) ^ 2 + 8 * B ^ 4 := by
  let θ_mean : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := fun k ↦ ∫ ω', ω' k ∂P
  let μ_r : EuclideanSpace ℝ (Fin d) := ∫ ω', prefixEstimator n ω' r ∂P
  let N_r : ℝ := ∑ j ∈ Finset.Iic r, (n j : ℝ); have hNr_pos := sum_Iic_pos (hn 0) r
  have hbias_r : ‖μ_r - θ₀‖ ≤ B := prefixMean_bias_le (hn 0) hint θ₀ r fun k _ ↦ hbiasB k
  have hdiff_eq : ∀ ω, prefixEstimator n ω r - μ_r =
      ∑ k ∈ Finset.Iic r, ((n k : ℝ) / N_r) • (ω k - θ_mean k) := fun ω ↦ by
    rw [show μ_r = prefixEstimator n θ_mean r from prefixMean_eq n hint r,
      prefixEstimator_def, prefixEstimator_def, ← smul_sub, ← Finset.sum_sub_distrib,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_sub, smul_smul, div_eq_inv_mul]
  have hcard : ((Finset.Iic r).card : ℝ) ≤ m + 1 := by
    have := Finset.card_le_univ (Finset.Iic r); rw [Fintype.card_fin] at this; exact_mod_cast this
  have hpt4 : ∀ ω, ‖prefixEstimator n ω r - θ₀‖ ^ 4 ≤
      8 * ((m + 1 : ℝ) ^ 3 * ∑ k ∈ Finset.Iic r,
        ((n k : ℝ) / N_r) ^ 4 * ‖ω k - θ_mean k‖ ^ 4) + 8 * B ^ 4 := fun ω ↦ by
    let f : Fin (m + 1) → ℝ := fun k ↦ ((n k : ℝ) / N_r) * ‖ω k - θ_mean k‖
    have hnorm_le : ‖prefixEstimator n ω r - μ_r‖ ≤ ∑ k ∈ Finset.Iic r, f k := by
      rw [hdiff_eq ω]; refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hNr_pos.le)]
    have hsum4 : (∑ k ∈ Finset.Iic r, f k) ^ 4 ≤ (m + 1 : ℝ) ^ 3 * ∑ k ∈ Finset.Iic r, f k ^ 4 := by
      have h1 : (∑ k ∈ Finset.Iic r, f k) ^ 2 ≤ ((Finset.Iic r).card : ℝ) *
          ∑ k ∈ Finset.Iic r, f k ^ 2 := sq_sum_le_card_mul_sum_sq
      have h1sq := pow_le_pow_left₀ (sq_nonneg _) h1 2
      have h2 : (∑ k ∈ Finset.Iic r, f k ^ 2) ^ 2 ≤ ((Finset.Iic r).card : ℝ) *
          ∑ k ∈ Finset.Iic r, (f k ^ 2) ^ 2 := sq_sum_le_card_mul_sum_sq
      have hc := pow_le_pow_left₀ (Nat.cast_nonneg ((Finset.Iic r).card)) hcard 3
      calc (∑ k ∈ Finset.Iic r, f k) ^ 4 = ((∑ k ∈ Finset.Iic r, f k) ^ 2) ^ 2 := by ring
        _ ≤ ((Finset.Iic r).card : ℝ) ^ 2 * (∑ k ∈ Finset.Iic r, f k ^ 2) ^ 2 := by
            linarith [show (((Finset.Iic r).card : ℝ) * ∑ k ∈ Finset.Iic r, f k ^ 2) ^ 2 =
              ((Finset.Iic r).card : ℝ) ^ 2 * (∑ k ∈ Finset.Iic r, f k ^ 2) ^ 2 by ring]
        _ ≤ ((Finset.Iic r).card : ℝ) ^ 2 *
              (((Finset.Iic r).card : ℝ) * ∑ k ∈ Finset.Iic r, (f k ^ 2) ^ 2) := by gcongr
        _ = ((Finset.Iic r).card : ℝ) ^ 3 * ∑ k ∈ Finset.Iic r, f k ^ 4 := by
            simp_rw [show ∀ k, (f k ^ 2) ^ 2 = f k ^ 4 by intro k; ring]; ring
        _ ≤ (m + 1 : ℝ) ^ 3 * ∑ k ∈ Finset.Iic r, f k ^ 4 := by gcongr
    have hpow4_center : ‖prefixEstimator n ω r - μ_r‖ ^ 4 ≤
        (m + 1 : ℝ) ^ 3 * ∑ k ∈ Finset.Iic r, ((n k : ℝ) / N_r) ^ 4 * ‖ω k - θ_mean k‖ ^ 4 := by
      simpa only [f, mul_pow] using (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 4).trans hsum4
    have htri : ‖prefixEstimator n ω r - θ₀‖ ≤ ‖prefixEstimator n ω r - μ_r‖ + B :=
      (norm_sub_le_norm_sub_add_norm_sub _ μ_r _).trans (add_le_add le_rfl hbias_r)
    have h4_split : (‖prefixEstimator n ω r - μ_r‖ + B) ^ 4 ≤
        8 * ‖prefixEstimator n ω r - μ_r‖ ^ 4 + 8 * B ^ 4 := by
      set a := ‖prefixEstimator n ω r - μ_r‖
      have h1 : (a + B) ^ 2 ≤ 2 * (a ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (a - B)]
      have h2 : (a ^ 2 + B ^ 2) ^ 2 ≤ 2 * (a ^ 4 + B ^ 4) := by
        nlinarith [sq_nonneg (a ^ 2 - B ^ 2)]
      calc (a + B) ^ 4 = ((a + B) ^ 2) ^ 2 := by ring
        _ ≤ (2 * (a ^ 2 + B ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ ≤ 8 * a ^ 4 + 8 * B ^ 4 := by linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans (h4_split.trans (by linarith))
  have hint_fsum : Integrable (fun ω ↦ 8 * ((m + 1 : ℝ) ^ 3 * ∑ k ∈ Finset.Iic r,
      ((n k : ℝ) / N_r) ^ 4 * ‖ω k - θ_mean k‖ ^ 4)) P :=
    ((integrable_finsetSum _ fun k _ ↦ (hint4 k).const_mul _).const_mul _).const_mul _
  have hint_lhs : Integrable (fun ω ↦ ‖prefixEstimator n ω r - θ₀‖ ^ 4) P :=
    (hint_fsum.add (integrable_const _)).mono' (((continuous_norm.pow 4).comp
      ((continuous_prefixEstimator n r).sub continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hpt4 ω)
  refine ⟨hint_lhs, (integral_mono hint_lhs (hint_fsum.add (integrable_const _)) hpt4).trans ?_⟩
  dsimp only [Pi.add_apply]
  rw [integral_add hint_fsum (integrable_const _), integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ ↦ (hint4 k).const_mul _, integral_const, smul_eq_mul]
  have hterm_le : ∀ k ∈ Finset.Iic r,
      ∫ ω, ((n k : ℝ) / N_r) ^ 4 * ‖ω k - θ_mean k‖ ^ 4 ∂P ≤
        32 * Cτ * (d : ℝ) ^ 2 * (τ ^ 2 / (n 0 : ℝ)) ^ 2 := fun k hk ↦ by
    rw [integral_const_mul]
    have hnk_le_Nr : (n k : ℝ) ≤ N_r := Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hk
    have hn0_le_Nr : (n 0 : ℝ) ≤ N_r :=
      Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_Iic.mpr (Fin.zero_le r))
    have hnk_pos : (0 : ℝ) < n k := by exact_mod_cast hn k
    have hn0_pos : (0 : ℝ) < n 0 := by exact_mod_cast hn 0
    calc ((n k : ℝ) / N_r) ^ 4 * ∫ ω, ‖ω k - θ_mean k‖ ^ 4 ∂P
        ≤ ((n k : ℝ) / N_r) ^ 4 * (32 * Cτ * (d : ℝ) ^ 2 * (τ ^ 2 / (n k : ℝ)) ^ 2) := by
          gcongr; exact hmom4 k
      _ = 32 * Cτ * (d : ℝ) ^ 2 * τ ^ 4 * ((n k : ℝ) ^ 2 / N_r ^ 4) := by
          field_simp [hnk_pos.ne', hNr_pos.ne']
      _ ≤ 32 * Cτ * (d : ℝ) ^ 2 * τ ^ 4 * (N_r ^ 2 / N_r ^ 4) := by gcongr
      _ = 32 * Cτ * (d : ℝ) ^ 2 * τ ^ 4 / N_r ^ 2 := by field_simp [hNr_pos.ne']
      _ ≤ 32 * Cτ * (d : ℝ) ^ 2 * τ ^ 4 / (n 0 : ℝ) ^ 2 := by gcongr
      _ = 32 * Cτ * (d : ℝ) ^ 2 * (τ ^ 2 / (n 0 : ℝ)) ^ 2 := by ring
  have hsum_bd : ∑ k ∈ Finset.Iic r, ∫ ω, ((n k : ℝ) / N_r) ^ 4 * ‖ω k - θ_mean k‖ ^ 4 ∂P ≤
      (m + 1 : ℝ) * (32 * Cτ * (d : ℝ) ^ 2 * (τ ^ 2 / (n 0 : ℝ)) ^ 2) :=
    (Finset.sum_le_sum hterm_le).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity))
  have h1 : 8 * ((m + 1 : ℝ) ^ 3 * ∑ k ∈ Finset.Iic r,
      ∫ ω, ((n k : ℝ) / N_r) ^ 4 * ‖ω k - θ_mean k‖ ^ 4 ∂P) ≤
      (m + 1 : ℝ) ^ 4 * 256 * Cτ * (d : ℝ) ^ 2 * (τ ^ 2 / (n 0 : ℝ)) ^ 2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
      (by norm_num)).trans_eq (by ring)
  have hconst_le : P.real Set.univ * (8 * B ^ 4) ≤ 8 * B ^ 4 := by
    nlinarith [pow_nonneg hB 4, (show P.real Set.univ ≤ 1 from measureReal_le_one)]
  linarith

lemma intersectionEstimator_moment_bound_core {d m : ℕ}
    {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ Cτ δ : ℝ}
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hint : ∀ k, Integrable (fun ω ↦ ω k) P)
    (hint4 : ∀ k, Integrable (fun ω ↦ ‖ω k - ∫ ω', ω' k ∂P‖ ^ 4) P)
    (hmom4 : ∀ k, ∫ ω, ‖ω k - ∫ ω', ω' k ∂P‖ ^ 4 ∂P ≤
      32 * Cτ * (d : ℝ) ^ 2 * (τ ^ 2 / (n k : ℝ)) ^ 2)
    (hCτ : 0 < Cτ) (θ₀ : EuclideanSpace ℝ (Fin d)) {B : ℝ} (hB : 0 ≤ B)
    (hbiasB : ∀ k, ‖(∫ ω', ω' k ∂P) - θ₀‖ ≤ B) :
    Integrable (fun ω ↦ ‖intersectionEstimator d m n τ Cτ δ ω - θ₀‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖intersectionEstimator d m n τ Cτ δ ω - θ₀‖ ^ 4) P ∧
      ∫ ω, ‖intersectionEstimator d m n τ Cτ δ ω - θ₀‖ ^ 4 ∂P ≤
        (m + 1 : ℝ) ^ 5 * (256 * Cτ * (d : ℝ) ^ 2 * (τ ^ 2 / (n 0 : ℝ)) ^ 2 + 8 * B ^ 4) := by
  have hr_bd := fun r ↦ prefixEstimator_moment_four_bound hn hCτ hint hint4 hmom4 θ₀ hB hbiasB r
  have hint_sum := integrable_finsetSum (Finset.univ : Finset (Fin (m + 1))) fun r _ ↦ (hr_bd r).1
  have hpt4 : ∀ ω, ‖intersectionEstimator d m n τ Cτ δ ω - θ₀‖ ^ 4 ≤
      ∑ r : Fin (m + 1), ‖prefixEstimator n ω r - θ₀‖ ^ 4 := fun ω ↦ by
    rw [intersectionEstimator_def]
    exact Finset.single_le_sum (f := fun r ↦ ‖prefixEstimator n ω r - θ₀‖ ^ 4)
      (fun _ _ ↦ by positivity) (Finset.mem_univ _)
  have hmeas_est := measurable_intersectionEstimator d m n τ Cτ δ
  have hint4_est : Integrable (fun ω ↦ ‖intersectionEstimator d m n τ Cτ δ ω - θ₀‖ ^ 4) P :=
    hint_sum.mono' (((continuous_norm.pow 4).measurable.comp
      (hmeas_est.sub measurable_const)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt4 ω)
  have hint2_est : Integrable (fun ω ↦ ‖intersectionEstimator d m n τ Cτ δ ω - θ₀‖ ^ 2) P :=
    (hint4_est.add (integrable_const 1)).mono' (((continuous_norm.pow 2).measurable.comp
      (hmeas_est.sub measurable_const)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖intersectionEstimator d m n τ Cτ δ ω - θ₀‖ ^ 2 - 1)])
  have hmom_est : ∫ ω, ‖intersectionEstimator d m n τ Cτ δ ω - θ₀‖ ^ 4 ∂P ≤
      (m + 1 : ℝ) ^ 5 * (256 * Cτ * (d : ℝ) ^ 2 * (τ ^ 2 / (n 0 : ℝ)) ^ 2 + 8 * B ^ 4) := by
    have hm4 : (1 : ℝ) ≤ (m + 1 : ℝ) ^ 4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    calc ∫ ω, ‖intersectionEstimator d m n τ Cτ δ ω - θ₀‖ ^ 4 ∂P
        ≤ ∫ ω, ∑ r : Fin (m + 1), ‖prefixEstimator n ω r - θ₀‖ ^ 4 ∂P :=
          integral_mono hint4_est hint_sum hpt4
      _ = ∑ r : Fin (m + 1), ∫ ω, ‖prefixEstimator n ω r - θ₀‖ ^ 4 ∂P :=
          integral_finsetSum _ fun r _ ↦ (hr_bd r).1
      _ ≤ (m + 1 : ℝ) *
            ((m + 1 : ℝ) ^ 4 * 256 * Cτ * (d : ℝ) ^ 2 * (τ ^ 2 / (n 0 : ℝ)) ^ 2 + 8 * B ^ 4) :=
          (Finset.sum_le_sum fun r _ ↦ (hr_bd r).2).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_cast)
      _ ≤ (m + 1 : ℝ) ^ 5 * (256 * Cτ * (d : ℝ) ^ 2 * (τ ^ 2 / (n 0 : ℝ)) ^ 2) +
            (m + 1 : ℝ) ^ 5 * (8 * B ^ 4) := by
          rw [mul_add, show (m + 1 : ℝ) * ((m + 1 : ℝ) ^ 4 * 256 * Cτ * (d : ℝ) ^ 2 *
            (τ ^ 2 / (n 0 : ℝ)) ^ 2) = (m + 1 : ℝ) ^ 5 * (256 * Cτ * (d : ℝ) ^ 2 *
            (τ ^ 2 / (n 0 : ℝ)) ^ 2) by ring]
          gcongr; exact le_mul_of_one_le_left (by positivity) hm4
      _ = _ := by ring
  exact ⟨hint2_est, hint4_est, hmom_est⟩

lemma split_good_bad_sq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg_meas : Measurable g)
    (hg2_int : Integrable (fun ω ↦ g ω ^ 2) P) (hg4_int : Integrable (fun ω ↦ g ω ^ 4) P)
    {K : ℝ} (hK : 0 ≤ K) :
    ∫ ω, g ω ^ 2 ∂P ≤ K + Real.sqrt (P.real {ω | K < g ω ^ 2}) *
      Real.sqrt (∫ ω, g ω ^ 4 ∂P) := by
  let E : Set Ω := {ω | K < g ω ^ 2}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const (hg_meas.pow_const 2)
  have hEc_int : ∫ ω in Eᶜ, g ω ^ 2 ∂P ≤ K := by
    have hpt : ∀ᵐ ω ∂(P.restrict Eᶜ), g ω ^ 2 ≤ K := (ae_restrict_mem hE_meas.compl).mono
      fun ω hω ↦ by simpa only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] using hω
    calc ∫ ω in Eᶜ, g ω ^ 2 ∂P ≤ ∫ _ω in Eᶜ, K ∂P :=
          integral_mono_ae hg2_int.integrableOn (integrable_const K) hpt
      _ = (P Eᶜ).toReal * K := by rw [setIntegral_const, smul_eq_mul]; rfl
      _ ≤ 1 * K := mul_le_mul_of_nonneg_right ((ENNReal.toReal_le_toReal (measure_ne_top _ _)
          ENNReal.one_ne_top).mpr prob_le_one) hK
      _ = K := one_mul K
  have hE_int : ∫ ω in E, g ω ^ 2 ∂P ≤ Real.sqrt (P.real E) * Real.sqrt (∫ ω, g ω ^ 4 ∂P) := by
    simpa only [show ∀ ω, (g ω ^ 2) ^ 2 = g ω ^ 4 from fun _ ↦ by ring] using
      setIntegral_le_sqrt_measureReal_mul_sqrt_integral_sq hE_meas hg2_int
        (by simpa only [show ∀ ω, (g ω ^ 2) ^ 2 = g ω ^ 4 from fun _ ↦ by ring] using hg4_int)
  rw [← integral_add_compl hE_meas hg2_int, add_comm]
  exact add_le_add hEc_int hE_int

/-- **High-probability oracle bound for the intersection estimator
(Theorem 15, Eq. (4.4))**:
for `1 ≤ d`, `1 ≤ m`, `h ∈ orderedBiasClass m`, `0 < δ < 1`, and `P ∈ transferClass d m h n τ Cτ`,
`‖intersectionEstimator d m n τ Cτ δ ω - targetMean P‖ ^ 2` exceeds
`172804 * (1 + 2 * Cτ) * oracleRate d m h n τ * Real.log ((m + 1 : ℝ) / δ)` with
`P`-probability at most `ENNReal.ofReal δ`. -/
theorem intersectionEstimator_highProb_le {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {h : Fin m → ℝ} (hh : h ∈ orderedBiasClass m)
    {n : Fin (m + 1) → ℕ} {τ Cτ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d m h n τ Cτ) :
    P {ω | 172804 * (1 + 2 * Cτ) * oracleRate d m h n τ * Real.log ((m + 1 : ℝ) / δ) <
        ‖intersectionEstimator d m n τ Cτ δ ω - targetMean P‖ ^ 2} ≤ ENNReal.ofReal δ := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hτ : 0 < τ := hP.2.1; have hCτ : 0 < Cτ := hP.2.2.1; have hn : ∀ k, 1 ≤ n k := hP.2.2.2.1
  have hindep := iIndepFun_of_mem_transferClass hP
  have hint := fun k ↦ integrable_coord_of_mem_transferClass hP k
  have htail := fun k a ha ↦ hasCenteredSubgaussianTail_inner_of_mem_transferClass hP k (a := a) ha
  have hball := integral_mem_biasBall_of_mem_transferClass hP
  have hbias : ∀ k : Fin (m + 1), ‖(∫ ω', ω' k ∂P) - targetMean P‖ ≤ padBias h k := fun k ↦ by
    cases k using Fin.cases with
    | zero => rw [targetMean_def, sub_self, norm_zero, padBias_zero]
    | succ j => rw [targetMean_def, padBias_succ]; exact hball j
  have hlog : 2 ≤ (m + 1 : ℝ) / δ := (le_div_iff₀ hδ0).mpr (by
    have hm' : (2 : ℝ) ≤ m + 1 := by exact_mod_cast Nat.succ_le_succ hm
    linarith)
  have horacle_inf : (Finset.univ : Finset (Fin (m + 1))).inf' Finset.univ_nonempty
      (fun r ↦ max (padBias h r ^ 2) ((d : ℝ) * τ ^ 2 / (∑ j ∈ Finset.Iic r, (n j : ℝ)))) ≤
      oracleRate d m h n τ := by
    rw [oracleRate_eq_inf'_Iic_of_mem_orderedBiasClass hh (hn 0) τ]
    refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun r _ ↦ (Finset.inf'_le _
      (Finset.mem_univ r)).trans ?_
    rw [oracleRateTerm_Iic_eq hh]
    exact max_le (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (sq_nonneg _))
  have hsub : {ω | 172804 * (1 + 2 * Cτ) * oracleRate d m h n τ * Real.log ((m + 1 : ℝ) / δ) <
        ‖intersectionEstimator d m n τ Cτ δ ω - targetMean P‖ ^ 2} ⊆
      {ω | 172804 * (1 + 2 * Cτ) *
        ((Finset.univ : Finset (Fin (m + 1))).inf' Finset.univ_nonempty
          (fun r ↦ max (padBias h r ^ 2) ((d : ℝ) * τ ^ 2 / (∑ j ∈ Finset.Iic r, (n j : ℝ))))) *
        Real.log ((m + 1 : ℝ) / δ) <
        ‖intersectionEstimator d m n τ Cτ δ ω - targetMean P‖ ^ 2} := by
    intro ω hω
    have hm1 : (2 : ℝ) ≤ (m + 1 : ℝ) / δ := hlog
    have hlog_nn : 0 ≤ Real.log ((m + 1 : ℝ) / δ) := Real.log_nonneg (by linarith)
    have hle : 172804 * (1 + 2 * Cτ) *
        ((Finset.univ : Finset (Fin (m + 1))).inf' Finset.univ_nonempty
          (fun r ↦ max (padBias h r ^ 2) ((d : ℝ) * τ ^ 2 / (∑ j ∈ Finset.Iic r, (n j : ℝ))))) *
        Real.log ((m + 1 : ℝ) / δ) ≤
        172804 * (1 + 2 * Cτ) * oracleRate d m h n τ * Real.log ((m + 1 : ℝ) / δ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left horacle_inf (by positivity)) hlog_nn
    exact hle.trans_lt (Set.mem_ofPred_eq.mp hω)
  exact (measure_mono hsub).trans (intersectionEstimator_highProb_le_core hd hn hτ hCτ hδ0 hδ1 hlog
    hindep hint htail (targetMean P) (by simp) (monotone_padBias_of_mem_orderedBiasClass hh) hbias)

/-- Explicit MSE upper bound for `intersectionEstimator d m n τ Cτ δ` under any
`P ∈ transferClass d m h n τ Cτ` with `h ∈ orderedBiasClass m`, `1 ≤ d`, `1 ≤ m`, `0 < δ < 1`,
and `(d : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ 1`. -/
theorem intersectionEstimator_transferSqRisk_le {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {h : Fin m → ℝ} (hh : h ∈ orderedBiasClass m)
    {n : Fin (m + 1) → ℕ} {τ Cτ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hqual : (d : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ 1)
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d m h n τ Cτ) :
    transferSqRisk (intersectionEstimator d m n τ Cτ δ) (targetMean P) P ≤
      ENNReal.ofReal (172804 * (1 + 2 * Cτ) * oracleRate d m h n τ *
          Real.log ((m + 1 : ℝ) / δ) +
        Real.sqrt δ * (m + 1 : ℝ) ^ 3 * Real.sqrt (256 * Cτ + 8)) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hCτ : 0 < Cτ := hP.2.2.1; have hn : ∀ k, 1 ≤ n k := hP.2.2.2.1
  have hball := integral_mem_biasBall_of_mem_transferClass hP
  have hbias1 : ∀ k : Fin (m + 1), ‖(∫ ω', ω' k ∂P) - targetMean P‖ ≤ 1 := fun k ↦ by
    cases k using Fin.cases with
    | zero => rw [targetMean_def, sub_self, norm_zero]; exact zero_le_one
    | succ j => rw [targetMean_def]; exact (hball j).trans (hh.1 j).2
  obtain ⟨hint2, hint4_est, hmom4_est⟩ := intersectionEstimator_moment_bound_core (δ := δ) (τ := τ)
    hn (fun k ↦ integrable_coord_of_mem_transferClass hP k)
    (fun k ↦ integrable_norm_sub_pow_four_of_mem_transferClass hP k)
    (fun k ↦ integral_norm_sub_pow_four_le_of_mem_transferClass hP k) hCτ (targetMean P)
    zero_le_one hbias1
  rw [transferSqRisk_eq_ofReal_transferRiskReal hint2, transferRiskReal_def]
  refine ENNReal.ofReal_le_ofReal ?_
  let K : ℝ := 172804 * (1 + 2 * Cτ) * oracleRate d m h n τ * Real.log ((m + 1 : ℝ) / δ)
  have hK_nn : 0 ≤ K := by
    have hm1 : (2 : ℝ) ≤ (m + 1 : ℝ) / δ := (le_div_iff₀ hδ0).mpr (by
      have : (2 : ℝ) ≤ m + 1 := by exact_mod_cast Nat.succ_le_succ hm
      linarith)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
      (oracleRate_nonneg d m h n τ)) (Real.log_nonneg (by linarith))
  have hsplit := split_good_bad_sq_integral
    (g := fun ω ↦ ‖intersectionEstimator d m n τ Cτ δ ω - targetMean P‖)
    (continuous_norm.measurable.comp ((measurable_intersectionEstimator d m n τ Cτ δ).sub
      measurable_const)) hint2 hint4_est hK_nn
  have hE_prob : P.real {ω | K < ‖intersectionEstimator d m n τ Cτ δ ω - targetMean P‖ ^ 2} ≤ δ :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) hδ0.le).mp
      (intersectionEstimator_highProb_le hd hm hh hδ0 hδ1 hP)
  have h4_le : ∫ ω, ‖intersectionEstimator d m n τ Cτ δ ω - targetMean P‖ ^ 4 ∂P ≤
      (m + 1 : ℝ) ^ 6 * (256 * Cτ + 8) := by
    have hq : (d : ℝ) ^ 2 * (τ ^ 2 / (n 0 : ℝ)) ^ 2 ≤ 1 := by
      have h2 := pow_le_pow_left₀ (by positivity) (by simpa [mul_div_assoc] using hqual :
        (d : ℝ) * (τ ^ 2 / (n 0 : ℝ)) ≤ 1) 2
      linarith [show ((d : ℝ) * (τ ^ 2 / (n 0 : ℝ))) ^ 2 =
        (d : ℝ) ^ 2 * (τ ^ 2 / (n 0 : ℝ)) ^ 2 by ring]
    have hm5 := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) ≤ m + 1)
      (by norm_num : 5 ≤ 6)
    exact hmom4_est.trans (mul_le_mul hm5 (by nlinarith) (by positivity) (by positivity))
  have hsqrt_le : Real.sqrt (∫ ω, ‖intersectionEstimator d m n τ Cτ δ ω - targetMean P‖ ^ 4 ∂P) ≤
      (m + 1 : ℝ) ^ 3 * Real.sqrt (256 * Cτ + 8) :=
    (Real.sqrt_le_sqrt h4_le).trans_eq (by
      rw [Real.sqrt_mul (by positivity), show (m + 1 : ℝ) ^ 6 = ((m + 1 : ℝ) ^ 3) ^ 2 by ring,
        Real.sqrt_sq (by positivity)])
  have hprod :
      Real.sqrt (P.real {ω | K < ‖intersectionEstimator d m n τ Cτ δ ω - targetMean P‖ ^ 2}) *
      Real.sqrt (∫ ω, ‖intersectionEstimator d m n τ Cτ δ ω - targetMean P‖ ^ 4 ∂P) ≤
      Real.sqrt δ * (m + 1 : ℝ) ^ 3 * Real.sqrt (256 * Cτ + 8) :=
    (mul_le_mul (Real.sqrt_le_sqrt hE_prob) hsqrt_le (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq (by ring)
  exact hsplit.trans (add_le_add_right hprod K)

private lemma intersectionEstimator_sub_zero_norm_le {d m : ℕ} {n : Fin (m + 1) → ℕ}
    (hn0 : 1 ≤ n 0) {τ : ℝ} (hτ : 0 < τ) (Cτ δ : ℝ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    ‖intersectionEstimator d m n τ Cτ δ ω - ω 0‖ ≤ 4 * intersectionRadius d m n τ Cτ δ 0 := by
  let t := intersectionIndex d m n τ Cτ δ ω
  obtain ⟨θ, hθ⟩ := nonempty_iInter_intersectionBall_le_intersectionIndex n hτ.le Cτ δ ω
  have hθ0 := (mem_intersectionBall_iff n τ Cτ δ ω 0 θ).mp
    (Set.mem_iInter₂.mp hθ 0 (Finset.mem_Iic.mpr (Fin.zero_le t)))
  have hθt := (mem_intersectionBall_iff n τ Cτ δ ω t θ).mp
    (Set.mem_iInter₂.mp hθ t (Finset.mem_Iic.mpr le_rfl))
  rw [prefixEstimator_zero hn0] at hθ0
  have hanti := intersectionRadius_antitone d m hn0 hτ.le Cτ δ (Fin.zero_le t)
  calc ‖intersectionEstimator d m n τ Cτ δ ω - ω 0‖
      = ‖(prefixEstimator n ω t - θ) + (θ - ω 0)‖ := by
        rw [intersectionEstimator_def, sub_add_sub_cancel]
    _ ≤ ‖θ - prefixEstimator n ω t‖ + ‖θ - ω 0‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_sub_rev])
    _ ≤ 4 * intersectionRadius d m n τ Cτ δ 0 := by linarith

/-- **Adaptation cost bound (Theorem 15, `adaptable-config.tex:124-127`)**:
for `1 ≤ d`, `1 ≤ m`, `∀ k, 1 ≤ n k`, `0 < τ`, `0 < Cτ`, and `(d : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ 1`,
setting the source's confidence level `δ := (d : ℝ) * τ ^ 2 / N_total` gives
`adaptationCost d m (orderedBiasClass m) n τ Cτ (intersectionEstimator d m n τ Cτ δ) ≤
ENNReal.ofReal (1400000 * (1 + 2 * Cτ) * Real.log ((m + 1 : ℝ) * N_total / ((d : ℝ) * τ ^ 2)))`. -/
theorem intersectionEstimator_adaptationCost_le {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 0 < Cτ)
    (hqual : (d : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ 1) :
    let N_total : ℝ := ∑ k : Fin (m + 1), (n k : ℝ)
    let δ : ℝ := (d : ℝ) * τ ^ 2 / N_total
    adaptationCost d m (orderedBiasClass m) n τ Cτ (intersectionEstimator d m n τ Cτ δ) ≤
      ENNReal.ofReal
        (1400000 * (1 + 2 * Cτ) * Real.log ((m + 1 : ℝ) * N_total / ((d : ℝ) * τ ^ 2))) := by
  intro N_total δ
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hm2 : (2 : ℝ) ≤ m + 1 := by exact_mod_cast Nat.succ_le_succ hm
  have hn0_pos : (0 : ℝ) < n 0 := by exact_mod_cast hn 0
  let k₁ : Fin (m + 1) := Fin.succ ⟨0, hm⟩
  have hpair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ (n k : ℝ))
    (Finset.subset_univ {0, k₁}) fun _ _ _ ↦ Nat.cast_nonneg _
  rw [Finset.sum_pair (Fin.succ_ne_zero _).symm] at hpair
  have hn0_add_1_le : (n 0 : ℝ) + 1 ≤ N_total :=
    by linarith [(by exact_mod_cast hn k₁ : (1 : ℝ) ≤ n k₁)]
  have hN_pos : 0 < N_total := by linarith
  have hdτ_lt_N : (d : ℝ) * τ ^ 2 < N_total := by linarith [(div_le_one hn0_pos).mp hqual]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := (div_lt_one hN_pos).mpr hdτ_lt_N
  let Q : ℝ := (m + 1 : ℝ) * N_total / ((d : ℝ) * τ ^ 2)
  have hQ_eq : (m + 1 : ℝ) / δ = Q := by dsimp [δ, Q]; field_simp [hd_pos.ne', hτ.ne', hN_pos.ne']
  have hQ_ge2 : 2 ≤ Q := (le_div_iff₀ (by positivity)).mpr
    (mul_le_mul hm2 hdτ_lt_N.le (by positivity) (by linarith))
  have hlogQ_ge := log_div_ge_half_of_two_le hQ_ge2
  have hlog_inv_le : Real.log (1 / δ) ≤ Real.log Q := by
    refine Real.log_le_log (one_div_pos.mpr hδ0) ?_
    rw [show 1 / δ = N_total / ((d : ℝ) * τ ^ 2) by
      dsimp [δ]; field_simp [hd_pos.ne', hτ.ne', hN_pos.ne']]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN_pos.le (by linarith)) (by positivity)
  have hL_le : max 1 (Real.log (1 / δ)) ≤ 2 * Real.log Q := max_le (by linarith) (by linarith)
  refine adaptationCost_le fun h hh ↦ ?_
  have hr_pos := oracleRate_pos hd h hn hτ
  have hr_ge : δ ≤ oracleRate d m h n τ := oracleRate_ge_allPooled d m h hn τ
  rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hr_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  refine iSup_le fun Psub ↦ ?_
  let P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) := Psub.1
  have hP : P ∈ transferClass d m h n τ Cτ := Psub.2
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hball := integral_mem_biasBall_of_mem_transferClass hP
  have hbias1 : ∀ k : Fin (m + 1), ‖(∫ ω', ω' k ∂P) - targetMean P‖ ≤ 1 := fun k ↦ by
    cases k using Fin.cases with
    | zero => rw [targetMean_def, sub_self, norm_zero]; exact zero_le_one
    | succ j => rw [targetMean_def]; exact (hball j).trans (hh.1 j).2
  obtain ⟨hint2, _, _⟩ := intersectionEstimator_moment_bound_core (δ := δ) (τ := τ)
    hn (fun k ↦ integrable_coord_of_mem_transferClass hP k)
    (fun k ↦ integrable_norm_sub_pow_four_of_mem_transferClass hP k)
    (fun k ↦ integral_norm_sub_pow_four_le_of_mem_transferClass hP k) hCτ (targetMean P)
    zero_le_one hbias1
  rw [transferSqRisk_eq_ofReal_transferRiskReal hint2, transferRiskReal_def,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  let est := intersectionEstimator d m n τ Cτ δ; let θ₀ := targetMean P
  let K : ℝ := 172804 * (1 + 2 * Cτ) * oracleRate d m h n τ * Real.log Q
  let E : Set (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) := {ω | K < ‖est ω - θ₀‖ ^ 2}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const
    ((continuous_norm.measurable.comp
      ((measurable_intersectionEstimator d m n τ Cτ δ).sub measurable_const)).pow_const 2)
  have hE_prob : P.real E ≤ δ :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) hδ0.le).mp (by
      simpa only [E, K, hQ_eq, est, θ₀] using intersectionEstimator_highProb_le hd hm hh hδ0 hδ1 hP)
  have hEc_int : ∫ ω in Eᶜ, ‖est ω - θ₀‖ ^ 2 ∂P ≤ K :=
    (integral_mono_ae hint2.integrableOn (integrable_const K) ((ae_restrict_mem hE_meas.compl).mono
      fun ω hω ↦ by simpa only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] using hω)).trans
      ((setIntegral_const K).le.trans (by
        rw [smul_eq_mul]
        exact mul_le_of_le_one_left (by dsimp [K]; positivity) measureReal_le_one))
  let ρ₀ : ℝ := intersectionRadius d m n τ Cτ δ 0
  have hρ₀_sq : ρ₀ ^ 2 ≤ 1152 * (1 + 2 * Cτ) * (1 + Real.log Q) := by
    have hIic0 : ∑ j ∈ Finset.Iic (0 : Fin (m + 1)), (n j : ℝ) = (n 0 : ℝ) := by
      rw [show Finset.Iic (0 : Fin (m + 1)) = {0} by ext k; simp, Finset.sum_singleton]
    have hρ₀_eq : ρ₀ = (24 * Real.sqrt (1 + 2 * Cτ)) *
        ((τ / Real.sqrt (n 0 : ℝ)) * (Real.sqrt d + Real.sqrt (Real.log Q))) := by
      dsimp only [ρ₀]; rw [intersectionRadius_apply, intersectionCalibConst_def,
        rawConfidenceRadius_apply, hIic0, hQ_eq]
    have hsq_sum : (Real.sqrt d + Real.sqrt (Real.log Q)) ^ 2 ≤ 2 * ((d : ℝ) + Real.log Q) := by
      have := Real.sq_sqrt (Nat.cast_nonneg d); have := Real.sq_sqrt (by linarith : 0 ≤ Real.log Q)
      nlinarith [sq_nonneg (Real.sqrt d - Real.sqrt (Real.log Q))]
    have hτ_div_n0 : τ ^ 2 / (n 0 : ℝ) ≤ 1 :=
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd : (1 : ℝ) ≤ d)).trans
        (by simpa [mul_div_assoc] using hqual)
    calc ρ₀ ^ 2 = 576 * (1 + 2 * Cτ) * (τ ^ 2 / (n 0 : ℝ)) *
            (Real.sqrt d + Real.sqrt (Real.log Q)) ^ 2 := by
          rw [hρ₀_eq, mul_pow, mul_pow, mul_pow, div_pow,
            Real.sq_sqrt (by linarith), Real.sq_sqrt hn0_pos.le]; ring
      _ ≤ 576 * (1 + 2 * Cτ) * (τ ^ 2 / (n 0 : ℝ)) * (2 * ((d : ℝ) + Real.log Q)) := by gcongr
      _ = 1152 * (1 + 2 * Cτ) *
            ((d : ℝ) * τ ^ 2 / (n 0 : ℝ) + (τ ^ 2 / (n 0 : ℝ)) * Real.log Q) := by ring
      _ ≤ 1152 * (1 + 2 * Cτ) * (1 + 1 * Real.log Q) := by gcongr
      _ = _ := by ring
  have hint_Z2 : Integrable (fun ω ↦ ‖ω 0 - θ₀‖ ^ 2) P := by
    simpa only [θ₀, targetMean_def] using integrable_norm_sub_sq_of_mem_transferClass hP 0
  have hE_int : ∫ ω in E, ‖est ω - θ₀‖ ^ 2 ∂P ≤
      32 * ρ₀ ^ 2 * P.real E + 2 * ∫ ω in E, ‖ω 0 - θ₀‖ ^ 2 ∂P := by
    have hE_pt : ∀ ω, ‖est ω - θ₀‖ ^ 2 ≤ 32 * ρ₀ ^ 2 + 2 * ‖ω 0 - θ₀‖ ^ 2 := fun ω ↦ by
      have htri := (norm_add_le (est ω - ω 0) (ω 0 - θ₀)).trans' (by rw [sub_add_sub_cancel])
      have htri2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsub := intersectionEstimator_sub_zero_norm_le (hn 0) hτ Cτ δ ω
      nlinarith [sq_nonneg (‖est ω - ω 0‖ - ‖ω 0 - θ₀‖), pow_le_pow_left₀ (norm_nonneg _) hsub 2]
    refine (setIntegral_mono_on hint2.integrableOn
      ((integrableOn_const (hs := measure_ne_top P E)).add (hint_Z2.integrableOn.const_mul 2))
      hE_meas fun ω _ ↦ hE_pt ω).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (integrableOn_const (hs := measure_ne_top P E))
        (hint_Z2.integrableOn.const_mul 2),
      setIntegral_const, smul_eq_mul, mul_comm (P.real E), integral_const_mul]
  have hterm_rho : 32 * ρ₀ ^ 2 * P.real E ≤
      110592 * (1 + 2 * Cτ) * oracleRate d m h n τ * Real.log Q := by
    have h1 : 1 + Real.log Q ≤ 3 * Real.log Q := by linarith
    have hρ_bd : 32 * ρ₀ ^ 2 ≤ 110592 * (1 + 2 * Cτ) * Real.log Q := by
      nlinarith [hρ₀_sq, show 0 ≤ 1 + 2 * Cτ by linarith]
    exact (mul_le_mul hρ_bd (hE_prob.trans hr_ge) measureReal_nonneg (by positivity)).trans_eq
      (by ring)
  have hterm_Z : 2 * ∫ ω in E, ‖ω 0 - θ₀‖ ^ 2 ∂P ≤
      (96 + 128 * Cτ) * oracleRate d m h n τ * Real.log Q := by
    have hC_nn : 0 ≤ 24 + 32 * Cτ := by linarith
    have hZ1 := (setIntegral_target_norm_sq_le_of_mem_transferClass
      hd hδ0 hδ1 hqual hP hE_meas hE_prob).trans (by gcongr :
        (24 + 32 * Cτ) * δ * max 1 (Real.log (1 / δ)) ≤
          (24 + 32 * Cτ) * oracleRate d m h n τ * (2 * Real.log Q))
    exact (mul_le_mul_of_nonneg_left hZ1 zero_le_two).trans_eq (by ring)
  rw [← integral_add_compl hE_meas hint2, add_comm]
  refine (add_le_add hEc_int (hE_int.trans (add_le_add hterm_rho hterm_Z))).trans ?_
  have hsum_eq : K + 110592 * (1 + 2 * Cτ) * oracleRate d m h n τ * Real.log Q +
      (96 + 128 * Cτ) * oracleRate d m h n τ * Real.log Q =
      (283492 + 566920 * Cτ) * (oracleRate d m h n τ * Real.log Q) := by dsimp only [K]; ring
  rw [← add_assoc, hsum_eq]
  have hC_le : 283492 + 566920 * Cτ ≤ 1400000 * (1 + 2 * Cτ) := by linarith
  exact (mul_le_mul_of_nonneg_right hC_le (mul_nonneg hr_pos.le (by linarith))).trans_eq (by ring)

/-- **Adaptation cost bound for $m \ge 2$ with literal
$\log(m N_{\mathrm{total}} / (d \tau^2))$ (Theorem 15, `adaptable-config.tex:124-127`)**:
when `2 ≤ m`, `log((m + 1) * N_total / (d * τ^2)) ≤ 2 * log(m * N_total / (d * τ^2))`,
recovering the paper's literal logarithmic factor up to a factor of `2`. -/
theorem intersectionEstimator_adaptationCost_le_of_two_le {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 0 < Cτ)
    (hqual : (d : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ 1) :
    let N_total : ℝ := ∑ k : Fin (m + 1), (n k : ℝ)
    let δ : ℝ := (d : ℝ) * τ ^ 2 / N_total
    adaptationCost d m (orderedBiasClass m) n τ Cτ (intersectionEstimator d m n τ Cτ δ) ≤
      ENNReal.ofReal
        (2800000 * (1 + 2 * Cτ) * Real.log ((m : ℝ) * N_total / ((d : ℝ) * τ ^ 2))) := by
  intro N_total δ
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn0_pos : (0 : ℝ) < n 0 := by exact_mod_cast hn 0
  have hn0_le : (n 0 : ℝ) ≤ N_total :=
    Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ 0)
  have hN_pos : 0 < N_total := lt_of_lt_of_le hn0_pos hn0_le
  have hdτ_le_N : (d : ℝ) * τ ^ 2 ≤ N_total := ((div_le_one hn0_pos).mp hqual).trans hn0_le
  let P : ℝ := (m : ℝ) * N_total / ((d : ℝ) * τ ^ 2)
  have hP_ge2 : 2 ≤ P :=
    (le_div_iff₀ (by positivity)).mpr (mul_le_mul hm_ge2 hdτ_le_N (by positivity) (by linarith))
  have hlog_le : Real.log ((m + 1 : ℝ) * N_total / ((d : ℝ) * τ ^ 2)) ≤ 2 * Real.log P := by
    have h1 : (m + 1 : ℝ) * N_total / ((d : ℝ) * τ ^ 2) ≤ 2 * P := by
      have hm1 : (m + 1 : ℝ) ≤ 2 * (m : ℝ) := by linarith
      calc (m + 1 : ℝ) * N_total / ((d : ℝ) * τ ^ 2)
          ≤ (2 * (m : ℝ)) * N_total / ((d : ℝ) * τ ^ 2) := by gcongr
        _ = 2 * P := by dsimp only [P]; ring
    exact (Real.log_le_log (by positivity) (h1.trans (by nlinarith : 2 * P ≤ P ^ 2))).trans_eq
      (by rw [Real.log_pow, Nat.cast_ofNat])
  refine (intersectionEstimator_adaptationCost_le hd (by omega) hn hτ hCτ hqual).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 1400000 * (1 + 2 * Cτ))
  linarith

/-- **Single-source adaptation cost**: when $m = 1$,
`orderedBiasClass 1` equals the full hypercube `{h : Fin 1 → ℝ | ∀ k, 0 ≤ h k ∧ h k ≤ 1}`. -/
theorem intersectionEstimator_adaptationCost_fin_one_le {d : ℕ} (hd : 1 ≤ d)
    {n : Fin 2 → ℕ} (hn : ∀ k, 1 ≤ n k) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 0 < Cτ)
    (hqual : (d : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ 1) :
    let N_total : ℝ := (n 0 : ℝ) + (n 1 : ℝ)
    let δ : ℝ := (d : ℝ) * τ ^ 2 / N_total
    adaptationCost d 1 {h : Fin 1 → ℝ | ∀ k, 0 ≤ h k ∧ h k ≤ 1} n τ Cτ
        (intersectionEstimator d 1 n τ Cτ δ) ≤
      ENNReal.ofReal (1400000 * (1 + 2 * Cτ) * Real.log (2 * N_total / ((d : ℝ) * τ ^ 2))) := by
  intro N_total δ
  have h := intersectionEstimator_adaptationCost_le hd le_rfl hn hτ hCτ hqual
  have hN : (∑ k : Fin 2, (n k : ℝ)) = N_total := Fin.sum_univ_two _
  have hm2 : ((1 : ℕ) + 1 : ℝ) = 2 := by norm_num
  dsimp only at h; rwa [orderedBiasClass_fin_one_eq, hN, hm2] at h

/-- **Single-source intrinsic cost upper bound**:
$\mathfrak{C}^\star([0, 1]^1) \le C_1 \log(2 (n_0 + n_1) / (d \tau^2))$. -/
theorem intrinsicCost_fin_one_le {d : ℕ} (hd : 1 ≤ d)
    {n : Fin 2 → ℕ} (hn : ∀ k, 1 ≤ n k) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 0 < Cτ)
    (hqual : (d : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ 1) :
    intrinsicCost d 1 {h : Fin 1 → ℝ | ∀ k, 0 ≤ h k ∧ h k ≤ 1} n τ Cτ ≤
      ENNReal.ofReal (1400000 * (1 + 2 * Cτ) *
        Real.log (2 * ((n 0 : ℝ) + (n 1 : ℝ)) / ((d : ℝ) * τ ^ 2))) :=
  (intrinsicCost_le (measurable_intersectionEstimator d 1 n τ Cτ _)).trans
    (intersectionEstimator_adaptationCost_fin_one_le hd hn hτ hCτ hqual)

end MainTheorems
end Papers.arxiv_2605_09471
end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.Defs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum

/-!
# Finite-Prevalence Explicit Bounds for Binary SGD Oracles

Explicit deterministic lower and upper bounds on `deterministicRareRisk`,
`deterministicOracleRisk`, and `deterministicStableOracleRisk` for `arXiv:2610.16845v1` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16845.finiteLowerR` / `finiteLowerC`: 4096-grid finite-prevalence lower
  bounds `L_R(q, τ)` and `L_C(q, τ)`.
* `Papers.arxiv_2610_16845.finiteUpperS` / `finiteUpperU`: explicit candidate upper bounds
  `V_S(q, τ)` and `V_U(q, τ)` at stable rates `α_S = 2 / (τ + 4)` and `α_U = 8b / τ`.
* `Papers.arxiv_2610_16845.deltaRare` / `deltaCommon`: gap functions `Δ_R` and `Δ_C`.
* `Papers.arxiv_2610_16845.deterministicRareRisk_unscaled_ge_finiteLowerR`,
  `deterministicRareRisk_standardized_le_finiteUpperS`,
  `deterministicRareRisk_standardized_ge_finiteLowerC`,
  `deterministicRareRisk_unscaled_le_finiteUpperU`: explicit trajectory bounds across all
  `α ≥ 0` and `k ≤ M` (including `k = 0` and unstable rates `α ≥ 1`).
* `Papers.arxiv_2610_16845.deterministicOracleRisk_gap_rare`,
  `Papers.arxiv_2610_16845.deterministicStableOracleRisk_gap_rare`,
  `Papers.arxiv_2610_16845.deterministicOracleRisk_gap_common`,
  `Papers.arxiv_2610_16845.deterministicStableOracleRisk_gap_common`: deterministic oracle gap
  bounds scaled by `σSq > 0`.

## Source correspondence

* Appendix A (`sec:predictive-proofs`), Subsections A.1–A.4 (`main.tex` lines 816–1042),
  including `eq:predictive-finite-lower` (lines 885–889) and `eq:predictive-oracle-gaps`
  (lines 919–924) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open Finset

/-! ### Explicit Finite-Prevalence Bound Functions -/

/-- Uncapped rare-signal noise coefficient `w a / (2 - a + 3 b a) + a / (8 - a)` under `U`. -/
noncomputable def rareNoiseCoeff (q a : ℝ) : ℝ :=
  rareWeight q * a / (2 - a + 3 * rareVar q * a) + a / (8 - a)

lemma rareNoiseCoeff_def (q a : ℝ) :
    rareNoiseCoeff q a = rareWeight q * a / (2 - a + 3 * rareVar q * a) + a / (8 - a) := by rfl

/-- Capped rare-signal noise coefficient `n_j = min(w, w a / (2 - a + 3 b a) + a / (8 - a))`. -/
noncomputable def cappedRareNoiseCoeff (q a : ℝ) : ℝ :=
  min (rareWeight q) (rareNoiseCoeff q a)

lemma cappedRareNoiseCoeff_def (q a : ℝ) :
    cappedRareNoiseCoeff q a = min (rareWeight q) (rareNoiseCoeff q a) := by rfl

/-- Rare-coordinate exponential lower bound factor `z_R(q, τ, a) = exp(-τ d_b(a) / (1 - b d_b(a)))`.
-/
noncomputable def rareExpBound (q τ a : ℝ) : ℝ :=
  Real.exp
    (-(τ * rareDecayPoly (rareVar q) a / (1 - rareVar q * rareDecayPoly (rareVar q) a)))

lemma rareExpBound_def (q τ a : ℝ) :
    rareExpBound q τ a =
      Real.exp
        (-(τ * rareDecayPoly (rareVar q) a / (1 - rareVar q * rareDecayPoly (rareVar q) a))) := by
  rfl

/-- Grid-interval lower bound term `(n(a_0) + (w - n(a_0)) z_R(a_1)) / 2` for `L_R`. -/
noncomputable def rareLowerTerm (q τ a0 a1 : ℝ) : ℝ :=
  (cappedRareNoiseCoeff q a0 +
    (rareWeight q - cappedRareNoiseCoeff q a0) * rareExpBound q τ a1) / 2

lemma rareLowerTerm_def (q τ a0 a1 : ℝ) :
    rareLowerTerm q τ a0 a1 =
      (cappedRareNoiseCoeff q a0 +
        (rareWeight q - cappedRareNoiseCoeff q a0) * rareExpBound q τ a1) / 2 := by rfl

/-- Uncapped smooth rare-signal lower bound term `(r(a_0) + (w - r(a_0)) z_R(a_1)) / 2`. -/
noncomputable def rareSmoothLowerTerm (q τ a0 a1 : ℝ) : ℝ :=
  (rareNoiseCoeff q a0 + (rareWeight q - rareNoiseCoeff q a0) * rareExpBound q τ a1) / 2

lemma rareSmoothLowerTerm_def (q τ a0 a1 : ℝ) :
    rareSmoothLowerTerm q τ a0 a1 =
      (rareNoiseCoeff q a0 + (rareWeight q - rareNoiseCoeff q a0) * rareExpBound q τ a1) / 2 := by
  rfl

/-- Large-rate lower floor `w / (2 (1 + 3 b))` covering all `α ≥ 1` under `U`. -/
noncomputable def rareLargeRateFloor (q : ℝ) : ℝ :=
  rareWeight q / (2 * (1 + 3 * rareVar q))

lemma rareLargeRateFloor_def (q : ℝ) :
    rareLargeRateFloor q = rareWeight q / (2 * (1 + 3 * rareVar q)) := by rfl

/-- Explicit finite-prevalence lower bound `L_R(q, τ)` on `R_U*(M)` (`N = 4096`). -/
noncomputable def finiteLowerR (q τ : ℝ) : ℝ :=
  min (rareLargeRateFloor q)
    ((Finset.univ : Finset (Fin 4096)).inf' Finset.univ_nonempty fun j ↦
      rareLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096))

lemma finiteLowerR_def (q τ : ℝ) :
    finiteLowerR q τ =
      min (rareLargeRateFloor q)
        ((Finset.univ : Finset (Fin 4096)).inf' Finset.univ_nonempty fun j ↦
          rareLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096)) := by rfl

/-- Uncapped common-signal rare-coordinate noise coefficient `w a / (2 (2 - b a))` under `S`. -/
noncomputable def commonNoiseCoeff (q a : ℝ) : ℝ :=
  rareWeight q * a / (2 * (2 - rareVar q * a))

lemma commonNoiseCoeff_def (q a : ℝ) :
    commonNoiseCoeff q a = rareWeight q * a / (2 * (2 - rareVar q * a)) := by rfl

/-- Capped common-signal noise coefficient `p_j = min(1/8, w a / (2 (2 - b a)))`. -/
noncomputable def cappedCommonNoiseCoeff (q a : ℝ) : ℝ :=
  min (1 / 8 : ℝ) (commonNoiseCoeff q a)

lemma cappedCommonNoiseCoeff_def (q a : ℝ) :
    cappedCommonNoiseCoeff q a = min (1 / 8 : ℝ) (commonNoiseCoeff q a) := by rfl

/-- Common-signal exponential lower bound factor `z_C(q, τ, a) = exp(-2 τ a / (1 - b a))`. -/
noncomputable def commonExpBound (q τ a : ℝ) : ℝ :=
  Real.exp (-(2 * τ * a / (1 - rareVar q * a)))

lemma commonExpBound_def (q τ a : ℝ) :
    commonExpBound q τ a = Real.exp (-(2 * τ * a / (1 - rareVar q * a))) := by rfl

/-- Grid-interval lower bound term `p(a_0) + (1/8 - p(a_0)) z_C(a_1)` for `L_C`. -/
noncomputable def commonLowerTerm (q τ a0 a1 : ℝ) : ℝ :=
  cappedCommonNoiseCoeff q a0 + (1 / 8 - cappedCommonNoiseCoeff q a0) * commonExpBound q τ a1

lemma commonLowerTerm_def (q τ a0 a1 : ℝ) :
    commonLowerTerm q τ a0 a1 =
      cappedCommonNoiseCoeff q a0 +
        (1 / 8 - cappedCommonNoiseCoeff q a0) * commonExpBound q τ a1 := by rfl

/-- Explicit finite-prevalence lower bound `L_C(q, τ)` on `R_S*(M)` (`N = 4096`). -/
noncomputable def finiteLowerC (q τ : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin 4096)).inf' Finset.univ_nonempty fun j ↦
    commonLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096)

lemma finiteLowerC_def (q τ : ℝ) :
    finiteLowerC q τ =
      (Finset.univ : Finset (Fin 4096)).inf' Finset.univ_nonempty fun j ↦
        commonLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096) := by rfl

/-- Stable candidate rate `α_S = 2 / (τ + 4)` for standardized training under dominant rare
signal. -/
noncomputable def alphaS (τ : ℝ) : ℝ := 2 / (τ + 4)

lemma alphaS_def (τ : ℝ) : alphaS τ = 2 / (τ + 4) := by rfl

/-- Plateau coefficient `p_S = α_S (1 - q) / (2 - (1 - q) α_S)` for `V_S`. -/
noncomputable def plateauS (q τ : ℝ) : ℝ :=
  alphaS τ * (1 - q) / (2 - (1 - q) * alphaS τ)

lemma plateauS_def (q τ : ℝ) :
    plateauS q τ = alphaS τ * (1 - q) / (2 - (1 - q) * alphaS τ) := by rfl

/-- Explicit upper bound `V_S(q, τ)` on `R_S*(M)` for the rare-signal family. -/
noncomputable def finiteUpperS (q τ : ℝ) : ℝ :=
  (plateauS q τ +
    (rareWeight q + 1 / 400 - plateauS q τ) *
      Real.exp (-τ * alphaS τ * (2 - (1 - q) * alphaS τ))) / 2

lemma finiteUpperS_def (q τ : ℝ) :
    finiteUpperS q τ =
      (plateauS q τ +
        (rareWeight q + 1 / 400 - plateauS q τ) *
          Real.exp (-τ * alphaS τ * (2 - (1 - q) * alphaS τ))) / 2 := by rfl

/-- Stable candidate rate `α_U = 8 b / τ` for unscaled training under dominant common signal. -/
noncomputable def alphaU (q τ : ℝ) : ℝ := 8 * rareVar q / τ

lemma alphaU_def (q τ : ℝ) : alphaU q τ = 8 * rareVar q / τ := by rfl

/-- Common-coordinate noise gain `G = α_U / (2 - α_U / 4)` for `V_U`. -/
noncomputable def gainG (q τ : ℝ) : ℝ := alphaU q τ / (2 - alphaU q τ / 4)

lemma gainG_def (q τ : ℝ) : gainG q τ = alphaU q τ / (2 - alphaU q τ / 4) := by rfl

/-- Maximum rare-moment bound `H_*` for unscaled training at `α_U = 8 b / τ`. -/
noncomputable def rareMaxBound (q τ : ℝ) : ℝ :=
  (1 / 100 + rareVar q * alphaU q τ / (2 - alphaU q τ / 4) +
      τ * (alphaU q τ) ^ 2 * (1 + gainG q τ / 4)) /
    (1 - τ * rareVar q * (alphaU q τ) ^ 2 * gainG q τ / 4)

lemma rareMaxBound_def (q τ : ℝ) :
    rareMaxBound q τ =
      (1 / 100 + rareVar q * alphaU q τ / (2 - alphaU q τ / 4) +
          τ * (alphaU q τ) ^ 2 * (1 + gainG q τ / 4)) /
        (1 - τ * rareVar q * (alphaU q τ) ^ 2 * gainG q τ / 4) := by rfl

/-- Explicit upper bound `V_U(q, τ)` on `R_U*(M)` for the common-signal family. -/
noncomputable def finiteUpperU (q τ : ℝ) : ℝ :=
  Real.exp (-4) / 8 + gainG q τ / 8 +
    (rareWeight q / 2 + rareVar q * gainG q τ / 8) * rareMaxBound q τ

lemma finiteUpperU_def (q τ : ℝ) :
    finiteUpperU q τ =
      Real.exp (-4) / 8 + gainG q τ / 8 +
        (rareWeight q / 2 + rareVar q * gainG q τ / 8) * rareMaxBound q τ := by rfl

/-- Rare-signal oracle gap lower bound `Δ_R(q, τ) = L_R(q, τ) - V_S(q, τ)`. -/
noncomputable def deltaRare (q τ : ℝ) : ℝ := finiteLowerR q τ - finiteUpperS q τ

lemma deltaRare_def (q τ : ℝ) : deltaRare q τ = finiteLowerR q τ - finiteUpperS q τ := by rfl

/-- Common-signal oracle gap lower bound `Δ_C(q, τ) = L_C(q, τ) - V_U(q, τ)`. -/
noncomputable def deltaCommon (q τ : ℝ) : ℝ := finiteLowerC q τ - finiteUpperU q τ

lemma deltaCommon_def (q τ : ℝ) : deltaCommon q τ = finiteLowerC q τ - finiteUpperU q τ := by rfl

/-! ### Positivity, Monotonicity, and Scaling Homogeneity -/

private lemma rareVar_bounds_of_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 16) :
    0 ≤ rareVar q ∧ rareVar q ≤ 1 / 16 := by
  rw [rareVar_def]; exact ⟨mul_nonneg hq0 (by linarith), by nlinarith⟩

private lemma rareVar_pos_and_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 16) :
    0 < rareVar q ∧ rareVar q ≤ 1 / 16 :=
  ⟨rareVar_pos hq0 (by linarith), (rareVar_bounds_of_le hq0.le hq1).2⟩

private lemma geom_sum_one_sub {r : ℝ} (hr : r ≠ 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, r ^ i = (1 - r ^ k) / (1 - r) := by
  rw [geom_sum_eq hr k, ← neg_div_neg_eq]; ring

private lemma sum_range_pow_succ (X : ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range j, X ^ (i + 1) = X * ∑ i ∈ Finset.range j, X ^ i := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma rescaledMomentPair_nonneg (A : FeatureScaling) {q ν s r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r) (α : ℝ) (k : ℕ) :
    0 ≤ (rescaledMomentPair A q ν s r α k).1 ∧
      0 ≤ (rescaledMomentPair A q ν s r α k).2 := by
  have hb0 : 0 ≤ rareVar q := by rw [rareVar_def]; exact mul_nonneg hq0 (sub_nonneg.mpr hq1)
  have hD : 0 ≤ rareDiagMultiplier (rareVar q) α :=
    rareDiagMultiplier_nonneg hb0 (rareVar_le_quarter q) α
  induction k with
  | zero => simp only [rescaledMomentPair_zero]; exact ⟨by linarith, hr⟩
  | succ k ih =>
      rw [rescaledMomentPair_succ]
      rcases ih with ⟨hG, hH⟩
      refine ⟨by positivity, ?_⟩
      dsimp only
      have h1 : 0 ≤ rareDiagMultiplier (rareVar q) α * (rescaledMomentPair A q ν s r α k).2 :=
        mul_nonneg hD hH
      have h2 : 0 ≤ rareVar q * α ^ 2 * ((rescaledMomentPair A q ν s r α k).1 + ν) := by
        have : 0 ≤ (rescaledMomentPair A q ν s r α k).1 + ν := add_nonneg hG hν
        positivity
      exact add_nonneg h1 h2

lemma deterministicRareRisk_nonneg (A : FeatureScaling) {q σSq s r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hσ : 0 ≤ σSq) (hs : 0 ≤ s) (hr : 0 ≤ r) (α : ℝ) (k : ℕ) :
    0 ≤ deterministicRareRisk A q σSq s r α k := by
  rw [deterministicRareRisk_def]
  obtain ⟨hG, hH⟩ := rescaledMomentPair_nonneg A hq0 hq1 hσ hs hr α k
  have hw : 0 ≤ rareWeight q := rareWeight_nonneg q
  positivity

lemma rescaledMomentPair_mono_init (A : FeatureScaling) {q ν s₁ s₂ r₁ r₂ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs : s₁ ≤ s₂) (hr : r₁ ≤ r₂) (α : ℝ) (k : ℕ) :
    (rescaledMomentPair A q ν s₁ r₁ α k).1 ≤ (rescaledMomentPair A q ν s₂ r₂ α k).1 ∧
      (rescaledMomentPair A q ν s₁ r₁ α k).2 ≤ (rescaledMomentPair A q ν s₂ r₂ α k).2 := by
  have hb0 : 0 ≤ rareVar q := by rw [rareVar_def]; exact mul_nonneg hq0 (sub_nonneg.mpr hq1)
  have hD : 0 ≤ rareDiagMultiplier (rareVar q) α :=
    rareDiagMultiplier_nonneg hb0 (rareVar_le_quarter q) α
  induction k with
  | zero => simp only [rescaledMomentPair_zero]; exact ⟨by linarith, hr⟩
  | succ k ih =>
      rw [rescaledMomentPair_succ, rescaledMomentPair_succ]
      rcases ih with ⟨ihG, ihH⟩
      dsimp only
      refine ⟨?_, ?_⟩
      · have hsq1 : 0 ≤ (1 - commonStep q α A) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ (commonStep q α A) ^ 2 * rareVar q := by positivity
        nlinarith
      · have hba : 0 ≤ rareVar q * α ^ 2 := by positivity
        nlinarith

lemma deterministicRareRisk_mono_init (A : FeatureScaling) {q σSq s₁ s₂ r₁ r₂ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs : s₁ ≤ s₂) (hr : r₁ ≤ r₂) (α : ℝ) (k : ℕ) :
    deterministicRareRisk A q σSq s₁ r₁ α k ≤ deterministicRareRisk A q σSq s₂ r₂ α k := by
  rw [deterministicRareRisk_def, deterministicRareRisk_def]
  obtain ⟨hG, hH⟩ := rescaledMomentPair_mono_init A hq0 hq1 hs hr α k
  have hw : 0 ≤ rareWeight q := rareWeight_nonneg q
  nlinarith

lemma rescaledMomentPair_smul (A : FeatureScaling) (q c ν s r α : ℝ) (k : ℕ) :
    rescaledMomentPair A q (c * ν) (c * s) (c * r) α k =
      (c * (rescaledMomentPair A q ν s r α k).1,
        c * (rescaledMomentPair A q ν s r α k).2) := by
  induction k with
  | zero => simp only [rescaledMomentPair_zero, mul_div_assoc]
  | succ k ih =>
      rw [rescaledMomentPair_succ, rescaledMomentPair_succ, ih]
      ext <;> simp only [] <;> ring

lemma deterministicRareRisk_smul (A : FeatureScaling) (q c σSq s r α : ℝ) (k : ℕ) :
    deterministicRareRisk A q (c * σSq) (c * s) (c * r) α k =
      c * deterministicRareRisk A q σSq s r α k := by
  rw [deterministicRareRisk_def, deterministicRareRisk_def, rescaledMomentPair_smul]
  dsimp only; ring

private lemma riskSet_nonempty (A : FeatureScaling) (q σSq s r : ℝ) (M : ℕ)
    (S : Set ℝ) (h0 : (0 : ℝ) ∈ S) :
    {x : ℝ | ∃ α ∈ S, ∃ k ≤ M, x = deterministicRareRisk A q σSq s r α k}.Nonempty :=
  ⟨deterministicRareRisk A q σSq s r 0 0, 0, h0, 0, Nat.zero_le M, rfl⟩

private lemma riskSet_bddBelow (A : FeatureScaling) {q σSq s r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hσ : 0 ≤ σSq) (hs : 0 ≤ s) (hr : 0 ≤ r) (M : ℕ)
    (S : Set ℝ) :
    BddBelow {x : ℝ | ∃ α ∈ S, ∃ k ≤ M, x = deterministicRareRisk A q σSq s r α k} :=
  ⟨0, fun _ ⟨α, _, k, _, h⟩ ↦ h ▸ deterministicRareRisk_nonneg A hq0 hq1 hσ hs hr α k⟩

private lemma sInf_risk_smul (A : FeatureScaling) {q c σSq s r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 ≤ c) (hσ : 0 ≤ σSq) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (M : ℕ) (S : Set ℝ) (h0 : (0 : ℝ) ∈ S) :
    sInf {x : ℝ | ∃ α ∈ S, ∃ k ≤ M,
        x = deterministicRareRisk A q (c * σSq) (c * s) (c * r) α k} =
      c * sInf {x : ℝ | ∃ α ∈ S, ∃ k ≤ M, x = deterministicRareRisk A q σSq s r α k} := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul]
    have hbdd0 := riskSet_bddBelow A hq0 hq1 le_rfl le_rfl le_rfl M S
    apply le_antisymm
    · refine csInf_le hbdd0 ⟨0, h0, 0, Nat.zero_le M, ?_⟩
      simpa using (deterministicRareRisk_smul A q 0 σSq s r 0 0).symm
    · refine le_csInf (riskSet_nonempty A q 0 0 0 M S h0) ?_
      rintro _ ⟨α, -, k, -, rfl⟩
      exact deterministicRareRisk_nonneg A hq0 hq1 le_rfl le_rfl le_rfl α k
  · have hbdd := riskSet_bddBelow A hq0 hq1 hσ hs hr M S
    have hbdd_c := riskSet_bddBelow A hq0 hq1 (mul_nonneg hc hσ) (mul_nonneg hc hs)
      (mul_nonneg hc hr) M S
    apply le_antisymm
    · rw [← div_le_iff₀' hc_pos]
      refine le_csInf (riskSet_nonempty A q σSq s r M S h0) ?_
      rintro _ ⟨α, hα, k, hk, rfl⟩
      rw [div_le_iff₀' hc_pos]
      have hle := csInf_le hbdd_c ⟨α, hα, k, hk, rfl⟩
      rwa [deterministicRareRisk_smul] at hle
    · refine le_csInf (riskSet_nonempty A q (c * σSq) (c * s) (c * r) M S h0) ?_
      rintro _ ⟨α, hα, k, hk, rfl⟩
      rw [deterministicRareRisk_smul]
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨α, hα, k, hk, rfl⟩) hc

lemma deterministicOracleRisk_smul (A : FeatureScaling) {q c σSq s r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 ≤ c) (hσ : 0 ≤ σSq) (hs : 0 ≤ s) (hr : 0 ≤ r) (M : ℕ) :
    deterministicOracleRisk A q (c * σSq) (c * s) (c * r) M =
      c * deterministicOracleRisk A q σSq s r M := by
  rw [deterministicOracleRisk_def, deterministicOracleRisk_def]
  exact sInf_risk_smul A hq0 hq1 hc hσ hs hr M (Set.Ici 0) le_rfl

lemma deterministicStableOracleRisk_smul (A : FeatureScaling) {q c σSq s r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 ≤ c) (hσ : 0 ≤ σSq) (hs : 0 ≤ s) (hr : 0 ≤ r) (M : ℕ) :
    deterministicStableOracleRisk A q (c * σSq) (c * s) (c * r) M =
      c * deterministicStableOracleRisk A q σSq s r M := by
  rw [deterministicStableOracleRisk_def, deterministicStableOracleRisk_def]
  exact sInf_risk_smul A hq0 hq1 hc hσ hs hr M (Set.Ico 0 (commonBlockStabRate 1 A q))
    ⟨le_rfl, commonBlockStabRate_pos_uncond 1 A q⟩

lemma deterministicOracleRisk_le_deterministicStableOracleRisk (A : FeatureScaling)
    {q σSq s r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hσ : 0 ≤ σSq) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (M : ℕ) :
    deterministicOracleRisk A q σSq s r M ≤ deterministicStableOracleRisk A q σSq s r M := by
  rw [deterministicOracleRisk_def, deterministicStableOracleRisk_def]
  have hbdd : BddBelow
      {x : ℝ | ∃ α ≥ 0, ∃ k ≤ M, x = deterministicRareRisk A q σSq s r α k} :=
    ⟨0, by rintro _ ⟨α, -, k, -, rfl⟩; exact deterministicRareRisk_nonneg A hq0 hq1 hσ hs hr α k⟩
  apply le_csInf
  · exact ⟨_, 0, ⟨le_rfl, commonBlockStabRate_pos_uncond 1 A q⟩, 0, Nat.zero_le M, rfl⟩
  · rintro _ ⟨α, hα, k, hk, rfl⟩; exact csInf_le hbdd ⟨α, hα.1, k, hk, rfl⟩

/-! ### Elementary Exponential Inequalities -/

/-- For `x < 1`, `(1 - x) ^ M ≥ exp(-M x / (1 - x))`. -/
lemma one_sub_pow_ge_exp {x : ℝ} (hx1 : x < 1) (M : ℕ) :
    Real.exp (-((M : ℝ) * x / (1 - x))) ≤ (1 - x) ^ M := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  have hadd : (1 - x)⁻¹ = x / (1 - x) + 1 := by field_simp [hpos.ne']; ring
  have hexp : (1 - x)⁻¹ ≤ Real.exp (x / (1 - x)) := by
    rw [hadd]; exact Real.add_one_le_exp (x / (1 - x))
  have hstep : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (inv_pos.mpr hpos) hexp
    rwa [inv_inv] at hinv
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hstep M
  rw [← Real.exp_nat_mul] at hpow
  have hmul : (M : ℝ) * (-(x / (1 - x))) = -((M : ℝ) * x / (1 - x)) := by ring
  rwa [hmul] at hpow

/-- For `y ≤ 1`, `(1 - y) ^ M ≤ exp(-M y)`. -/
lemma one_sub_pow_le_exp {y : ℝ} (hy : y ≤ 1) (M : ℕ) :
    (1 - y) ^ M ≤ Real.exp (-((M : ℝ) * y)) := by
  have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hy) h1 M
  rw [← Real.exp_nat_mul] at hpow
  have hmul : (M : ℝ) * (-y) = -((M : ℝ) * y) := by ring
  rwa [hmul] at hpow

/-! ### Helper Bounds for Grid Terms -/

private lemma grid_partition_of_Icc {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∃ j : Fin 4096, (j.1 : ℝ) / 4096 ≤ α ∧ α ≤ ((j.1 : ℝ) + 1) / 4096 := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · refine ⟨⟨4095, by norm_num⟩, by norm_num, by norm_num⟩
  · have hprod_nn : 0 ≤ 4096 * α := by positivity
    have hprod_lt : 4096 * α < (4096 : ℕ) := by norm_num; linarith
    let n : ℕ := Nat.floor (4096 * α)
    have hn_le : (n : ℝ) ≤ 4096 * α := Nat.floor_le hprod_nn
    have hn_lt_succ : 4096 * α < (n : ℝ) + 1 := Nat.lt_floor_add_one (4096 * α)
    have hn_lt : n < 4096 := (Nat.floor_lt hprod_nn).mpr hprod_lt
    refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩ <;> dsimp only <;> linarith

private lemma rareDecayPoly_mono {b x y : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 16)
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    rareDecayPoly b x ≤ rareDecayPoly b y := by
  rw [rareDecayPoly_def, rareDecayPoly_def]
  have hdiff : y * (2 - y + 3 * b * y) - x * (2 - x + 3 * b * x) =
      (y - x) * (2 - (1 - 3 * b) * (x + y)) := by ring
  have h1 : 0 ≤ y - x := sub_nonneg.mpr hxy
  have h2 : 0 ≤ 2 - (1 - 3 * b) * (x + y) := by
    have hx_le : x ≤ 1 := hxy.trans hy1
    have h3b0 : 0 ≤ 1 - 3 * b := by linarith
    have hsum : x + y ≤ 2 := by linarith
    nlinarith
  linarith [mul_nonneg h1 h2]

private lemma rareDecayPoly_bounds {b a : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 16)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ rareDecayPoly b a ∧ b * rareDecayPoly b a ≤ 19 / 256 := by
  have h0 : 0 ≤ rareDecayPoly b a := by
    simpa [rareDecayPoly_def] using rareDecayPoly_mono hb0 hb1 le_rfl ha0 ha1
  have h1 : rareDecayPoly b a ≤ rareDecayPoly b 1 := rareDecayPoly_mono hb0 hb1 ha0 ha1 le_rfl
  rw [rareDecayPoly_def b 1] at h1
  have h1_val : (1 : ℝ) * (2 - 1 + 3 * b * 1) = 1 + 3 * b := by ring
  rw [h1_val] at h1
  have h19 : rareDecayPoly b a ≤ 19 / 16 := by linarith
  exact ⟨h0, by nlinarith⟩

private lemma rareNoiseCoeff_mono_a {q x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 16)
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    rareNoiseCoeff q x ≤ rareNoiseCoeff q y := by
  obtain ⟨hb0, hb1⟩ := rareVar_bounds_of_le hq0 hq1
  have hw : 0 ≤ rareWeight q := rareWeight_nonneg q
  have hd1x : 0 < 2 - x + 3 * rareVar q * x := by nlinarith
  have hd1y : 0 < 2 - y + 3 * rareVar q * y := by nlinarith
  have ht1 : rareWeight q * x / (2 - x + 3 * rareVar q * x) ≤
      rareWeight q * y / (2 - y + 3 * rareVar q * y) := by
    rw [div_le_div_iff₀ hd1x hd1y]
    have hdiff : rareWeight q * y * (2 - x + 3 * rareVar q * x) -
        rareWeight q * x * (2 - y + 3 * rareVar q * y) = 2 * rareWeight q * (y - x) := by ring
    nlinarith
  have ht2 : x / (8 - x) ≤ y / (8 - y) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  rw [rareNoiseCoeff_def, rareNoiseCoeff_def]
  exact add_le_add ht1 ht2

private lemma rareExpBound_antitone_a {q τ x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 16)
    (hτ0 : 0 ≤ τ) (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    rareExpBound q τ y ≤ rareExpBound q τ x := by
  obtain ⟨hb0, hb1⟩ := rareVar_bounds_of_le hq0 hq1
  have hdx := rareDecayPoly_bounds hb0 hb1 hx0 (hxy.trans hy1)
  have hdy := rareDecayPoly_bounds hb0 hb1 (hx0.trans hxy) hy1
  have hdxy : rareDecayPoly (rareVar q) x ≤ rareDecayPoly (rareVar q) y :=
    rareDecayPoly_mono hb0 hb1 hx0 hxy hy1
  have hdenx : 0 < 1 - rareVar q * rareDecayPoly (rareVar q) x := by linarith [hdx.2]
  have hdeny : 0 < 1 - rareVar q * rareDecayPoly (rareVar q) y := by linarith [hdy.2]
  have hfrac : rareDecayPoly (rareVar q) x / (1 - rareVar q * rareDecayPoly (rareVar q) x) ≤
      rareDecayPoly (rareVar q) y / (1 - rareVar q * rareDecayPoly (rareVar q) y) := by
    rw [div_le_div_iff₀ hdenx hdeny]; nlinarith
  rw [rareExpBound_def, rareExpBound_def, Real.exp_le_exp, neg_le_neg_iff]
  have hleft : τ * rareDecayPoly (rareVar q) x / (1 - rareVar q * rareDecayPoly (rareVar q) x) =
      τ * (rareDecayPoly (rareVar q) x / (1 - rareVar q * rareDecayPoly (rareVar q) x)) := by ring
  have hright : τ * rareDecayPoly (rareVar q) y / (1 - rareVar q * rareDecayPoly (rareVar q) y) =
      τ * (rareDecayPoly (rareVar q) y / (1 - rareVar q * rareDecayPoly (rareVar q) y)) := by ring
  rw [hleft, hright]
  exact mul_le_mul_of_nonneg_left hfrac hτ0

lemma rareExpBound_le_one {q τ a : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 16)
    (hτ0 : 0 ≤ τ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 < rareExpBound q τ a ∧ rareExpBound q τ a ≤ 1 := by
  obtain ⟨hb0, hb1⟩ := rareVar_bounds_of_le hq0 hq1
  have hd := rareDecayPoly_bounds hb0 hb1 ha0 ha1
  have hden : 0 < 1 - rareVar q * rareDecayPoly (rareVar q) a := by linarith [hd.2]
  have harg : 0 ≤ τ * rareDecayPoly (rareVar q) a / (1 - rareVar q * rareDecayPoly (rareVar q) a) :=
    div_nonneg (mul_nonneg hτ0 hd.1) hden.le
  rw [rareExpBound_def]
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩

private lemma commonNoiseCoeff_mono_a {q x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 16)
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    commonNoiseCoeff q x ≤ commonNoiseCoeff q y := by
  obtain ⟨hb0, hb1⟩ := rareVar_bounds_of_le hq0 hq1
  have hw : 0 ≤ rareWeight q := rareWeight_nonneg q
  rw [commonNoiseCoeff_def, commonNoiseCoeff_def, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  have hdiff : rareWeight q * y * (2 * (2 - rareVar q * x)) -
      rareWeight q * x * (2 * (2 - rareVar q * y)) = 4 * rareWeight q * (y - x) := by ring
  nlinarith

private lemma commonExpBound_antitone_a {q τ x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 16)
    (hτ0 : 0 ≤ τ) (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    commonExpBound q τ y ≤ commonExpBound q τ x := by
  obtain ⟨hb0, hb1⟩ := rareVar_bounds_of_le hq0 hq1
  rw [commonExpBound_def, commonExpBound_def, Real.exp_le_exp, neg_le_neg_iff,
    div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith

lemma commonExpBound_le_one {q τ a : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 16)
    (hτ0 : 0 ≤ τ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 < commonExpBound q τ a ∧ commonExpBound q τ a ≤ 1 := by
  obtain ⟨hb0, hb1⟩ := rareVar_bounds_of_le hq0 hq1
  have hden : 0 < 1 - rareVar q * a := by nlinarith
  have harg : 0 ≤ 2 * τ * a / (1 - rareVar q * a) := div_nonneg (by positivity) hden.le
  rw [commonExpBound_def]
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩

/-! ### Finite-Prevalence Trajectory Bounds (Appendix A.3–A.4) -/

/-- For dominant rare signal (`r = 1`, `s ≥ 0`), unscaled SGD rare-subgroup risk is bounded below by
`L_R(q, τ)` for every nonnegative rate `α ≥ 0` and every stopping time `k ≤ M`. -/
theorem deterministicRareRisk_unscaled_ge_finiteLowerR {q τ s α : ℝ} {M k : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 16) (hτ1 : 1 ≤ τ) (hτM : τ = (M : ℝ) * rareVar q)
    (hs : 0 ≤ s) (hα : 0 ≤ α) (hk : k ≤ M) :
    finiteLowerR q τ ≤ deterministicRareRisk .unscaled q 1 s 1 α k := by
  obtain ⟨hb0, hb1⟩ := rareVar_pos_and_le hq0 hq1
  have hw0 : 0 ≤ rareWeight q := rareWeight_nonneg q
  have hD0 : 0 ≤ rareDiagMultiplier (rareVar q) α :=
    rareDiagMultiplier_nonneg hb0.le (by linarith) α
  rcases le_or_gt 1 α with hα1 | hα1
  · let mb : ℝ := 1 / (1 + 3 * rareVar q)
    have hden : 0 < 1 + 3 * rareVar q := by positivity
    have hH_ge : ∀ j : ℕ, mb ≤ (rescaledMomentPair .unscaled q 1 s 1 α j).2 := by
      intro j
      induction j with
      | zero =>
          simp only [rescaledMomentPair_zero, mb]
          rw [one_div, inv_le_one₀ hden]; linarith
      | succ j ih =>
          rw [rescaledMomentPair_succ]; dsimp only
          have hGj : 0 ≤ (rescaledMomentPair .unscaled q 1 s 1 α j).1 :=
            (rescaledMomentPair_nonneg .unscaled hq0.le (by linarith) zero_le_one hs zero_le_one
              α j).1
          have hstep1 : rareDiagMultiplier (rareVar q) α * mb + rareVar q * α ^ 2 ≤
              rareDiagMultiplier (rareVar q) α * (rescaledMomentPair .unscaled q 1 s 1 α j).2 +
                rareVar q * α ^ 2 * ((rescaledMomentPair .unscaled q 1 s 1 α j).1 + 1) := by
            nlinarith [mul_nonneg hb0.le (sq_nonneg α)]
          have hdiff : rareDiagMultiplier (rareVar q) α * mb + rareVar q * α ^ 2 - mb =
              2 * rareVar q * α * (α - 1) / (1 + 3 * rareVar q) := by
            dsimp only [mb]; rw [rareDiagMultiplier_def]; field_simp [hden.ne']; ring
          have hnum : 0 ≤ 2 * rareVar q * α * (α - 1) := by
            have : 0 ≤ α - 1 := sub_nonneg.mpr hα1
            positivity
          linarith [div_nonneg hnum hden.le]
    have hGk : 0 ≤ (rescaledMomentPair .unscaled q 1 s 1 α k).1 :=
      (rescaledMomentPair_nonneg .unscaled hq0.le (by linarith) zero_le_one hs zero_le_one
        α k).1
    have hfloor : rareLargeRateFloor q ≤ deterministicRareRisk .unscaled q 1 s 1 α k := by
      rw [rareLargeRateFloor_def, deterministicRareRisk_def]
      have hmb : rareWeight q / (2 * (1 + 3 * rareVar q)) = rareWeight q * mb / 2 := by
        dsimp only [mb]; field_simp [hden.ne']
      rw [hmb]
      have hHk := hH_ge k
      nlinarith
    exact (min_le_left _ _).trans hfloor
  · have hα_le1 : α ≤ 1 := hα1.le
    let b := rareVar q; let w := rareWeight q
    let A : ℝ := (1 - α / 4) ^ 2; let D : ℝ := rareDiagMultiplier b α
    have hA0 : 0 ≤ A := sq_nonneg _
    have hDA : A ≤ D := by
      have hid : D - A = (1 - 4 * b) * α / 16 * (8 + (12 * b - 1) * α) := by
        dsimp only [D, A]; rw [rareDiagMultiplier_def]; ring
      have h1 : 0 ≤ 1 - 4 * b := by linarith
      have h2 : 0 ≤ 8 + (12 * b - 1) * α := by nlinarith
      linarith [show 0 ≤ D - A by rw [hid]; positivity]
    have hD1 : D ≤ 1 := by
      dsimp only [D]; rw [rareDiagMultiplier_def]
      linarith [mul_nonneg (mul_nonneg hb0.le hα) (by nlinarith : 0 ≤ 2 - α + 3 * b * α)]
    have hG_rec : ∀ j : ℕ,
        (α ^ 2 / 16) * (∑ i ∈ Finset.range j, A ^ i) ≤
          (rescaledMomentPair .unscaled q 1 s 1 α j).1 := by
      intro j
      induction j with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, rescaledMomentPair_zero]
                linarith
      | succ j ih =>
          rw [rescaledMomentPair_succ, commonStep_unscaled, Finset.sum_range_succ', pow_zero,
            sum_range_pow_succ]
          have hHj : 0 ≤ (rescaledMomentPair .unscaled q 1 s 1 α j).2 :=
            (rescaledMomentPair_nonneg .unscaled hq0.le (by linarith) zero_le_one hs zero_le_one
              α j).2
          have hA_eq : (1 - α / 4) ^ 2 = A := rfl
          rw [hA_eq]
          have hc : 0 ≤ (α / 4) ^ 2 * b * (rescaledMomentPair .unscaled q 1 s 1 α j).2 := by
            positivity
          have hmul : (α ^ 2 / 16) * (A * ∑ i ∈ Finset.range j, A ^ i + 1) =
              A * ((α ^ 2 / 16) * ∑ i ∈ Finset.range j, A ^ i) + α ^ 2 / 16 := by ring
          rw [hmul]; nlinarith [show (α / 4) ^ 2 * 1 = α ^ 2 / 16 by ring]
    have hH_rec : ∀ j : ℕ,
        D ^ j + (b * α ^ 2) * (∑ i ∈ Finset.range j, D ^ i) ≤
          (rescaledMomentPair .unscaled q 1 s 1 α j).2 := by
      intro j
      induction j with
      | zero => simp [rescaledMomentPair_zero]
      | succ j ih =>
          rw [rescaledMomentPair_succ, Finset.sum_range_succ', pow_zero, sum_range_pow_succ]
          dsimp only
          have hGj : 0 ≤ (rescaledMomentPair .unscaled q 1 s 1 α j).1 :=
            (rescaledMomentPair_nonneg .unscaled hq0.le (by linarith) zero_le_one hs zero_le_one
              α j).1
          have hstep : D * (rescaledMomentPair .unscaled q 1 s 1 α j).2 + b * α ^ 2 ≤
              D * (rescaledMomentPair .unscaled q 1 s 1 α j).2 +
                b * α ^ 2 * ((rescaledMomentPair .unscaled q 1 s 1 α j).1 + 1) := by
            nlinarith [mul_nonneg hb0.le (sq_nonneg α)]
          have hmul : D ^ (j + 1) + (b * α ^ 2) * (D * ∑ i ∈ Finset.range j, D ^ i + 1) =
              D * (D ^ j + (b * α ^ 2) * ∑ i ∈ Finset.range j, D ^ i) + b * α ^ 2 := by ring
          rw [hmul]; nlinarith [hD0]
    have hG_bound : (α / (8 - α)) * (1 - D ^ k) ≤
        (rescaledMomentPair .unscaled q 1 s 1 α k).1 := by
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · simpa using hG_rec k
      · have hAlt : A < 1 := by dsimp only [A]; nlinarith
        have h1A_eq : 1 - A = α * (8 - α) / 16 := by dsimp only [A]; ring
        have hgeom : (∑ i ∈ Finset.range k, A ^ i) = (1 - A ^ k) / (1 - A) :=
          geom_sum_one_sub hAlt.ne k
        have hA_pow : A ^ k ≤ D ^ k := pow_le_pow_left₀ hA0 hDA k
        have h8pos : 0 < 8 - α := by linarith
        have hstep1 : (α / (8 - α)) * (1 - D ^ k) ≤ (α / (8 - α)) * (1 - A ^ k) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hA_pow 1) (div_nonneg hα (by linarith))
        have hstep2 :
            (α / (8 - α)) * (1 - A ^ k) = (α ^ 2 / 16) * (∑ i ∈ Finset.range k, A ^ i) := by
          rw [hgeom, h1A_eq]; field_simp [hα_pos.ne', h8pos.ne']
        exact hstep1.trans (hstep2.symm ▸ hG_rec k)
    have hH_bound : D ^ k + (α / (2 - α + 3 * b * α)) * (1 - D ^ k) ≤
        (rescaledMomentPair .unscaled q 1 s 1 α k).2 := by
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · simpa [D, rareDiagMultiplier_def] using hH_rec k
      · have hb_ne : b ≠ 0 := hb0.ne'
        have hden_pos : 0 < 2 - α + 3 * b * α := by nlinarith
        have h1D_eq : 1 - D = b * α * (2 - α + 3 * b * α) := by
          dsimp only [D]; rw [rareDiagMultiplier_def]; ring
        have h1D_pos : 0 < 1 - D := by rw [h1D_eq]; positivity
        have hDlt : D < 1 := by linarith
        have hgeom : (∑ i ∈ Finset.range k, D ^ i) = (1 - D ^ k) / (1 - D) :=
          geom_sum_one_sub hDlt.ne k
        have hstep : (α / (2 - α + 3 * b * α)) * (1 - D ^ k) =
            (b * α ^ 2) * (∑ i ∈ Finset.range k, D ^ i) := by
          rw [hgeom, h1D_eq]; field_simp [hb_ne, hα_pos.ne', hden_pos.ne']
        linarith [hH_rec k]
    have hrisk_z : (w * D ^ k + rareNoiseCoeff q α * (1 - D ^ k)) / 2 ≤
        deterministicRareRisk .unscaled q 1 s 1 α k := by
      rw [deterministicRareRisk_def, rareNoiseCoeff_def]
      set Gk := (rescaledMomentPair .unscaled q 1 s 1 α k).1
      set Hk := (rescaledMomentPair .unscaled q 1 s 1 α k).2
      have hG : (α / (8 - α)) * (1 - D ^ k) ≤ Gk := hG_bound
      have hH : D ^ k + (α / (2 - α + 3 * b * α)) * (1 - D ^ k) ≤ Hk := hH_bound
      have hcomb : w * D ^ k + (w * α / (2 - α + 3 * b * α) + α / (8 - α)) * (1 - D ^ k) =
          (α / (8 - α)) * (1 - D ^ k) + w * (D ^ k + (α / (2 - α + 3 * b * α)) * (1 - D ^ k)) := by
        ring
      rw [hcomb]; nlinarith
    have hDM_le_Dk : D ^ M ≤ D ^ k := pow_le_pow_of_le_one hD0 hD1 hk
    have hDk_le1 : D ^ k ≤ 1 := pow_le_one₀ hD0 hD1
    have hDM_ge_exp : rareExpBound q τ α ≤ D ^ M := by
      have hbd := rareDecayPoly_bounds hb0.le hb1 hα hα_le1
      have hbx_lt : b * rareDecayPoly b α < 1 := by linarith [hbd.2]
      have hpow := one_sub_pow_ge_exp hbx_lt M
      have hD_eq : 1 - b * rareDecayPoly b α = D := by
        dsimp only [D]; rw [rareDiagMultiplier_def, rareDecayPoly_def]; ring
      rw [hD_eq] at hpow
      have hexp_eq : -((M : ℝ) * (b * rareDecayPoly b α) / D) =
          -(τ * rareDecayPoly b α / (1 - b * rareDecayPoly b α)) := by rw [← hD_eq, hτM]; ring
      rwa [hexp_eq, ← rareExpBound_def] at hpow
    have hcap : rareLowerTerm q τ α α ≤ (w * D ^ k + rareNoiseCoeff q α * (1 - D ^ k)) / 2 := by
      rw [rareLowerTerm_def, cappedRareNoiseCoeff_def]
      have hmin_eq : min w (rareNoiseCoeff q α) +
          (w - min w (rareNoiseCoeff q α)) * rareExpBound q τ α =
          min w (rareNoiseCoeff q α + (w - rareNoiseCoeff q α) * rareExpBound q τ α) := by
        have hle1 : rareExpBound q τ α ≤ 1 :=
          (rareExpBound_le_one hq0.le hq1 (by linarith) hα hα_le1).2
        rcases le_total w (rareNoiseCoeff q α) with hw_le | hc_le
        · rw [min_eq_left hw_le, min_eq_left (by nlinarith)]; ring
        · rw [min_eq_right hc_le, min_eq_right (by nlinarith)]
      rw [hmin_eq]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply min_le_iff.mpr
      rcases le_total w (rareNoiseCoeff q α) with hw_le | hc_le
      · left; have h1m : 0 ≤ 1 - D ^ k := sub_nonneg.mpr hDk_le1; nlinarith
      · right
        have hw_c : 0 ≤ w - rareNoiseCoeff q α := sub_nonneg.mpr hc_le
        have hrew : w * D ^ k + rareNoiseCoeff q α * (1 - D ^ k) =
            rareNoiseCoeff q α + (w - rareNoiseCoeff q α) * D ^ k := by ring
        rw [hrew]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hDM_ge_exp.trans hDM_le_Dk) hw_c) _
    obtain ⟨j, hj0, hj1⟩ := grid_partition_of_Icc hα hα_le1
    have hj0_nn : 0 ≤ (j.1 : ℝ) / 4096 := by positivity
    have hj1_le1 : ((j.1 : ℝ) + 1) / 4096 ≤ 1 := by
      have : (j.1 : ℝ) + 1 ≤ 4096 := by exact_mod_cast j.isLt
      linarith
    have hcoeff_mono : cappedRareNoiseCoeff q ((j.1 : ℝ) / 4096) ≤ cappedRareNoiseCoeff q α := by
      rw [cappedRareNoiseCoeff_def, cappedRareNoiseCoeff_def]
      exact min_le_min_left _ (rareNoiseCoeff_mono_a hq0.le hq1 hj0_nn hj0 hα_le1)
    have hexp_mono : rareExpBound q τ (((j.1 : ℝ) + 1) / 4096) ≤ rareExpBound q τ α :=
      rareExpBound_antitone_a hq0.le hq1 (by linarith) hα hj1 hj1_le1
    have hgrid_le : rareLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096) ≤
        rareLowerTerm q τ α α := by
      rw [rareLowerTerm_def, rareLowerTerm_def]
      set n0 := cappedRareNoiseCoeff q ((j.1 : ℝ) / 4096)
      set n1 := cappedRareNoiseCoeff q α
      set z0 := rareExpBound q τ (((j.1 : ℝ) + 1) / 4096)
      set z1 := rareExpBound q τ α
      have hz0_le1 : z0 ≤ 1 :=
        (rareExpBound_le_one hq0.le hq1 (by linarith) (by positivity) hj1_le1).2
      have h1m : 0 ≤ 1 - z0 := sub_nonneg.mpr hz0_le1
      have hw_diff : 0 ≤ w - n1 := by
        dsimp only [n1]; rw [cappedRareNoiseCoeff_def]; exact sub_nonneg.mpr (min_le_left _ _)
      have hstep1 : n0 + (w - n0) * z0 ≤ n1 + (w - n1) * z0 := by
        have : n0 * (1 - z0) ≤ n1 * (1 - z0) := mul_le_mul_of_nonneg_right hcoeff_mono h1m
        linarith
      have hstep2 : n1 + (w - n1) * z0 ≤ n1 + (w - n1) * z1 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hexp_mono hw_diff) n1
      linarith
    have hinf : finiteLowerR q τ ≤
        rareLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096) :=
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
    exact hinf.trans (hgrid_le.trans (hcap.trans hrisk_z))

/-- The candidate standardized rate `α_S = 2 / (τ + 4)` lies in `[0, 1]` for `τ ≥ 0`. -/
lemma alphaS_mem_Icc {τ : ℝ} (hτ : 0 ≤ τ) : alphaS τ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [alphaS_def]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by linarith)]; linarith

/-- For dominant rare signal (`0 ≤ s ≤ 1/100`, `0 ≤ r ≤ 1`), standardized SGD at `α_S = 2 / (τ + 4)`
and full budget `k = M` has rare-subgroup risk at most `V_S(q, τ)`. -/
theorem deterministicRareRisk_standardized_le_finiteUpperS {q τ s r : ℝ} {M : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 16) (hτ1 : 1 ≤ τ) (hτM : τ = (M : ℝ) * rareVar q)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 100) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    deterministicRareRisk .standardized q 1 s r (alphaS τ) M ≤ finiteUpperS q τ := by
  obtain ⟨hb0, hb1⟩ := rareVar_pos_and_le hq0 hq1
  have hw0 : 0 ≤ rareWeight q := rareWeight_nonneg q
  let α : ℝ := alphaS τ
  have hα0 : 0 < α := by dsimp only [α]; rw [alphaS_def]; positivity
  have hα1 : α ≤ 2 / 5 := by
    dsimp only [α]; rw [alphaS_def, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  let b := rareVar q
  let w := rareWeight q
  let ρ : ℝ := 1 - b * α * (2 - (1 - q) * α)
  have h2qa : 0 < 2 - (1 - q) * α := by nlinarith
  have h1ρ_eq : 1 - ρ = b * α * (2 - (1 - q) * α) := by dsimp only [ρ]; ring
  have hρ_lt1 : ρ < 1 := by
    have hpos : 0 < b * α * (2 - (1 - q) * α) := by positivity
    linarith
  have hρ_pos : 0 < ρ := by
    have hprod : b * α * (2 - (1 - q) * α) ≤ 1 / 20 := by
      have : b * α ≤ (1 / 16) * (2 / 5) := mul_le_mul hb1 hα1 hα0.le (by norm_num)
      nlinarith
    linarith
  let W : ℕ → ℝ := fun j ↦
    (rescaledMomentPair .standardized q 1 s r α j).1 +
      w * (rescaledMomentPair .standardized q 1 s r α j).2
  have hW_rec : ∀ j : ℕ, W (j + 1) ≤ ρ * W j + b * α ^ 2 * (1 - q) := by
    intro j
    dsimp only [W]
    rw [rescaledMomentPair_succ, commonStep_standardized]
    set Gj := (rescaledMomentPair .standardized q 1 s r α j).1
    set Hj := (rescaledMomentPair .standardized q 1 s r α j).2
    have hGj : 0 ≤ Gj :=
      (rescaledMomentPair_nonneg .standardized hq0.le (by linarith) zero_le_one hs0 hr0 α j).1
    have hHj : 0 ≤ Hj :=
      (rescaledMomentPair_nonneg .standardized hq0.le (by linarith) zero_le_one hs0 hr0 α j).2
    have hcoefG : (1 - b * α) ^ 2 + w * b * α ^ 2 = ρ := by
      dsimp only [ρ, b, w]; rw [rareVar_def, rareWeight_def]; ring
    have hcoefH : ρ * w - (w * rareDiagMultiplier b α + b ^ 3 * α ^ 2) =
        2 * w * b * q * (1 - 2 * q) * α ^ 2 := by
      dsimp only [ρ, b, w]; rw [rareDiagMultiplier_def, rareVar_def, rareWeight_def]; ring
    have hcoefH_le : (b * α) ^ 2 * b + w * rareDiagMultiplier b α ≤ ρ * w := by
      have hpos : 0 ≤ 2 * w * b * q * (1 - 2 * q) * α ^ 2 := by
        have : 0 ≤ 1 - 2 * q := by linarith
        positivity
      linarith
    have hconst : (b * α) ^ 2 * 1 + w * (b * α ^ 2) * 1 = b * α ^ 2 * (1 - q) := by
      dsimp only [b, w]; rw [rareVar_def, rareWeight_def]; ring
    have hexpand :
        (1 - b * α) ^ 2 * Gj + (b * α) ^ 2 * b * Hj + (b * α) ^ 2 * 1 +
            w * (rareDiagMultiplier b α * Hj + b * α ^ 2 * (Gj + 1)) =
          ((1 - b * α) ^ 2 + w * b * α ^ 2) * Gj +
            ((b * α) ^ 2 * b + w * rareDiagMultiplier b α) * Hj +
            ((b * α) ^ 2 * 1 + w * (b * α ^ 2) * 1) := by ring
    change (1 - b * α) ^ 2 * Gj + (b * α) ^ 2 * b * Hj + (b * α) ^ 2 * 1 +
        w * (rareDiagMultiplier b α * Hj + b * α ^ 2 * (Gj + 1)) ≤ _
    rw [hexpand, hcoefG, hconst]
    nlinarith
  have hW_geom : ∀ j : ℕ,
      W j ≤ ρ ^ j * W 0 + b * α ^ 2 * (1 - q) * ∑ i ∈ Finset.range j, ρ ^ i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        have hstep := hW_rec j
        have hmul : ρ * W j ≤
            ρ * (ρ ^ j * W 0 + b * α ^ 2 * (1 - q) * ∑ i ∈ Finset.range j, ρ ^ i) :=
          mul_le_mul_of_nonneg_left ih hρ_pos.le
        rw [Finset.sum_range_succ', pow_zero, sum_range_pow_succ]
        linarith [show ρ ^ (j + 1) * W 0 = ρ * (ρ ^ j * W 0) by ring]
  have hgeom : b * α ^ 2 * (1 - q) * ∑ i ∈ Finset.range M, ρ ^ i = plateauS q τ * (1 - ρ ^ M) := by
    have hb_ne : b ≠ 0 := hb0.ne'
    rw [geom_sum_one_sub hρ_lt1.ne M, h1ρ_eq]
    have hp : plateauS q τ = α * (1 - q) / (2 - (1 - q) * α) := rfl
    rw [hp]
    field_simp [hb_ne, hα0.ne', h2qa.ne']
  have hW_M : W M ≤ plateauS q τ + (w + 1 / 400 - plateauS q τ) * ρ ^ M := by
    have h0 := hW_geom M
    rw [hgeom] at h0
    have hW0 : W 0 ≤ w + 1 / 400 := by
      dsimp only [W]; rw [rescaledMomentPair_zero]; nlinarith
    have h1 : ρ ^ M * W 0 ≤ ρ ^ M * (w + 1 / 400) :=
      mul_le_mul_of_nonneg_left hW0 (pow_nonneg hρ_pos.le M)
    linarith
  have hρM_exp : ρ ^ M ≤ Real.exp (-τ * α * (2 - (1 - q) * α)) := by
    have hpow := one_sub_pow_le_exp (y := b * α * (2 - (1 - q) * α)) (by linarith) M
    have hρ_eq : 1 - b * α * (2 - (1 - q) * α) = ρ := rfl
    rw [hρ_eq] at hpow
    have harg : -((M : ℝ) * (b * α * (2 - (1 - q) * α))) = -τ * α * (2 - (1 - q) * α) := by
      rw [hτM]; ring
    rwa [harg] at hpow
  have hcoef_pos : 0 ≤ w + 1 / 400 - plateauS q τ := by
    have hp_le : plateauS q τ ≤ 1 / 4 := by
      rw [plateauS_def, alphaS_def]
      have hτ4 : τ + 4 ≠ 0 := by linarith
      have hden_pos : 0 < τ + 3 + q := by linarith
      have h2eq : 2 - (1 - q) * (2 / (τ + 4)) = 2 * (τ + 3 + q) / (τ + 4) := by
        field_simp [hτ4]; ring
      rw [h2eq]
      have h4 : 2 / (τ + 4) * (1 - q) / (2 * (τ + 3 + q) / (τ + 4)) =
          (1 - q) / (τ + 3 + q) := by
        field_simp [hτ4, hden_pos.ne']
      rw [h4, div_le_iff₀ hden_pos]; nlinarith
    have hw_ge : 225 / 256 ≤ w := by dsimp only [w]; rw [rareWeight_def]; nlinarith
    linarith
  have hfinal : W M / 2 ≤ finiteUpperS q τ := by
    rw [finiteUpperS_def]
    have hmul : (w + 1 / 400 - plateauS q τ) * ρ ^ M ≤
        (w + 1 / 400 - plateauS q τ) * Real.exp (-τ * α * (2 - (1 - q) * α)) :=
      mul_le_mul_of_nonneg_left hρM_exp hcoef_pos
    linarith
  simpa [deterministicRareRisk_def, W, w, α] using hfinal

/-- The common-signal lower bound `L_C(q, τ)` is always at most `1 / 8`. -/
lemma finiteLowerC_le_eighth {q τ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 16) (hτ0 : 0 ≤ τ) :
    finiteLowerC q τ ≤ 1 / 8 := by
  have hle := Finset.inf'_le (s := (Finset.univ : Finset (Fin 4096)))
    (f := fun j ↦ commonLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096))
    (Finset.mem_univ ⟨0, by norm_num⟩)
  rw [← finiteLowerC_def] at hle
  have hterm : commonLowerTerm q τ 0 (1 / 4096) ≤ 1 / 8 := by
    rw [commonLowerTerm_def, cappedCommonNoiseCoeff_def, commonNoiseCoeff_def]
    simp only [mul_zero, zero_div]
    rw [min_eq_right (by norm_num), zero_add, sub_zero]
    have hexp1 : commonExpBound q τ (1 / 4096) ≤ 1 :=
      (commonExpBound_le_one hq0 hq1 hτ0 (by norm_num) (by norm_num)).2
    linarith
  refine hle.trans ?_
  simpa using hterm

/-- For dominant common signal (`s = 1`, `r ≥ 0`), standardized SGD rare-subgroup risk is bounded
below by `L_C(q, τ)` for every nonnegative rate `α ≥ 0` and every stopping time `k ≤ M`. -/
theorem deterministicRareRisk_standardized_ge_finiteLowerC {q τ r α : ℝ} {M k : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 16) (hτ1 : 1 ≤ τ) (hτM : τ = (M : ℝ) * rareVar q)
    (hr : 0 ≤ r) (hα : 0 ≤ α) (hk : k ≤ M) :
    finiteLowerC q τ ≤ deterministicRareRisk .standardized q 1 1 r α k := by
  obtain ⟨hb0, hb1⟩ := rareVar_pos_and_le hq0 hq1
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ1
  have hw0 : 0 ≤ rareWeight q := rareWeight_nonneg q
  let b := rareVar q; have hb_ne : b ≠ 0 := hb0.ne'; let w := rareWeight q
  let A : ℝ := (1 - b * α) ^ 2; let D : ℝ := rareDiagMultiplier b α
  have hA0 : 0 ≤ A := sq_nonneg _
  have hDA : A ≤ D := by
    have hid : D - A = b * α ^ 2 * (1 - 4 * b) := by
      dsimp only [D, A]; rw [rareDiagMultiplier_def]; ring
    have h1 : 0 ≤ 1 - 4 * b := by linarith only [hb1]
    linarith only [show 0 ≤ D - A by rw [hid]; positivity]
  have hG_rec : ∀ j : ℕ, A ^ j / 4 ≤ (rescaledMomentPair .standardized q 1 1 r α j).1 := by
    intro j
    induction j with
    | zero => simp [rescaledMomentPair_zero]
    | succ j ih =>
        rw [rescaledMomentPair_succ, commonStep_standardized]; dsimp only
        have hHj : 0 ≤ (rescaledMomentPair .standardized q 1 1 r α j).2 :=
          (rescaledMomentPair_nonneg .standardized hq0.le (by linarith only [hq1]) zero_le_one
            zero_le_one hr α j).2
        have hA_eq : (1 - b * α) ^ 2 = A := rfl
        have hb_eq : rareVar q = b := rfl
        rw [hb_eq, hA_eq, show A ^ (j + 1) / 4 = A * (A ^ j / 4) by ring]
        have hadd : 0 ≤ (b * α) ^ 2 * b * (rescaledMomentPair .standardized q 1 1 r α j).2 +
            (b * α) ^ 2 * 1 := by positivity
        linarith only [mul_le_mul_of_nonneg_left ih hA0, hadd]
  have hH_rec : ∀ j : ℕ,
      (b * α ^ 2) * (∑ i ∈ Finset.range j, A ^ i) ≤
        (rescaledMomentPair .standardized q 1 1 r α j).2 := by
    intro j
    induction j with
    | zero => simpa [rescaledMomentPair_zero] using hr
    | succ j ih =>
        rw [rescaledMomentPair_succ, Finset.sum_range_succ', pow_zero, sum_range_pow_succ]
        dsimp only
        have hGj : 0 ≤ (rescaledMomentPair .standardized q 1 1 r α j).1 :=
          (rescaledMomentPair_nonneg .standardized hq0.le (by linarith only [hq1]) zero_le_one
            zero_le_one hr α j).1
        have hHj : 0 ≤ (rescaledMomentPair .standardized q 1 1 r α j).2 :=
          (rescaledMomentPair_nonneg .standardized hq0.le (by linarith only [hq1]) zero_le_one
            zero_le_one hr α j).2
        have hmul : (b * α ^ 2) * (A * ∑ i ∈ Finset.range j, A ^ i + 1) =
            A * ((b * α ^ 2) * ∑ i ∈ Finset.range j, A ^ i) + b * α ^ 2 := by ring
        rw [hmul]
        have hb_mul : b * α ^ 2 ≤ b * α ^ 2 *
            ((rescaledMomentPair .standardized q 1 1 r α j).1 + 1) :=
          le_mul_of_one_le_right (by positivity) (by linarith only [hGj])
        exact add_le_add
          ((mul_le_mul_of_nonneg_left ih hA0).trans (mul_le_mul_of_nonneg_right hDA hHj)) hb_mul
  have hLC_eighth : finiteLowerC q τ ≤ 1 / 8 := finiteLowerC_le_eighth hq0.le hq1 hτ0
  rcases le_or_gt 1 α with hα1 | hα1
  · rcases le_or_gt 1 A with hA_ge1 | hA_lt1
    · have hAk_ge1 : 1 ≤ A ^ k := one_le_pow₀ hA_ge1
      have hGk : 1 / 4 ≤ (rescaledMomentPair .standardized q 1 1 r α k).1 := by
        linarith only [hG_rec k, hAk_ge1]
      have hHk : 0 ≤ (rescaledMomentPair .standardized q 1 1 r α k).2 :=
        (rescaledMomentPair_nonneg .standardized hq0.le (by linarith only [hq1]) zero_le_one
          zero_le_one hr α k).2
      have hrisk : 1 / 8 ≤ deterministicRareRisk .standardized q 1 1 r α k := by
        rw [deterministicRareRisk_def]; linarith only [hGk, mul_nonneg hw0 hHk]
      exact hLC_eighth.trans hrisk
    · have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
      have h2ba_pos : 0 < 2 - b * α := by
        have hlt : |1 - b * α| < 1 := by rw [← sq_lt_one_iff_abs_lt_one]; exact hA_lt1
        linarith only [(abs_lt.mp hlt).1]
      have h1A_eq : 1 - A = b * α * (2 - b * α) := by dsimp only [A]; ring
      have hgeom : (∑ i ∈ Finset.range k, A ^ i) = (1 - A ^ k) / (1 - A) :=
        geom_sum_one_sub hA_lt1.ne k
      have hH_geom : (α / (2 - b * α)) * (1 - A ^ k) ≤
          (rescaledMomentPair .standardized q 1 1 r α k).2 := by
        have h := hH_rec k; rw [hgeom, h1A_eq] at h
        have heq : b * α ^ 2 * ((1 - A ^ k) / (b * α * (2 - b * α))) =
            (α / (2 - b * α)) * (1 - A ^ k) := by
          field_simp [hb_ne, hα_pos.ne', h2ba_pos.ne']
        linarith only [h, heq]
      have hrisk : A ^ k / 8 + (w * α / (2 * (2 - b * α))) * (1 - A ^ k) ≤
          deterministicRareRisk .standardized q 1 1 r α k := by
        rw [deterministicRareRisk_def]
        have hcomb : A ^ k / 8 + (w * α / (2 * (2 - b * α))) * (1 - A ^ k) =
            (A ^ k / 4 + w * ((α / (2 - b * α)) * (1 - A ^ k))) / 2 := by
          field_simp [h2ba_pos.ne']; ring
        rw [hcomb]
        exact div_le_div_of_nonneg_right
          (add_le_add (hG_rec k) (mul_le_mul_of_nonneg_left hH_geom hw0)) (by norm_num)
      have hAk_le1 : A ^ k ≤ 1 := pow_le_one₀ hA0 hA_lt1.le
      have hcoef_ge : 1 / 8 ≤ w * α / (2 * (2 - b * α)) := by
        have hw_ge : 225 / 256 ≤ w := by
          dsimp only [w]; rw [rareWeight_def]; nlinarith only [hq0, hq1]
        have h2b : 0 < 2 - b := by linarith only [hb1]
        have hstep1 : w / (2 * (2 - b)) ≤ w * α / (2 * (2 - b * α)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hdiff : w * α * (2 * (2 - b)) - w * (2 * (2 - b * α)) = 4 * w * (α - 1) := by ring
          have hsub : 0 ≤ 4 * w * (α - 1) :=
            mul_nonneg (mul_nonneg (by norm_num) hw0) (sub_nonneg.mpr hα1)
          linarith only [hdiff, hsub]
        have hstep2 : 1 / 8 ≤ w / (2 * (2 - b)) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hw_ge, hb0]
        exact hstep2.trans hstep1
      have hfinal : 1 / 8 ≤ A ^ k / 8 + (w * α / (2 * (2 - b * α))) * (1 - A ^ k) := by
        linarith only [mul_le_mul_of_nonneg_right hcoef_ge (sub_nonneg.mpr hAk_le1)]
      exact hLC_eighth.trans (hfinal.trans hrisk)
  · have hα_le1 : α ≤ 1 := hα1.le
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hA1 : A = 1 := by dsimp only [A]; ring
      have hGk : 1 / 4 ≤ (rescaledMomentPair .standardized q 1 1 r 0 k).1 := by
        simpa [hA1] using hG_rec k
      have hHk : 0 ≤ (rescaledMomentPair .standardized q 1 1 r 0 k).2 :=
        (rescaledMomentPair_nonneg .standardized hq0.le (by linarith only [hq1]) zero_le_one
          zero_le_one hr 0 k).2
      have hrisk : 1 / 8 ≤ deterministicRareRisk .standardized q 1 1 r 0 k := by
        rw [deterministicRareRisk_def]; linarith only [hGk, mul_nonneg hw0 hHk]
      exact hLC_eighth.trans hrisk
    · have hba_lt1 : b * α < 1 := by nlinarith only [hb0, hb1, hα_pos, hα_le1]
      have h2ba_pos : 0 < 2 - b * α := by linarith only [hba_lt1]
      have hAlt1 : A < 1 := by
        dsimp only [A]
        have hmul_pos : 0 < b * α * (2 - b * α) := mul_pos (mul_pos hb0 hα_pos) h2ba_pos
        linarith only [hmul_pos, show (1 - b * α) ^ 2 = 1 - b * α * (2 - b * α) by ring]
      have h1A_eq : 1 - A = b * α * (2 - b * α) := by dsimp only [A]; ring
      have hgeom : (∑ i ∈ Finset.range k, A ^ i) = (1 - A ^ k) / (1 - A) :=
        geom_sum_one_sub hAlt1.ne k
      have hH_geom : (α / (2 - b * α)) * (1 - A ^ k) ≤
          (rescaledMomentPair .standardized q 1 1 r α k).2 := by
        have h := hH_rec k; rw [hgeom, h1A_eq] at h
        have heq : b * α ^ 2 * ((1 - A ^ k) / (b * α * (2 - b * α))) =
            (α / (2 - b * α)) * (1 - A ^ k) := by
          field_simp [hb_ne, hα_pos.ne', h2ba_pos.ne']
        linarith only [h, heq]
      have hrisk_A : commonNoiseCoeff q α * (1 - A ^ k) + A ^ k / 8 ≤
          deterministicRareRisk .standardized q 1 1 r α k := by
        rw [deterministicRareRisk_def, commonNoiseCoeff_def]
        have hcomb : (w * α / (2 * (2 - b * α))) * (1 - A ^ k) + A ^ k / 8 =
            (A ^ k / 4 + w * ((α / (2 - b * α)) * (1 - A ^ k))) / 2 := by
          field_simp [h2ba_pos.ne']; ring
        rw [hcomb]
        exact div_le_div_of_nonneg_right
          (add_le_add (hG_rec k) (mul_le_mul_of_nonneg_left hH_geom hw0)) (by norm_num)
      have hAM_le_Ak : A ^ M ≤ A ^ k := pow_le_pow_of_le_one hA0 hAlt1.le hk
      have hAk_le1 : A ^ k ≤ 1 := pow_le_one₀ hA0 hAlt1.le
      have hAM_ge_exp : commonExpBound q τ α ≤ A ^ M := by
        have hpow := one_sub_pow_ge_exp hba_lt1 (2 * M)
        have hA_pow : ((1 - b * α) ^ 2) ^ M = (1 - b * α) ^ (2 * M) := by
          rw [← pow_mul, mul_comm]
        rw [← hA_pow] at hpow
        have hexp_eq : -(((2 * M : ℕ) : ℝ) * (b * α) / (1 - b * α)) =
            -(2 * τ * α / (1 - b * α)) := by push_cast; rw [hτM]; ring
        rwa [hexp_eq, ← commonExpBound_def] at hpow
      have hcap : commonLowerTerm q τ α α ≤ commonNoiseCoeff q α * (1 - A ^ k) + A ^ k / 8 := by
        rw [commonLowerTerm_def, cappedCommonNoiseCoeff_def]
        have hmin_eq : min (1 / 8 : ℝ) (commonNoiseCoeff q α) +
            (1 / 8 - min (1 / 8 : ℝ) (commonNoiseCoeff q α)) * commonExpBound q τ α =
            min (1 / 8 : ℝ)
              (commonNoiseCoeff q α + (1 / 8 - commonNoiseCoeff q α) * commonExpBound q τ α) := by
          have hexp1 : commonExpBound q τ α ≤ 1 :=
            (commonExpBound_le_one hq0.le hq1 hτ0 hα hα_le1).2
          rcases le_total (1 / 8 : ℝ) (commonNoiseCoeff q α) with h18_le | hc_le
          · have h1m : 0 ≤ 1 - commonExpBound q τ α := sub_nonneg.mpr hexp1
            rw [min_eq_left h18_le, min_eq_left (by nlinarith only [h18_le, h1m])]; ring
          · have hc0 : 0 ≤ 1 / 8 - commonNoiseCoeff q α := sub_nonneg.mpr hc_le
            rw [min_eq_right hc_le, min_eq_right (by nlinarith only [hc0, hexp1])]
        rw [hmin_eq]; apply min_le_iff.mpr
        rcases le_total (1 / 8 : ℝ) (commonNoiseCoeff q α) with h18_le | hc_le
        · left; nlinarith only [h18_le, sub_nonneg.mpr hAk_le1]
        · right
          have hc18 : 0 ≤ 1 / 8 - commonNoiseCoeff q α := sub_nonneg.mpr hc_le
          have hrew : commonNoiseCoeff q α * (1 - A ^ k) + A ^ k / 8 =
              commonNoiseCoeff q α + (1 / 8 - commonNoiseCoeff q α) * A ^ k := by ring
          rw [hrew]
          exact add_le_add_right (mul_le_mul_of_nonneg_left (hAM_ge_exp.trans hAM_le_Ak) hc18) _
      obtain ⟨j, hj0, hj1⟩ := grid_partition_of_Icc hα hα_le1
      have hj0_nn : 0 ≤ (j.1 : ℝ) / 4096 := by positivity
      have hj1_le1 : ((j.1 : ℝ) + 1) / 4096 ≤ 1 := by
        have : (j.1 : ℝ) + 1 ≤ 4096 := by exact_mod_cast j.isLt
        linarith only [this]
      have hcoeff_mono :
          cappedCommonNoiseCoeff q ((j.1 : ℝ) / 4096) ≤ cappedCommonNoiseCoeff q α := by
        rw [cappedCommonNoiseCoeff_def, cappedCommonNoiseCoeff_def]
        exact min_le_min_left _ (commonNoiseCoeff_mono_a hq0.le hq1 hj0_nn hj0 hα_le1)
      have hexp_mono : commonExpBound q τ (((j.1 : ℝ) + 1) / 4096) ≤ commonExpBound q τ α :=
        commonExpBound_antitone_a hq0.le hq1 hτ0 hα hj1 hj1_le1
      have hgrid_le : commonLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096) ≤
          commonLowerTerm q τ α α := by
        rw [commonLowerTerm_def, commonLowerTerm_def]
        set p0 := cappedCommonNoiseCoeff q ((j.1 : ℝ) / 4096)
        set p1 := cappedCommonNoiseCoeff q α
        set z0 := commonExpBound q τ (((j.1 : ℝ) + 1) / 4096)
        set z1 := commonExpBound q τ α
        have hz0_le1 : z0 ≤ 1 :=
          (commonExpBound_le_one hq0.le hq1 hτ0 (by positivity) hj1_le1).2
        have hp1_le : p1 ≤ 1 / 8 := by
          dsimp only [p1]; rw [cappedCommonNoiseCoeff_def]; exact min_le_left _ _
        have hstep1 : p0 + (1 / 8 - p0) * z0 ≤ p1 + (1 / 8 - p1) * z0 := by
          linarith only [mul_le_mul_of_nonneg_right hcoeff_mono (sub_nonneg.mpr hz0_le1)]
        have hstep2 : p1 + (1 / 8 - p1) * z0 ≤ p1 + (1 / 8 - p1) * z1 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_mono (sub_nonneg.mpr hp1_le))
        exact hstep1.trans hstep2
      have hinf : finiteLowerC q τ ≤
          commonLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096) := by
        rw [finiteLowerC_def]; exact Finset.inf'_le _ (Finset.mem_univ j)
      exact hinf.trans (hgrid_le.trans (hcap.trans hrisk_A))

/-- The candidate unscaled rate `α_U = 8 b / τ` lies in `[0, 1]` when `0 < q ≤ 1/16`, `1 ≤ τ`. -/
lemma alphaU_mem_Icc {q τ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 16) (hτ1 : 1 ≤ τ) :
    alphaU q τ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hb0, hb1⟩ := rareVar_pos_and_le hq0 hq1
  rw [alphaU_def]; refine ⟨by positivity, ?_⟩
  rw [div_le_one (by linarith only [hτ1])]; linarith only [hb1, hτ1]

/-- For dominant common signal (`0 ≤ s ≤ 1`, `0 ≤ r ≤ 1/100`), unscaled SGD at `α_U = 8 b / τ`
and full budget `k = M` has rare-subgroup risk at most `V_U(q, τ)`. -/
theorem deterministicRareRisk_unscaled_le_finiteUpperU {q τ s r : ℝ} {M : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 16) (hτ1 : 1 ≤ τ) (hτM : τ = (M : ℝ) * rareVar q)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 100) :
    deterministicRareRisk .unscaled q 1 s r (alphaU q τ) M ≤ finiteUpperU q τ := by
  obtain ⟨hb0, hb1⟩ := rareVar_pos_and_le hq0 hq1
  have hτ0 : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  have hw0 : 0 ≤ rareWeight q := rareWeight_nonneg q
  let α : ℝ := alphaU q τ
  have hα0 : 0 < α := by dsimp only [α]; rw [alphaU_def]; positivity
  have hα_le_half : α ≤ 1 / 2 := by
    dsimp only [α]; rw [alphaU_def, div_le_iff₀ hτ0]; linarith only [hb1, hτ1]
  let b := rareVar q; let w := rareWeight q; let u : ℝ := α / 4
  have hu0 : 0 < u := by dsimp only [u]; positivity
  have hu_le : u ≤ 1 / 8 := by dsimp only [u]; linarith only [hα_le_half]
  let A : ℝ := (1 - u) ^ 2
  have hA0 : 0 < A := sq_pos_of_pos (by linarith only [hu_le])
  have hAlt : A < 1 := by
    have hmul : 0 < u * (2 - u) := mul_pos hu0 (by linarith only [hu_le])
    linarith only [hmul, show A = 1 - u * (2 - u) by dsimp only [A]; ring]
  have h1A_pos : 0 < 1 - A := sub_pos.mpr hAlt
  have h2u_pos : 0 < 2 - α / 4 := by linarith only [hα_le_half]
  have h1A_eq : 1 - A = α * (2 - α / 4) / 4 := by dsimp only [A, u]; ring
  let G : ℝ := gainG q τ
  have hG0 : 0 < G := by dsimp only [G]; rw [gainG_def]; exact div_pos hα0 h2u_pos
  have hG_le : G ≤ 4 / 15 := by
    dsimp only [G]; rw [gainG_def, div_le_iff₀ h2u_pos]; linarith only [hα_le_half]
  have hu2_div : u ^ 2 / (1 - A) = G / 4 := by
    dsimp only [G]; rw [gainG_def, h1A_eq]
    have : u = α / 4 := rfl
    rw [this]; field_simp [hα0.ne', h2u_pos.ne']; ring
  have hG_div : (b * α ^ 2 / 4) / (1 - A) = b * α / (2 - α / 4) := by
    rw [h1A_eq]; field_simp [hα0.ne', h2u_pos.ne']
  let Hseq : ℕ → ℝ := fun j ↦ (rescaledMomentPair .unscaled q 1 s r α j).2
  let Hmax : ℝ := (Finset.range (M + 1)).sup' (by simp) Hseq
  have hHmax_ge : ∀ j ≤ M, Hseq j ≤ Hmax := fun j hj ↦
    Finset.le_sup' Hseq (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hHmax0 : 0 ≤ Hmax :=
    (rescaledMomentPair_nonneg .unscaled hq0.le (by linarith only [hq1])
      zero_le_one hs0 hr0 α 0).2.trans (hHmax_ge 0 (Nat.zero_le M))
  have hG_bound : ∀ j ≤ M,
      (rescaledMomentPair .unscaled q 1 s r α j).1 ≤
        A ^ j / 4 + (G / 4) * (1 + b * Hmax) := by
    intro j hjM
    have hrec : ∀ n ≤ M,
        (rescaledMomentPair .unscaled q 1 s r α n).1 ≤
          A ^ n * (s / 4) + u ^ 2 * (1 + b * Hmax) * ∑ i ∈ Finset.range n, A ^ i := by
      intro n hnM
      induction n with
      | zero => simp [rescaledMomentPair_zero]
      | succ n ih =>
          have ih' := ih (Nat.le_of_succ_le hnM)
          rw [rescaledMomentPair_succ, commonStep_unscaled, Finset.sum_range_succ', pow_zero,
            sum_range_pow_succ]
          have hHn : Hseq n ≤ Hmax := hHmax_ge n (Nat.le_of_succ_le hnM)
          have hA_eq : (1 - α / 4) ^ 2 = A := rfl
          have hu_eq : α / 4 = u := rfl
          have hb_eq : rareVar q = b := rfl
          rw [hA_eq, hu_eq, hb_eq]
          have h1 : A * (rescaledMomentPair .unscaled q 1 s r α n).1 + u ^ 2 * b * Hseq n +
              u ^ 2 * 1 ≤ A * (rescaledMomentPair .unscaled q 1 s r α n).1 +
              u ^ 2 * (1 + b * Hmax) :=
            by linarith only [mul_le_mul_of_nonneg_left hHn (mul_nonneg (sq_nonneg u) hb0.le)]
          have h2 : A * (rescaledMomentPair .unscaled q 1 s r α n).1 + u ^ 2 * (1 + b * Hmax) ≤
              A * (A ^ n * (s / 4) + u ^ 2 * (1 + b * Hmax) * ∑ i ∈ Finset.range n, A ^ i) +
                u ^ 2 * (1 + b * Hmax) :=
            add_le_add (mul_le_mul_of_nonneg_left ih' hA0.le) le_rfl
          have heq : A * (A ^ n * (s / 4) + u ^ 2 * (1 + b * Hmax) * ∑ i ∈ Finset.range n, A ^ i) +
              u ^ 2 * (1 + b * Hmax) =
              A ^ (n + 1) * (s / 4) +
                u ^ 2 * (1 + b * Hmax) * (A * ∑ i ∈ Finset.range n, A ^ i + 1) := by ring
          exact h1.trans (h2.trans heq.le)
    have h0 := hrec j hjM
    have hs4 : A ^ j * (s / 4) ≤ A ^ j / 4 := by
      linarith only [mul_le_mul_of_nonneg_left (by linarith only [hs1] : s / 4 ≤ 1 / 4)
        (pow_nonneg hA0.le j)]
    have hsum_le : ∑ i ∈ Finset.range j, A ^ i ≤ 1 / (1 - A) := by
      rw [geom_sum_one_sub hAlt.ne j]
      exact div_le_div_of_nonneg_right (by linarith only [pow_nonneg hA0.le j]) h1A_pos.le
    have h1bH : 0 ≤ 1 + b * Hmax := add_nonneg zero_le_one (mul_nonneg hb0.le hHmax0)
    have hmul_sum : u ^ 2 * (1 + b * Hmax) * ∑ i ∈ Finset.range j, A ^ i ≤
        u ^ 2 * (1 + b * Hmax) * (1 / (1 - A)) :=
      mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (sq_nonneg u) h1bH)
    have heq2 : u ^ 2 * (1 + b * Hmax) * (1 / (1 - A)) = (G / 4) * (1 + b * Hmax) := by
      rw [← hu2_div]; ring
    linarith only [h0, hs4, hmul_sum, heq2]
  have hD_le1 : rareDiagMultiplier b α ≤ 1 := by
    rw [rareDiagMultiplier_def]
    have hpos : 0 ≤ 2 - α + 3 * b * α := by nlinarith only [hb0, hα0, hα_le_half]
    have hprod : 0 ≤ b * α * (2 - α + 3 * b * α) := mul_nonneg (mul_nonneg hb0.le hα0.le) hpos
    linarith only [hprod]
  have hH_step : ∀ j < M,
      Hseq (j + 1) ≤ Hseq j + b * α ^ 2 * (A ^ j / 4 + 1 + (G / 4) * (1 + b * Hmax)) := by
    intro j hjM
    dsimp only [Hseq]
    rw [rescaledMomentPair_succ]; dsimp only
    have hHj0 : 0 ≤ Hseq j :=
      (rescaledMomentPair_nonneg .unscaled hq0.le (by linarith only [hq1]) zero_le_one hs0 hr0 α
        j).2
    have hDH : rareDiagMultiplier b α * Hseq j ≤ Hseq j := mul_le_of_le_one_left hHj0 hD_le1
    have hGj := hG_bound j hjM.le
    have hG_add : b * α ^ 2 * ((rescaledMomentPair .unscaled q 1 s r α j).1 + 1) ≤
        b * α ^ 2 * (A ^ j / 4 + 1 + (G / 4) * (1 + b * Hmax)) := by
      have hinc : (rescaledMomentPair .unscaled q 1 s r α j).1 + 1 ≤
          A ^ j / 4 + 1 + (G / 4) * (1 + b * Hmax) := by
        linarith only [hGj]
      exact mul_le_mul_of_nonneg_left hinc (by positivity)
    exact add_le_add hDH hG_add
  have hH_sum : ∀ j ≤ M,
      Hseq j ≤ 1 / 100 + b * α / (2 - α / 4) +
        τ * α ^ 2 * (1 + G / 4) + (τ * b * α ^ 2 * G / 4) * Hmax := by
    intro j hjM
    have htel : ∀ n ≤ M,
        Hseq n ≤ Hseq 0 +
          b * α ^ 2 * ∑ i ∈ Finset.range n, (A ^ i / 4 + 1 + (G / 4) * (1 + b * Hmax)) := by
      intro n hnM
      induction n with
      | zero => simp
      | succ n ih =>
          have ih' := ih (Nat.le_of_succ_le hnM)
          have hstep := hH_step n (Nat.lt_of_succ_le hnM)
          rw [Finset.sum_range_succ, mul_add]
          linarith only [ih', hstep]
    have h0 := htel j hjM
    have hH0 : Hseq 0 ≤ 1 / 100 := by
      dsimp only [Hseq]; rw [rescaledMomentPair_zero]; exact hr1
    have hsum_split :
        b * α ^ 2 * ∑ i ∈ Finset.range j, (A ^ i / 4 + 1 + (G / 4) * (1 + b * Hmax)) =
          (b * α ^ 2 / 4) * ∑ i ∈ Finset.range j, A ^ i +
            (j : ℝ) * b * α ^ 2 * (1 + (G / 4) * (1 + b * Hmax)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        Finset.sum_const, Finset.card_range, ← Finset.sum_div, nsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [hsum_split] at h0
    have hA_term : (b * α ^ 2 / 4) * ∑ i ∈ Finset.range j, A ^ i ≤ b * α / (2 - α / 4) := by
      have hsum_le : ∑ i ∈ Finset.range j, A ^ i ≤ 1 / (1 - A) := by
        rw [geom_sum_one_sub hAlt.ne j]
        exact div_le_div_of_nonneg_right
          (by linarith only [pow_nonneg hA0.le j]) h1A_pos.le
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ b * α ^ 2 / 4)
      have heq : (b * α ^ 2 / 4) * (1 / (1 - A)) = b * α / (2 - α / 4) := by
        rw [← hG_div]; ring
      linarith only [hmul, heq]
    have hj_le_M : (j : ℝ) * b ≤ τ := by
      rw [hτM]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjM) hb0.le
    have hconst_nn : 0 ≤ α ^ 2 * (1 + (G / 4) * (1 + b * Hmax)) := by
      have h1bH : 0 ≤ 1 + (G / 4) * (1 + b * Hmax) :=
        add_nonneg zero_le_one
          (mul_nonneg (div_nonneg hG0.le (by norm_num))
            (add_nonneg zero_le_one (mul_nonneg hb0.le hHmax0)))
      exact mul_nonneg (sq_nonneg α) h1bH
    have hlin_term : (j : ℝ) * b * α ^ 2 * (1 + (G / 4) * (1 + b * Hmax)) ≤
        τ * α ^ 2 * (1 + G / 4) + (τ * b * α ^ 2 * G / 4) * Hmax := by
      have hring1 : (j : ℝ) * b * α ^ 2 * (1 + (G / 4) * (1 + b * Hmax)) =
          ((j : ℝ) * b) * (α ^ 2 * (1 + (G / 4) * (1 + b * Hmax))) := by ring
      have hring2 : τ * (α ^ 2 * (1 + (G / 4) * (1 + b * Hmax))) =
          τ * α ^ 2 * (1 + G / 4) + (τ * b * α ^ 2 * G / 4) * Hmax := by ring
      rw [hring1, ← hring2]
      exact mul_le_mul_of_nonneg_right hj_le_M hconst_nn
    linarith only [h0, hH0, hA_term, hlin_term]
  have hHmax_le_rhs :
      Hmax ≤ 1 / 100 + b * α / (2 - α / 4) +
        τ * α ^ 2 * (1 + G / 4) + (τ * b * α ^ 2 * G / 4) * Hmax := by
    dsimp only [Hmax]
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    exact hH_sum j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hfeedback_le : τ * b * α ^ 2 * G / 4 ≤ 1 / 960 := by
    have hτbα2 : τ * b * α ^ 2 ≤ 1 / 64 := by
      have heq : τ * b * α ^ 2 = 64 * b ^ 3 / τ := by
        dsimp only [α]; rw [alphaU_def]; field_simp [hτ0.ne']; ring
      rw [heq, div_le_iff₀ hτ0]
      have hb3 : b ^ 3 ≤ 1 / 4096 := by
        have := pow_le_pow_left₀ hb0.le hb1 3
        norm_num at this ⊢; exact this
      nlinarith only [hb3, hτ1]
    nlinarith only [hτbα2, hG0, hG_le]
  have hden_pos : 0 < 1 - τ * b * α ^ 2 * G / 4 := by linarith only [hfeedback_le]
  have hHmax_le : Hmax ≤ rareMaxBound q τ := by
    rw [rareMaxBound_def, le_div_iff₀ hden_pos]
    dsimp only [b, α, G] at hHmax_le_rhs ⊢
    have hmul_eq : (1 - τ * rareVar q * alphaU q τ ^ 2 * gainG q τ / 4) =
        1 - τ * rareVar q * alphaU q τ ^ 2 * gainG q τ / 4 := rfl
    linarith only [hHmax_le_rhs]
  have hAM_exp : A ^ M ≤ Real.exp (-4) := by
    have hpow := one_sub_pow_le_exp (y := u) (by linarith only [hu_le]) (2 * M)
    have hA_pow : ((1 - u) ^ 2) ^ M = (1 - u) ^ (2 * M) := by rw [← pow_mul, mul_comm]
    have hA_eq : (1 - u) ^ 2 = A := rfl
    rw [← hA_pow, hA_eq] at hpow
    have hM_ne : (M : ℝ) ≠ 0 := by
      intro hM0; rw [hM0, zero_mul] at hτM; linarith only [hτ1, hτM]
    have harg : -(((2 * M : ℕ) : ℝ) * u) = -4 := by
      push_cast; dsimp only [u, α]; rw [alphaU_def, hτM]; field_simp [hb0.ne', hM_ne]; ring
    rwa [harg] at hpow
  rw [deterministicRareRisk_def, finiteUpperU_def]
  have hGM := hG_bound M le_rfl
  have hHM : (rescaledMomentPair .unscaled q 1 s r α M).2 ≤ Hmax := hHmax_ge M le_rfl
  have hw_coef : 0 ≤ w / 2 + b * G / 8 := by positivity
  have hstep1 :
      ((rescaledMomentPair .unscaled q 1 s r α M).1 +
        w * (rescaledMomentPair .unscaled q 1 s r α M).2) / 2 ≤
        A ^ M / 8 + G / 8 + (w / 2 + b * G / 8) * Hmax := by
    have hsum := add_le_add hGM (mul_le_mul_of_nonneg_left hHM hw0)
    have heq : (A ^ M / 4 + (G / 4) * (1 + b * Hmax) + w * Hmax) / 2 =
        A ^ M / 8 + G / 8 + (w / 2 + b * G / 8) * Hmax := by ring
    exact (div_le_div_of_nonneg_right hsum (by norm_num)).trans_eq heq
  have hstep2 : A ^ M / 8 + G / 8 + (w / 2 + b * G / 8) * Hmax ≤
      Real.exp (-4) / 8 + G / 8 + (w / 2 + b * G / 8) * rareMaxBound q τ := by
    have hAM_div : A ^ M / 8 ≤ Real.exp (-4) / 8 := div_le_div_of_nonneg_right hAM_exp (by norm_num)
    exact add_le_add (add_le_add hAM_div le_rfl) (mul_le_mul_of_nonneg_left hHmax_le hw_coef)
  exact hstep1.trans hstep2

/-! ### Deterministic Oracle Gap Theorems -/

private lemma deterministic_rare_unit_gap {q s' : ℝ} {M : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 16) (hτ1 : 1 ≤ (M : ℝ) * rareVar q)
    (hs'0 : 0 ≤ s') (hs'1 : s' ≤ 1 / 100) :
    deltaRare q ((M : ℝ) * rareVar q) ≤
      deterministicOracleRisk .unscaled q 1 s' 1 M -
        deterministicStableOracleRisk .standardized q 1 s' 1 M := by
  let τ := (M : ℝ) * rareVar q
  have hU_ge : finiteLowerR q τ ≤ deterministicOracleRisk .unscaled q 1 s' 1 M := by
    rw [deterministicOracleRisk_def]
    refine le_csInf ⟨_, 0, le_rfl, 0, Nat.zero_le M, rfl⟩ ?_
    rintro _ ⟨α, hα, k, hk, rfl⟩
    exact deterministicRareRisk_unscaled_ge_finiteLowerR hq0 hq1 hτ1 rfl hs'0 hα hk
  have hS_le : deterministicStableOracleRisk .standardized q 1 s' 1 M ≤ finiteUpperS q τ := by
    rw [deterministicStableOracleRisk_def]
    have hbdd := riskSet_bddBelow .standardized hq0.le (by linarith only [hq1]) zero_le_one hs'0
      zero_le_one M (Set.Ico 0 (commonBlockStabRate 1 .standardized q))
    have hαS : alphaS τ ∈ Set.Ico (0 : ℝ) (commonBlockStabRate 1 .standardized q) :=
      Icc_zero_one_subset_Ico_commonBlockStabRate_one .standardized hq0.le
        (by linarith only [hq1]) (alphaS_mem_Icc (by linarith only [hτ1]))
    refine (csInf_le hbdd ⟨alphaS τ, hαS, M, le_rfl, rfl⟩).trans ?_
    exact deterministicRareRisk_standardized_le_finiteUpperS hq0 hq1 hτ1 rfl hs'0 hs'1
      zero_le_one le_rfl
  rw [deltaRare_def]
  linarith only [hU_ge, hS_le]

private lemma deterministic_common_unit_gap {q r' : ℝ} {M : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 16) (hτ1 : 1 ≤ (M : ℝ) * rareVar q)
    (hr'0 : 0 ≤ r') (hr'1 : r' ≤ 1 / 100) :
    deltaCommon q ((M : ℝ) * rareVar q) ≤
      deterministicOracleRisk .standardized q 1 1 r' M -
        deterministicStableOracleRisk .unscaled q 1 1 r' M := by
  let τ := (M : ℝ) * rareVar q
  have hS_ge : finiteLowerC q τ ≤ deterministicOracleRisk .standardized q 1 1 r' M := by
    rw [deterministicOracleRisk_def]
    refine le_csInf ⟨_, 0, le_rfl, 0, Nat.zero_le M, rfl⟩ ?_
    rintro _ ⟨α, hα, k, hk, rfl⟩
    exact deterministicRareRisk_standardized_ge_finiteLowerC hq0 hq1 hτ1 rfl hr'0 hα hk
  have hU_le : deterministicStableOracleRisk .unscaled q 1 1 r' M ≤ finiteUpperU q τ := by
    rw [deterministicStableOracleRisk_def]
    have hbdd := riskSet_bddBelow .unscaled hq0.le (by linarith only [hq1]) zero_le_one zero_le_one
      hr'0 M (Set.Ico 0 (commonBlockStabRate 1 .unscaled q))
    have hαU : alphaU q τ ∈ Set.Ico (0 : ℝ) (commonBlockStabRate 1 .unscaled q) :=
      Icc_zero_one_subset_Ico_commonBlockStabRate_one .unscaled hq0.le
        (by linarith only [hq1]) (alphaU_mem_Icc hq0 hq1 hτ1)
    refine (csInf_le hbdd ⟨alphaU q τ, hαU, M, le_rfl, rfl⟩).trans ?_
    exact deterministicRareRisk_unscaled_le_finiteUpperU hq0 hq1 hτ1 rfl zero_le_one le_rfl
      hr'0 hr'1
  rw [deltaCommon_def]
  linarith only [hS_ge, hU_le]

private lemma oracle_smul_rare (A : FeatureScaling) {q σSq s r : ℝ} (M : ℕ)
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 16) (hσ : 0 < σSq) (hs0 : 0 ≤ s) (hr : r = σSq) :
    deterministicOracleRisk A q σSq s r M =
      σSq * deterministicOracleRisk A q 1 (s / σSq) 1 M := by
  have heq : deterministicOracleRisk A q σSq s r M =
      deterministicOracleRisk A q (σSq * 1) (σSq * (s / σSq)) (σSq * 1) M := by
    rw [mul_one, mul_div_cancel₀ s hσ.ne', hr]
  rw [heq]
  exact deterministicOracleRisk_smul A hq0.le (by linarith only [hq1]) hσ.le zero_le_one
    (div_nonneg hs0 hσ.le) zero_le_one M

private lemma stable_smul_rare (A : FeatureScaling) {q σSq s r : ℝ} (M : ℕ)
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 16) (hσ : 0 < σSq) (hs0 : 0 ≤ s) (hr : r = σSq) :
    deterministicStableOracleRisk A q σSq s r M =
      σSq * deterministicStableOracleRisk A q 1 (s / σSq) 1 M := by
  have heq : deterministicStableOracleRisk A q σSq s r M =
      deterministicStableOracleRisk A q (σSq * 1) (σSq * (s / σSq)) (σSq * 1) M := by
    rw [mul_one, mul_div_cancel₀ s hσ.ne', hr]
  rw [heq]
  exact deterministicStableOracleRisk_smul A hq0.le (by linarith only [hq1]) hσ.le zero_le_one
    (div_nonneg hs0 hσ.le) zero_le_one M

private lemma oracle_smul_common (A : FeatureScaling) {q σSq s r : ℝ} (M : ℕ)
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 16) (hσ : 0 < σSq) (hs : s = σSq) (hr0 : 0 ≤ r) :
    deterministicOracleRisk A q σSq s r M =
      σSq * deterministicOracleRisk A q 1 1 (r / σSq) M := by
  have heq : deterministicOracleRisk A q σSq s r M =
      deterministicOracleRisk A q (σSq * 1) (σSq * 1) (σSq * (r / σSq)) M := by
    rw [mul_one, mul_div_cancel₀ r hσ.ne', hs]
  rw [heq]
  exact deterministicOracleRisk_smul A hq0.le (by linarith only [hq1]) hσ.le zero_le_one
    zero_le_one (div_nonneg hr0 hσ.le) M

private lemma stable_smul_common (A : FeatureScaling) {q σSq s r : ℝ} (M : ℕ)
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 16) (hσ : 0 < σSq) (hs : s = σSq) (hr0 : 0 ≤ r) :
    deterministicStableOracleRisk A q σSq s r M =
      σSq * deterministicStableOracleRisk A q 1 1 (r / σSq) M := by
  have heq : deterministicStableOracleRisk A q σSq s r M =
      deterministicStableOracleRisk A q (σSq * 1) (σSq * 1) (σSq * (r / σSq)) M := by
    rw [mul_one, mul_div_cancel₀ r hσ.ne', hs]
  rw [heq]
  exact deterministicStableOracleRisk_smul A hq0.le (by linarith only [hq1]) hσ.le zero_le_one
    zero_le_one (div_nonneg hr0 hσ.le) M

/-- Under dominant rare signal (`r = σSq`, `0 ≤ s ≤ σSq / 100`), `deterministicOracleRisk` for `U`
exceeds `deterministicOracleRisk` for `S` by at least `σSq * Δ_R(q, τ)`. -/
theorem deterministicOracleRisk_gap_rare {q σSq s r : ℝ} {M : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 16) (hσ : 0 < σSq)
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hs0 : 0 ≤ s) (hs1 : s ≤ σSq / 100) (hr : r = σSq) :
    σSq * deltaRare q ((M : ℝ) * rareVar q) ≤
      deterministicOracleRisk .unscaled q σSq s r M -
        deterministicOracleRisk .standardized q σSq s r M := by
  have hs'0 : 0 ≤ s / σSq := div_nonneg hs0 hσ.le
  have hs'1 : s / σSq ≤ 1 / 100 := (div_le_iff₀ hσ).mpr (by linarith only [hs1])
  have hgap := (deterministic_rare_unit_gap hq0 hq1 hτ1 hs'0 hs'1).trans
    (sub_le_sub_left (deterministicOracleRisk_le_deterministicStableOracleRisk .standardized
      hq0.le (by linarith only [hq1]) zero_le_one hs'0 zero_le_one M) _)
  rw [oracle_smul_rare .unscaled M hq0 hq1 hσ hs0 hr,
    oracle_smul_rare .standardized M hq0 hq1 hσ hs0 hr, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hgap hσ.le

/-- Stable-rate counterpart of `deterministicOracleRisk_gap_rare`. -/
theorem deterministicStableOracleRisk_gap_rare {q σSq s r : ℝ} {M : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 16) (hσ : 0 < σSq)
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hs0 : 0 ≤ s) (hs1 : s ≤ σSq / 100) (hr : r = σSq) :
    σSq * deltaRare q ((M : ℝ) * rareVar q) ≤
      deterministicStableOracleRisk .unscaled q σSq s r M -
        deterministicStableOracleRisk .standardized q σSq s r M := by
  have hs'0 : 0 ≤ s / σSq := div_nonneg hs0 hσ.le
  have hs'1 : s / σSq ≤ 1 / 100 := (div_le_iff₀ hσ).mpr (by linarith only [hs1])
  have hgap := (deterministic_rare_unit_gap hq0 hq1 hτ1 hs'0 hs'1).trans
    (sub_le_sub_right (deterministicOracleRisk_le_deterministicStableOracleRisk .unscaled
      hq0.le (by linarith only [hq1]) zero_le_one hs'0 zero_le_one M) _)
  rw [stable_smul_rare .unscaled M hq0 hq1 hσ hs0 hr,
    stable_smul_rare .standardized M hq0 hq1 hσ hs0 hr, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hgap hσ.le

/-- Under dominant common signal (`s = σSq`, `0 ≤ r ≤ σSq / 100`), `deterministicOracleRisk` for
`S` exceeds `deterministicOracleRisk` for `U` by at least `σSq * Δ_C(q, τ)`. -/
theorem deterministicOracleRisk_gap_common {q σSq s r : ℝ} {M : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 16) (hσ : 0 < σSq)
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hs : s = σSq) (hr0 : 0 ≤ r) (hr1 : r ≤ σSq / 100) :
    σSq * deltaCommon q ((M : ℝ) * rareVar q) ≤
      deterministicOracleRisk .standardized q σSq s r M -
        deterministicOracleRisk .unscaled q σSq s r M := by
  have hr'0 : 0 ≤ r / σSq := div_nonneg hr0 hσ.le
  have hr'1 : r / σSq ≤ 1 / 100 := (div_le_iff₀ hσ).mpr (by linarith only [hr1])
  have hgap := (deterministic_common_unit_gap hq0 hq1 hτ1 hr'0 hr'1).trans
    (sub_le_sub_left (deterministicOracleRisk_le_deterministicStableOracleRisk .unscaled
      hq0.le (by linarith only [hq1]) zero_le_one zero_le_one hr'0 M) _)
  rw [oracle_smul_common .standardized M hq0 hq1 hσ hs hr0,
    oracle_smul_common .unscaled M hq0 hq1 hσ hs hr0, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hgap hσ.le

/-- Stable-rate counterpart of `deterministicOracleRisk_gap_common`. -/
theorem deterministicStableOracleRisk_gap_common {q σSq s r : ℝ} {M : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 16) (hσ : 0 < σSq)
    (hτ1 : 1 ≤ (M : ℝ) * rareVar q) (hs : s = σSq) (hr0 : 0 ≤ r) (hr1 : r ≤ σSq / 100) :
    σSq * deltaCommon q ((M : ℝ) * rareVar q) ≤
      deterministicStableOracleRisk .standardized q σSq s r M -
        deterministicStableOracleRisk .unscaled q σSq s r M := by
  have hr'0 : 0 ≤ r / σSq := div_nonneg hr0 hσ.le
  have hr'1 : r / σSq ≤ 1 / 100 := (div_le_iff₀ hσ).mpr (by linarith only [hr1])
  have hgap := (deterministic_common_unit_gap hq0 hq1 hτ1 hr'0 hr'1).trans
    (sub_le_sub_right (deterministicOracleRisk_le_deterministicStableOracleRisk .standardized
      hq0.le (by linarith only [hq1]) zero_le_one zero_le_one hr'0 M) _)
  rw [stable_smul_common .standardized M hq0 hq1 hσ hs hr0,
    stable_smul_common .unscaled M hq0 hq1 hσ hs hr0, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hgap hσ.le

attribute [irreducible] deltaRare deltaCommon

end Papers.arxiv_2610_16845

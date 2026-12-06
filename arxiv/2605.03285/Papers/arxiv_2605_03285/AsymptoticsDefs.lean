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

public import Papers.arxiv_2605_03285.EfficiencyOrtho
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Cross-Fitted Estimators, Finite-Sample Expansions, and Regularity Assumptions

Formalizes the cross-fitted nuisance estimators (`eqn:ne`), Horvitz–Thompson and Hájek area-ATE
point and variance estimators (`eqn:HT`, `eqn:vht`, `algo`), the repaired orthogonalized Hájek
estimator `orthoHajekAreaATE`, exact finite-sample algebraic expansions, and Appendix S4
assumptions `(SA1)`–`(SA3)` for *Causal Small Area Estimation with Survey-only Covariates*
(`arXiv:2605.03285`).

## Main declarations

- `Papers.arxiv_2605_03285.crossFittedOutcomeReg`,
  `Papers.arxiv_2605_03285.crossFittedPropensity`,
  `Papers.arxiv_2605_03285.crossFittedAreaProb`: cross-fitted nuisance functions (`eqn:ne`).
- `Papers.arxiv_2605_03285.htAreaATE`, `Papers.arxiv_2605_03285.hajekWeightMean`,
  `Papers.arxiv_2605_03285.hajekAreaATE`, `Papers.arxiv_2605_03285.orthoHajekAreaATE`,
  `Papers.arxiv_2605_03285.htAreaVarEst`, `Papers.arxiv_2605_03285.hajekAreaVarEst`,
  `Papers.arxiv_2605_03285.algorithmOneEstimate`: point and variance estimators (`eqn:HT`,
  `eqn:vht`, `algo`).
- `Papers.arxiv_2605_03285.htAreaATE_sub_eq_oracle_add_rem`,
  `Papers.arxiv_2605_03285.hajekAreaATE_sub_eq_linear_add_rem`: finite-sample expansions.
- `Papers.arxiv_2605_03285.l2SurveyNorm`, `Papers.arxiv_2605_03285.HasSecondMoments`,
  `Papers.arxiv_2605_03285.HasQuarterRateConvergence`,
  `Papers.arxiv_2605_03285.IsCrossFittedIndep`,
  `Papers.arxiv_2605_03285.unitTuple`: regularity assumptions `(SA1)`–`(SA3)`.

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`).

- Section 3.1: `crossFittedOutcomeReg`, `crossFittedPropensity`,
  `crossFittedAreaProb`.
- Section 3.3: `htAreaATE`, `hajekWeightMean`, `hajekAreaATE`,
  `orthoHajekAreaATE`, `algorithmOneEstimate`.
- Section 3.4 & Appendix S4 (`(SA1)`–`(SA3)`): `htAreaVarEst`,
  `hajekAreaVarEst`, `htAreaATE_sub_eq_oracle_add_rem`, `hajekAreaATE_sub_eq_linear_add_rem`,
  `HasSecondMoments`, `HasQuarterRateConvergence`, `IsCrossFittedIndep`.

## Formalization Notes

In `main.tex` (`arXiv:2605.03285`, Appendix S4, lines 1837–1843), the Hájek denominator expansion
omits the first-order $\pi_A$-sensitivity bias $\mathbb{P}[w_{ij1}(W; \widehat{\eta}) -
w_{ij1}(W; \eta_0)]$. `hajekAreaATE_sub_eq_linear_add_rem` isolates this term explicitly, and
`orthoHajekAreaATE` replaces $w_{ij1}$ by $w_{ij1} + w_{ij2}$ (`orthoHajekAreaATE_eq`). See
`README.md#formalization-notes` and `ErrataCounterexamples.lean`.
-/

open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2605_03285

public section

/-! ### Cross-fitted nuisance estimators (`eqn:ne`) -/

section CrossFittedNuisance
variable {𝒳 𝒵 𝒜 : Type*}

/-- Cross-fitted outcome regression estimator $\widehat{m}_t(x, z)$ (`eqn:ne`, `main.tex:588`). -/
@[expose] def crossFittedOutcomeReg {n K : ℕ} (fold : Fin n → Fin K)
    (mHat : Fin K → Bool → 𝒳 → 𝒵 → ℝ) (i : Fin n) (t : Bool) (x : 𝒳) (z : 𝒵) : ℝ :=
  ∑ k : Fin K, (if fold i = k then 1 else 0) * mHat k t x z

/-- Definitional equality for `crossFittedOutcomeReg`. -/
theorem crossFittedOutcomeReg_def {n K : ℕ} (fold : Fin n → Fin K)
    (mHat : Fin K → Bool → 𝒳 → 𝒵 → ℝ) (i : Fin n) (t : Bool) (x : 𝒳) (z : 𝒵) :
    crossFittedOutcomeReg fold mHat i t x z =
      ∑ k : Fin K, (if fold i = k then 1 else 0) * mHat k t x z := rfl

/-- Evaluation of `crossFittedOutcomeReg` at unit `i` selects fold `fold i`. -/
@[simp, grind =] theorem crossFittedOutcomeReg_apply {n K : ℕ} (fold : Fin n → Fin K)
    (mHat : Fin K → Bool → 𝒳 → 𝒵 → ℝ) (i : Fin n) (t : Bool) (x : 𝒳) (z : 𝒵) :
    crossFittedOutcomeReg fold mHat i t x z = mHat (fold i) t x z := by
  simp [crossFittedOutcomeReg_def, ite_mul]

/-- Cross-fitted propensity score estimator $\widehat{e}(x, z)$ (`eqn:ne`, `main.tex:593`). -/
@[expose] def crossFittedPropensity {n K : ℕ} (fold : Fin n → Fin K)
    (eHat : Fin K → 𝒳 → 𝒵 → ℝ) (i : Fin n) (x : 𝒳) (z : 𝒵) : ℝ :=
  ∑ k : Fin K, (if fold i = k then 1 else 0) * eHat k x z

/-- Definitional equality for `crossFittedPropensity`. -/
theorem crossFittedPropensity_def {n K : ℕ} (fold : Fin n → Fin K)
    (eHat : Fin K → 𝒳 → 𝒵 → ℝ) (i : Fin n) (x : 𝒳) (z : 𝒵) :
    crossFittedPropensity fold eHat i x z =
      ∑ k : Fin K, (if fold i = k then 1 else 0) * eHat k x z := rfl

/-- Evaluation of `crossFittedPropensity` at unit `i` selects fold `fold i`. -/
@[simp, grind =] theorem crossFittedPropensity_apply {n K : ℕ} (fold : Fin n → Fin K)
    (eHat : Fin K → 𝒳 → 𝒵 → ℝ) (i : Fin n) (x : 𝒳) (z : 𝒵) :
    crossFittedPropensity fold eHat i x z = eHat (fold i) x z := by
  simp [crossFittedPropensity_def, ite_mul]

/-- Cross-fitted area assignment probability $\widehat{\pi}_A(j \mid x, z)$ (`eqn:ne`,
`main.tex:598`). -/
@[expose] def crossFittedAreaProb {n K : ℕ} (fold : Fin n → Fin K)
    (πAHat : Fin K → 𝒜 → 𝒳 → 𝒵 → ℝ) (i : Fin n) (j : 𝒜) (x : 𝒳) (z : 𝒵) : ℝ :=
  ∑ k : Fin K, (if fold i = k then 1 else 0) * πAHat k j x z

/-- Definitional equality for `crossFittedAreaProb`. -/
theorem crossFittedAreaProb_def {n K : ℕ} (fold : Fin n → Fin K)
    (πAHat : Fin K → 𝒜 → 𝒳 → 𝒵 → ℝ) (i : Fin n) (j : 𝒜) (x : 𝒳) (z : 𝒵) :
    crossFittedAreaProb fold πAHat i j x z =
      ∑ k : Fin K, (if fold i = k then 1 else 0) * πAHat k j x z := rfl

/-- Evaluation of `crossFittedAreaProb` at unit `i` selects fold `fold i`. -/
@[simp, grind =] theorem crossFittedAreaProb_apply {n K : ℕ} (fold : Fin n → Fin K)
    (πAHat : Fin K → 𝒜 → 𝒳 → 𝒵 → ℝ) (i : Fin n) (j : 𝒜) (x : 𝒳) (z : 𝒵) :
    crossFittedAreaProb fold πAHat i j x z = πAHat (fold i) j x z := by
  simp [crossFittedAreaProb_def, ite_mul]

end CrossFittedNuisance

/-! ### Horvitz–Thompson, Hájek, and orthogonalized Hájek estimators (`eqn:HT`, `eqn:vht`,
`algo`) -/

section EstimatorsAndVarEst
variable {𝒳 𝒵 𝒜 : Type*}

/-- Horvitz–Thompson type area-specific ATE estimator $\widehat{\tau}_j^{\mathrm{HT}}$
(`eqn:HT`, `main.tex:669`). -/
@[expose] noncomputable def htAreaATE {n : ℕ} (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ)
    (mHat : Fin n → Bool → 𝒳 → 𝒵 → ℝ) (eHat : Fin n → 𝒳 → 𝒵 → ℝ)
    (πAHat : Fin n → 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜) (Y_obs : Fin n → ℝ) (X : Fin n → 𝒳)
    (Z : Fin n → 𝒵) (T : Fin n → Bool) (A : Fin n → 𝒜) (S : Fin n → Bool) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    drScore πS p (mHat i) (eHat i) (πAHat i) j (Y_obs i) (X i) (Z i) (T i) (A i) (S i)

/-- Definitional equality for `htAreaATE`. -/
theorem htAreaATE_def {n : ℕ} (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ)
    (mHat : Fin n → Bool → 𝒳 → 𝒵 → ℝ) (eHat : Fin n → 𝒳 → 𝒵 → ℝ)
    (πAHat : Fin n → 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜) (Y_obs : Fin n → ℝ) (X : Fin n → 𝒳)
    (Z : Fin n → 𝒵) (T : Fin n → Bool) (A : Fin n → 𝒜) (S : Fin n → Bool) :
    htAreaATE πS p mHat eHat πAHat j Y_obs X Z T A S = (n : ℝ)⁻¹ * ∑ i : Fin n,
      drScore πS p (mHat i) (eHat i) (πAHat i) j (Y_obs i) (X i) (Z i) (T i) (A i) (S i) := rfl

/-- Sample mean $\overline{w}_{j1} = n^{-1} \sum_{i=1}^n \widehat{w}_{ij1}$ (`main.tex:778`). -/
@[expose] noncomputable def hajekWeightMean {n : ℕ} (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ)
    (πAHat : Fin n → 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜) (X : Fin n → 𝒳) (Z : Fin n → 𝒵)
    (S : Fin n → Bool) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, drWeight₁ πS p (πAHat i) j (X i) (Z i) (S i)

/-- Definitional equality for `hajekWeightMean`. -/
theorem hajekWeightMean_def {n : ℕ} (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ)
    (πAHat : Fin n → 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜) (X : Fin n → 𝒳) (Z : Fin n → 𝒵)
    (S : Fin n → Bool) : hajekWeightMean πS p πAHat j X Z S =
      (n : ℝ)⁻¹ * ∑ i : Fin n, drWeight₁ πS p (πAHat i) j (X i) (Z i) (S i) := rfl

/-- Hájek type area-specific ATE estimator $\widehat{\tau}_j^{\mathrm{Hajek}}$
(`eqn:HT`, `main.tex:672`). -/
@[expose] noncomputable def hajekAreaATE {n : ℕ} (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ)
    (mHat : Fin n → Bool → 𝒳 → 𝒵 → ℝ) (eHat : Fin n → 𝒳 → 𝒵 → ℝ)
    (πAHat : Fin n → 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜) (Y_obs : Fin n → ℝ) (X : Fin n → 𝒳)
    (Z : Fin n → 𝒵) (T : Fin n → Bool) (A : Fin n → 𝒜) (S : Fin n → Bool) : ℝ :=
  (∑ i : Fin n,
    drScore πS p (mHat i) (eHat i) (πAHat i) j (Y_obs i) (X i) (Z i) (T i) (A i) (S i)) /
  (∑ i : Fin n, drWeight₁ πS p (πAHat i) j (X i) (Z i) (S i))

/-- Definitional equality for `hajekAreaATE`. -/
theorem hajekAreaATE_def {n : ℕ} (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ)
    (mHat : Fin n → Bool → 𝒳 → 𝒵 → ℝ) (eHat : Fin n → 𝒳 → 𝒵 → ℝ)
    (πAHat : Fin n → 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜) (Y_obs : Fin n → ℝ) (X : Fin n → 𝒳)
    (Z : Fin n → 𝒵) (T : Fin n → Bool) (A : Fin n → 𝒜) (S : Fin n → Bool) :
    hajekAreaATE πS p mHat eHat πAHat j Y_obs X Z T A S =
      (∑ i : Fin n,
        drScore πS p (mHat i) (eHat i) (πAHat i) j (Y_obs i) (X i) (Z i) (T i) (A i) (S i)) /
      (∑ i : Fin n, drWeight₁ πS p (πAHat i) j (X i) (Z i) (S i)) := rfl

/-- Ratio representation `hajekAreaATE = htAreaATE / hajekWeightMean` for `n ≠ 0`. -/
theorem hajekAreaATE_eq_div_hajekWeightMean {n : ℕ} (hn : n ≠ 0) (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ)
    (mHat : Fin n → Bool → 𝒳 → 𝒵 → ℝ) (eHat : Fin n → 𝒳 → 𝒵 → ℝ)
    (πAHat : Fin n → 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜) (Y_obs : Fin n → ℝ) (X : Fin n → 𝒳)
    (Z : Fin n → 𝒵) (T : Fin n → Bool) (A : Fin n → 𝒜) (S : Fin n → Bool) :
    hajekAreaATE πS p mHat eHat πAHat j Y_obs X Z T A S =
      htAreaATE πS p mHat eHat πAHat j Y_obs X Z T A S /
        hajekWeightMean πS p πAHat j X Z S := by
  rw [hajekAreaATE_def, htAreaATE_def, hajekWeightMean_def]; field_simp [Nat.cast_ne_zero.mpr hn]

/-- Repaired orthogonalized Hájek estimator using total weight `drWeight₁ + drWeight₂`, which
eliminates $\widehat{\pi}_A$ from the denominator and restores `thm:an` under `(SA1)`–`(SA3)`. -/
@[expose] noncomputable def orthoHajekAreaATE {n : ℕ} (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ)
    (mHat : Fin n → Bool → 𝒳 → 𝒵 → ℝ) (eHat : Fin n → 𝒳 → 𝒵 → ℝ)
    (πAHat : Fin n → 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜) (Y_obs : Fin n → ℝ) (X : Fin n → 𝒳)
    (Z : Fin n → 𝒵) (T : Fin n → Bool) (A : Fin n → 𝒜) (S : Fin n → Bool) : ℝ :=
  (∑ i : Fin n,
    drScore πS p (mHat i) (eHat i) (πAHat i) j (Y_obs i) (X i) (Z i) (T i) (A i) (S i)) /
  (∑ i : Fin n, (drWeight₁ πS p (πAHat i) j (X i) (Z i) (S i) +
    drWeight₂ πS p (πAHat i) j (X i) (Z i) (A i) (S i)))

/-- Definitional equality for `orthoHajekAreaATE`. -/
theorem orthoHajekAreaATE_def {n : ℕ} (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ)
    (mHat : Fin n → Bool → 𝒳 → 𝒵 → ℝ) (eHat : Fin n → 𝒳 → 𝒵 → ℝ)
    (πAHat : Fin n → 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜) (Y_obs : Fin n → ℝ) (X : Fin n → 𝒳)
    (Z : Fin n → 𝒵) (T : Fin n → Bool) (A : Fin n → 𝒜) (S : Fin n → Bool) :
    orthoHajekAreaATE πS p mHat eHat πAHat j Y_obs X Z T A S =
      (∑ i : Fin n,
        drScore πS p (mHat i) (eHat i) (πAHat i) j (Y_obs i) (X i) (Z i) (T i) (A i) (S i)) /
      (∑ i : Fin n, (drWeight₁ πS p (πAHat i) j (X i) (Z i) (S i) +
        drWeight₂ πS p (πAHat i) j (X i) (Z i) (A i) (S i))) := rfl

/-- The denominator of `orthoHajekAreaATE` simplifies to
$\sum_{i=1}^n \mathbf{1}\{S_i = 1\}\mathbf{1}\{A_i = j\} / (\pi_S(X_i, j) p(j))$, independent of
$\widehat{\pi}_A$. -/
theorem orthoHajekAreaATE_eq {n : ℕ} (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ)
    (mHat : Fin n → Bool → 𝒳 → 𝒵 → ℝ) (eHat : Fin n → 𝒳 → 𝒵 → ℝ)
    (πAHat : Fin n → 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜) (Y_obs : Fin n → ℝ) (X : Fin n → 𝒳)
    (Z : Fin n → 𝒵) (T : Fin n → Bool) (A : Fin n → 𝒜) (S : Fin n → Bool) :
    orthoHajekAreaATE πS p mHat eHat πAHat j Y_obs X Z T A S =
      (∑ i : Fin n,
        drScore πS p (mHat i) (eHat i) (πAHat i) j (Y_obs i) (X i) (Z i) (T i) (A i) (S i)) /
      (∑ i : Fin n, (boolInd (S i) * areaInd j (A i)) / (πS (X i) j * p j)) := by
  rw [orthoHajekAreaATE_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    drWeight₁_add_drWeight₂ πS p (πAHat i) j (X i) (Z i) (A i) (S i)

/-- Sample-analogue variance estimator $\widehat{V}_j^{\mathrm{HT}}$ (`eqn:vht`, `main.tex:772`). -/
@[expose] noncomputable def htAreaVarEst {n : ℕ} (phiHat : Fin n → ℝ) (tauHT : ℝ) : ℝ :=
  (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, (phiHat i - tauHT) ^ 2

/-- Definitional equality for `htAreaVarEst`. -/
theorem htAreaVarEst_def {n : ℕ} (phiHat : Fin n → ℝ) (tauHT : ℝ) :
    htAreaVarEst phiHat tauHT = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, (phiHat i - tauHT) ^ 2 := rfl

/-- Sample-analogue variance estimator $\widehat{V}_j^{\mathrm{Hajek}}$
(`eqn:vht`, `main.tex:773`). -/
@[expose] noncomputable def hajekAreaVarEst {n : ℕ} (phiHat w1Hat : Fin n → ℝ)
    (wBar tauHajek : ℝ) : ℝ :=
  ((n : ℝ) * wBar)⁻¹ ^ 2 * ∑ i : Fin n, (phiHat i - tauHajek * w1Hat i) ^ 2

/-- Definitional equality for `hajekAreaVarEst`. -/
theorem hajekAreaVarEst_def {n : ℕ} (phiHat w1Hat : Fin n → ℝ) (wBar tauHajek : ℝ) :
    hajekAreaVarEst phiHat w1Hat wBar tauHajek =
      ((n : ℝ) * wBar)⁻¹ ^ 2 * ∑ i : Fin n, (phiHat i - tauHajek * w1Hat i) ^ 2 := rfl

/-- Bundled pair $(\widehat{\tau}_j^{\mathrm{HT}}, \widehat{\tau}_j^{\mathrm{Hajek}})$
produced by Algorithm 1 (`algo`, `main.tex:684-716`) from fold-wise nuisance estimates. -/
@[expose] noncomputable def algorithmOneEstimate {n K : ℕ} (fold : Fin n → Fin K)
    (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (mHat : Fin K → Bool → 𝒳 → 𝒵 → ℝ)
    (eHat : Fin K → 𝒳 → 𝒵 → ℝ) (πAHat : Fin K → 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜)
    (Y_obs : Fin n → ℝ) (X : Fin n → 𝒳) (Z : Fin n → 𝒵)
    (T : Fin n → Bool) (A : Fin n → 𝒜) (S : Fin n → Bool) : ℝ × ℝ :=
  (htAreaATE πS p (crossFittedOutcomeReg fold mHat) (crossFittedPropensity fold eHat)
      (crossFittedAreaProb fold πAHat) j Y_obs X Z T A S,
    hajekAreaATE πS p (crossFittedOutcomeReg fold mHat) (crossFittedPropensity fold eHat)
      (crossFittedAreaProb fold πAHat) j Y_obs X Z T A S)

/-- Definitional equality for `algorithmOneEstimate`. -/
theorem algorithmOneEstimate_def {n K : ℕ} (fold : Fin n → Fin K)
    (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (mHat : Fin K → Bool → 𝒳 → 𝒵 → ℝ)
    (eHat : Fin K → 𝒳 → 𝒵 → ℝ) (πAHat : Fin K → 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜)
    (Y_obs : Fin n → ℝ) (X : Fin n → 𝒳) (Z : Fin n → 𝒵)
    (T : Fin n → Bool) (A : Fin n → 𝒜) (S : Fin n → Bool) :
    algorithmOneEstimate fold πS p mHat eHat πAHat j Y_obs X Z T A S =
      (htAreaATE πS p (crossFittedOutcomeReg fold mHat) (crossFittedPropensity fold eHat)
          (crossFittedAreaProb fold πAHat) j Y_obs X Z T A S,
        hajekAreaATE πS p (crossFittedOutcomeReg fold mHat) (crossFittedPropensity fold eHat)
          (crossFittedAreaProb fold πAHat) j Y_obs X Z T A S) := rfl

/-- First coordinate of `algorithmOneEstimate` is `htAreaATE`. -/
theorem algorithmOneEstimate_fst {n K : ℕ} (fold : Fin n → Fin K)
    (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (mHat : Fin K → Bool → 𝒳 → 𝒵 → ℝ)
    (eHat : Fin K → 𝒳 → 𝒵 → ℝ) (πAHat : Fin K → 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜)
    (Y_obs : Fin n → ℝ) (X : Fin n → 𝒳) (Z : Fin n → 𝒵)
    (T : Fin n → Bool) (A : Fin n → 𝒜) (S : Fin n → Bool) :
    (algorithmOneEstimate fold πS p mHat eHat πAHat j Y_obs X Z T A S).1 =
      htAreaATE πS p (crossFittedOutcomeReg fold mHat) (crossFittedPropensity fold eHat)
        (crossFittedAreaProb fold πAHat) j Y_obs X Z T A S := rfl

/-- Second coordinate of `algorithmOneEstimate` is `hajekAreaATE`. -/
theorem algorithmOneEstimate_snd {n K : ℕ} (fold : Fin n → Fin K)
    (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (mHat : Fin K → Bool → 𝒳 → 𝒵 → ℝ)
    (eHat : Fin K → 𝒳 → 𝒵 → ℝ) (πAHat : Fin K → 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜)
    (Y_obs : Fin n → ℝ) (X : Fin n → 𝒳) (Z : Fin n → 𝒵)
    (T : Fin n → Bool) (A : Fin n → 𝒜) (S : Fin n → Bool) :
    (algorithmOneEstimate fold πS p mHat eHat πAHat j Y_obs X Z T A S).2 =
      hajekAreaATE πS p (crossFittedOutcomeReg fold mHat) (crossFittedPropensity fold eHat)
        (crossFittedAreaProb fold πAHat) j Y_obs X Z T A S := rfl

end EstimatorsAndVarEst

/-! ### Exact finite-sample algebraic decompositions (`main.tex:1717-1741, 1820-1866`) -/

section FiniteSampleDecompositions
variable {𝒳 𝒵 𝒜 : Type*}

/-- Exact algebraic decomposition $\widehat{\tau}_j^{\mathrm{HT}} - \tau_j =
(\mathbb{P}_n - \mathbb{P})\phi_{ij}(W; \eta_0) + R_{n1} + R_{n2}$ (`main.tex:1719-1741`). -/
theorem htAreaATE_sub_eq_oracle_add_rem {n : ℕ} (hn : n ≠ 0) (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ)
    (m₀ : Bool → 𝒳 → 𝒵 → ℝ) (e₀ : 𝒳 → 𝒵 → ℝ) (πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (mHat : Fin n → Bool → 𝒳 → 𝒵 → ℝ) (eHat : Fin n → 𝒳 → 𝒵 → ℝ)
    (πAHat : Fin n → 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜) (Y_obs : Fin n → ℝ) (X : Fin n → 𝒳)
    (Z : Fin n → 𝒵) (T : Fin n → Bool) (A : Fin n → 𝒜) (S : Fin n → Bool)
    (τ : ℝ) (μDiff : Fin n → ℝ) :
    htAreaATE πS p mHat eHat πAHat j Y_obs X Z T A S - τ =
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (drScore πS p m₀ e₀ πA₀ j (Y_obs i) (X i) (Z i) (T i) (A i) (S i) - τ)) +
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ((drScore πS p (mHat i) (eHat i) (πAHat i) j (Y_obs i) (X i) (Z i) (T i) (A i) (S i) -
          drScore πS p m₀ e₀ πA₀ j (Y_obs i) (X i) (Z i) (T i) (A i) (S i)) - μDiff i)) +
      ((n : ℝ)⁻¹ * ∑ i : Fin n, μDiff i) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [htAreaATE_def, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hpt : ∀ i : Fin n,
      (drScore πS p m₀ e₀ πA₀ j (Y_obs i) (X i) (Z i) (T i) (A i) (S i) - τ) +
        ((drScore πS p (mHat i) (eHat i) (πAHat i) j (Y_obs i) (X i) (Z i) (T i) (A i) (S i) -
          drScore πS p m₀ e₀ πA₀ j (Y_obs i) (X i) (Z i) (T i) (A i) (S i)) - μDiff i) +
        μDiff i =
      drScore πS p (mHat i) (eHat i) (πAHat i) j (Y_obs i) (X i) (Z i) (T i) (A i) (S i) - τ :=
    fun i ↦ by ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_ne]

/-- Exact finite-sample expansion of $\widehat{\tau}_j^{\mathrm{Hajek}} - \tau_j$
(`main.tex:1846-1866`), isolating the influence function term, the HT score remainder, the weight
empirical-process remainder, the first-order $\pi_A$-sensitivity bias
$-(\tau_j / \mu_{wj1}) \mathbb{P}[w_{ij1}(\widehat{\eta}) - w_{ij1}(\eta_0)]$, and the
denominator ratio remainder. -/
theorem hajekAreaATE_sub_eq_linear_add_rem {n : ℕ} (hn : n ≠ 0) (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ)
    (m₀ : Bool → 𝒳 → 𝒵 → ℝ) (e₀ : 𝒳 → 𝒵 → ℝ) (πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (mHat : Fin n → Bool → 𝒳 → 𝒵 → ℝ) (eHat : Fin n → 𝒳 → 𝒵 → ℝ)
    (πAHat : Fin n → 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜) (Y_obs : Fin n → ℝ) (X : Fin n → 𝒳)
    (Z : Fin n → 𝒵) (T : Fin n → Bool) (A : Fin n → 𝒜) (S : Fin n → Bool)
    (τ μ_w1 : ℝ) (μDiffScore μDiffW1 : Fin n → ℝ)
    (hwBar : hajekWeightMean πS p πAHat j X Z S ≠ 0) :
    hajekAreaATE πS p mHat eHat πAHat j Y_obs X Z T A S - τ =
      μ_w1⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (drScore πS p m₀ e₀ πA₀ j (Y_obs i) (X i) (Z i) (T i) (A i) (S i) -
          τ * drWeight₁ πS p πA₀ j (X i) (Z i) (S i))) +
      μ_w1⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ((drScore πS p (mHat i) (eHat i) (πAHat i) j (Y_obs i) (X i) (Z i) (T i) (A i) (S i) -
          drScore πS p m₀ e₀ πA₀ j (Y_obs i) (X i) (Z i) (T i) (A i) (S i)) - μDiffScore i)) +
      μ_w1⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, μDiffScore i) -
      μ_w1⁻¹ * τ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ((drWeight₁ πS p (πAHat i) j (X i) (Z i) (S i) -
          drWeight₁ πS p πA₀ j (X i) (Z i) (S i)) - μDiffW1 i)) -
      μ_w1⁻¹ * τ * ((n : ℝ)⁻¹ * ∑ i : Fin n, μDiffW1 i) +
      ((hajekWeightMean πS p πAHat j X Z S)⁻¹ - μ_w1⁻¹) *
        (htAreaATE πS p mHat eHat πAHat j Y_obs X Z T A S -
          τ * hajekWeightMean πS p πAHat j X Z S) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [hajekAreaATE_eq_div_hajekWeightMean hn]
  have hht := htAreaATE_sub_eq_oracle_add_rem hn πS p m₀ e₀ πA₀ mHat eHat πAHat j
    Y_obs X Z T A S (τ * μ_w1) μDiffScore
  have hw1 : hajekWeightMean πS p πAHat j X Z S - μ_w1 =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (drWeight₁ πS p πA₀ j (X i) (Z i) (S i) - μ_w1)) +
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ((drWeight₁ πS p (πAHat i) j (X i) (Z i) (S i) -
          drWeight₁ πS p πA₀ j (X i) (Z i) (S i)) - μDiffW1 i)) +
      ((n : ℝ)⁻¹ * ∑ i : Fin n, μDiffW1 i) := by
    rw [hajekWeightMean_def, ← mul_add, ← mul_add, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin n, (drWeight₁ πS p πA₀ j (X i) (Z i) (S i) - μ_w1) +
        ((drWeight₁ πS p (πAHat i) j (X i) (Z i) (S i) -
          drWeight₁ πS p πA₀ j (X i) (Z i) (S i)) - μDiffW1 i) + μDiffW1 i =
        drWeight₁ πS p (πAHat i) j (X i) (Z i) (S i) - μ_w1 := fun i ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_ne]
  have hlin : (n : ℝ)⁻¹ * ∑ i : Fin n,
      (drScore πS p m₀ e₀ πA₀ j (Y_obs i) (X i) (Z i) (T i) (A i) (S i) -
        τ * drWeight₁ πS p πA₀ j (X i) (Z i) (S i)) =
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (drScore πS p m₀ e₀ πA₀ j (Y_obs i) (X i) (Z i) (T i) (A i) (S i) - τ * μ_w1)) -
      τ * ((n : ℝ)⁻¹ * ∑ i : Fin n, (drWeight₁ πS p πA₀ j (X i) (Z i) (S i) - μ_w1)) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hdiv : htAreaATE πS p mHat eHat πAHat j Y_obs X Z T A S /
      hajekWeightMean πS p πAHat j X Z S - τ =
      μ_w1⁻¹ * (htAreaATE πS p mHat eHat πAHat j Y_obs X Z T A S -
        τ * hajekWeightMean πS p πAHat j X Z S) +
      ((hajekWeightMean πS p πAHat j X Z S)⁻¹ - μ_w1⁻¹) *
        (htAreaATE πS p mHat eHat πAHat j Y_obs X Z T A S -
          τ * hajekWeightMean πS p πAHat j X Z S) := by field_simp [hwBar]; ring
  rw [hdiv]; linear_combination μ_w1⁻¹ * (hht - τ * hw1 - hlin)

end FiniteSampleDecompositions

/-! ### Regularity assumptions `(SA1)`–`(SA3)` (`main.tex:1698-1710`) -/

section RegularityAssumptions
variable {Ω Θ 𝒲 𝒳 𝒵 𝒜 : Type*}

/-- Survey-conditioned $L^2(\mathrm{sampledMeasure}\ P\ S)$ norm
$\|f - f_0\|_{L^2(P_{S=1})} = \big(\mathbb{E}[(f(X, Z) - f_0(X, Z))^2 \mid S = 1]\big)^{1/2}$. -/
@[expose] noncomputable def l2SurveyNorm [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → 𝒳) (Z : Ω → 𝒵) (S : Ω → Bool) (f f₀ : 𝒳 → 𝒵 → ℝ) : ℝ :=
  Real.sqrt (∫ ω, (f (X ω) (Z ω) - f₀ (X ω) (Z ω)) ^ 2 ∂(sampledMeasure P S))

/-- Definitional equality for `l2SurveyNorm`. -/
theorem l2SurveyNorm_def [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → 𝒳) (Z : Ω → 𝒵) (S : Ω → Bool) (f f₀ : 𝒳 → 𝒵 → ℝ) :
    l2SurveyNorm P X Z S f f₀ =
      Real.sqrt (∫ ω, (f (X ω) (Z ω) - f₀ (X ω) (Z ω)) ^ 2 ∂(sampledMeasure P S)) := rfl

/-- Assumption `(SA1)` (`main.tex:1698`): finite second moment $\mathbb{E}[Y^2] < \infty$
of the realized outcome $Y = T Y(1) + (1 - T) Y(0)$. -/
@[expose] def HasSecondMoments [MeasurableSpace Ω] (P : Measure Ω) (T : Ω → Bool)
    (Y : Bool → Ω → ℝ) : Prop :=
  MemLp (realizedOutcome T Y) 2 P

/-- Definitional equality for `HasSecondMoments`. -/
theorem hasSecondMoments_def [MeasurableSpace Ω] (P : Measure Ω) (T : Ω → Bool)
    (Y : Bool → Ω → ℝ) :
    HasSecondMoments P T Y ↔ MemLp (realizedOutcome T Y) 2 P := Iff.rfl

/-- Assumption `(SA2)` (`main.tex:1701-1706`): $n^{1/4}$-rate convergence in probability in
$L^2(P_{S=1})$ for $\widehat{m}_t - m_{t,0}$, $\widehat{e} - e_0$, and
$\widehat{\pi}_A - \pi_{A,0}$, together with working overlap $\widehat{e} \in [\delta, 1 - \delta]$
and boundedness $|\widehat{\pi}_A(j \mid \cdot)| \le C_\pi$. -/
@[expose] def HasQuarterRateConvergence [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒵] (P : Measure Ω) (X : Ω → 𝒳) (Z : Ω → 𝒵) (S : Ω → Bool)
    (m₀ : Bool → 𝒳 → 𝒵 → ℝ) (e₀ : 𝒳 → 𝒵 → ℝ) (πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ)
    {K : ℕ} (mHat : ℕ → Fin K → Ω → Bool → 𝒳 → 𝒵 → ℝ)
    (eHat : ℕ → Fin K → Ω → 𝒳 → 𝒵 → ℝ)
    (πAHat : ℕ → Fin K → Ω → 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜) : Prop :=
  (∃ δ C_π : ℝ, 0 < δ ∧ 0 ≤ C_π ∧
    (∀ n k t, Measurable (fun p : Ω × 𝒳 × 𝒵 ↦ mHat n k p.1 t p.2.1 p.2.2)) ∧
    (∀ n k, Measurable (fun p : Ω × 𝒳 × 𝒵 ↦ eHat n k p.1 p.2.1 p.2.2)) ∧
    (∀ n k, Measurable (fun p : Ω × 𝒳 × 𝒵 ↦ πAHat n k p.1 j p.2.1 p.2.2)) ∧
    (∀ n k ω t, MemLp (fun ω' ↦ mHat n k ω t (X ω') (Z ω')) 2 (sampledMeasure P S)) ∧
    (∀ n k ω, ∀ᵐ ω' ∂(sampledMeasure P S),
      δ ≤ eHat n k ω (X ω') (Z ω') ∧ eHat n k ω (X ω') (Z ω') ≤ 1 - δ) ∧
    (∀ n k ω, ∀ᵐ ω' ∂(sampledMeasure P S), |πAHat n k ω j (X ω') (Z ω')| ≤ C_π)) ∧
  (∀ k t, TendstoInMeasure P
    (fun (n : ℕ) ω ↦ (n : ℝ) ^ ((1 : ℝ) / 4) * l2SurveyNorm P X Z S (mHat n k ω t) (m₀ t))
    atTop 0) ∧
  (∀ k, TendstoInMeasure P
    (fun (n : ℕ) ω ↦ (n : ℝ) ^ ((1 : ℝ) / 4) * l2SurveyNorm P X Z S (eHat n k ω) e₀)
    atTop 0) ∧
  (∀ k, TendstoInMeasure P
    (fun (n : ℕ) ω ↦ (n : ℝ) ^ ((1 : ℝ) / 4) * l2SurveyNorm P X Z S (πAHat n k ω j) (πA₀ j))
    atTop 0)

/-- Assumption `(SA3)` (`main.tex:1708-1710`): for each fold $k$, the nuisance estimator
$\widehat{\theta}^{(-k)}$ trained outside fold $k$ is independent of the fold-$k$ observations
$\{W_i : \mathrm{fold}(i) = k\}$. -/
@[expose] def IsCrossFittedIndep [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace 𝒲]
    (P : Measure Ω) {n K : ℕ} (fold : Fin n → Fin K)
    (θHat : Fin K → Ω → Θ) (W : ℕ → Ω → 𝒲) : Prop :=
  ∀ k : Fin K,
    IndepFun (θHat k) (fun ω (i : {i : Fin n // fold i = k}) ↦ W i.1.1 ω) P

/-- Joint observable/potential tuple for unit $i$ used to state i.i.d. sampling across units. -/
@[expose] def unitTuple (Y : ℕ → Bool → Ω → ℝ) (X : ℕ → Ω → 𝒳) (Z : ℕ → Ω → 𝒵)
    (T : ℕ → Ω → Bool) (A : ℕ → Ω → 𝒜) (S : ℕ → Ω → Bool) (i : ℕ) (ω : Ω) :
    (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool) :=
  ((Y i false ω, Y i true ω), (X i ω, Z i ω), (T i ω, A i ω, S i ω))

/-- Definitional equality for `unitTuple`. -/
theorem unitTuple_def (Y : ℕ → Bool → Ω → ℝ) (X : ℕ → Ω → 𝒳) (Z : ℕ → Ω → 𝒵)
    (T : ℕ → Ω → Bool) (A : ℕ → Ω → 𝒜) (S : ℕ → Ω → Bool) (i : ℕ) (ω : Ω) :
    unitTuple Y X Z T A S i ω =
      ((Y i false ω, Y i true ω), (X i ω, Z i ω), (T i ω, A i ω, S i ω)) := rfl

end RegularityAssumptions

end

end Papers.arxiv_2605_03285

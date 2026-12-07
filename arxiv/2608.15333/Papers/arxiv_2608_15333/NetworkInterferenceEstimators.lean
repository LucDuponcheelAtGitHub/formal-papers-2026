module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinglong Zhao, "Optimal Control Variates
   for Survey Sampling and Causal Inference", arXiv:2608.15333 (v2),
   https://arxiv.org/abs/2608.15333v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15333.ControlVariateAsymptotics
public import Papers.arxiv_2608_15333.NetworkInterferenceDesign

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Control Variate Estimators and Asymptotic Theory under Network Interference

Formalizes Horvitz–Thompson and two-basis control variate estimators under network interference,
unconditional Moore–Penrose variance minimization, plug-in Horvitz–Thompson estimation, optimal
coefficient growth bounds, consistency, first-order variance equivalence, Studentized asymptotic
normality, and superpopulation second-moment matrix and trace objective definitions from Jinglong
Zhao, *"Optimal Control Variates for Survey Sampling and Causal Inference"* (`arXiv:2608.15333v2`),
under standard Lean axioms.

## Main declarations

- Section 3.2 & Lemma 2: `netBlockBasis`, `IsNetBlockDiag`, `netBasisCV₁`, `netBasisCV₀`,
  `netBasisCVPair`, `netHT`, `netCV`, `netOptGamma`, `variance_netCV_netOptGamma_le`,
  `variance_netCV_netOptGamma_eq`.
- Section 3.3, Lemma EC.6 & Theorem 3: `netYHat₁`, `netYHat₀`, `netYHatVec`, `netGammaHat`,
  `netPlugInCV`, `IsNetRegularBases`, `abs_netOptGamma_le`, `tendsto_netPlugInCV_consistency`,
  `tendsto_netPlugInCV_variance_sub`, `tendstoInDistribution_netPlugInCV_studentized`,
  `exists_netPlugInCV_asymptotics_witness`.
- Section 3.4 matrix definitions: `netOutcomeSecondMoment`, `netM`, `netTraceObj`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.15333v2`):
- Section 3.2 (`main.tex:979–1061`) and Lemma 2 (`main.tex:1046`; proof `main.tex:2896–3047`).
- Section 3.3 (`main.tex:1065–1125`), Assumption `2†` (`main.tex:1082`), Lemma EC.7
  (`main.tex:3059`), and Theorem 3 (`main.tex:1104`; proof `main.tex:3107–3513`).
- Section 3.4 matrix definitions in Theorem 4 (`main.tex:1160–1176`):
  `netOutcomeSecondMoment`, `netM`, `netTraceObj`.

## Formalization notes

- Claim 3 of Theorem 3 invokes Lemma EC.2, which requires reflexive symmetric neighborhoods and
  pairwise complement independence as formalized in `HasDependencyNeighborhoods`; see
  `Papers/arxiv_2608_15333/README.md` (`## Formalization Notes`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2608_15333

/-! ### 3. Control Variate Estimators & Variance Minimizing Coefficients (Section 3.2, Lemma 2) -/

section ControlVariates

/-- Block-diagonal `2n × 2` basis matrix $B = \begin{bmatrix} a(1) & 0 \\ 0 & a(0) \end{bmatrix}$.
-/
def netBlockBasis {m : ℕ} (a₁ a₀ : Fin m → ℝ) : Matrix (Fin (2 * m)) (Fin 2) ℝ :=
  fun k r ↦
    if h : k.1 < m then (if r = 0 then a₁ ⟨k.1, h⟩ else 0)
    else (if r = 1 then a₀ ⟨k.1 - m, by omega⟩ else 0)
@[simp, grind =] theorem netBlockBasis_netFirstIdx_zero {m : ℕ} (a₁ a₀ : Fin m → ℝ) (i : Fin m) :
    netBlockBasis a₁ a₀ (netFirstIdx i) 0 = a₁ i := by simp [netBlockBasis]
@[simp, grind =] theorem netBlockBasis_netFirstIdx_one {m : ℕ} (a₁ a₀ : Fin m → ℝ) (i : Fin m) :
    netBlockBasis a₁ a₀ (netFirstIdx i) 1 = 0 := by simp [netBlockBasis]
@[simp, grind =] theorem netBlockBasis_netSecondIdx_zero {m : ℕ} (a₁ a₀ : Fin m → ℝ) (i : Fin m) :
    netBlockBasis a₁ a₀ (netSecondIdx i) 0 = 0 := by
  rw [netBlockBasis, dite_eq_right (not_netSecondIdx_lt i)]; simp
@[simp, grind =] theorem netBlockBasis_netSecondIdx_one {m : ℕ} (a₁ a₀ : Fin m → ℝ) (i : Fin m) :
    netBlockBasis a₁ a₀ (netSecondIdx i) 1 = a₀ i := by
  rw [netBlockBasis, dite_eq_right (not_netSecondIdx_lt i)]
  simp only [↓reduceIte]; exact congrArg a₀ (Fin.ext (by simp))

/-- Predicate characterizing block-diagonal basis matrices `netBlockBasis a₁ a₀`. -/
def IsNetBlockDiag {m : ℕ} (B : Matrix (Fin (2 * m)) (Fin 2) ℝ) : Prop :=
  ∃ a₁ a₀ : Fin m → ℝ, B = netBlockBasis a₁ a₀
theorem isNetBlockDiag_netBlockBasis {m : ℕ} (a₁ a₀ : Fin m → ℝ) :
    IsNetBlockDiag (netBlockBasis a₁ a₀) := by exact ⟨a₁, a₀, rfl⟩
theorem isNetBlockDiag_iff {m : ℕ} (B : Matrix (Fin (2 * m)) (Fin 2) ℝ) :
    IsNetBlockDiag B ↔
      (∀ i : Fin m, B (netFirstIdx i) 1 = 0) ∧ (∀ i : Fin m, B (netSecondIdx i) 0 = 0) := by
  refine ⟨by rintro ⟨a₁, a₀, rfl⟩; simp, fun ⟨h1, h0⟩ ↦
    ⟨fun i ↦ B (netFirstIdx i) 0, fun i ↦ B (netSecondIdx i) 1, ?_⟩⟩
  ext k r; rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases r <;> simp [h1, h0]

variable {Ω : Type*} {n : ℕ} {Δ : Fin n → Type*} [∀ i, DecidableEq (Δ i)]

/-- First basis control variate
$\widehat{X}(1) = \frac{1}{n} \sum_i a_i(1) \mathbb{I}\{\mathcal{E}_i(1)\}$. -/
noncomputable def netBasisCV₁ (W : Fin n → Ω → Bool) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ : ∀ i, Δ i) (a₁ : Fin n → ℝ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, a₁ i * boolIndicator (netExpBool W f d₁) i ω
theorem netBasisCV₁_def (W : Fin n → Ω → Bool) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ : ∀ i, Δ i) (a₁ : Fin n → ℝ) :
    netBasisCV₁ W f d₁ a₁ =
      fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, a₁ i * boolIndicator (netExpBool W f d₁) i ω := by
  rfl
@[simp, grind =] theorem netBasisCV₁_apply (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ : ∀ i, Δ i) (a₁ : Fin n → ℝ) (ω : Ω) :
    netBasisCV₁ W f d₁ a₁ ω =
      (1 / (n : ℝ)) * ∑ i : Fin n, a₁ i * boolIndicator (netExpBool W f d₁) i ω := by rfl
/-- Second basis control variate
$\widehat{X}(0) = \frac{1}{n} \sum_i a_i(0) \mathbb{I}\{\mathcal{E}_i(0)\}$. -/
noncomputable def netBasisCV₀ (W : Fin n → Ω → Bool) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₀ : ∀ i, Δ i) (a₀ : Fin n → ℝ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, a₀ i * boolIndicator (netExpBool W f d₀) i ω
theorem netBasisCV₀_def (W : Fin n → Ω → Bool) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₀ : ∀ i, Δ i) (a₀ : Fin n → ℝ) :
    netBasisCV₀ W f d₀ a₀ =
      fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, a₀ i * boolIndicator (netExpBool W f d₀) i ω := by
  rfl
@[simp, grind =] theorem netBasisCV₀_apply (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₀ : ∀ i, Δ i) (a₀ : Fin n → ℝ) (ω : Ω) :
    netBasisCV₀ W f d₀ a₀ ω =
      (1 / (n : ℝ)) * ∑ i : Fin n, a₀ i * boolIndicator (netExpBool W f d₀) i ω := by rfl
/-- Two-dimensional basis control variate family `![netBasisCV₁, netBasisCV₀]`. -/
noncomputable def netBasisCVPair (W : Fin n → Ω → Bool) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (a₁ a₀ : Fin n → ℝ) (r : Fin 2) (ω : Ω) : ℝ :=
  if r = 0 then netBasisCV₁ W f d₁ a₁ ω else netBasisCV₀ W f d₀ a₀ ω
@[simp, grind =] theorem netBasisCVPair_apply (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ d₀ : ∀ i, Δ i) (a₁ a₀ : Fin n → ℝ)
    (r : Fin 2) (ω : Ω) :
    netBasisCVPair W f d₁ d₀ a₁ a₀ r ω =
      if r = 0 then netBasisCV₁ W f d₁ a₁ ω else netBasisCV₀ W f d₀ a₀ ω := by rfl

theorem netBasisCVPair_eq_sum_netD (W : Fin n → Ω → Bool) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (a₁ a₀ : Fin n → ℝ) (r : Fin 2) (ω : Ω) :
    netBasisCVPair W f d₁ d₀ a₁ a₀ r ω =
      (1 / (n : ℝ)) * ∑ k : Fin (2 * n), netBlockBasis a₁ a₀ k r * netD W f d₁ d₀ k ω := by
  rw [sum_fin_two_mul]; fin_cases r <;> simp

theorem netObs_mul_boolIndicator_netExpBool {W : Fin n → Ω → Bool}
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {Yfull : Fin n → (Fin n → Bool) → ℝ}
    {d : ∀ i, Δ i} {Y_d : Fin n → ℝ}
    (hd : ∀ (i : Fin n) (w : Fin n → Bool), f i w = d i → Yfull i w = Y_d i)
    (i : Fin n) (ω : Ω) :
    netObs W Yfull i ω * boolIndicator (netExpBool W f d) i ω =
      Y_d i * boolIndicator (netExpBool W f d) i ω := by
  simp only [boolIndicator_apply, netExpBool_apply, netObs_apply]
  by_cases h : f i (fun j ↦ W j ω) = d i
  · simp [h, hd i (fun j ↦ W j ω) h]
  · simp [h]

section MeasurableCV
variable [MeasurableSpace Ω]

/-- Horvitz–Thompson estimator $\widehat{\tau}^{\mathrm{HT}}$ of `netATE Y₁ Y₀`. -/
noncomputable def netHT (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n,
    (netObs W Yfull i ω * boolIndicator (netExpBool W f d₁) i ω / netProb₁ P W f d₁ i -
      netObs W Yfull i ω * boolIndicator (netExpBool W f d₀) i ω / netProb₀ P W f d₀ i)
theorem netHT_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) :
    netHT P W Yfull f d₁ d₀ = fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
      (netObs W Yfull i ω * boolIndicator (netExpBool W f d₁) i ω / netProb₁ P W f d₁ i -
        netObs W Yfull i ω * boolIndicator (netExpBool W f d₀) i ω / netProb₀ P W f d₀ i) := by
  rfl
@[simp, grind =] theorem netHT_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (ω : Ω) :
    netHT P W Yfull f d₁ d₀ ω = (1 / (n : ℝ)) * ∑ i : Fin n,
      (netObs W Yfull i ω * boolIndicator (netExpBool W f d₁) i ω / netProb₁ P W f d₁ i -
        netObs W Yfull i ω * boolIndicator (netExpBool W f d₀) i ω / netProb₀ P W f d₀ i) := by
  rfl

/-- Two-basis control variate estimator $\widehat{\tau}^{\mathrm{CV}}(\gamma_1, \gamma_0)$. -/
noncomputable def netCV (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (a₁ a₀ : Fin n → ℝ) (γ : Fin 2 → ℝ) (ω : Ω) : ℝ :=
  netHT P W Yfull f d₁ d₀ ω -
    γ 0 * (netBasisCV₁ W f d₁ a₁ ω - (1 / (n : ℝ)) * ∑ i : Fin n, a₁ i * netProb₁ P W f d₁ i) -
    γ 1 * (netBasisCV₀ W f d₀ a₀ ω - (1 / (n : ℝ)) * ∑ i : Fin n, a₀ i * netProb₀ P W f d₀ i)
theorem netCV_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (a₁ a₀ : Fin n → ℝ) (γ : Fin 2 → ℝ) :
    netCV P W Yfull f d₁ d₀ a₁ a₀ γ = fun ω ↦ netHT P W Yfull f d₁ d₀ ω -
      γ 0 * (netBasisCV₁ W f d₁ a₁ ω - (1 / (n : ℝ)) * ∑ i : Fin n, a₁ i * netProb₁ P W f d₁ i) -
      γ 1 * (netBasisCV₀ W f d₀ a₀ ω -
        (1 / (n : ℝ)) * ∑ i : Fin n, a₀ i * netProb₀ P W f d₀ i) := by rfl
@[simp, grind =] theorem netCV_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (a₁ a₀ : Fin n → ℝ) (γ : Fin 2 → ℝ) (ω : Ω) :
    netCV P W Yfull f d₁ d₀ a₁ a₀ γ ω = netHT P W Yfull f d₁ d₀ ω -
      γ 0 * (netBasisCV₁ W f d₁ a₁ ω - (1 / (n : ℝ)) * ∑ i : Fin n, a₁ i * netProb₁ P W f d₁ i) -
      γ 1 * (netBasisCV₀ W f d₀ a₀ ω -
        (1 / (n : ℝ)) * ∑ i : Fin n, a₀ i * netProb₀ P W f d₀ i) := by rfl

/-- Variance-minimizing coefficient vector
$\gamma^* = (B^\top \Omega B)^+ B^\top \Omega \Pi^{-1} Y$. -/
noncomputable def netOptGamma (P : Measure Ω) (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ d₀ : ∀ i, Δ i)
    (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) : Fin 2 → ℝ :=
  (psdPinv ((netBlockBasis a₁ a₀)ᵀ * netOmega P W f d₁ d₀ * netBlockBasis a₁ a₀)).mulVec
    (((netBlockBasis a₁ a₀)ᵀ * netOmega P W f d₁ d₀ *
      (netPiMatrix P W f d₁ d₀)⁻¹).mulVec (netYVec Y₁ Y₀))
theorem netOptGamma_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ d₀ : ∀ i, Δ i)
    (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) :
    netOptGamma P W f d₁ d₀ Y₁ Y₀ a₁ a₀ =
      (psdPinv ((netBlockBasis a₁ a₀)ᵀ * netOmega P W f d₁ d₀ * netBlockBasis a₁ a₀)).mulVec
        (((netBlockBasis a₁ a₀)ᵀ * netOmega P W f d₁ d₀ *
          (netPiMatrix P W f d₁ d₀)⁻¹).mulVec (netYVec Y₁ Y₀)) := by rfl

/-- Pointwise linear representation of `netHT` in terms of `netD` under `HasExposureOutcomes`. -/
theorem netHT_eq_sum_netD (P : Measure Ω) (W : Fin n → Ω → Bool)
    {Yfull : Fin n → (Fin n → Bool) → ℝ} {f : (i : Fin n) → (Fin n → Bool) → Δ i}
    {d₁ d₀ : ∀ i, Δ i} {Y₁ Y₀ : Fin n → ℝ} (hout : HasExposureOutcomes f Yfull d₁ d₀ Y₁ Y₀)
    (ω : Ω) :
    netHT P W Yfull f d₁ d₀ ω =
      (1 / (n : ℝ)) * ∑ k : Fin (2 * n),
        (netYVec Y₁ Y₀ k / netPiMatrix P W f d₁ d₀ k k) * netD W f d₁ d₀ k ω := by
  rw [sum_fin_two_mul, netHT_apply]
  rw [hasExposureOutcomes_iff] at hout
  simp only [netObs_mul_boolIndicator_netExpBool hout.1,
    netObs_mul_boolIndicator_netExpBool hout.2, netYVec_netFirstIdx, netPiMatrix_netFirstIdx,
    netD_netFirstIdx, netYVec_netSecondIdx, netPiMatrix_netSecondIdx, netD_netSecondIdx,
    Finset.sum_sub_distrib]
  congr 1; rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Centered linear expansion of `netHT - netATE` in terms of `netD - E[netD]`. -/
theorem netHT_sub_netATE_eq {P : Measure Ω} {W : Fin n → Ω → Bool}
    {Yfull : Fin n → (Fin n → Bool) → ℝ} {f : (i : Fin n) → (Fin n → Bool) → Δ i}
    {d₁ d₀ : ∀ i, Δ i} {Y₁ Y₀ : Fin n → ℝ} (hout : HasExposureOutcomes f Yfull d₁ d₀ Y₁ Y₀)
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i) (ω : Ω) :
    netHT P W Yfull f d₁ d₀ ω - netATE Y₁ Y₀ =
      (1 / (n : ℝ)) * ∑ k : Fin (2 * n),
        (netYVec Y₁ Y₀ k / netPiMatrix P W f d₁ d₀ k k) *
          (netD W f d₁ d₀ k ω - netPiMatrix P W f d₁ d₀ k k) := by
  have hpi_ne : ∀ k : Fin (2 * n), netPiMatrix P W f d₁ d₀ k k ≠ 0 := fun k ↦ by
    rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simpa using (h₁ i).ne'
    · simpa using (h₀ i).ne'
  have hsum_Y : ∑ k : Fin (2 * n),
      (netYVec Y₁ Y₀ k / netPiMatrix P W f d₁ d₀ k k) * netPiMatrix P W f d₁ d₀ k k =
      ∑ i : Fin n, (Y₁ i - Y₀ i) := by
    calc ∑ k : Fin (2 * n),
          (netYVec Y₁ Y₀ k / netPiMatrix P W f d₁ d₀ k k) * netPiMatrix P W f d₁ d₀ k k
      _ = ∑ k : Fin (2 * n), netYVec Y₁ Y₀ k :=
        Finset.sum_congr rfl fun k _ ↦ div_mul_cancel₀ _ (hpi_ne k)
      _ = ∑ i : Fin n, (Y₁ i - Y₀ i) := by
        rw [sum_fin_two_mul, Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        simp
  rw [netHT_eq_sum_netD P W hout ω, netATE_def, ← hsum_Y, ← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ (mul_sub _ _ _).symm)

/-- `netHT` belongs to `ℒ²(P)` whenever `W` is coordinatewise measurable. -/
theorem memLp_two_netHT {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin n → Ω → Bool}
    (hW : ∀ j, Measurable (W j)) (Yfull : Fin n → (Fin n → Bool) → ℝ)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ d₀ : ∀ i, Δ i) :
    MemLp (netHT P W Yfull f d₁ d₀) 2 P := by
  let M : ℝ := |1 / (n : ℝ)| * ∑ i : Fin n,
    (∑ w : Fin n → Bool, |Yfull i w|) * (|(netProb₁ P W f d₁ i)⁻¹| + |(netProb₀ P W f d₀ i)⁻¹|)
  have hm : Measurable (netHT P W Yfull f d₁ d₀) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (((measurable_netObs hW Yfull i).mul
        (measurable_boolIndicator (measurable_netExpBool hW f d₁) i)).div_const _).sub
      (((measurable_netObs hW Yfull i).mul
        (measurable_boolIndicator (measurable_netExpBool hW f d₀) i)).div_const _)).const_mul _
  refine memLp_of_bounded (a := -M) (b := M) (Eventually.of_forall fun ω ↦ abs_le.mp ?_)
    hm.aestronglyMeasurable 2
  rw [netHT_apply, abs_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)) (abs_nonneg _)
  have hw_le : |netObs W Yfull i ω| ≤ ∑ w : Fin n → Bool, |Yfull i w| := by
    rw [netObs_apply]
    exact Finset.single_le_sum (f := fun w ↦ |Yfull i w|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ (fun j ↦ W j ω))
  have hb1 : |boolIndicator (netExpBool W f d₁) i ω| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(boolIndicator_mem_Icc (netExpBool W f d₁) i ω).1],
      (boolIndicator_mem_Icc (netExpBool W f d₁) i ω).2⟩
  have hb0 : |boolIndicator (netExpBool W f d₀) i ω| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(boolIndicator_mem_Icc (netExpBool W f d₀) i ω).1],
      (boolIndicator_mem_Icc (netExpBool W f d₀) i ω).2⟩
  refine (abs_sub _ _).trans ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, abs_mul, abs_mul, abs_mul, abs_mul]
  have ht1 := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (abs_nonneg _) hb1).trans hw_le) (abs_nonneg (netProb₁ P W f d₁ i)⁻¹)
  have ht0 := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (abs_nonneg _) hb0).trans hw_le) (abs_nonneg (netProb₀ P W f d₀ i)⁻¹)
  linarith

/-- Unbiasedness of `netHT`: $\mathbb{E}_P[\widehat{\tau}^{\mathrm{HT}}] =
\tau(\delta_1, \delta_0)$. -/
theorem integral_netHT {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin n → Ω → Bool}
    (hW : ∀ j, Measurable (W j)) {Yfull : Fin n → (Fin n → Bool) → ℝ}
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i} {Y₁ Y₀ : Fin n → ℝ}
    (hout : HasExposureOutcomes f Yfull d₁ d₀ Y₁ Y₀)
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i) :
    ∫ ω, netHT P W Yfull f d₁ d₀ ω ∂P = netATE Y₁ Y₀ := by
  have hsub : ∫ ω, (netHT P W Yfull f d₁ d₀ ω - netATE Y₁ Y₀) ∂P = 0 := by
    simp_rw [netHT_sub_netATE_eq hout h₁ h₀]; rw [integral_const_mul]
    have hint : ∀ k : Fin (2 * n), Integrable (fun ω ↦
        (netYVec Y₁ Y₀ k / netPiMatrix P W f d₁ d₀ k k) *
          (netD W f d₁ d₀ k ω - netPiMatrix P W f d₁ d₀ k k)) P := fun k ↦
      (((memLp_two_netD hW f d₁ d₀ k).integrable one_le_two).sub (integrable_const _)).const_mul _
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint k]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
    rw [integral_const_mul, integral_sub ((memLp_two_netD hW f d₁ d₀ k).integrable one_le_two)
      (integrable_const _), integral_netD_eq hW, integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self, mul_zero]
  rw [integral_sub ((memLp_two_netHT hW Yfull f d₁ d₀).integrable one_le_two) (integrable_const _),
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hsub
  exact sub_eq_zero.mp hsub

/-- Exact matrix variance formula $\mathrm{Var}_P(\widehat{\tau}^{\mathrm{HT}}) =
\frac{1}{n^2} Y^\top \Pi^{-1} \Omega \Pi^{-1} Y$. -/
theorem variance_netHT_eq {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin n → Ω → Bool}
    (hW : ∀ j, Measurable (W j)) {Yfull : Fin n → (Fin n → Bool) → ℝ}
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i} {Y₁ Y₀ : Fin n → ℝ}
    (hout : HasExposureOutcomes f Yfull d₁ d₀ Y₁ Y₀)
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i) :
    variance (netHT P W Yfull f d₁ d₀) P =
      (1 / (n : ℝ) ^ 2) * dotProduct (netYVec Y₁ Y₀)
        (((netPiMatrix P W f d₁ d₀)⁻¹ * netOmega P W f d₁ d₀ *
          (netPiMatrix P W f d₁ d₀)⁻¹).mulVec (netYVec Y₁ Y₀)) := by
  let PiMat := netPiMatrix P W f d₁ d₀; let u : Fin (2 * n) → ℝ := PiMat⁻¹.mulVec (netYVec Y₁ Y₀)
  have hinv := inv_netPiMatrix (fun i ↦ (h₁ i).ne') (fun i ↦ (h₀ i).ne')
  have hu_eq : ∀ k, u k = netYVec Y₁ Y₀ k / netPiMatrix P W f d₁ d₀ k k := fun k ↦ by
    dsimp only [u, PiMat]; rw [hinv, Matrix.mulVec_diagonal, div_eq_inv_mul]
  have hfn : netHT P W Yfull f d₁ d₀ =
      fun ω ↦ (1 / (n : ℝ)) * ∑ k : Fin (2 * n), u k * netD W f d₁ d₀ k ω :=
    funext fun ω ↦ by rw [netHT_eq_sum_netD P W hout ω]; simp_rw [hu_eq]
  rw [hfn, variance_const_mul,
    variance_sum_mul_eq_dotProduct_covMatrixOfRV (memLp_two_netD hW f d₁ d₀) u]
  have hsymm : (PiMat⁻¹)ᵀ = PiMat⁻¹ := by simp [PiMat, hinv]
  have hquad : dotProduct u ((covMatrixOfRV P (netD W f d₁ d₀)).mulVec u) =
      dotProduct (netYVec Y₁ Y₀) ((PiMat⁻¹ * netOmega P W f d₁ d₀ * PiMat⁻¹).mulVec
        (netYVec Y₁ Y₀)) := by
    dsimp only [u]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm,
      dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, netOmega_def, Matrix.mul_assoc]
  rw [hquad]; ring

theorem integral_netBasisCV₁ {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin n → Ω → Bool}
    (hW : ∀ j, Measurable (W j)) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ : ∀ i, Δ i) (a₁ : Fin n → ℝ) :
    ∫ ω, netBasisCV₁ W f d₁ a₁ ω ∂P = (1 / (n : ℝ)) * ∑ i : Fin n, a₁ i * netProb₁ P W f d₁ i := by
  rw [netBasisCV₁_def, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    ((memLp_two_boolIndicator (measurable_netExpBool hW f d₁) i).integrable one_le_two).const_mul _]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [integral_const_mul, integral_boolIndicator_eq_measureReal (measurable_netExpBool hW f d₁) i]
  simp [netProb₁_def]

theorem integral_netBasisCV₀ {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin n → Ω → Bool}
    (hW : ∀ j, Measurable (W j)) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₀ : ∀ i, Δ i) (a₀ : Fin n → ℝ) :
    ∫ ω, netBasisCV₀ W f d₀ a₀ ω ∂P = (1 / (n : ℝ)) * ∑ i : Fin n, a₀ i * netProb₀ P W f d₀ i := by
  rw [netBasisCV₀_def, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    ((memLp_two_boolIndicator (measurable_netExpBool hW f d₀) i).integrable one_le_two).const_mul _]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [integral_const_mul, integral_boolIndicator_eq_measureReal (measurable_netExpBool hW f d₀) i]
  simp [netProb₀_def]

theorem memLp_two_netBasisCVPair {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin n → Ω → Bool}
    (hW : ∀ j, Measurable (W j)) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (a₁ a₀ : Fin n → ℝ) (r : Fin 2) :
    MemLp (netBasisCVPair W f d₁ d₀ a₁ a₀ r) 2 P := by
  rw [funext (netBasisCVPair_eq_sum_netD W f d₁ d₀ a₁ a₀ r)]
  exact (memLp_finsetSum Finset.univ fun k _ ↦
    (memLp_two_netD hW f d₁ d₀ k).const_mul _).const_mul _

/-- Equivalence of `netCV` with `controlVariate`, unbiasedness, and covariance identities. -/
theorem netCV_eq_controlVariate {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin n → Ω → Bool}
    (hW : ∀ j, Measurable (W j)) (Yfull : Fin n → (Fin n → Bool) → ℝ)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ d₀ : ∀ i, Δ i)
    (a₁ a₀ : Fin n → ℝ) (γ : Fin 2 → ℝ) :
    netCV P W Yfull f d₁ d₀ a₁ a₀ γ =
      controlVariate P (netHT P W Yfull f d₁ d₀) (netBasisCVPair W f d₁ d₀ a₁ a₀) γ := by
  ext ω; rw [netCV_apply, controlVariate_apply, Fin.sum_univ_two]
  simp only [netBasisCVPair_apply, ↓reduceIte, one_ne_zero, integral_netBasisCV₁ hW,
    integral_netBasisCV₀ hW]; ring

theorem integral_netCV {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin n → Ω → Bool}
    (hW : ∀ j, Measurable (W j)) {Yfull : Fin n → (Fin n → Bool) → ℝ}
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i} {Y₁ Y₀ : Fin n → ℝ}
    (hout : HasExposureOutcomes f Yfull d₁ d₀ Y₁ Y₀)
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i)
    (a₁ a₀ : Fin n → ℝ) (γ : Fin 2 → ℝ) :
    ∫ ω, netCV P W Yfull f d₁ d₀ a₁ a₀ γ ω ∂P = netATE Y₁ Y₀ := by
  rw [netCV_eq_controlVariate hW, integral_controlVariate
    ((memLp_two_netHT hW Yfull f d₁ d₀).integrable one_le_two)
    (fun r ↦ (memLp_two_netBasisCVPair hW f d₁ d₀ a₁ a₀ r).integrable one_le_two) γ,
    integral_netHT hW hout h₁ h₀]

theorem covMatrixOfRV_netBasisCVPair {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hW : ∀ j, Measurable (W j)) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (a₁ a₀ : Fin n → ℝ) :
    covMatrixOfRV P (netBasisCVPair W f d₁ d₀ a₁ a₀) =
      (1 / (n : ℝ) ^ 2) •
        ((netBlockBasis a₁ a₀)ᵀ * netOmega P W f d₁ d₀ * netBlockBasis a₁ a₀) := by
  ext r s
  rw [covMatrixOfRV_apply, funext (netBasisCVPair_eq_sum_netD W f d₁ d₀ a₁ a₀ r),
    funext (netBasisCVPair_eq_sum_netD W f d₁ d₀ a₁ a₀ s), covariance_const_mul_left,
    covariance_const_mul_right,
    covariance_sum_mul_eq_dotProduct_covMatrixOfRV (memLp_two_netD hW f d₁ d₀)]
  simp only [Matrix.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Matrix.transpose_apply, netOmega_apply, covMatrixOfRV_apply]
  rw [show (1 / (n : ℝ)) * ((1 / (n : ℝ)) * ∑ k, netBlockBasis a₁ a₀ k r *
      ∑ l, covariance (netD W f d₁ d₀ k) (netD W f d₁ d₀ l) P * netBlockBasis a₁ a₀ l s) =
    (1 / (n : ℝ) ^ 2) * ∑ k, netBlockBasis a₁ a₀ k r *
      ∑ l, covariance (netD W f d₁ d₀ k) (netD W f d₁ d₀ l) P * netBlockBasis a₁ a₀ l s by ring]
  congr 1; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem covariance_netHT_netBasisCVPair {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hW : ∀ j, Measurable (W j)) {Yfull : Fin n → (Fin n → Bool) → ℝ}
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i} {Y₁ Y₀ : Fin n → ℝ}
    (hout : HasExposureOutcomes f Yfull d₁ d₀ Y₁ Y₀)
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i)
    (a₁ a₀ : Fin n → ℝ) (r : Fin 2) :
    covariance (netHT P W Yfull f d₁ d₀) (netBasisCVPair W f d₁ d₀ a₁ a₀ r) P =
      (1 / (n : ℝ) ^ 2) *
        (((netBlockBasis a₁ a₀)ᵀ * netOmega P W f d₁ d₀ *
          (netPiMatrix P W f d₁ d₀)⁻¹).mulVec (netYVec Y₁ Y₀)) r := by
  let PiMat := netPiMatrix P W f d₁ d₀; let u : Fin (2 * n) → ℝ := PiMat⁻¹.mulVec (netYVec Y₁ Y₀)
  have hinv := inv_netPiMatrix (fun i ↦ (h₁ i).ne') (fun i ↦ (h₀ i).ne')
  have hu_eq : ∀ k, u k = netYVec Y₁ Y₀ k / netPiMatrix P W f d₁ d₀ k k := fun k ↦ by
    dsimp only [u, PiMat]; rw [hinv, Matrix.mulVec_diagonal, div_eq_inv_mul]
  have hht : netHT P W Yfull f d₁ d₀ =
      fun ω ↦ (1 / (n : ℝ)) * ∑ k : Fin (2 * n), u k * netD W f d₁ d₀ k ω :=
    funext fun ω ↦ by rw [netHT_eq_sum_netD P W hout ω]; simp_rw [hu_eq]
  rw [hht, funext (netBasisCVPair_eq_sum_netD W f d₁ d₀ a₁ a₀ r), covariance_const_mul_left,
    covariance_const_mul_right,
    covariance_sum_mul_eq_dotProduct_covMatrixOfRV (memLp_two_netD hW f d₁ d₀)]
  have hdot : dotProduct u ((covMatrixOfRV P (netD W f d₁ d₀)).mulVec
        (fun l ↦ netBlockBasis a₁ a₀ l r)) =
      (((netBlockBasis a₁ a₀)ᵀ * netOmega P W f d₁ d₀ * PiMat⁻¹).mulVec (netYVec Y₁ Y₀)) r := by
    have hmul : ((netBlockBasis a₁ a₀)ᵀ * netOmega P W f d₁ d₀ * PiMat⁻¹).mulVec (netYVec Y₁ Y₀) =
        ((netBlockBasis a₁ a₀)ᵀ * netOmega P W f d₁ d₀).mulVec u := by
      dsimp only [u]; rw [Matrix.mulVec_mulVec]
    rw [hmul]; simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      netOmega_apply, covMatrixOfRV_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [covariance_comm]; ring
  rw [hdot]; ring

private lemma psdPinv_smul_of_ne_zero {m : ℕ} {c : ℝ} (hc : c ≠ 0) (H : Matrix (Fin m) (Fin m) ℝ) :
    psdPinv (c • H) = c⁻¹ • psdPinv H := by
  rw [psdPinv_def, psdPinv_def, Matrix.pinv_eq_iff_isMoorePenroseInverse]
  have hMP := Matrix.isMoorePenroseInverse_pinv H
  rw [Matrix.isMoorePenroseInverse_iff] at hMP ⊢
  rcases hMP with ⟨h1, h2, h3, h4⟩
  have hc1 : (c • H) * (c⁻¹ • H.pinv) = H * H.pinv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hc2 : (c⁻¹ • H.pinv) * (c • H) = H.pinv * H := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact ⟨by rw [hc1, Matrix.mul_smul, h1], by rw [hc2, Matrix.mul_smul, h2],
    hc1.symm ▸ h3, hc2.symm ▸ h4⟩

/-- Agreement of `netOptGamma` with `optControlVariateCoeff` whenever `0 < n`. -/
theorem netOptGamma_eq_optControlVariateCoeff {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hn : 0 < n) (hW : ∀ j, Measurable (W j))
    {Yfull : Fin n → (Fin n → Bool) → ℝ} {f : (i : Fin n) → (Fin n → Bool) → Δ i}
    {d₁ d₀ : ∀ i, Δ i} {Y₁ Y₀ : Fin n → ℝ} (hout : HasExposureOutcomes f Yfull d₁ d₀ Y₁ Y₀)
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i)
    (a₁ a₀ : Fin n → ℝ) :
    netOptGamma P W f d₁ d₀ Y₁ Y₀ a₁ a₀ =
      optControlVariateCoeff P (netHT P W Yfull f d₁ d₀) (netBasisCVPair W f d₁ d₀ a₁ a₀) := by
  have hc : (1 / (n : ℝ) ^ 2) ≠ 0 := one_div_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne'))
  rw [optControlVariateCoeff_def, covMatrixOfRV_netBasisCVPair hW, psdPinv_smul_of_ne_zero hc]
  have hcov : (fun r ↦ covariance (netHT P W Yfull f d₁ d₀) (netBasisCVPair W f d₁ d₀ a₁ a₀ r) P) =
      (1 / (n : ℝ) ^ 2) • (((netBlockBasis a₁ a₀)ᵀ * netOmega P W f d₁ d₀ *
        (netPiMatrix P W f d₁ d₀)⁻¹).mulVec (netYVec Y₁ Y₀)) :=
    funext fun r ↦ covariance_netHT_netBasisCVPair hW hout h₁ h₀ a₁ a₀ r
  rw [hcov, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]; rfl

/-- Global variance optimality of `netOptGamma`: for every `γ : Fin 2 → ℝ`,
`Var(netCV ... netOptGamma) ≤ Var(netCV ... γ)`, holding unconditionally. -/
theorem variance_netCV_netOptGamma_le {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hW : ∀ j, Measurable (W j)) {Yfull : Fin n → (Fin n → Bool) → ℝ}
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i} {Y₁ Y₀ : Fin n → ℝ}
    (hout : HasExposureOutcomes f Yfull d₁ d₀ Y₁ Y₀)
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i)
    (a₁ a₀ : Fin n → ℝ) (γ : Fin 2 → ℝ) :
    variance (netCV P W Yfull f d₁ d₀ a₁ a₀ (netOptGamma P W f d₁ d₀ Y₁ Y₀ a₁ a₀)) P ≤
      variance (netCV P W Yfull f d₁ d₀ a₁ a₀ γ) P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz : ∀ g : Fin 2 → ℝ, netCV P W Yfull f d₁ d₀ a₁ a₀ g = 0 := fun g ↦
      funext fun ω ↦ by simp [netCV, netHT, netBasisCV₁, netBasisCV₀]
    simp [hz]
  · rw [netOptGamma_eq_optControlVariateCoeff hn hW hout h₁ h₀, netCV_eq_controlVariate hW,
      netCV_eq_controlVariate hW]
    exact variance_controlVariate_opt_le (memLp_two_netHT hW Yfull f d₁ d₀)
      (memLp_two_netBasisCVPair hW f d₁ d₀ a₁ a₀) γ

/-- Closed-form variance of the optimal network-interference control variate estimator:
$\mathrm{Var}_P(\widehat{\tau}^{\mathrm{CV}}(\gamma^*)) = \frac{1}{n^2}\big(Y^\top \Pi^{-1} \Omega
\Pi^{-1} Y - Y^\top \Pi^{-1} \Omega B (B^\top \Omega B)^+ B^\top \Omega \Pi^{-1} Y\big)$. -/
theorem variance_netCV_netOptGamma_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hW : ∀ j, Measurable (W j)) {Yfull : Fin n → (Fin n → Bool) → ℝ}
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i} {Y₁ Y₀ : Fin n → ℝ}
    (hout : HasExposureOutcomes f Yfull d₁ d₀ Y₁ Y₀)
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i)
    (a₁ a₀ : Fin n → ℝ) :
    let B := netBlockBasis a₁ a₀; let Ωmat := netOmega P W f d₁ d₀
    let PiMat := netPiMatrix P W f d₁ d₀; let Y := netYVec Y₁ Y₀
    variance (netCV P W Yfull f d₁ d₀ a₁ a₀ (netOptGamma P W f d₁ d₀ Y₁ Y₀ a₁ a₀)) P =
      (1 / (n : ℝ) ^ 2) * (dotProduct Y ((PiMat⁻¹ * Ωmat * PiMat⁻¹).mulVec Y) -
        dotProduct Y ((PiMat⁻¹ * Ωmat * B * psdPinv (Bᵀ * Ωmat * B) * Bᵀ * Ωmat * PiMat⁻¹).mulVec
          Y)) := by
  intro B Ωmat PiMat Y
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz : netCV P W Yfull f d₁ d₀ a₁ a₀ (netOptGamma P W f d₁ d₀ Y₁ Y₀ a₁ a₀) = 0 :=
      funext fun ω ↦ by simp [netCV, netHT, netBasisCV₁, netBasisCV₀]
    rw [hz, variance_zero]; simp
  · rw [netOptGamma_eq_optControlVariateCoeff hn hW hout h₁ h₀, netCV_eq_controlVariate hW,
      variance_controlVariate_opt_eq (memLp_two_netHT hW Yfull f d₁ d₀)
        (memLp_two_netBasisCVPair hW f d₁ d₀ a₁ a₀),
      ← netOptGamma_eq_optControlVariateCoeff hn hW hout h₁ h₀, variance_netHT_eq hW hout h₁ h₀]
    have hcov : (fun r ↦ covariance (netHT P W Yfull f d₁ d₀)
          (netBasisCVPair W f d₁ d₀ a₁ a₀ r) P) =
        (1 / (n : ℝ) ^ 2) • ((Bᵀ * Ωmat * PiMat⁻¹).mulVec Y) :=
      funext fun r ↦ covariance_netHT_netBasisCVPair hW hout h₁ h₀ a₁ a₀ r
    have hsymm_Pi : (PiMat⁻¹)ᵀ = PiMat⁻¹ := by
      simp [PiMat, inv_netPiMatrix (fun i ↦ (h₁ i).ne') (fun i ↦ (h₀ i).ne')]
    have hsymm_Om : Ωmatᵀ = Ωmat := (isSymm_netOmega P W f d₁ d₀).eq
    have hdot : dotProduct ((Bᵀ * Ωmat * PiMat⁻¹).mulVec Y) (netOptGamma P W f d₁ d₀ Y₁ Y₀ a₁ a₀) =
        dotProduct Y ((PiMat⁻¹ * Ωmat * B * psdPinv (Bᵀ * Ωmat * B) * Bᵀ * Ωmat * PiMat⁻¹).mulVec
          Y) := by
      rw [netOptGamma, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp only [B, Ωmat, PiMat, Y, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm_Om,
        hsymm_Pi, Matrix.mulVec_mulVec, Matrix.mul_assoc]; rw [dotProduct_comm]
    rw [hcov, smul_dotProduct, smul_eq_mul, hdot]; ring
end MeasurableCV
end ControlVariates

/-! ### 4. Plug-in Estimation, Coefficient Bound & Asymptotics (Section 3.3, Lemma EC.6, Theorem 3)
-/

section PlugInFixedSize

variable {Ω : Type*} {n : ℕ} {Δ : Fin n → Type*} [MeasurableSpace Ω] [∀ i, DecidableEq (Δ i)]

/-- Horvitz–Thompson unit-level outcome estimate $\widehat{Y}_i(\delta_1)$ under exposure `d₁`. -/
noncomputable def netYHat₁ (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ : ∀ i, Δ i) (i : Fin n) (ω : Ω) : ℝ :=
  netObs W Yfull i ω * boolIndicator (netExpBool W f d₁) i ω / netProb₁ P W f d₁ i
/-- Horvitz–Thompson unit-level outcome estimate $\widehat{Y}_i(\delta_0)$ under exposure `d₀`. -/
noncomputable def netYHat₀ (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₀ : ∀ i, Δ i) (i : Fin n) (ω : Ω) : ℝ :=
  netObs W Yfull i ω * boolIndicator (netExpBool W f d₀) i ω / netProb₀ P W f d₀ i
/-- Stacked `2n`-dimensional Horvitz–Thompson outcome estimate
$(\widehat{Y}(\delta_1)^\top, -\widehat{Y}(\delta_0)^\top)^\top$. -/
noncomputable def netYHatVec (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (k : Fin (2 * n)) (ω : Ω) : ℝ :=
  netYVec (fun i ↦ netYHat₁ P W Yfull f d₁ i ω) (fun i ↦ netYHat₀ P W Yfull f d₀ i ω) k

/-- Plug-in Horvitz–Thompson coefficient estimator $\widehat{\gamma}^{\mathrm{HT}}$. -/
noncomputable def netGammaHat (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (a₁ a₀ : Fin n → ℝ) (ω : Ω) : Fin 2 → ℝ :=
  (psdPinv ((netBlockBasis a₁ a₀)ᵀ * netOmega P W f d₁ d₀ * netBlockBasis a₁ a₀)).mulVec
    (((netBlockBasis a₁ a₀)ᵀ * netOmega P W f d₁ d₀ *
      (netPiMatrix P W f d₁ d₀)⁻¹).mulVec (fun k ↦ netYHatVec P W Yfull f d₁ d₀ k ω))
/-- Plug-in network-interference control variate estimator
$\widehat{\tau}^{\mathrm{CV}}(\widehat{\gamma}^{\mathrm{HT}})$. -/
noncomputable def netPlugInCV (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (a₁ a₀ : Fin n → ℝ) (ω : Ω) : ℝ :=
  netCV P W Yfull f d₁ d₀ a₁ a₀ (netGammaHat P W Yfull f d₁ d₀ a₁ a₀ ω) ω

theorem netYHatVec_eq_mul_netD (P : Measure Ω) (W : Fin n → Ω → Bool)
    {Yfull : Fin n → (Fin n → Bool) → ℝ} {f : (i : Fin n) → (Fin n → Bool) → Δ i}
    {d₁ d₀ : ∀ i, Δ i} {Y₁ Y₀ : Fin n → ℝ} (hout : HasExposureOutcomes f Yfull d₁ d₀ Y₁ Y₀)
    (k : Fin (2 * n)) (ω : Ω) :
    netYHatVec P W Yfull f d₁ d₀ k ω =
      (netYVec Y₁ Y₀ k / netPiMatrix P W f d₁ d₀ k k) * netD W f d₁ d₀ k ω := by
  rw [hasExposureOutcomes_iff] at hout
  rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp only [netYHatVec, netYVec_netFirstIdx, netYHat₁,
      netObs_mul_boolIndicator_netExpBool hout.1, netPiMatrix_netFirstIdx, netD_netFirstIdx]; ring
  · simp only [netYHatVec, netYVec_netSecondIdx, netYHat₀,
      netObs_mul_boolIndicator_netExpBool hout.2, netPiMatrix_netSecondIdx, netD_netSecondIdx]; ring

/-- Unbiasedness of `netYHatVec`: $\mathbb{E}_P[\widehat{Y}_k] = Y_k$. -/
theorem integral_netYHatVec {P : Measure Ω} {W : Fin n → Ω → Bool}
    (hW : ∀ j, Measurable (W j)) {Yfull : Fin n → (Fin n → Bool) → ℝ}
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i} {Y₁ Y₀ : Fin n → ℝ}
    (hout : HasExposureOutcomes f Yfull d₁ d₀ Y₁ Y₀)
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i) (k : Fin (2 * n)) :
    ∫ ω, netYHatVec P W Yfull f d₁ d₀ k ω ∂P = netYVec Y₁ Y₀ k := by
  have hpi_ne : netPiMatrix P W f d₁ d₀ k k ≠ 0 := by
    rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simpa using (h₁ i).ne'
    · simpa using (h₀ i).ne'
  simp_rw [netYHatVec_eq_mul_netD P W hout k]
  rw [integral_const_mul, integral_netD_eq hW, div_mul_cancel₀ _ hpi_ne]

theorem integral_netGammaHat {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin n → Ω → Bool}
    (hW : ∀ j, Measurable (W j)) {Yfull : Fin n → (Fin n → Bool) → ℝ}
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i} {Y₁ Y₀ : Fin n → ℝ}
    (hout : HasExposureOutcomes f Yfull d₁ d₀ Y₁ Y₀)
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i)
    (a₁ a₀ : Fin n → ℝ) (r : Fin 2) :
    ∫ ω, netGammaHat P W Yfull f d₁ d₀ a₁ a₀ ω r ∂P = netOptGamma P W f d₁ d₀ Y₁ Y₀ a₁ a₀ r := by
  let B := netBlockBasis a₁ a₀
  let L : Matrix (Fin 2) (Fin (2 * n)) ℝ :=
    psdPinv (Bᵀ * netOmega P W f d₁ d₀ * B) *
      (Bᵀ * netOmega P W f d₁ d₀ * (netPiMatrix P W f d₁ d₀)⁻¹)
  have hL : ∀ ω, netGammaHat P W Yfull f d₁ d₀ a₁ a₀ ω r =
      ∑ k : Fin (2 * n), L r k * netYHatVec P W Yfull f d₁ d₀ k ω := fun ω ↦ by
    rw [netGammaHat, Matrix.mulVec_mulVec]; rfl
  have hint_Y (k : Fin (2 * n)) : Integrable (netYHatVec P W Yfull f d₁ d₀ k) P := by
    rw [funext (netYHatVec_eq_mul_netD P W hout k)]
    exact ((memLp_two_netD hW f d₁ d₀ k).integrable one_le_two).const_mul _
  simp_rw [hL]; rw [integral_finsetSum Finset.univ fun k _ ↦ (hint_Y k).const_mul _]
  simp_rw [integral_const_mul, integral_netYHatVec hW hout h₁ h₀]
  rw [netOptGamma, Matrix.mulVec_mulVec]; rfl

/-- Measurability of `netPlugInCV` from coordinatewise measurability of `W`. -/
theorem measurable_netPlugInCV (P : Measure Ω) {W : Fin n → Ω → Bool}
    (hW : ∀ j, Measurable (W j)) (Yfull : Fin n → (Fin n → Bool) → ℝ)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ d₀ : ∀ i, Δ i) (a₁ a₀ : Fin n → ℝ) :
    Measurable (netPlugInCV P W Yfull f d₁ d₀ a₁ a₀) := by
  have hm_ht : Measurable (netHT P W Yfull f d₁ d₀) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (((measurable_netObs hW Yfull i).mul
        (measurable_boolIndicator (measurable_netExpBool hW f d₁) i)).div_const _).sub
      (((measurable_netObs hW Yfull i).mul
        (measurable_boolIndicator (measurable_netExpBool hW f d₀) i)).div_const _)).const_mul _
  have hm_yh (k : Fin (2 * n)) : Measurable (netYHatVec P W Yfull f d₁ d₀ k) := by
    rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [show netYHatVec P W Yfull f d₁ d₀ (netFirstIdx i) =
        fun ω ↦ netObs W Yfull i ω * boolIndicator (netExpBool W f d₁) i ω /
          netProb₁ P W f d₁ i from funext fun ω ↦ by simp [netYHatVec, netYHat₁]]
      exact ((measurable_netObs hW Yfull i).mul
        (measurable_boolIndicator (measurable_netExpBool hW f d₁) i)).div_const _
    · rw [show netYHatVec P W Yfull f d₁ d₀ (netSecondIdx i) =
        fun ω ↦ -(netObs W Yfull i ω * boolIndicator (netExpBool W f d₀) i ω /
          netProb₀ P W f d₀ i) from funext fun ω ↦ by simp [netYHatVec, netYHat₀]]
      exact (((measurable_netObs hW Yfull i).mul
        (measurable_boolIndicator (measurable_netExpBool hW f d₀) i)).div_const _).neg
  have hm_gh (r : Fin 2) : Measurable (fun ω ↦ netGammaHat P W Yfull f d₁ d₀ a₁ a₀ ω r) := by
    let B := netBlockBasis a₁ a₀
    let L := psdPinv (Bᵀ * netOmega P W f d₁ d₀ * B) *
      (Bᵀ * netOmega P W f d₁ d₀ * (netPiMatrix P W f d₁ d₀)⁻¹)
    rw [show (fun ω ↦ netGammaHat P W Yfull f d₁ d₀ a₁ a₀ ω r) =
      fun ω ↦ ∑ k : Fin (2 * n), L r k * netYHatVec P W Yfull f d₁ d₀ k ω from
        funext fun ω ↦ by rw [netGammaHat, Matrix.mulVec_mulVec]; rfl]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ (hm_yh k).const_mul _
  exact (hm_ht.sub ((hm_gh 0).mul ((Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_boolIndicator (measurable_netExpBool hW f d₁) i).const_mul _).const_mul _
      |>.sub measurable_const))).sub ((hm_gh 1).mul ((Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_boolIndicator (measurable_netExpBool hW f d₀) i).const_mul _).const_mul _
      |>.sub measurable_const))

/-- Regularity conditions on basis vectors `a₁, a₀`: uniform coordinate boundedness and
linear-in-`n` smallest eigenvalue lower bound on `Bᵀ Ω B`. -/
structure IsNetRegularBases (P : Measure Ω) (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ d₀ : ∀ i, Δ i)
    (a₁ a₀ : Fin n → ℝ) (a_bar lam_Omega : ℝ) : Prop where
  /-- Strictly positive baseline eigenvalue constant `lam_Omega > 0`. -/
  lam_Omega_pos : 0 < lam_Omega
  /-- Uniform coordinate bound `|a₁ i| ≤ a_bar`. -/
  bdd₁ : ∀ i : Fin n, |a₁ i| ≤ a_bar
  /-- Uniform coordinate bound `|a₀ i| ≤ a_bar`. -/
  bdd₀ : ∀ i : Fin n, |a₀ i| ≤ a_bar
  /-- Smallest-eigenvalue lower bound `lam_Omega * n ≤ λ_min(Bᵀ Ω B)`. -/
  eig_ge : lam_Omega * (n : ℝ) ≤
    sortedEigenvalue ((netBlockBasis a₁ a₀)ᵀ * netOmega P W f d₁ d₀ * netBlockBasis a₁ a₀) 1

private lemma isSymm_gram_netBlockBasis (P : Measure Ω) (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ d₀ : ∀ i, Δ i) (a₁ a₀ : Fin n → ℝ) :
    ((netBlockBasis a₁ a₀)ᵀ * netOmega P W f d₁ d₀ * netBlockBasis a₁ a₀).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_netOmega P W f d₁ d₀).eq, Matrix.mul_assoc]

/-- Under `IsNetRegularBases` and `0 < n`, `psdPinv (Bᵀ Ω B) = (Bᵀ Ω B)⁻¹`. -/
theorem IsNetRegularBases.psdPinv_eq_inv {P : Measure Ω} {W : Fin n → Ω → Bool}
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i} {a₁ a₀ : Fin n → ℝ}
    {a_bar lam_Omega : ℝ} (hreg : IsNetRegularBases P W f d₁ d₀ a₁ a₀ a_bar lam_Omega)
    (hn : 0 < n) :
    psdPinv ((netBlockBasis a₁ a₀)ᵀ * netOmega P W f d₁ d₀ * netBlockBasis a₁ a₀) =
      ((netBlockBasis a₁ a₀)ᵀ * netOmega P W f d₁ d₀ * netBlockBasis a₁ a₀)⁻¹ := by
  exact psdPinv_eq_inv_of_posDef (posDef_of_le_sortedEigenvalue_one
    (isSymm_gram_netBlockBasis P W f d₁ d₀ a₁ a₀)
    (mul_pos hreg.lam_Omega_pos (Nat.cast_pos.mpr hn)) hreg.eig_ge)

private lemma abs_netYVec_div_netPiMatrix_le {P : Measure Ω} {W : Fin n → Ω → Bool}
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i}
    {N : Fin (2 * n) → Finset (Fin (2 * n))} {π_lo d_bar α β y_bar : ℝ}
    (hdes : IsNetInterferenceDesign P W f d₁ d₀ N π_lo d_bar α β) (hn : 0 < n)
    {Y₁ Y₀ : Fin n → ℝ} (hy_nn : 0 ≤ y_bar)
    (hY₁ : ∀ i, |Y₁ i| ≤ y_bar) (hY₀ : ∀ i, |Y₀ i| ≤ y_bar) (k : Fin (2 * n)) :
    |netYVec Y₁ Y₀ k / netPiMatrix P W f d₁ d₀ k k| ≤ (y_bar / π_lo) * (n : ℝ) ^ β := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlo_pos : 0 < π_lo * (n : ℝ) ^ (-β) :=
    mul_pos hdes.π_lo_pos (Real.rpow_pos_of_pos hn_pos (-β))
  have hpi_ge : π_lo * (n : ℝ) ^ (-β) ≤ netPiMatrix P W f d₁ d₀ k k := by
    rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simpa using hdes.positivity₁ i
    · simpa using hdes.positivity₀ i
  have hy_le : |netYVec Y₁ Y₀ k| ≤ y_bar := by
    rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simpa using hY₁ i
    · simpa using hY₀ i
  rw [abs_div, abs_of_pos (hlo_pos.trans_le hpi_ge)]
  calc |netYVec Y₁ Y₀ k| / netPiMatrix P W f d₁ d₀ k k
      ≤ y_bar / (π_lo * (n : ℝ) ^ (-β)) := div_le_div₀ hy_nn hy_le hlo_pos hpi_ge
    _ = (y_bar / π_lo) * (n : ℝ) ^ β := by
        rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg]

/-- Growth bound on the variance-minimizing coefficients:
$|\gamma^*_r| \le \frac{\sqrt{2}\,\overline{y}\,\sqrt{\overline{d}}}{\underline{\pi}\,
\sqrt{\underline{\lambda}_\Omega}} n^{\alpha / 2 + \beta}$. -/
theorem abs_netOptGamma_le {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin n → Ω → Bool}
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i}
    {N : Fin (2 * n) → Finset (Fin (2 * n))} {a₁ a₀ Y₁ Y₀ : Fin n → ℝ}
    {π_lo d_bar α β a_bar lam_Omega y_bar : ℝ}
    (hdes : IsNetInterferenceDesign P W f d₁ d₀ N π_lo d_bar α β)
    (hreg : IsNetRegularBases P W f d₁ d₀ a₁ a₀ a_bar lam_Omega) (hn : 0 < n)
    (hY₁ : ∀ i, |Y₁ i| ≤ y_bar) (hY₀ : ∀ i, |Y₀ i| ≤ y_bar) (r : Fin 2) :
    |netOptGamma P W f d₁ d₀ Y₁ Y₀ a₁ a₀ r| ≤
      (Real.sqrt 2 * y_bar * Real.sqrt d_bar / (π_lo * Real.sqrt lam_Omega)) *
        (n : ℝ) ^ (α / 2 + β) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hy_nn : 0 ≤ y_bar := (abs_nonneg _).trans (hY₁ ⟨0, hn⟩)
  let B := netBlockBasis a₁ a₀; let Ωmat := netOmega P W f d₁ d₀
  let PiMat := netPiMatrix P W f d₁ d₀; let u : Fin (2 * n) → ℝ := PiMat⁻¹.mulVec (netYVec Y₁ Y₀)
  let H : Matrix (Fin 2) (Fin 2) ℝ := Bᵀ * Ωmat * B
  let γOpt := netOptGamma P W f d₁ d₀ Y₁ Y₀ a₁ a₀
  have hinv := inv_netPiMatrix (fun i ↦ (hdes.netProb₁_pos hn i).ne')
    (fun i ↦ (hdes.netProb₀_pos hn i).ne')
  have hu_bdd : ∀ k, |u k| ≤ (y_bar / π_lo) * (n : ℝ) ^ β := fun k ↦ by
    have huk : u k = netYVec Y₁ Y₀ k / PiMat k k := by
      dsimp only [u, PiMat]; rw [hinv, Matrix.mulVec_diagonal, div_eq_inv_mul]
    rw [huk]; exact abs_netYVec_div_netPiMatrix_le hdes hn hy_nn hY₁ hY₀ k
  have hU_nn : 0 ≤ (y_bar / π_lo) * (n : ℝ) ^ β :=
    mul_nonneg (div_nonneg hy_nn hdes.π_lo_pos.le) (Real.rpow_nonneg hn_pos.le β)
  have hquad_u : dotProduct u (Ωmat.mulVec u) ≤
      2 * (n : ℝ) * (d_bar * (n : ℝ) ^ α) * ((y_bar / π_lo) * (n : ℝ) ^ β) ^ 2 := by
    simpa [Ωmat, netOmega_def, Fintype.card_fin, Nat.cast_mul, mul_assoc] using
      dotProduct_covMatrixOfRV_mulVec_le hdes.dep (netD_mem_Icc W f d₁ d₀) hdes.card_le hU_nn hu_bdd
  have hH_symm : H.IsSymm := isSymm_gram_netBlockBasis P W f d₁ d₀ a₁ a₀
  have hγ_quad_eq : dotProduct γOpt (H.mulVec γOpt) =
      dotProduct u ((Ωmat * B * psdPinv H * Bᵀ * Ωmat).mulVec u) := by
    have hγ_u : γOpt = (psdPinv H).mulVec ((Bᵀ * Ωmat).mulVec u) := by
      dsimp only [γOpt, netOptGamma, B, Ωmat, PiMat, H, u]
      rw [← Matrix.mulVec_mulVec (netYVec Y₁ Y₀) ((netBlockBasis a₁ a₀)ᵀ * netOmega P W f d₁ d₀)
        (netPiMatrix P W f d₁ d₀)⁻¹]
    have hpinv3 : psdPinv H * H * psdPinv H = psdPinv H := by
      rw [psdPinv_def, Matrix.pinv_mul_self_mul_pinv]
    have hv_symm : (Bᵀ * Ωmat)ᵀ = Ωmat * B := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, (isSymm_netOmega P W f d₁ d₀).eq]
    rw [hγ_u, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_psdPinv hH_symm).eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hpinv3,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hv_symm,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]
    simp only [Matrix.mul_assoc]
  have hγ_quad_le : dotProduct γOpt (H.mulVec γOpt) ≤ dotProduct u (Ωmat.mulVec u) :=
    hγ_quad_eq.trans_le (dotProduct_mulVec_psdPinv_quadratic_le
      (posSemidef_netOmega hdes.measurable_W f d₁ d₀) B u)
  have hγ_quad_ge := le_dotProduct_mulVec_of_le_sortedEigenvalue_one hH_symm hreg.eig_ge γOpt
  have hlam_n_pos : 0 < lam_Omega * (n : ℝ) := mul_pos hreg.lam_Omega_pos hn_pos
  have hr_sq : (γOpt r) ^ 2 ≤ dotProduct γOpt γOpt := by
    rw [sq]; exact Finset.single_le_sum (f := fun s ↦ γOpt s * γOpt s)
      (fun s _ ↦ mul_self_nonneg (γOpt s)) (Finset.mem_univ r)
  let bound : ℝ := (Real.sqrt 2 * y_bar * Real.sqrt d_bar / (π_lo * Real.sqrt lam_Omega)) *
    (n : ℝ) ^ (α / 2 + β)
  have hbound_nn : 0 ≤ bound := mul_nonneg (div_nonneg
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hy_nn) (Real.sqrt_nonneg _))
    (mul_nonneg hdes.π_lo_pos.le (Real.sqrt_nonneg _))) (Real.rpow_nonneg hn_pos.le _)
  have hbound_sq : (lam_Omega * (n : ℝ)) * bound ^ 2 =
      2 * (n : ℝ) * (d_bar * (n : ℝ) ^ α) * ((y_bar / π_lo) * (n : ℝ) ^ β) ^ 2 := by
    have hrpow1 : ((n : ℝ) ^ (α / 2 + β)) ^ 2 = (n : ℝ) ^ α * ((n : ℝ) ^ β) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; ring
    dsimp only [bound]
    rw [mul_pow, hrpow1, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt hdes.d_bar_pos.le, Real.sq_sqrt hreg.lam_Omega_pos.le]
    field_simp [hdes.π_lo_pos.ne', hreg.lam_Omega_pos.ne']
  exact abs_le.mpr (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left (by
    calc (lam_Omega * (n : ℝ)) * (γOpt r) ^ 2
        ≤ (lam_Omega * (n : ℝ)) * dotProduct γOpt γOpt :=
          mul_le_mul_of_nonneg_left hr_sq hlam_n_pos.le
      _ ≤ 2 * (n : ℝ) * (d_bar * (n : ℝ) ^ α) * ((y_bar / π_lo) * (n : ℝ) ^ β) ^ 2 :=
          hγ_quad_ge.trans (hγ_quad_le.trans hquad_u)
      _ = (lam_Omega * (n : ℝ)) * bound ^ 2 := hbound_sq.symm) hlam_n_pos) hbound_nn)

private noncomputable def netZWeight (P : Measure Ω) (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ d₀ : ∀ i, Δ i)
    (Y₁ Y₀ a₁ a₀ : Fin n → ℝ) (r : Fin 2) (k : Fin (2 * n)) : ℝ :=
  let B := netBlockBasis a₁ a₀; let Ωmat := netOmega P W f d₁ d₀
  (psdPinv (Bᵀ * Ωmat * B) * (Bᵀ * Ωmat)) r k *
    (netYVec Y₁ Y₀ k / (netPiMatrix P W f d₁ d₀ k k) ^ 2)

private lemma netAsymptotic_single_step {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i}
    {N : Fin (2 * n) → Finset (Fin (2 * n))} {Yfull : Fin n → (Fin n → Bool) → ℝ}
    {Y₁ Y₀ a₁ a₀ : Fin n → ℝ} {π_lo d_bar α β a_bar lam_Omega y_bar : ℝ}
    (hn : 0 < n) (hdes : IsNetInterferenceDesign P W f d₁ d₀ N π_lo d_bar α β)
    (hreg : IsNetRegularBases P W f d₁ d₀ a₁ a₀ a_bar lam_Omega)
    (hout : HasExposureOutcomes f Yfull d₁ d₀ Y₁ Y₀)
    (hY : ∀ i : Fin n, |Y₁ i| ≤ y_bar ∧ |Y₀ i| ≤ y_bar) :
    let ξ : Fin (2 * n) → Ω → ℝ :=
      fun k ω ↦ netD W f d₁ d₀ k ω - netPiMatrix P W f d₁ d₀ k k
    let XCentered : Fin 2 → Ω → ℝ := fun r ω ↦
      netBasisCVPair W f d₁ d₀ a₁ a₀ r ω -
        (1 / (n : ℝ)) * ∑ k : Fin (2 * n), netBlockBasis a₁ a₀ k r * netPiMatrix P W f d₁ d₀ k k
    let γOpt := netOptGamma P W f d₁ d₀ Y₁ Y₀ a₁ a₀
    let θOracle := netCV P W Yfull f d₁ d₀ a₁ a₀ γOpt
    let θPlugIn := netPlugInCV P W Yfull f d₁ d₀ a₁ a₀
    let y' := max 0 y_bar; let a' := max 0 a_bar
    HasDependencyNeighborhoods P ξ N ∧ (∀ k, ∫ ω, ξ k ω ∂P = 0) ∧ (∀ k ω, |ξ k ω| ≤ 1) ∧
      (∀ k, |netYVec Y₁ Y₀ k / netPiMatrix P W f d₁ d₀ k k| ≤ (y' / π_lo) * (n : ℝ) ^ β) ∧
      (∀ r k, |netBlockBasis a₁ a₀ k r| ≤ a') ∧
      (∀ r, |γOpt r| ≤ (Real.sqrt 2 * y' * Real.sqrt d_bar / (π_lo * Real.sqrt lam_Omega)) *
        (n : ℝ) ^ (α / 2 + β)) ∧
      (∀ r k, |netZWeight P W f d₁ d₀ Y₁ Y₀ a₁ a₀ r k| ≤
        (2 * y' * a' * d_bar / (π_lo ^ 2 * lam_Omega)) * (n : ℝ) ^ (α + 2 * β - 1)) ∧
      (∀ ω, θOracle ω - netATE Y₁ Y₀ = (1 / (n : ℝ)) * ∑ k : Fin (2 * n),
        (netYVec Y₁ Y₀ k / netPiMatrix P W f d₁ d₀ k k -
          ∑ r : Fin 2, γOpt r * netBlockBasis a₁ a₀ k r) * ξ k ω) ∧
      (∀ r ω, XCentered r ω = (1 / (n : ℝ)) * ∑ k : Fin (2 * n), netBlockBasis a₁ a₀ k r * ξ k ω) ∧
      (∀ r ω, netGammaHat P W Yfull f d₁ d₀ a₁ a₀ ω r - γOpt r =
        ∑ k : Fin (2 * n), netZWeight P W f d₁ d₀ Y₁ Y₀ a₁ a₀ r k * ξ k ω) ∧
      (∀ ω, θPlugIn ω = θOracle ω -
        ∑ r : Fin 2, (netGammaHat P W Yfull f d₁ d₀ a₁ a₀ ω r - γOpt r) * XCentered r ω) := by
  intro ξ XCentered γOpt θOracle θPlugIn y' a'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hY₁ : ∀ i, |Y₁ i| ≤ y' := fun i ↦ (hY i).1.trans (le_max_right 0 y_bar)
  have hY₀ : ∀ i, |Y₀ i| ≤ y' := fun i ↦ (hY i).2.trans (le_max_right 0 y_bar)
  have hξ_eq : ξ = fun k ω ↦ netD W f d₁ d₀ k ω - ∫ ω', netD W f d₁ d₀ k ω' ∂P :=
    funext fun k ↦ funext fun ω ↦ by simp [ξ, integral_netD_eq hdes.measurable_W]
  have ha'_nn : 0 ≤ a' := le_max_left 0 a_bar
  have hwX : ∀ r k, |netBlockBasis a₁ a₀ k r| ≤ a' := fun r k ↦ by
    rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases r
    · exact (netBlockBasis_netFirstIdx_zero a₁ a₀ i).symm ▸
        (hreg.bdd₁ i).trans (le_max_right 0 a_bar)
    · exact (netBlockBasis_netFirstIdx_one a₁ a₀ i).symm ▸ (abs_zero (α := ℝ)).symm ▸ ha'_nn
    · exact (netBlockBasis_netSecondIdx_zero a₁ a₀ i).symm ▸ (abs_zero (α := ℝ)).symm ▸ ha'_nn
    · exact (netBlockBasis_netSecondIdx_one a₁ a₀ i).symm ▸
        (hreg.bdd₀ i).trans (le_max_right 0 a_bar)
  have hwZ : ∀ r k, |netZWeight P W f d₁ d₀ Y₁ Y₀ a₁ a₀ r k| ≤
      (2 * y' * a' * d_bar / (π_lo ^ 2 * lam_Omega)) * (n : ℝ) ^ (α + 2 * β - 1) := by
    intro r k
    let B := netBlockBasis a₁ a₀; let Ωmat := netOmega P W f d₁ d₀; let H := Bᵀ * Ωmat * B
    have hH_inv := abs_inv_apply_le_of_le_sortedEigenvalue_one
      (isSymm_gram_netBlockBasis P W f d₁ d₀ a₁ a₀) (mul_pos hreg.lam_Omega_pos hn_pos)
      hreg.eig_ge r
    have hBΩ : ∀ s : Fin 2, |(Bᵀ * Ωmat) s k| ≤ (d_bar * (n : ℝ) ^ α) * a' := fun s ↦ by
      have hsymm_eq : (Bᵀ * Ωmat) s k = (Ωmat.mulVec (fun m ↦ B m s)) k := by
        simp only [B, Ωmat, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hkx := congrArg (fun A ↦ A x k) (isSymm_netOmega P W f d₁ d₀).eq
        simp only [Matrix.transpose_apply] at hkx; rw [hkx, mul_comm]
      rw [hsymm_eq]
      dsimp only [Ωmat]; rw [netOmega_def]
      exact abs_mulVec_covMatrixOfRV_le hdes.dep (netD_mem_Icc W f d₁ d₀) hdes.card_le ha'_nn
        (hwX s) k
    have hmat_le : |(psdPinv H * (Bᵀ * Ωmat)) r k| ≤
        2 * (lam_Omega * (n : ℝ))⁻¹ * ((d_bar * (n : ℝ) ^ α) * a') := by
      rw [hreg.psdPinv_eq_inv hn, Matrix.mul_apply, Fin.sum_univ_two]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      have h0 := mul_le_mul (hH_inv 0) (hBΩ 0) (abs_nonneg _)
        (inv_nonneg.mpr (mul_pos hreg.lam_Omega_pos hn_pos).le)
      have h1 := mul_le_mul (hH_inv 1) (hBΩ 1) (abs_nonneg _)
        (inv_nonneg.mpr (mul_pos hreg.lam_Omega_pos hn_pos).le)
      linarith
    have hy_pi2 : |netYVec Y₁ Y₀ k / (netPiMatrix P W f d₁ d₀ k k) ^ 2| ≤
        (y' / π_lo ^ 2) * (n : ℝ) ^ (2 * β) := by
      have hlo_pos : 0 < π_lo * (n : ℝ) ^ (-β) :=
        mul_pos hdes.π_lo_pos (Real.rpow_pos_of_pos hn_pos (-β))
      have hpi_ge : π_lo * (n : ℝ) ^ (-β) ≤ netPiMatrix P W f d₁ d₀ k k := by
        rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · simpa using hdes.positivity₁ i
        · simpa using hdes.positivity₀ i
      have hy_k : |netYVec Y₁ Y₀ k| ≤ y' := by
        rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · simpa using hY₁ i
        · simpa using hY₀ i
      rw [abs_div, abs_of_pos (sq_pos_of_pos (hlo_pos.trans_le hpi_ge))]
      calc |netYVec Y₁ Y₀ k| / (netPiMatrix P W f d₁ d₀ k k) ^ 2
          ≤ y' / (π_lo * (n : ℝ) ^ (-β)) ^ 2 :=
            div_le_div₀ (le_max_left 0 y_bar) hy_k (sq_pos_of_pos hlo_pos)
              (pow_le_pow_left₀ hlo_pos.le hpi_ge 2)
        _ = (y' / π_lo ^ 2) * (n : ℝ) ^ (2 * β) := by
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-β)) 2, ← Real.rpow_mul hn_pos.le,
              div_mul_eq_div_div, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]; congr 2; ring
    have hmat_nn : 0 ≤ 2 * (lam_Omega * (n : ℝ))⁻¹ * ((d_bar * (n : ℝ) ^ α) * a') :=
      mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (mul_pos hreg.lam_Omega_pos hn_pos).le))
        (mul_nonneg (mul_nonneg hdes.d_bar_pos.le (Real.rpow_nonneg hn_pos.le α)) ha'_nn)
    dsimp only [netZWeight]; rw [abs_mul]
    refine (mul_le_mul hmat_le hy_pi2 (abs_nonneg _) hmat_nn).trans_eq ?_
    have hrpow : (n : ℝ) ^ α * (n : ℝ) ^ (2 * β) / (n : ℝ) = (n : ℝ) ^ (α + 2 * β - 1) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_sub_one hn_pos.ne']
    rw [mul_inv, show 2 * (lam_Omega⁻¹ * (n : ℝ)⁻¹) * (d_bar * (n : ℝ) ^ α * a') *
        (y' / π_lo ^ 2 * (n : ℝ) ^ (2 * β)) =
      (2 * y' * a' * d_bar / (π_lo ^ 2 * lam_Omega)) *
        ((n : ℝ) ^ α * (n : ℝ) ^ (2 * β) / (n : ℝ)) by
      field_simp [hdes.π_lo_pos.ne', hreg.lam_Omega_pos.ne', hn_pos.ne'], hrpow]
  have hX_eq : ∀ r ω, XCentered r ω =
      (1 / (n : ℝ)) * ∑ k : Fin (2 * n), netBlockBasis a₁ a₀ k r * ξ k ω := fun r ω ↦ by
    dsimp only [XCentered, ξ]; rw [netBasisCVPair_eq_sum_netD, ← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ (mul_sub _ _ _).symm)
  have hX_split : ∀ r : Fin 2, ∑ k : Fin (2 * n), netBlockBasis a₁ a₀ k r *
        netPiMatrix P W f d₁ d₀ k k =
      if r = 0 then ∑ i : Fin n, a₁ i * netProb₁ P W f d₁ i
      else ∑ i : Fin n, a₀ i * netProb₀ P W f d₀ i := fun r ↦ by
    rw [sum_fin_two_mul]; fin_cases r <;> simp
  refine ⟨hξ_eq ▸ hasDependencyNeighborhoods_sub_integral hdes.dep,
    fun k ↦ by
      dsimp only [ξ]
      rw [integral_sub ((memLp_two_netD hdes.measurable_W f d₁ d₀ k).integrable one_le_two)
        (integrable_const _), integral_netD_eq hdes.measurable_W, integral_const, probReal_univ,
        smul_eq_mul, one_mul, sub_self],
    fun k ω ↦ hξ_eq ▸ abs_sub_integral_le_one_of_mem_Icc
      (measurable_netD hdes.measurable_W f d₁ d₀ k) (netD_mem_Icc W f d₁ d₀ k) ω,
    abs_netYVec_div_netPiMatrix_le hdes hn (le_max_left 0 y_bar) hY₁ hY₀, hwX,
    abs_netOptGamma_le hdes hreg hn hY₁ hY₀, hwZ,
    fun ω ↦ ?_, hX_eq, fun r ω ↦ ?_, fun ω ↦ ?_⟩
  · have hcv_xc : θOracle ω - netATE Y₁ Y₀ =
        (netHT P W Yfull f d₁ d₀ ω - netATE Y₁ Y₀) - ∑ r : Fin 2, γOpt r * XCentered r ω := by
      dsimp only [θOracle, netCV, XCentered]
      rw [Fin.sum_univ_two, hX_split 0, hX_split 1]; simp [netBasisCVPair]; ring
    rw [hcv_xc, netHT_sub_netATE_eq hout (hdes.netProb₁_pos hn) (hdes.netProb₀_pos hn) ω]
    simp_rw [hX_eq, ← mul_assoc, Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Fin.sum_univ_two, Fin.sum_univ_two]; dsimp only [ξ]; ring
  · let B := netBlockBasis a₁ a₀; let Ωmat := netOmega P W f d₁ d₀
    let PiMat := netPiMatrix P W f d₁ d₀
    have hinv := inv_netPiMatrix (fun i ↦ (hdes.netProb₁_pos hn i).ne')
      (fun i ↦ (hdes.netProb₀_pos hn i).ne')
    have hdiff (k : Fin (2 * n)) :
        (PiMat⁻¹.mulVec (fun m ↦ netYHatVec P W Yfull f d₁ d₀ m ω - netYVec Y₁ Y₀ m)) k =
          (netYVec Y₁ Y₀ k / (PiMat k k) ^ 2) * ξ k ω := by
      have hpi_ne : netPiMatrix P W f d₁ d₀ k k ≠ 0 := by
        rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · simpa using (hdes.netProb₁_pos hn i).ne'
        · simpa using (hdes.netProb₀_pos hn i).ne'
      simp only [PiMat, hinv, Matrix.mulVec_diagonal, netYHatVec_eq_mul_netD P W hout, ξ]
      field_simp [hpi_ne]
    let A : Matrix (Fin 2) (Fin (2 * n)) ℝ := psdPinv (Bᵀ * Ωmat * B) * (Bᵀ * Ωmat)
    have hsub_eq : netGammaHat P W Yfull f d₁ d₀ a₁ a₀ ω r - γOpt r =
        (A.mulVec (PiMat⁻¹.mulVec (fun m ↦ netYHatVec P W Yfull f d₁ d₀ m ω - netYVec Y₁ Y₀ m)))
          r := by
      have hsub_vec : (fun m ↦ netYHatVec P W Yfull f d₁ d₀ m ω - netYVec Y₁ Y₀ m) =
          (fun m ↦ netYHatVec P W Yfull f d₁ d₀ m ω) - netYVec Y₁ Y₀ := rfl
      rw [hsub_vec, Matrix.mulVec_sub, Matrix.mulVec_sub]
      dsimp only [A, γOpt, netGammaHat, netOptGamma, B, Ωmat, PiMat]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, Pi.sub_apply]
    rw [hsub_eq]; change ∑ k : Fin (2 * n), A r k *
      (PiMat⁻¹.mulVec (fun m ↦ netYHatVec P W Yfull f d₁ d₀ m ω - netYVec Y₁ Y₀ m)) k = _
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hdiff k]; dsimp only [netZWeight, A, B, Ωmat, PiMat]; ring
  · dsimp only [θPlugIn, θOracle, netPlugInCV, netCV, XCentered]
    rw [Fin.sum_univ_two, hX_split 0, hX_split 1]; simp [netBasisCVPair]; ring

end PlugInFixedSize

section PlugInSequence

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Δ : (n : ℕ) → Fin n → Type*} [∀ n i, DecidableEq (Δ n i)]
  {W : (n : ℕ) → Fin n → Ω n → Bool} {f : (n : ℕ) → (i : Fin n) → (Fin n → Bool) → Δ n i}
  {d₁ d₀ : (n : ℕ) → ∀ i, Δ n i} {N : (n : ℕ) → Fin (2 * n) → Finset (Fin (2 * n))}
  {Yfull : (n : ℕ) → Fin n → (Fin n → Bool) → ℝ} {Y₁ Y₀ a₁ a₀ : (n : ℕ) → Fin n → ℝ}
  {π_lo d_bar α β a_bar lam_Omega y_bar : ℝ}

/-- Consistency in probability of `netPlugInCV` for `netATE` whenever `3 * α + 4 * β < 1`. -/
theorem tendsto_netPlugInCV_consistency
    (hdes : ∀ᶠ n in atTop,
      IsNetInterferenceDesign (P n) (W n) (f n) (d₁ n) (d₀ n) (N n) π_lo d_bar α β)
    (hreg : ∀ᶠ n in atTop,
      IsNetRegularBases (P n) (W n) (f n) (d₁ n) (d₀ n) (a₁ n) (a₀ n) a_bar lam_Omega)
    (hout : ∀ᶠ n in atTop, HasExposureOutcomes (f n) (Yfull n) (d₁ n) (d₀ n) (Y₁ n) (Y₀ n))
    (hY : ∀ᶠ n in atTop, ∀ i : Fin n, |Y₁ n i| ≤ y_bar ∧ |Y₀ n i| ≤ y_bar)
    (h34 : 3 * α + 4 * β < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real
      {ω | ε ≤ |netPlugInCV (P n) (W n) (Yfull n) (f n) (d₁ n) (d₀ n) (a₁ n) (a₀ n) ω -
        netATE (Y₁ n) (Y₀ n)|}) atTop (𝓝 0) := by
  obtain ⟨n₀, hn₀⟩ := hdes.exists
  have hs := ((eventually_gt_atTop 0).and (hdes.and (hreg.and (hout.and hY)))).mono
    fun n ⟨hn, hd, hr, ho, hy⟩ ↦ netAsymptotic_single_step hn hd hr ho hy
  exact tendsto_plugInControlVariate_consistency (p := 2) (K := 2)
    hn₀.α_nonneg hn₀.β_nonneg h34 (Eventually.of_forall fun n ↦ by simp [Fintype.card_fin])
    (hs.mono fun _ h ↦ h.1) (hs.mono fun _ h ↦ h.2.1) (hs.mono fun _ h ↦ h.2.2.1)
    (hdes.mono fun _ h ↦ h.card_le) (hs.mono fun _ h ↦ h.2.2.2.1) (hs.mono fun _ h ↦ h.2.2.2.2.1)
    (hs.mono fun _ h ↦ h.2.2.2.2.2.1) (hs.mono fun _ h ↦ h.2.2.2.2.2.2.1)
    (hs.mono fun _ h ↦ h.2.2.2.2.2.2.2.1) (hs.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.1)
    (hs.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.2.1) (hs.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.2.2) hε

/-- First-order asymptotic variance equivalence `(n : ℝ) * (Var(netPlugInCV) - Var(netCV γ*)) → 0`
whenever `4 * α + 4 * β < 1`. -/
theorem tendsto_netPlugInCV_variance_sub
    (hdes : ∀ᶠ n in atTop,
      IsNetInterferenceDesign (P n) (W n) (f n) (d₁ n) (d₀ n) (N n) π_lo d_bar α β)
    (hreg : ∀ᶠ n in atTop,
      IsNetRegularBases (P n) (W n) (f n) (d₁ n) (d₀ n) (a₁ n) (a₀ n) a_bar lam_Omega)
    (hout : ∀ᶠ n in atTop, HasExposureOutcomes (f n) (Yfull n) (d₁ n) (d₀ n) (Y₁ n) (Y₀ n))
    (hY : ∀ᶠ n in atTop, ∀ i : Fin n, |Y₁ n i| ≤ y_bar ∧ |Y₀ n i| ≤ y_bar)
    (h44 : 4 * α + 4 * β < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (variance (netPlugInCV (P n) (W n) (Yfull n) (f n) (d₁ n) (d₀ n) (a₁ n) (a₀ n)) (P n) -
        variance (netCV (P n) (W n) (Yfull n) (f n) (d₁ n) (d₀ n) (a₁ n) (a₀ n)
          (netOptGamma (P n) (W n) (f n) (d₁ n) (d₀ n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n))) (P n)))
      atTop (𝓝 0) := by
  obtain ⟨n₀, hn₀⟩ := hdes.exists
  have hs := ((eventually_gt_atTop 0).and (hdes.and (hreg.and (hout.and hY)))).mono
    fun n ⟨hn, hd, hr, ho, hy⟩ ↦ netAsymptotic_single_step hn hd hr ho hy
  exact tendsto_plugInControlVariate_variance_sub (p := 2) (K := 2)
    hn₀.α_nonneg hn₀.β_nonneg h44 (Eventually.of_forall fun n ↦ by simp [Fintype.card_fin])
    (hs.mono fun _ h ↦ h.1) (hs.mono fun _ h ↦ h.2.1) (hs.mono fun _ h ↦ h.2.2.1)
    (hdes.mono fun _ h ↦ h.card_le) (hs.mono fun _ h ↦ h.2.2.2.1) (hs.mono fun _ h ↦ h.2.2.2.2.1)
    (hs.mono fun _ h ↦ h.2.2.2.2.2.1) (hs.mono fun _ h ↦ h.2.2.2.2.2.2.1)
    (hs.mono fun _ h ↦ h.2.2.2.2.2.2.2.1) (hs.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.1)
    (hs.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.2.1) (hs.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.2.2)

/-- Studentized asymptotic normality of `netPlugInCV` toward `gaussianReal 0 1` whenever
`7 * α + 6 * β < 1` and `(n : ℝ) * Var(netCV γ*) ≥ c_lo > 0` eventually. -/
theorem tendstoInDistribution_netPlugInCV_studentized {c_lo : ℝ}
    (hmeas_W : ∀ n i, Measurable (W n i))
    (hdes : ∀ᶠ n in atTop,
      IsNetInterferenceDesign (P n) (W n) (f n) (d₁ n) (d₀ n) (N n) π_lo d_bar α β)
    (hreg : ∀ᶠ n in atTop,
      IsNetRegularBases (P n) (W n) (f n) (d₁ n) (d₀ n) (a₁ n) (a₀ n) a_bar lam_Omega)
    (hout : ∀ᶠ n in atTop, HasExposureOutcomes (f n) (Yfull n) (d₁ n) (d₀ n) (Y₁ n) (Y₀ n))
    (hY : ∀ᶠ n in atTop, ∀ i : Fin n, |Y₁ n i| ≤ y_bar ∧ |Y₀ n i| ≤ y_bar)
    (h76 : 7 * α + 6 * β < 1) (hc_lo : 0 < c_lo)
    (hvar_lo : ∀ᶠ n : ℕ in atTop, c_lo ≤ (n : ℝ) *
      variance (netCV (P n) (W n) (Yfull n) (f n) (d₁ n) (d₀ n) (a₁ n) (a₀ n)
        (netOptGamma (P n) (W n) (f n) (d₁ n) (d₀ n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n))) (P n)) :
    TendstoInDistribution (fun n ω ↦
      (netPlugInCV (P n) (W n) (Yfull n) (f n) (d₁ n) (d₀ n) (a₁ n) (a₀ n) ω -
        netATE (Y₁ n) (Y₀ n)) /
        Real.sqrt (variance (netPlugInCV (P n) (W n) (Yfull n) (f n) (d₁ n) (d₀ n) (a₁ n) (a₀ n))
          (P n)))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  obtain ⟨n₀, hn₀⟩ := hdes.exists
  have hs := ((eventually_gt_atTop 0).and (hdes.and (hreg.and (hout.and hY)))).mono
    fun n ⟨hn, hd, hr, ho, hy⟩ ↦ netAsymptotic_single_step hn hd hr ho hy
  exact tendstoInDistribution_plugInControlVariate_studentized (p := 2) (K := 2)
    hn₀.α_nonneg hn₀.β_nonneg h76
    (fun n ↦ measurable_netPlugInCV (P n) (hmeas_W n) (Yfull n) (f n) (d₁ n) (d₀ n) (a₁ n) (a₀ n))
    (Eventually.of_forall fun n ↦ by simp [Fintype.card_fin])
    (hs.mono fun _ h ↦ h.1) (hs.mono fun _ h ↦ h.2.1) (hs.mono fun _ h ↦ h.2.2.1)
    (hdes.mono fun _ h ↦ h.card_le) (hs.mono fun _ h ↦ h.2.2.2.1) (hs.mono fun _ h ↦ h.2.2.2.2.1)
    (hs.mono fun _ h ↦ h.2.2.2.2.2.1) (hs.mono fun _ h ↦ h.2.2.2.2.2.2.1)
    (hs.mono fun _ h ↦ h.2.2.2.2.2.2.2.1) (hs.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.1)
    (hs.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.2.1) (hs.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.2.2)
    hc_lo hvar_lo

end PlugInSequence

/-! ### 5. Superpopulation Second-Moment Matrix and Trace Objective (Section 3.4, Theorem 4) -/

/-- Superpopulation `2n × 2n` second-moment block matrix
$\begin{bmatrix} \mu_1^2 \mathbf{1}\mathbf{1}^\top + \sigma_1^2 I_n &
-\mu_1 \mu_0 \mathbf{1}\mathbf{1}^\top - \sigma_{10} I_n \\
-\mu_1 \mu_0 \mathbf{1}\mathbf{1}^\top - \sigma_{10} I_n &
\mu_0^2 \mathbf{1}\mathbf{1}^\top + \sigma_0^2 I_n \end{bmatrix}$ of `netYVec Y₁ Y₀`. -/
def netOutcomeSecondMoment {n : ℕ} (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  fun k l ↦
    if hk : k.1 < n then
      if hl : l.1 < n then μ₁ ^ 2 + if (⟨k.1, hk⟩ : Fin n) = ⟨l.1, hl⟩ then σ₁_sq else 0
      else -μ₁ * μ₀ - if (⟨k.1, hk⟩ : Fin n) = ⟨l.1 - n, by omega⟩ then σ₁₀ else 0
    else
      if hl : l.1 < n then -μ₁ * μ₀ - if (⟨k.1 - n, by omega⟩ : Fin n) = ⟨l.1, hl⟩ then σ₁₀ else 0
      else μ₀ ^ 2 + if (⟨k.1 - n, by omega⟩ : Fin n) = ⟨l.1 - n, by omega⟩ then σ₀_sq else 0

@[simp, grind =] theorem netOutcomeSecondMoment_first_first {n : ℕ}
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (i j : Fin n) :
    netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ (netFirstIdx i) (netFirstIdx j) =
      μ₁ ^ 2 + if i = j then σ₁_sq else 0 := by
  rw [netOutcomeSecondMoment, dite_eq_left (netFirstIdx_lt i), dite_eq_left (netFirstIdx_lt j)]
  simp only [val_netFirstIdx]

@[simp, grind =] theorem netOutcomeSecondMoment_first_second {n : ℕ}
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (i j : Fin n) :
    netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ (netFirstIdx i) (netSecondIdx j) =
      -μ₁ * μ₀ - if i = j then σ₁₀ else 0 := by
  rw [netOutcomeSecondMoment, dite_eq_left (netFirstIdx_lt i),
    dite_eq_right (not_netSecondIdx_lt j)]
  congr 2; exact propext ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
    fun h ↦ by subst h; ext; simp⟩

@[simp, grind =] theorem netOutcomeSecondMoment_second_first {n : ℕ}
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (i j : Fin n) :
    netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ (netSecondIdx i) (netFirstIdx j) =
      -μ₁ * μ₀ - if i = j then σ₁₀ else 0 := by
  rw [netOutcomeSecondMoment, dite_eq_right (not_netSecondIdx_lt i),
    dite_eq_left (netFirstIdx_lt j)]
  congr 2; exact propext ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
    fun h ↦ by subst h; ext; simp⟩

@[simp, grind =] theorem netOutcomeSecondMoment_second_second {n : ℕ}
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) (i j : Fin n) :
    netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ (netSecondIdx i) (netSecondIdx j) =
      μ₀ ^ 2 + if i = j then σ₀_sq else 0 := by
  rw [netOutcomeSecondMoment, dite_eq_right (not_netSecondIdx_lt i),
    dite_eq_right (not_netSecondIdx_lt j)]
  congr 2; exact propext ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
    fun h ↦ by subst h; ext; simp⟩

/-- `netOutcomeSecondMoment` is symmetric for all scalar parameters. -/
theorem isSymm_netOutcomeSecondMoment {n : ℕ} (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) :
    (netOutcomeSecondMoment (n := n) μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).IsSymm := by
  ext k l
  rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases fin_two_mul_cases l with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp [eq_comm]

/-- Whitened `2n × 2n` target matrix
$M = \Omega^{1/2} \Pi^{-1} \mathbb{E}[Y Y^\top] \Pi^{-1} \Omega^{1/2}$. -/
noncomputable def netM {n : ℕ} (Ωmat PiMat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  psdSqrt Ωmat * PiMat⁻¹ * netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ * PiMat⁻¹ * psdSqrt Ωmat

theorem netM_def {n : ℕ} (Ωmat PiMat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) :
    netM Ωmat PiMat μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ =
      psdSqrt Ωmat * PiMat⁻¹ * netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ *
        PiMat⁻¹ * psdSqrt Ωmat := by rfl

/-- Generalized Ky Fan trace objective $\mathrm{Tr}\big((B^\top \Omega B)^+
(B^\top \Omega^{1/2} M \Omega^{1/2} B)\big)$ for expected variance reduction. -/
noncomputable def netTraceObj {N p : ℕ} (Ωmat M : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin p) ℝ) : ℝ :=
  (psdPinv (Bᵀ * Ωmat * B) * (Bᵀ * psdSqrt Ωmat * M * psdSqrt Ωmat * B)).trace

theorem netTraceObj_def {N p : ℕ} (Ωmat M : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin p) ℝ) :
    netTraceObj Ωmat M B =
      (psdPinv (Bᵀ * Ωmat * B) * (Bᵀ * psdSqrt Ωmat * M * psdSqrt Ωmat * B)).trace := by rfl

end Papers.arxiv_2608_15333

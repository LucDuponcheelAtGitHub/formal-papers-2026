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

public import Papers.arxiv_2605_03285.DoublyRobust
public import Papers.arxiv_2605_03285.SamplingBayes

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Appendix S3 Efficiency Score Components and $L^2$ Regularity

Defines the Appendix S3 three-term influence score decomposition `eifScoreS3 = varphiY + varphiT +
varphiA`, the verbatim Theorem 2 right-hand side `sebPaperRHS`, and the observed-data augmentation
score `obsAugScore` for *Causal Small Area Estimation with Survey-only Covariates*
(`arXiv:2605.03285`), and establishes survey-to-population $L^p$ transfer and $L^2(P)$ regularity
under `(A1)`–`(A3)`.

## Main declarations

- `Papers.arxiv_2605_03285.condOutcomeVar`, `Papers.arxiv_2605_03285.varphiY`,
  `Papers.arxiv_2605_03285.varphiT`, `Papers.arxiv_2605_03285.varphiA`,
  `Papers.arxiv_2605_03285.eifScoreS3`, `Papers.arxiv_2605_03285.sebPaperRHS`,
  `Papers.arxiv_2605_03285.obsAugScore`: Appendix S3 score components, verbatim Theorem 2 RHS,
  and observed-data augmentation score.
- `Papers.arxiv_2605_03285.memLp_boolInd_mul_of_memLp_sampled`,
  `Papers.arxiv_2605_03285.integrable_of_integrable_sampledMeasure`,
  `Papers.arxiv_2605_03285.memLp_two_of_memLp_two_sampledMeasure`: survey-to-population $L^p$
  and $L^2$ transfer lemmas under `(A1)` and overlap.
- `Papers.arxiv_2605_03285.memLp_two_drWeight₁`, `Papers.arxiv_2605_03285.memLp_two_drWeight₂`,
  `Papers.arxiv_2605_03285.memLp_two_varphiY`, `Papers.arxiv_2605_03285.memLp_two_varphiT`,
  `Papers.arxiv_2605_03285.memLp_two_varphiA`, `Papers.arxiv_2605_03285.memLp_two_eifScoreS3`,
  `Papers.arxiv_2605_03285.memLp_two_drScore`, `Papers.arxiv_2605_03285.memLp_two_obsAugScore`:
  $L^2(P)$ regularity of weights and influence scores.

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`).

- Section 2.4 (`thm:seb`) & Appendix S3 (`main.tex:513-529, 1444-1685`): `condOutcomeVar`,
  `varphiY`, `varphiT`, `varphiA`, `eifScoreS3`, `sebPaperRHS`, and $L^2(P)$ regularity.

## Formalization Notes

See `Papers/arxiv_2605_03285/Efficiency.lean`, `ErrataCounterexamples.lean`, and
`README.md#formalization-notes`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2605_03285

public section

/-! ### Efficiency score components and algebraic identities -/

section EfficiencyDefs

variable {Ω 𝒳 𝒵 𝒜 : Type*}

/-- Conditional potential-outcome variance given $(X, Z, S = 1)$:
$\mathbb{V}(Y(t) \mid X, Z) := \mathbb{E}[(Y(t) - m_{t,0}(X, Z))^2 \mid X, Z, S = 1]$. -/
@[expose] noncomputable def condOutcomeVar [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒵] (P : Measure Ω) (X : Ω → 𝒳) (Z : Ω → 𝒵) (S : Ω → Bool)
    (Y : Bool → Ω → ℝ) (m₀ : Bool → 𝒳 → 𝒵 → ℝ) (t : Bool) : Ω → ℝ :=
  (sampledMeasure P S)[fun ω ↦ (Y t ω - m₀ t (X ω) (Z ω)) ^ 2 | sigmaXZ X Z]

/-- Definitional equality for `condOutcomeVar`. -/
theorem condOutcomeVar_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (P : Measure Ω) (X : Ω → 𝒳) (Z : Ω → 𝒵) (S : Ω → Bool)
    (Y : Bool → Ω → ℝ) (m₀ : Bool → 𝒳 → 𝒵 → ℝ) (t : Bool) :
    condOutcomeVar P X Z S Y m₀ t =
      (sampledMeasure P S)[fun ω ↦ (Y t ω - m₀ t (X ω) (Z ω)) ^ 2 | sigmaXZ X Z] := rfl

/-- First Appendix S3 score component $\varphi_Y$ (`main.tex:1532`). -/
@[expose] noncomputable def varphiY (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (m₀ : Bool → 𝒳 → 𝒵 → ℝ)
    (e₀ : 𝒳 → 𝒵 → ℝ) (πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜)
    (y : ℝ) (x : 𝒳) (z : 𝒵) (t s : Bool) : ℝ :=
  boolInd s / πS x j * (πA₀ j x z / p j) *
    (boolInd t * (y - m₀ true x z) / e₀ x z -
      (1 - boolInd t) * (y - m₀ false x z) / (1 - e₀ x z))

/-- Definitional equality for `varphiY`. -/
theorem varphiY_def (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (m₀ : Bool → 𝒳 → 𝒵 → ℝ)
    (e₀ : 𝒳 → 𝒵 → ℝ) (πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜)
    (y : ℝ) (x : 𝒳) (z : 𝒵) (t s : Bool) :
    varphiY πS p m₀ e₀ πA₀ j y x z t s =
      boolInd s / πS x j * (πA₀ j x z / p j) *
        (boolInd t * (y - m₀ true x z) / e₀ x z -
          (1 - boolInd t) * (y - m₀ false x z) / (1 - e₀ x z)) := rfl

/-- Second Appendix S3 score component $\varphi_T$ (`main.tex:1619`). -/
@[expose] noncomputable def varphiT (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (m₀ : Bool → 𝒳 → 𝒵 → ℝ)
    (πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ) (τ : ℝ) (j : 𝒜) (x : 𝒳) (z : 𝒵) (s : Bool) : ℝ :=
  drWeight₁ πS p πA₀ j x z s * (m₀ true x z - m₀ false x z - τ)

/-- Definitional equality for `varphiT`. -/
theorem varphiT_def (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (m₀ : Bool → 𝒳 → 𝒵 → ℝ)
    (πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ) (τ : ℝ) (j : 𝒜) (x : 𝒳) (z : 𝒵) (s : Bool) :
    varphiT πS p m₀ πA₀ τ j x z s =
      drWeight₁ πS p πA₀ j x z s * (m₀ true x z - m₀ false x z - τ) := rfl

/-- Third Appendix S3 score component $\varphi_A$ (`main.tex:1652`). -/
@[expose] noncomputable def varphiA (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (m₀ : Bool → 𝒳 → 𝒵 → ℝ)
    (πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ) (τ : ℝ) (j : 𝒜) (x : 𝒳) (z : 𝒵) (a : 𝒜) (s : Bool) : ℝ :=
  drWeight₂ πS p πA₀ j x z a s * (m₀ true x z - m₀ false x z - τ)

/-- Definitional equality for `varphiA`. -/
theorem varphiA_def (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (m₀ : Bool → 𝒳 → 𝒵 → ℝ)
    (πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ) (τ : ℝ) (j : 𝒜) (x : 𝒳) (z : 𝒵) (a : 𝒜) (s : Bool) :
    varphiA πS p m₀ πA₀ τ j x z a s =
      drWeight₂ πS p πA₀ j x z a s * (m₀ true x z - m₀ false x z - τ) := rfl

/-- Appendix S3 efficient influence function $\varphi_{\mathrm{S3}} = \varphi_Y + \varphi_T +
\varphi_A$ (`main.tex:1671`). -/
@[expose] noncomputable def eifScoreS3 (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (m₀ : Bool → 𝒳 → 𝒵 → ℝ)
    (e₀ : 𝒳 → 𝒵 → ℝ) (πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ) (τ : ℝ) (j : 𝒜)
    (y : ℝ) (x : 𝒳) (z : 𝒵) (t : Bool) (a : 𝒜) (s : Bool) : ℝ :=
  varphiY πS p m₀ e₀ πA₀ j y x z t s +
    varphiT πS p m₀ πA₀ τ j x z s +
    varphiA πS p m₀ πA₀ τ j x z a s

/-- Definitional equality for `eifScoreS3`. -/
theorem eifScoreS3_def (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (m₀ : Bool → 𝒳 → 𝒵 → ℝ)
    (e₀ : 𝒳 → 𝒵 → ℝ) (πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ) (τ : ℝ) (j : 𝒜)
    (y : ℝ) (x : 𝒳) (z : 𝒵) (t : Bool) (a : 𝒜) (s : Bool) :
    eifScoreS3 πS p m₀ e₀ πA₀ τ j y x z t a s =
      varphiY πS p m₀ e₀ πA₀ j y x z t s +
        varphiT πS p m₀ πA₀ τ j x z s +
        varphiA πS p m₀ πA₀ τ j x z a s := rfl

/-- Displayed right-hand side of Theorem 2 (`thm:seb`, `main.tex:519-526`). -/
@[expose] noncomputable def sebPaperRHS [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒵] (P : Measure Ω) (X : Ω → 𝒳) (Z : Ω → 𝒵) (S : Ω → Bool)
    (Y : Bool → Ω → ℝ) (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (m₀ : Bool → 𝒳 → 𝒵 → ℝ)
    (e₀ : 𝒳 → 𝒵 → ℝ) (πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ) (τ : ℝ) (j : 𝒜) : ℝ :=
  ∫ ω,
    (πA₀ j (X ω) (Z ω)) ^ 2 / (πS (X ω) j * (p j) ^ 2) *
      (condOutcomeVar P X Z S Y m₀ true ω / e₀ (X ω) (Z ω) +
        condOutcomeVar P X Z S Y m₀ false ω / (1 - e₀ (X ω) (Z ω))) +
    πA₀ j (X ω) (Z ω) / (πS (X ω) j * (p j) ^ 2) *
      (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) ^ 2 ∂P

/-- Definitional equality for `sebPaperRHS`. -/
theorem sebPaperRHS_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (P : Measure Ω) (X : Ω → 𝒳) (Z : Ω → 𝒵) (S : Ω → Bool) (Y : Bool → Ω → ℝ)
    (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (m₀ : Bool → 𝒳 → 𝒵 → ℝ)
    (e₀ : 𝒳 → 𝒵 → ℝ) (πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ) (τ : ℝ) (j : 𝒜) :
    sebPaperRHS P X Z S Y πS p m₀ e₀ πA₀ τ j =
      ∫ ω,
        (πA₀ j (X ω) (Z ω)) ^ 2 / (πS (X ω) j * (p j) ^ 2) *
          (condOutcomeVar P X Z S Y m₀ true ω / e₀ (X ω) (Z ω) +
            condOutcomeVar P X Z S Y m₀ false ω / (1 - e₀ (X ω) (Z ω))) +
        πA₀ j (X ω) (Z ω) / (πS (X ω) j * (p j) ^ 2) *
          (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) ^ 2 ∂P := rfl

/-- Observed-data augmentation term
$h_{\mathrm{aug}}(x, a, s) := \frac{\mathbf{1}\{a = j\}}{p(j)}
\big(\frac{\mathbf{1}\{s = 1\}}{\pi_S(x, j)} - 1\big) g(x)$
exploiting full-population observation of $(X_i, A_i)$. -/
@[expose] noncomputable def obsAugScore (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (g : 𝒳 → ℝ)
    (j : 𝒜) (x : 𝒳) (a : 𝒜) (s : Bool) : ℝ :=
  areaInd j a / p j * (boolInd s / πS x j - 1) * g x

/-- Definitional equality for `obsAugScore`. -/
theorem obsAugScore_def (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (g : 𝒳 → ℝ)
    (j : 𝒜) (x : 𝒳) (a : 𝒜) (s : Bool) :
    obsAugScore πS p g j x a s =
      areaInd j a / p j * (boolInd s / πS x j - 1) * g x := rfl

/-- Algebraic identity combining $\varphi_T + \varphi_A$ via `drWeight₁ + drWeight₂`. -/
theorem varphiT_add_varphiA_eq (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (m₀ : Bool → 𝒳 → 𝒵 → ℝ)
    (πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ) (τ : ℝ) (j : 𝒜) (x : 𝒳) (z : 𝒵) (a : 𝒜) (s : Bool) :
    varphiT πS p m₀ πA₀ τ j x z s + varphiA πS p m₀ πA₀ τ j x z a s =
      (boolInd s * areaInd j a) / (πS x j * p j) * (m₀ true x z - m₀ false x z - τ) := by
  simp only [varphiT_def, varphiA_def, ← add_mul, drWeight₁_add_drWeight₂]

/-- Identity $\varphi_{\mathrm{S3}}(W, \eta_0) = \phi_{ij}(W, \eta_0) - \tau_j(w_{ij1} + w_{ij2})$.
-/
theorem eifScoreS3_eq_drScore_sub_weights (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ)
    (m₀ : Bool → 𝒳 → 𝒵 → ℝ) (e₀ : 𝒳 → 𝒵 → ℝ) (πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ) (τ : ℝ) (j : 𝒜)
    (y : ℝ) (x : 𝒳) (z : 𝒵) (t : Bool) (a : 𝒜) (s : Bool) :
    eifScoreS3 πS p m₀ e₀ πA₀ τ j y x z t a s =
      drScore πS p m₀ e₀ πA₀ j y x z t a s -
        τ * (drWeight₁ πS p πA₀ j x z s + drWeight₂ πS p πA₀ j x z a s) := by
  simp only [eifScoreS3_def, varphiY_def, varphiT_def, varphiA_def, drScore_def,
    drWeight₁_def, drWeight₂_def]
  ring

/-- Rearrangement $\phi_{ij}(W, \eta_0) - \tau_j = \varphi_{\mathrm{S3}}(W, \eta_0) +
\tau_j (w_{ij1} + w_{ij2} - 1)$. -/
theorem drScore_sub_eq_eifScoreS3_add (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ)
    (m₀ : Bool → 𝒳 → 𝒵 → ℝ) (e₀ : 𝒳 → 𝒵 → ℝ) (πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ) (τ : ℝ) (j : 𝒜)
    (y : ℝ) (x : 𝒳) (z : 𝒵) (t : Bool) (a : 𝒜) (s : Bool) :
    drScore πS p m₀ e₀ πA₀ j y x z t a s - τ =
      eifScoreS3 πS p m₀ e₀ πA₀ τ j y x z t a s +
        τ * (drWeight₁ πS p πA₀ j x z s + drWeight₂ πS p πA₀ j x z a s - 1) := by
  rw [eifScoreS3_eq_drScore_sub_weights]
  ring

end EfficiencyDefs

/-! ### Survey-to-population $L^p$ transfer and regularity of efficiency scores -/

section IntegrabilityAndL2

variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]

/-- Product of a bounded `AEStronglyMeasurable` function and an $L^p(\mu)$ function is in
$L^p(\mu)$. -/
theorem memLp_bdd_mul {μ : Measure Ω} {p : ℝ≥0∞} {b g : Ω → ℝ} (c : ℝ)
    (hg : MemLp g p μ) (hb_aesm : AEStronglyMeasurable b μ) (hb_bd : ∀ᵐ ω ∂μ, ‖b ω‖ ≤ c) :
    MemLp (fun ω ↦ b ω * g ω) p μ := by
  refine hg.of_le_mul (c := max c 0) (hb_aesm.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hb_bd] with ω hω
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hω.trans (le_max_left c 0)) (norm_nonneg _)

/-- Any `f ∈ L^p(sampledMeasure P S)` yields `boolInd (S ω) * f ω ∈ L^p(P)` when `S` is
measurable and `P` is a finite measure. -/
theorem memLp_boolInd_mul_of_memLp_sampled {P : Measure Ω} [IsFiniteMeasure P] {S : Ω → Bool}
    (hS : Measurable S) {p : ℝ≥0∞} {f : Ω → ℝ} (hf : MemLp f p (sampledMeasure P S)) :
    MemLp (fun ω ↦ boolInd (S ω) * f ω) p P := by
  let s : Set Ω := {ω | S ω = true}
  have hs : MeasurableSet s := hS (measurableSet_singleton true)
  have hrew : (fun ω ↦ boolInd (S ω) * f ω) = s.indicator f := by
    ext ω; exact boolInd_mul_eq_indicator S f ω
  rw [hrew, memLp_indicator_iff_restrict hs.nullMeasurableSet]
  by_cases hs0 : P s = 0
  · rw [Measure.restrict_eq_zero.mpr hs0]
    simp
  · have hres : P.restrict s = (P s) • sampledMeasure P S := by
      rw [sampledMeasure_def, ProbabilityTheory.cond, smul_smul,
        ENNReal.mul_inv_cancel hs0 (measure_ne_top P s), one_smul]
    rw [hres]
    exact hf.smul_measure (measure_ne_top P s)

section WithMeasSpaces

variable [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]

omit mΩ in
private lemma sigmaXZ_le_sup_A1 {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T : Ω → Bool}
    {Y : Bool → Ω → ℝ} :
    sigmaXZ X Z ≤
      MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔
        sigmaXA X A := by
  have hX_sup : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔ sigmaXA X A] X := by
    have hX_XA : Measurable[sigmaXA X A] X := by
      rw [sigmaXA_def]; exact measurable_fst.comp (comap_measurable _)
    exact hX_XA.mono le_sup_right le_rfl
  have hZ_sup : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔ sigmaXA X A] Z :=
    ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp
      (comap_measurable (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)))).mono
      le_sup_left le_rfl
  rw [sigmaXZ_def]
  exact Measurable.comap_le (hX_sup.prodMk hZ_sup)

/-- Under `(A1)` and uniform lower bound `ε ≤ πS x a`, any `sigmaXZ X Z`-measurable function
integrable under `sampledMeasure P S` is also integrable under the population measure `P`. -/
theorem integrable_of_integrable_sampledMeasure
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {ε : ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (hπS : IsSamplingProb P X A S πS) (hε : 0 < ε) (hπS_lb : ∀ j x, ε ≤ πS x j)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    {f : Ω → ℝ} (hf_meas : Measurable[sigmaXZ X Z] f)
    (hf_Q : Integrable f (sampledMeasure P S)) :
    Integrable f P := by
  let Q := sampledMeasure P S
  have hπS_ce := (isSamplingProb_iff.mp hπS).2
  have hS0 : P {ω | S ω = true} ≠ 0 := by
    have hmS : MeasurableSet {ω | S ω = true} := hS (measurableSet_singleton true)
    have hreal_pos : 0 < P.real {ω | S ω = true} := by
      have hint_eq : P.real {ω | S ω = true} = ∫ ω, boolInd (S ω) ∂P := by
        rw [← integral_indicator_one hmS]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ (boolInd_eq_indicator S ω).symm)
      have hce_eq : ∫ ω, boolInd (S ω) ∂P = ∫ ω, πS (X ω) (A ω) ∂P := by
        rw [← integral_condExp (sigmaXA_le hX hA)]
        exact integral_congr_ae hπS_ce
      have hpi_int : Integrable (fun ω ↦ πS (X ω) (A ω)) P :=
        integrable_condExp.congr hπS_ce
      have hge : ε ≤ ∫ ω, πS (X ω) (A ω) ∂P := by
        calc ε = ∫ _ : Ω, ε ∂P := by simp [probReal_univ]
          _ ≤ ∫ ω, πS (X ω) (A ω) ∂P :=
              integral_mono (integrable_const ε) hpi_int fun ω ↦ hπS_lb (A ω) (X ω)
      linarith
    exact (measureReal_ne_zero_iff).mp hreal_pos.ne'
  have hf_aesm : AEStronglyMeasurable f P :=
    (hf_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
  let fn : ℕ → Ω → ℝ := fun n ω ↦ min ‖f ω‖ (n : ℝ)
  have hfn_meas_XZ : ∀ n, Measurable[sigmaXZ X Z] (fn n) := fun n ↦
    (continuous_norm.measurable.comp hf_meas).min measurable_const
  have hfn_int_P : ∀ n, Integrable (fn n) P := fun n ↦
    Integrable.of_bound
      ((hfn_meas_XZ n).mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable (n : ℝ)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min (norm_nonneg _) (Nat.cast_nonneg n))]
        exact min_le_right _ _)
  have hfn_int_Q : ∀ n, Integrable (fn n) Q := fun n ↦
    Integrable.of_bound
      ((hfn_meas_XZ n).mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable (n : ℝ)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min (norm_nonneg _) (Nat.cast_nonneg n))]
        exact min_le_right _ _)
  have hmH : MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ≤ mΩ :=
    (hY₀.prodMk (hY₁.prodMk (hT.prodMk hZ))).comap_le
  have hmF : MeasurableSpace.comap S inferInstance ≤ mΩ := hS.comap_le
  have hmG : sigmaXA X A ≤ mΩ := sigmaXA_le hX hA
  have hCI : CondIndep (sigmaXA X A) (MeasurableSpace.comap S inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance) hmG P :=
    ((isSamplingIgnorable_iff (mΩ := mΩ)).mp hA1).symm
  have hB_S : MeasurableSet[MeasurableSpace.comap S inferInstance] {ω | S ω = true} :=
    ⟨{true}, measurableSet_singleton true, rfl⟩
  have hfn_bound : ∀ n : ℕ,
      ∫ ω, fn n ω ∂P ≤ ε⁻¹ * (P.real {ω | S ω = true} * ∫ ω, ‖f ω‖ ∂Q) := by
    intro n
    have hfn_sup : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔ sigmaXA X A] (fn n) :=
      (hfn_meas_XZ n).mono sigmaXZ_le_sup_A1 le_rfl
    have hsplit := integral_indicator_mul_eq_of_condIndep (mΩ := mΩ)
      hmF hmG hmH hCI hB_S hfn_sup (hfn_int_P n)
    have hS_ind : {ω | S ω = true}.indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ boolInd (S ω) := by
      ext ω; exact (boolInd_eq_indicator S ω).symm
    rw [hS_ind] at hsplit
    have hL : ∫ ω, boolInd (S ω) * fn n ω ∂P ≤
        P.real {ω | S ω = true} * ∫ ω, ‖f ω‖ ∂Q := by
      rw [integral_boolInd_mul_eq hS hS0]
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      exact integral_mono (hfn_int_Q n) hf_Q.norm fun ω ↦ min_le_left _ _
    have hR : ε * ∫ ω, fn n ω ∂P ≤
        ∫ ω, P[fun ω' ↦ boolInd (S ω') | sigmaXA X A] ω * fn n ω ∂P := by
      have hce_eq : ∫ ω, P[fun ω' ↦ boolInd (S ω') | sigmaXA X A] ω * fn n ω ∂P =
          ∫ ω, πS (X ω) (A ω) * fn n ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hπS_ce] with ω hω
        have hω' : P[fun ω' ↦ boolInd (S ω') | sigmaXA X A] ω = πS (X ω) (A ω) := hω
        rw [hω']
      have hpi_fn_int : Integrable (fun ω ↦ πS (X ω) (A ω) * fn n ω) P := by
        have hcomm : (fun ω ↦ πS (X ω) (A ω) * fn n ω) =
            fun ω ↦ fn n ω * πS (X ω) (A ω) := by ext ω; ring
        rw [hcomm]
        refine (integrable_condExp.congr hπS_ce).bdd_mul (c := (n : ℝ))
          ((hfn_meas_XZ n).mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (le_min (norm_nonneg _) (Nat.cast_nonneg n))]
        exact min_le_right _ _
      rw [hce_eq, ← integral_const_mul]
      refine integral_mono ((hfn_int_P n).const_mul ε) hpi_fn_int fun ω ↦ ?_
      exact mul_le_mul_of_nonneg_right (hπS_lb (A ω) (X ω))
        (le_min (norm_nonneg _) (Nat.cast_nonneg n))
    rw [le_inv_mul_iff₀ hε]
    exact hR.trans (hsplit ▸ hL)
  refine ⟨hf_aesm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  let C : ℝ := ε⁻¹ * (P.real {ω | S ω = true} * ∫ ω, ‖f ω‖ ∂Q)
  have hsup_eq : (fun ω ↦ ‖f ω‖ₑ) = fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (fn n ω) := by
    ext ω; rw [← ofReal_norm]; apply le_antisymm
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖f ω‖
      exact le_iSup_of_le N (ENNReal.ofReal_le_ofReal (le_min le_rfl hN))
    · exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hfn_meas : ∀ n : ℕ, Measurable (fun ω ↦ ENNReal.ofReal (fn n ω)) := fun n ↦
    ((hfn_meas_XZ n).mono (sigmaXZ_le hX hZ) le_rfl).ennreal_ofReal
  have hfn_mono : Monotone (fun n ω ↦ ENNReal.ofReal (fn n ω)) := fun i j hij ω ↦
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hij))
  rw [hsup_eq, lintegral_iSup hfn_meas hfn_mono]
  refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
  rw [← ofReal_integral_eq_lintegral_ofReal (hfn_int_P n)
    (Eventually.of_forall fun ω ↦ le_min (norm_nonneg _) (Nat.cast_nonneg n))]
  exact ENNReal.ofReal_le_ofReal (hfn_bound n)

/-- Under `(A1)` and `ε ≤ πS x a`, any `sigmaXZ X Z`-measurable function in $L^2(P[\cdot|S=1])$
belongs to $L^2(P)$. -/
theorem memLp_two_of_memLp_two_sampledMeasure
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {ε : ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (hπS : IsSamplingProb P X A S πS) (hε : 0 < ε) (hπS_lb : ∀ j x, ε ≤ πS x j)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    {f : Ω → ℝ} (hf_meas : Measurable[sigmaXZ X Z] f)
    (hf_2Q : MemLp f 2 (sampledMeasure P S)) :
    MemLp f 2 P := by
  have hf_aesm : AEStronglyMeasurable f P :=
    (hf_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq hf_aesm).mpr <|
    integrable_of_integrable_sampledMeasure hX hZ hA hT hS hY₀ hY₁ hπS hε hπS_lb hA1
      (hf_meas.pow_const 2) hf_2Q.integrable_sq

/-- Sample-measure $L^2$ regularity of the within-sample AIPW residual from $L^2(P[\cdot|S=1])$
outcomes under `(A2)`–`(A3)`. -/
theorem memLp_two_aipwResid_sampled_of_sampled
    [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2Q : MemLp (Y false) 2 (sampledMeasure P S))
    (hY₁_2Q : MemLp (Y true) 2 (sampledMeasure P S))
    (hπS : IsSamplingProb P X A S πS) (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) :
    MemLp (fun ω ↦
      boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω)) / e₀ (X ω) (Z ω) -
        (1 - boolInd (T ω)) * (realizedOutcome T Y ω - m₀ false (X ω) (Z ω)) /
          (1 - e₀ (X ω) (Z ω))) 2 (sampledMeasure P S) := by
  let Q := sampledMeasure P S
  obtain ⟨ε, hε, _, _, hε_e₀⟩ := hasAreaCausalOverlap_iff.mp hov
  have hm₀_2Q : ∀ t, MemLp (fun ω ↦ m₀ t (X ω) (Z ω)) 2 Q := fun t ↦
    memLp_two_outcomeReg_of_sampled hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2Q hY₁_2Q
      hπS he₀ hm₀ hA2 hov t
  have he₀_m : Measurable (fun ω ↦ e₀ (X ω) (Z ω)) :=
    (isSamplePropensity_iff.mp he₀).1.comp (hX.prodMk hZ)
  have hT_m : Measurable (fun ω ↦ boolInd (T ω)) := measurable_boolInd_comp hT
  have ht1 : MemLp (fun ω ↦ boolInd (T ω) / e₀ (X ω) (Z ω) *
      (Y true ω - m₀ true (X ω) (Z ω))) 2 Q :=
    memLp_bdd_mul ε⁻¹ (hY₁_2Q.sub (hm₀_2Q true)) (hT_m.div he₀_m).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have hpos : 0 < e₀ (X ω) (Z ω) := hε.trans_le (hε_e₀ (X ω) (Z ω)).1.le
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
        calc |boolInd (T ω)| / e₀ (X ω) (Z ω) ≤ 1 / e₀ (X ω) (Z ω) :=
              div_le_div_of_nonneg_right
                (by simpa [Real.norm_eq_abs] using norm_boolInd_le_one (T ω)) hpos.le
          _ = (e₀ (X ω) (Z ω))⁻¹ := one_div _
          _ ≤ ε⁻¹ := inv_anti₀ hε (hε_e₀ (X ω) (Z ω)).1.le)
  have ht0 : MemLp (fun ω ↦ (1 - boolInd (T ω)) / (1 - e₀ (X ω) (Z ω)) *
      (Y false ω - m₀ false (X ω) (Z ω))) 2 Q :=
    memLp_bdd_mul ε⁻¹ (hY₀_2Q.sub (hm₀_2Q false))
      ((measurable_const.sub hT_m).div (measurable_const.sub he₀_m)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have hpos : 0 < 1 - e₀ (X ω) (Z ω) := by linarith [(hε_e₀ (X ω) (Z ω)).2]
        have hnum_le : |1 - boolInd (T ω)| ≤ 1 :=
          abs_le.mpr ⟨by linarith [boolInd_le_one (T ω)], by linarith [boolInd_nonneg (T ω)]⟩
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
        calc |1 - boolInd (T ω)| / (1 - e₀ (X ω) (Z ω)) ≤ 1 / (1 - e₀ (X ω) (Z ω)) :=
              div_le_div_of_nonneg_right hnum_le hpos.le
          _ = (1 - e₀ (X ω) (Z ω))⁻¹ := one_div _
          _ ≤ ε⁻¹ := inv_anti₀ hε (by linarith [(hε_e₀ (X ω) (Z ω)).2]))
  refine (ht1.sub ht0).ae_eq (Eventually.of_forall fun ω ↦ ?_)
  cases hTω : T ω <;> simp [realizedOutcome_apply, hTω] <;> ring

/-- Sample-measure $L^2$ regularity of the within-sample AIPW residual. -/
theorem memLp_two_aipwResid_sampled
    [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) :
    MemLp (fun ω ↦
      boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω)) / e₀ (X ω) (Z ω) -
        (1 - boolInd (T ω)) * (realizedOutcome T Y ω - m₀ false (X ω) (Z ω)) /
          (1 - e₀ (X ω) (Z ω))) 2 (sampledMeasure P S) :=
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  memLp_two_aipwResid_sampled_of_sampled hX hZ hA hT hS hY₀_meas hY₁_meas
    (memLp_two_sampledMeasure_of_memLp hS0 hY₀_2)
    (memLp_two_sampledMeasure_of_memLp hS0 hY₁_2)
    hπS he₀ hm₀ hA2 hov

/-- `drWeight₁` belongs to $L^2(P)$ under overlap `(A3)`. -/
theorem memLp_two_drWeight₁
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {S : Ω → Bool}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hS : Measurable S)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜) :
    MemLp (fun ω ↦ drWeight₁ πS (areaProb P A) πA₀ j (X ω) (Z ω) (S ω)) 2 P := by
  obtain ⟨ε, hε, hε_πS, hε_πA₀, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  have hm_S := measurable_boolInd_comp hS
  have hm_πS : Measurable (fun ω ↦ πS (X ω) j) :=
    ((isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)).comp hX
  have hm_πA : Measurable (fun ω ↦ πA₀ j (X ω) (Z ω)) :=
    ((isSampleAreaProb_iff.mp hπA₀).1 j).comp (hX.prodMk hZ)
  have haesm : AEStronglyMeasurable
      (fun ω ↦ drWeight₁ πS (areaProb P A) πA₀ j (X ω) (Z ω) (S ω)) P := by
    simp only [drWeight₁_def]
    exact ((hm_S.div_const (areaProb P A j)).mul (hm_πA.div hm_πS)).aestronglyMeasurable
  refine MemLp.of_bound haesm ((ε * areaProb P A j)⁻¹) (Eventually.of_forall fun ω ↦ ?_)
  have hden_ge : ε * areaProb P A j ≤ πS (X ω) j * areaProb P A j :=
    mul_le_mul_of_nonneg_right (hε_πS j (X ω)).1.le hp_pos.le
  rw [drWeight₁_def, Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_of_pos hp_pos,
    abs_of_pos (hε.trans_le (hε_πS j (X ω)).1.le)]
  have hb1 : |boolInd (S ω)| ≤ 1 := by
    simpa [Real.norm_eq_abs] using norm_boolInd_le_one (S ω)
  have hb2 : |πA₀ j (X ω) (Z ω)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hε_πA₀ j (X ω) (Z ω)).1], by linarith [(hε_πA₀ j (X ω) (Z ω)).2]⟩
  calc |boolInd (S ω)| / areaProb P A j * (|πA₀ j (X ω) (Z ω)| / πS (X ω) j)
      ≤ 1 / areaProb P A j * (1 / πS (X ω) j) := by
        refine mul_le_mul (div_le_div_of_nonneg_right hb1 hp_pos.le)
          (div_le_div_of_nonneg_right hb2 (hε.trans_le (hε_πS j (X ω)).1.le).le)
          (div_nonneg (abs_nonneg _) (hε.trans_le (hε_πS j (X ω)).1.le).le)
          (div_nonneg zero_le_one hp_pos.le)
    _ = (πS (X ω) j * areaProb P A j)⁻¹ := by field_simp
    _ ≤ (ε * areaProb P A j)⁻¹ := inv_anti₀ (mul_pos hε hp_pos) hden_ge

/-- `drWeight₂` belongs to $L^2(P)$ under overlap `(A3)`. -/
theorem memLp_two_drWeight₂
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {S : Ω → Bool}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hS : Measurable S)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜) :
    MemLp (fun ω ↦ drWeight₂ πS (areaProb P A) πA₀ j (X ω) (Z ω) (A ω) (S ω)) 2 P := by
  obtain ⟨ε, hε, hε_πS, hε_πA₀, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  have hm_S := measurable_boolInd_comp hS
  have hm_A := measurable_areaInd_comp hA j
  have hm_πS : Measurable (fun ω ↦ πS (X ω) j) :=
    ((isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)).comp hX
  have hm_πA : Measurable (fun ω ↦ πA₀ j (X ω) (Z ω)) :=
    ((isSampleAreaProb_iff.mp hπA₀).1 j).comp (hX.prodMk hZ)
  have haesm : AEStronglyMeasurable
      (fun ω ↦ drWeight₂ πS (areaProb P A) πA₀ j (X ω) (Z ω) (A ω) (S ω)) P := by
    simp only [drWeight₂_def]
    exact ((hm_S.div_const (areaProb P A j)).mul
      ((hm_A.sub hm_πA).div hm_πS)).aestronglyMeasurable
  refine MemLp.of_bound haesm ((ε * areaProb P A j)⁻¹) (Eventually.of_forall fun ω ↦ ?_)
  have hden_ge : ε * areaProb P A j ≤ πS (X ω) j * areaProb P A j :=
    mul_le_mul_of_nonneg_right (hε_πS j (X ω)).1.le hp_pos.le
  rw [drWeight₂_def, Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_of_pos hp_pos,
    abs_of_pos (hε.trans_le (hε_πS j (X ω)).1.le)]
  have hb1 : |boolInd (S ω)| ≤ 1 := by
    simpa [Real.norm_eq_abs] using norm_boolInd_le_one (S ω)
  have hb2 : |areaInd j (A ω) - πA₀ j (X ω) (Z ω)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [areaInd_nonneg j (A ω), (hε_πA₀ j (X ω) (Z ω)).2],
      by linarith [areaInd_le_one j (A ω), (hε_πA₀ j (X ω) (Z ω)).1]⟩
  calc |boolInd (S ω)| / areaProb P A j *
          (|areaInd j (A ω) - πA₀ j (X ω) (Z ω)| / πS (X ω) j)
      ≤ 1 / areaProb P A j * (1 / πS (X ω) j) := by
        refine mul_le_mul (div_le_div_of_nonneg_right hb1 hp_pos.le)
          (div_le_div_of_nonneg_right hb2 (hε.trans_le (hε_πS j (X ω)).1.le).le)
          (div_nonneg (abs_nonneg _) (hε.trans_le (hε_πS j (X ω)).1.le).le)
          (div_nonneg zero_le_one hp_pos.le)
    _ = (πS (X ω) j * areaProb P A j)⁻¹ := by field_simp
    _ ≤ (ε * areaProb P A j)⁻¹ := inv_anti₀ (mul_pos hε hp_pos) hden_ge

/-- `varphiY` belongs to $L^2(P)$ when $Y(0), Y(1) \in L^2(P[\cdot \mid S = 1])$ and `(A2)`–`(A3)`
hold. -/
theorem memLp_two_varphiY_of_sampled
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2Q : MemLp (Y false) 2 (sampledMeasure P S))
    (hY₁_2Q : MemLp (Y true) 2 (sampledMeasure P S))
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜) :
    MemLp (fun ω ↦ varphiY πS (areaProb P A) m₀ e₀ πA₀ j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω)) 2 P := by
  let Q := sampledMeasure P S
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨ε, hε, hε_πS, hε_πA₀, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hR_2Q := memLp_two_aipwResid_sampled_of_sampled hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_2Q hY₁_2Q hπS he₀ hm₀ hA2 hov
  have hm_πS : Measurable (fun ω ↦ πS (X ω) j) :=
    ((isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)).comp hX
  have hm_πA : Measurable (fun ω ↦ πA₀ j (X ω) (Z ω)) :=
    ((isSampleAreaProb_iff.mp hπA₀).1 j).comp (hX.prodMk hZ)
  have hinner : MemLp (fun ω ↦ πA₀ j (X ω) (Z ω) / (πS (X ω) j * areaProb P A j) *
      (boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω)) / e₀ (X ω) (Z ω) -
        (1 - boolInd (T ω)) * (realizedOutcome T Y ω - m₀ false (X ω) (Z ω)) /
          (1 - e₀ (X ω) (Z ω)))) 2 Q := by
    refine memLp_bdd_mul ((ε * areaProb P A j)⁻¹) hR_2Q
      (hm_πA.div (hm_πS.mul measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hden_ge : ε * areaProb P A j ≤ πS (X ω) j * areaProb P A j :=
      mul_le_mul_of_nonneg_right (hε_πS j (X ω)).1.le hp_pos.le
    have hpos : 0 < πS (X ω) j * areaProb P A j :=
      mul_pos (hε.trans_le (hε_πS j (X ω)).1.le) hp_pos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    have hπA_bd : |πA₀ j (X ω) (Z ω)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hε_πA₀ j (X ω) (Z ω)).1], by linarith [(hε_πA₀ j (X ω) (Z ω)).2]⟩
    calc |πA₀ j (X ω) (Z ω)| / (πS (X ω) j * areaProb P A j)
        ≤ 1 / (πS (X ω) j * areaProb P A j) := div_le_div_of_nonneg_right hπA_bd hpos.le
      _ = (πS (X ω) j * areaProb P A j)⁻¹ := one_div _
      _ ≤ (ε * areaProb P A j)⁻¹ := inv_anti₀ (mul_pos hε hp_pos) hden_ge
  refine (memLp_boolInd_mul_of_memLp_sampled hS hinner).ae_eq (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [varphiY_def]; ring

/-- `varphiY` belongs to $L^2(P)$ when $Y(0), Y(1) \in L^2(P)$ and `(A2)`–`(A3)` hold. -/
theorem memLp_two_varphiY
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜) :
    MemLp (fun ω ↦ varphiY πS (areaProb P A) m₀ e₀ πA₀ j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω)) 2 P :=
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  memLp_two_varphiY_of_sampled hX hZ hA hT hS hY₀_meas hY₁_meas
    (memLp_two_sampledMeasure_of_memLp hS0 hY₀_2)
    (memLp_two_sampledMeasure_of_memLp hS0 hY₁_2)
    hπS hπA₀ he₀ hm₀ hA2 hov j

/-- `varphiT` belongs to $L^2(P)$ when $Y(0), Y(1) \in L^2(P[\cdot \mid S = 1])$ and `(A2)`–`(A3)`
hold. -/
theorem memLp_two_varphiT_of_sampled
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2Q : MemLp (Y false) 2 (sampledMeasure P S))
    (hY₁_2Q : MemLp (Y true) 2 (sampledMeasure P S))
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (τ : ℝ) (j : 𝒜) :
    MemLp (fun ω ↦ varphiT πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (S ω)) 2 P := by
  let Q := sampledMeasure P S
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨ε, hε, hε_πS, hε_πA₀, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hm₀_2Q : ∀ t, MemLp (fun ω ↦ m₀ t (X ω) (Z ω)) 2 Q := fun t ↦
    memLp_two_outcomeReg_of_sampled hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2Q hY₁_2Q
      hπS he₀ hm₀ hA2 hov t
  have hdiff : MemLp (fun ω ↦ m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) 2 Q :=
    ((hm₀_2Q true).sub (hm₀_2Q false)).sub (memLp_const τ)
  let w_aesm : AEStronglyMeasurable
      (fun ω ↦ πA₀ j (X ω) (Z ω) / (πS (X ω) j * areaProb P A j)) Q :=
    ((((isSampleAreaProb_iff.mp hπA₀).1 j).comp (hX.prodMk hZ)).div
      ((((isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)).comp hX).mul
        measurable_const)).aestronglyMeasurable
  have hinner : MemLp (fun ω ↦ πA₀ j (X ω) (Z ω) / (πS (X ω) j * areaProb P A j) *
      (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ)) 2 Q := by
    refine memLp_bdd_mul ((ε * areaProb P A j)⁻¹) hdiff w_aesm (Eventually.of_forall fun ω ↦ ?_)
    have hpos : 0 < πS (X ω) j * areaProb P A j :=
      mul_pos (hε.trans_le (hε_πS j (X ω)).1.le) hp_pos
    have hden_ge : ε * areaProb P A j ≤ πS (X ω) j * areaProb P A j :=
      mul_le_mul_of_nonneg_right (hε_πS j (X ω)).1.le hp_pos.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    have hπA_bd : |πA₀ j (X ω) (Z ω)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hε_πA₀ j (X ω) (Z ω)).1], by linarith [(hε_πA₀ j (X ω) (Z ω)).2]⟩
    calc |πA₀ j (X ω) (Z ω)| / (πS (X ω) j * areaProb P A j)
        ≤ 1 / (πS (X ω) j * areaProb P A j) := div_le_div_of_nonneg_right hπA_bd hpos.le
      _ = (πS (X ω) j * areaProb P A j)⁻¹ := one_div _
      _ ≤ (ε * areaProb P A j)⁻¹ := inv_anti₀ (mul_pos hε hp_pos) hden_ge
  refine (memLp_boolInd_mul_of_memLp_sampled hS hinner).ae_eq (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [varphiT_def, drWeight₁_def]; ring

/-- `varphiT` belongs to $L^2(P)$ when $Y(0), Y(1) \in L^2(P)$ and `(A2)`–`(A3)` hold. -/
theorem memLp_two_varphiT
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (τ : ℝ) (j : 𝒜) :
    MemLp (fun ω ↦ varphiT πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (S ω)) 2 P :=
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  memLp_two_varphiT_of_sampled hX hZ hA hT hS hY₀_meas hY₁_meas
    (memLp_two_sampledMeasure_of_memLp hS0 hY₀_2)
    (memLp_two_sampledMeasure_of_memLp hS0 hY₁_2)
    hπS hπA₀ he₀ hm₀ hA2 hov τ j

/-- `varphiA` belongs to $L^2(P)$ when $Y(0), Y(1) \in L^2(P[\cdot \mid S = 1])$ and `(A2)`–`(A3)`
hold. -/
theorem memLp_two_varphiA_of_sampled
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2Q : MemLp (Y false) 2 (sampledMeasure P S))
    (hY₁_2Q : MemLp (Y true) 2 (sampledMeasure P S))
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (τ : ℝ) (j : 𝒜) :
    MemLp (fun ω ↦ varphiA πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (A ω) (S ω)) 2 P := by
  let Q := sampledMeasure P S
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨ε, hε, hε_πS, hε_πA₀, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hm₀_2Q : ∀ t, MemLp (fun ω ↦ m₀ t (X ω) (Z ω)) 2 Q := fun t ↦
    memLp_two_outcomeReg_of_sampled hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2Q hY₁_2Q
      hπS he₀ hm₀ hA2 hov t
  have hdiff : MemLp (fun ω ↦ m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) 2 Q :=
    ((hm₀_2Q true).sub (hm₀_2Q false)).sub (memLp_const τ)
  let w_aesm : AEStronglyMeasurable
      (fun ω ↦ (areaInd j (A ω) - πA₀ j (X ω) (Z ω)) / (πS (X ω) j * areaProb P A j)) Q :=
    (((measurable_areaInd_comp hA j).sub
      (((isSampleAreaProb_iff.mp hπA₀).1 j).comp (hX.prodMk hZ))).div
      ((((isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)).comp hX).mul
        measurable_const)).aestronglyMeasurable
  have hinner : MemLp (fun ω ↦ (areaInd j (A ω) - πA₀ j (X ω) (Z ω)) /
      (πS (X ω) j * areaProb P A j) *
      (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ)) 2 Q := by
    refine memLp_bdd_mul ((ε * areaProb P A j)⁻¹) hdiff w_aesm (Eventually.of_forall fun ω ↦ ?_)
    have hpos : 0 < πS (X ω) j * areaProb P A j :=
      mul_pos (hε.trans_le (hε_πS j (X ω)).1.le) hp_pos
    have hden_ge : ε * areaProb P A j ≤ πS (X ω) j * areaProb P A j :=
      mul_le_mul_of_nonneg_right (hε_πS j (X ω)).1.le hp_pos.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    have hbd : |areaInd j (A ω) - πA₀ j (X ω) (Z ω)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [areaInd_nonneg j (A ω), (hε_πA₀ j (X ω) (Z ω)).2],
        by linarith [areaInd_le_one j (A ω), (hε_πA₀ j (X ω) (Z ω)).1]⟩
    calc |areaInd j (A ω) - πA₀ j (X ω) (Z ω)| / (πS (X ω) j * areaProb P A j)
        ≤ 1 / (πS (X ω) j * areaProb P A j) := div_le_div_of_nonneg_right hbd hpos.le
      _ = (πS (X ω) j * areaProb P A j)⁻¹ := one_div _
      _ ≤ (ε * areaProb P A j)⁻¹ := inv_anti₀ (mul_pos hε hp_pos) hden_ge
  refine (memLp_boolInd_mul_of_memLp_sampled hS hinner).ae_eq (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [varphiA_def, drWeight₂_def]; ring

/-- `varphiA` belongs to $L^2(P)$ when $Y(0), Y(1) \in L^2(P)$ and `(A2)`–`(A3)` hold. -/
theorem memLp_two_varphiA
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (τ : ℝ) (j : 𝒜) :
    MemLp (fun ω ↦ varphiA πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (A ω) (S ω)) 2 P :=
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  memLp_two_varphiA_of_sampled hX hZ hA hT hS hY₀_meas hY₁_meas
    (memLp_two_sampledMeasure_of_memLp hS0 hY₀_2)
    (memLp_two_sampledMeasure_of_memLp hS0 hY₁_2)
    hπS hπA₀ he₀ hm₀ hA2 hov τ j

/-- `eifScoreS3` belongs to $L^2(P)$ when $Y(0), Y(1) \in L^2(P[\cdot \mid S = 1])$ and
`(A2)`–`(A3)` hold. -/
theorem memLp_two_eifScoreS3_of_sampled
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2Q : MemLp (Y false) 2 (sampledMeasure P S))
    (hY₁_2Q : MemLp (Y true) 2 (sampledMeasure P S))
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (τ : ℝ) (j : 𝒜) :
    MemLp (fun ω ↦ eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ τ j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) 2 P :=
  ((memLp_two_varphiY_of_sampled hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2Q hY₁_2Q
    hπS hπA₀ he₀ hm₀ hA2 hov j).add
    (memLp_two_varphiT_of_sampled hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2Q hY₁_2Q
      hπS hπA₀ he₀ hm₀ hA2 hov τ j)).add
    (memLp_two_varphiA_of_sampled hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2Q hY₁_2Q
      hπS hπA₀ he₀ hm₀ hA2 hov τ j)

/-- `eifScoreS3` belongs to $L^2(P)$ when $Y(0), Y(1) \in L^2(P)$ and `(A2)`–`(A3)` hold. -/
theorem memLp_two_eifScoreS3
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (τ : ℝ) (j : 𝒜) :
    MemLp (fun ω ↦ eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ τ j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) 2 P :=
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  memLp_two_eifScoreS3_of_sampled hX hZ hA hT hS hY₀_meas hY₁_meas
    (memLp_two_sampledMeasure_of_memLp hS0 hY₀_2)
    (memLp_two_sampledMeasure_of_memLp hS0 hY₁_2)
    hπS hπA₀ he₀ hm₀ hA2 hov τ j

/-- `drScore` at the true nuisance functions belongs to $L^2(P)$ when
$Y(0), Y(1) \in L^2(P[\cdot \mid S = 1])$ and `(A2)`–`(A3)` hold. -/
theorem memLp_two_drScore_of_sampled
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2Q : MemLp (Y false) 2 (sampledMeasure P S))
    (hY₁_2Q : MemLp (Y true) 2 (sampledMeasure P S))
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜) :
    MemLp (fun ω ↦ drScore πS (areaProb P A) m₀ e₀ πA₀ j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) 2 P := by
  have heif := memLp_two_eifScoreS3_of_sampled hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2Q hY₁_2Q
    hπS hπA₀ he₀ hm₀ hA2 hov 0 j
  refine heif.ae_eq (Eventually.of_forall fun ω ↦ ?_)
  rw [eifScoreS3_eq_drScore_sub_weights]; ring

/-- `drScore` at the true nuisance functions belongs to $L^2(P)$. -/
theorem memLp_two_drScore
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜) :
    MemLp (fun ω ↦ drScore πS (areaProb P A) m₀ e₀ πA₀ j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) 2 P :=
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  memLp_two_drScore_of_sampled hX hZ hA hT hS hY₀_meas hY₁_meas
    (memLp_two_sampledMeasure_of_memLp hS0 hY₀_2)
    (memLp_two_sampledMeasure_of_memLp hS0 hY₁_2)
    hπS hπA₀ he₀ hm₀ hA2 hov j

/-- Observed-data augmentation score `obsAugScore` belongs to $L^2(P)$ whenever
`fun ω ↦ g (X ω)` is in $L^2(P)$. -/
theorem memLp_two_obsAugScore
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {S : Ω → Bool}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {g : 𝒳 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hS : Measurable S)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    (hg_2 : MemLp (fun ω ↦ g (X ω)) 2 P) :
    MemLp (fun ω ↦ obsAugScore πS (areaProb P A) g j (X ω) (A ω) (S ω)) 2 P := by
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  have hm_S := measurable_boolInd_comp hS
  have hm_A := measurable_areaInd_comp hA j
  have hm_πS : Measurable (fun ω ↦ πS (X ω) j) :=
    ((isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)).comp hX
  have hm_b : Measurable (fun ω ↦
      areaInd j (A ω) / areaProb P A j * (boolInd (S ω) / πS (X ω) j - 1)) :=
    (hm_A.div_const _).mul ((hm_S.div hm_πS).sub measurable_const)
  refine (memLp_bdd_mul ((areaProb P A j)⁻¹ * (ε⁻¹ + 1)) hg_2 hm_b.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)).ae_eq
    (Eventually.of_forall fun ω ↦ by dsimp only; rw [obsAugScore_def])
  have h1 : |areaInd j (A ω) / areaProb P A j| ≤ (areaProb P A j)⁻¹ := by
    rw [abs_div, abs_of_pos hp_pos]
    exact (div_le_div_of_nonneg_right
      (by simpa [Real.norm_eq_abs] using norm_areaInd_le_one j (A ω))
      hp_pos.le).trans_eq (one_div _)
  have h2 : |boolInd (S ω) / πS (X ω) j - 1| ≤ ε⁻¹ + 1 := by
    have hpos : 0 < πS (X ω) j := hε.trans_le (hε_πS j (X ω)).1.le
    calc |boolInd (S ω) / πS (X ω) j - 1|
        ≤ |boolInd (S ω) / πS (X ω) j| + 1 := by
            simpa using abs_sub (boolInd (S ω) / πS (X ω) j) 1
      _ = |boolInd (S ω)| / πS (X ω) j + 1 := by rw [abs_div, abs_of_pos hpos]
      _ ≤ 1 / πS (X ω) j + 1 := by
          gcongr; simpa [Real.norm_eq_abs] using norm_boolInd_le_one (S ω)
      _ = (πS (X ω) j)⁻¹ + 1 := by rw [one_div]
      _ ≤ ε⁻¹ + 1 := by gcongr; exact (hε_πS j (X ω)).1.le
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) (inv_nonneg.mpr hp_pos.le)

end WithMeasSpaces

end IntegrabilityAndL2

end

end Papers.arxiv_2605_03285

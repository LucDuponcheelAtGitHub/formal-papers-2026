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

public import Papers.arxiv_2605_03285.FiniteModelHelpers

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Source Discrepancy Counterexamples

Constructs explicit finite-probability-space counterexamples documenting source discrepancies in
*Causal Small Area Estimation with Survey-only Covariates* (`arXiv:2605.03285`) under standard
Lean axioms:

- `Papers.arxiv_2605_03285.directIPW_fails_without_areaIgnorable`: 32-point uniform model
  satisfying `(A1)`–`(A3)` with $\tau_{\mathrm{true}} = 0$ where the direct within-area IPW
  integrand of `eqn:de` has expectation $4 \ne 0$ when `(A4)` fails.
- `Papers.arxiv_2605_03285.seb_verbatim_score_variance_ne_eifScoreS3_variance`: 32-point model
  satisfying `(A1)`–`(A4)` with $\tau_{\mathrm{true}} = 2 \ne 0$ where
  $\mathrm{Var}[\varphi_{\mathrm{S3}}] = 0$ (matching `sebPaperRHS`), while the uncentered doubly
  robust score $\phi_{ij}$ has $\mathrm{Var}[\phi_{ij}] = 12 \ne 0$.
- `Papers.arxiv_2605_03285.sebPaperRHS_ne_variance_eifScoreS3_of_areaVarying_piS`: 32-point
  model with area-varying sampling probabilities $\pi_S(\cdot, \mathrm{false}) = 3/4$ and
  $\pi_S(\cdot, \mathrm{true}) = 1/4$ satisfying `(A1)`–`(A4)` where
  $\mathrm{Var}[\varphi_{\mathrm{S3}}] = 32$ whereas `sebPaperRHS` evaluates to $16 \ne 32$.
- `Papers.arxiv_2605_03285.obsAugScore_strictly_reduces_variance`: 16-point two-stratum model
  satisfying `(A1)`–`(A4)` with $\pi_S = 1/2 < 1$ and heterogeneous treatment effects where
  subtracting `obsAugScore` strictly reduces variance from $16$ to $8$.
- `Papers.arxiv_2605_03285.hajek_piA_perturbation_diverges_under_quarter_rate`: deterministic
  $O(n^{-1/3}) = o(n^{-1/4})$ perturbation $\widehat{\pi}_{A,n}$ showing that
  $\sqrt{n}\,|\mathbb{E}[w_{ij1}(W; \widehat{\eta}_n)] - 1| \to \infty$ as $n \to \infty$, while
  $w_{ij1} + w_{ij2}$ remains identically unbiased.

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`).

- Section 2.3 (`main.tex:366-378`): `directIPW_fails_without_areaIgnorable`.
- Section 2.4 (`main.tex:513-529`):
  `seb_verbatim_score_variance_ne_eifScoreS3_variance`,
  `sebPaperRHS_ne_variance_eifScoreS3_of_areaVarying_piS`,
  `obsAugScore_strictly_reduces_variance`.
- Section 3.4 (`main.tex:736-738`):
  `hajek_piA_perturbation_diverges_under_quarter_rate`.

## Formalization Notes

See `README.md#formalization-notes` for full analysis of each counterexample.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Papers.arxiv_2605_03285

public section

/-! ### Counterexample 1: Direct IPW failure without area ignorability (`eqn:de`) -/

section Counterexample1

private def ce1X (ω : Fin 32) : Bool := decide (ω.val ≥ 16)
private def ce1Z (ω : Fin 32) : Bool := decide ((ω.val / 8) % 2 = 1)
private def ce1S (ω : Fin 32) : Bool := decide ((ω.val / 4) % 2 = 1)
private def ce1A (ω : Fin 32) : Bool := decide ((ω.val / 2) % 2 = 1)
private def ce1T (ω : Fin 32) : Bool := decide (ω.val % 2 = 1)
private noncomputable def ce1PiS (_ _ : Bool) : ℝ := 1 / 2
private noncomputable def ce1PiA (_ _ _ : Bool) : ℝ := 1 / 2
private noncomputable def ce1E (_ _ : Bool) : ℝ := 1 / 2
private def ce1B (ω : Fin 32) : Bool := decide (ω.val % 4 = 0 ∨ ω.val % 4 = 3)
private def ce1Y (_ : Bool) (ω : Fin 32) : ℝ := if ce1B ω then 4 else 0

private lemma ce1_S_real : (unifFin 32).real {ω | ce1S ω = true} = 1 / 2 := by
  rw [unifFin_real_bool_of_len ce1S 16 (by decide)]; norm_num

private lemma ce1_S_ne_zero : unifFin 32 {ω | ce1S ω = true} ≠ 0 :=
  unifFin_ne_zero_of_real_pos (by rw [ce1_S_real]; norm_num)

private lemma ce1_SA_real (j : Bool) :
    (unifFin 32).real {ω | ce1S ω = true ∧ ce1A ω = j} = 1 / 4 := by
  rw [unifFin_real_and_eq_of_len ce1S ce1A j 8 (by cases j <;> decide)]; norm_num

private lemma ce1_SA_ne_zero (j : Bool) :
    unifFin 32 {ω | ce1S ω = true ∧ ce1A ω = j} ≠ 0 :=
  unifFin_ne_zero_of_real_pos (by rw [ce1_SA_real j]; norm_num)

private lemma ce1_areaProb (j : Bool) : areaProb (unifFin 32) ce1A j = 1 / 2 := by
  rw [areaProb_unifFin_of_len ce1A j 16 (by cases j <;> decide)]; norm_num

private lemma ce1_isSamplingProb :
    IsSamplingProb (unifFin 32) ce1X ce1A ce1S ce1PiS := by
  refine isSamplingProb_unifFin ce1X ce1A ce1S ce1PiS fun x a ↦ ?_
  cases x <;> cases a <;>
    (refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num [ce1PiS]) ?_; decide)

private lemma ce1_isSampleAreaProb :
    IsSampleAreaProb (unifFin 32) ce1X ce1Z ce1A ce1S ce1PiA := by
  refine isSampleAreaProb_unifFin ce1X ce1Z ce1A ce1S ce1_S_ne_zero ce1PiA fun j x z ↦ ?_
  cases x <;> cases z <;> cases j <;>
    (refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num [ce1PiA]) ?_; decide)

private lemma ce1_isSamplePropensity :
    IsSamplePropensity (unifFin 32) ce1X ce1Z ce1T ce1S ce1E := by
  refine isSamplePropensity_unifFin ce1X ce1Z ce1T ce1S ce1_S_ne_zero ce1E fun x z ↦ ?_
  cases x <;> cases z <;>
    (refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num [ce1E]) ?_; decide)

private lemma ce1_overlap : HasAreaCausalOverlap ce1PiS ce1PiA ce1E :=
  hasAreaCausalOverlap_iff.mpr ⟨1 / 4, by norm_num,
    fun _ _ ↦ ⟨by norm_num [ce1PiS], by norm_num [ce1PiS]⟩,
    fun _ _ _ ↦ ⟨by norm_num [ce1PiA], by norm_num [ce1PiA]⟩,
    fun _ _ ↦ ⟨by norm_num [ce1E], by norm_num [ce1E]⟩⟩

/-- **Counterexample 1** (Section 2.3, `eqn:de`): without area ignorability `(A4)`, all of
`(A1)`–`(A3)` and the nuisance specifications hold on a 32-point uniform probability space with
non-constant covariates and $\tau_{\mathrm{true}} = 0$, yet the direct within-area IPW estimator
has expectation $4 \ne 0$. -/
theorem directIPW_fails_without_areaIgnorable :
    ∃ (P : Measure (Fin 32)) (_ : IsProbabilityMeasure P)
      (X : Fin 32 → Bool) (Z : Fin 32 → Bool) (A : Fin 32 → Bool) (T S : Fin 32 → Bool)
      (Y : Bool → Fin 32 → ℝ) (πS : Bool → Bool → ℝ) (πA₀ : Bool → Bool → Bool → ℝ)
      (e₀ : Bool → Bool → ℝ) (ej : Bool → Bool → Bool → ℝ)
      (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A),
      IsSamplingProb P X A S πS ∧
      IsSampleAreaProb P X Z A S πA₀ ∧
      IsSamplePropensity P X Z T S e₀ ∧
      IsAreaSamplePropensity P X Z A T S ej ∧
      IsSamplingIgnorable P X Z A T S Y hX hA ∧
      IsSampleUnconfounded P X Z T S Y hX hZ ∧
      HasAreaCausalOverlap πS πA₀ e₀ ∧
      areaATE P A Y true = 0 ∧
      ∫ ω, directIPWScore πS (areaProb P A) ej true
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P = 4 := by
  refine ⟨unifFin 32, inferInstance, ce1X, ce1Z, ce1A, ce1T, ce1S, ce1Y, ce1PiS, ce1PiA, ce1E,
    ce1PiA, Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete,
    ce1_isSamplingProb, ce1_isSampleAreaProb, ce1_isSamplePropensity, ?_, ?_, ?_,
    ce1_overlap, ?_, ?_⟩
  · refine isAreaSamplePropensity_unifFin ce1X ce1Z ce1A ce1T ce1S ce1_SA_ne_zero ce1PiA
      fun j x z ↦ ?_
    cases x <;> cases z <;> cases j <;>
      (refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num [ce1PiA]) ?_; decide)
  · let pN : Bool × Bool → Bool × Bool × Bool → ℕ :=
      fun q b ↦ if (if q.2 then b.1 == b.2.1 else b.1 != b.2.1) then 1 else 0
    let pD : Bool × Bool → Bool × Bool × Bool → ℕ :=
      fun q b ↦ if (if q.2 then b.1 == b.2.1 else b.1 != b.2.1) then 4 else 1
    refine isSamplingIgnorable_unifFin ce1X ce1Z ce1A ce1T ce1S ce1Y
      (fun ω ↦ (ce1B ω, ce1T ω, ce1Z ω))
      (fun b : Bool × Bool × Bool ↦
        ((if b.1 then (4 : ℝ) else 0), (if b.1 then (4 : ℝ) else 0), b.2.1, b.2.2))
      (fun q b ↦ (pN q b : ℝ) / (pD q b : ℝ)) (fun _ ↦ rfl)
      (fun s ⟨x, a⟩ ⟨y4, t, z⟩ ↦ ?_) (fun ⟨x, a⟩ ⟨y4, t, z⟩ ↦ ?_)
    · cases x <;> cases s <;> cases a <;> cases y4 <;> cases t <;> cases z <;>
        exact nat_ratio_cast_of_num_den _ _ (by decide) (by decide)
    · cases x <;> cases a <;> cases y4 <;> cases t <;> cases z <;>
        exact nat_ratio_cast_of_num_den _ _ (by decide) (by decide)
  · refine isSampleUnconfounded_unifFin ce1X ce1Z ce1T ce1S ce1Y ce1_S_ne_zero ce1B
      (fun b : Bool ↦ ((if b then (4 : ℝ) else 0), (if b then (4 : ℝ) else 0)))
      (fun _ _ ↦ 1 / 2) (fun _ ↦ rfl)
      (fun t ⟨x, z⟩ y4 ↦ ?_) (fun ⟨x, z⟩ y4 ↦ ?_)
    · cases x <;> cases z <;> cases t <;> cases y4 <;>
        (refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num) ?_; decide)
    · cases x <;> cases z <;> cases y4 <;>
        (refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num) ?_; decide)
  · rw [areaATE_eq_integral_div Measurable.of_discrete, integral_unifFin]
    simp only [ce1Y, sub_self, mul_zero, Finset.sum_const_zero, zero_div]
  · let g : Fin 32 → ℤ := fun ω ↦
      if ce1S ω && ce1A ω then (if ce1B ω then (if ce1T ω then 32 else -32) else 0) else 0
    have hcongr : ∀ ω : Fin 32,
        directIPWScore ce1PiS (areaProb (unifFin 32) ce1A) ce1PiA true
          (realizedOutcome ce1T ce1Y ω) (ce1X ω) (ce1Z ω) (ce1T ω) (ce1A ω) (ce1S ω) =
          (g ω : ℝ) := by
      intro ω
      simp only [directIPWScore_def, ce1_areaProb, realizedOutcome_apply, ce1Y, ce1PiS, ce1PiA, g]
      cases ce1S ω <;> cases ce1A ω <;> cases ce1T ω <;> cases ce1B ω <;> simp <;> norm_num
    rw [integral_unifFin, sum_fin_int_eq_cast _ g hcongr,
      show ((List.finRange 32).map g).sum = 128 by decide]
    norm_num

end Counterexample1

/-! ### Counterexamples 2 & 5: Uncentered DR score variance and Hájek $\pi_A$ sensitivity -/

section Counterexamples2And5

private def ce2Y (t : Bool) (_ : Fin 32) : ℝ := if t then 2 else 0
private def ce2M (t : Bool) (_ _ : Bool) : ℝ := if t then 2 else 0

private lemma ce2_areaATE (j : Bool) : areaATE (unifFin 32) ce1A ce2Y j = 2 := by
  refine areaATE_unifFin_of_int ce1A ce2Y j (1 / 2) (ce1_areaProb j)
    (fun ω ↦ if ce1A ω == j then 2 else 0)
    (fun ω ↦ by by_cases h : ce1A ω = j <;> simp [h, ce2Y]) 32
    (by cases j <;> decide) |>.trans (by norm_num)

private lemma ce2_assumptions :
    MemLp (ce2Y false) 2 (unifFin 32) ∧ MemLp (ce2Y true) 2 (unifFin 32) ∧
    IsSamplingProb (unifFin 32) ce1X ce1A ce1S ce1PiS ∧
    IsSampleAreaProb (unifFin 32) ce1X ce1Z ce1A ce1S ce1PiA ∧
    IsSamplePropensity (unifFin 32) ce1X ce1Z ce1T ce1S ce1E ∧
    IsOutcomeRegression (unifFin 32) ce1X ce1Z ce1T ce1S (realizedOutcome ce1T ce2Y) ce2M ∧
    IsSamplingIgnorable (unifFin 32) ce1X ce1Z ce1A ce1T ce1S ce2Y
      Measurable.of_discrete Measurable.of_discrete ∧
    IsSampleUnconfounded (unifFin 32) ce1X ce1Z ce1T ce1S ce2Y
      Measurable.of_discrete Measurable.of_discrete ∧
    HasAreaCausalOverlap ce1PiS ce1PiA ce1E ∧
    IsAreaIgnorable (unifFin 32) ce1X ce1Z ce1A ce1T ce1S ce2Y
      Measurable.of_discrete Measurable.of_discrete := by
  have hST_ne0 : ∀ t : Bool, unifFin 32 {ω | ce1S ω = true ∧ ce1T ω = t} ≠ 0 := fun t ↦ by
    refine unifFin_ne_zero_of_real_pos ?_
    rw [unifFin_real_and_eq_of_len ce1S ce1T t 8 (by cases t <;> decide)]; norm_num
  refine ⟨memLp_two_of_finite _, memLp_two_of_finite _, ce1_isSamplingProb, ce1_isSampleAreaProb,
    ce1_isSamplePropensity, ?_, ?_, ?_, ce1_overlap, ?_⟩
  · refine isOutcomeRegression_unifFin ce1X ce1Z ce1T ce1S ce2Y hST_ne0 ce2M fun t x z ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs with h
    · obtain ⟨⟨_, ht⟩, _⟩ := h
      simp [realizedOutcome_apply, ce2Y, ce2M, ht]
    · ring
  · refine isSamplingIgnorable_unifFin ce1X ce1Z ce1A ce1T ce1S ce2Y
      (fun ω ↦ (ce1T ω, ce1Z ω))
      (fun b : Bool × Bool ↦ ((0 : ℝ), (2 : ℝ), b.1, b.2)) (fun _ _ ↦ 1 / 4)
      (fun _ ↦ by simp [ce2Y])
      (fun s ⟨x, a⟩ ⟨t, z⟩ ↦ ?_) (fun ⟨x, a⟩ ⟨t, z⟩ ↦ ?_)
    · cases x <;> cases s <;> cases a <;> cases t <;> cases z <;>
        exact nat_ratio_cast _ 1 4 (by norm_num) (by norm_num) (by decide)
    · cases x <;> cases a <;> cases t <;> cases z <;>
        exact nat_ratio_cast _ 1 4 (by norm_num) (by norm_num) (by decide)
  · refine isSampleUnconfounded_unifFin ce1X ce1Z ce1T ce1S ce2Y ce1_S_ne_zero ce1A
      (fun _ : Bool ↦ ((0 : ℝ), (2 : ℝ))) (fun _ _ ↦ 1 / 2)
      (fun _ ↦ by simp [ce2Y])
      (fun t ⟨x, z⟩ a ↦ ?_) (fun ⟨x, z⟩ a ↦ ?_)
    · cases x <;> cases z <;> cases a <;> cases t <;>
        exact nat_ratio_cast _ 1 2 (by norm_num) (by norm_num) (by decide)
    · cases x <;> cases z <;> cases a <;>
        exact nat_ratio_cast _ 1 2 (by norm_num) (by norm_num) (by decide)
  · refine isAreaIgnorable_unifFin ce1X ce1Z ce1A ce1T ce1S ce2Y ce1_S_ne_zero ce1T
      (fun t : Bool ↦ ((0 : ℝ), (2 : ℝ), t)) (fun _ _ ↦ 1 / 2)
      (fun _ ↦ by simp [ce2Y])
      (fun a ⟨x, z⟩ t ↦ ?_) (fun ⟨x, z⟩ t ↦ ?_)
    · cases x <;> cases z <;> cases a <;> cases t <;>
        exact nat_ratio_cast _ 1 2 (by norm_num) (by norm_num) (by decide)
    · cases x <;> cases z <;> cases t <;>
        exact nat_ratio_cast _ 1 2 (by norm_num) (by norm_num) (by decide)

/-- **Counterexample 2** (Section 2.4, `thm:seb`): when $\tau_{\mathrm{true}} = 2 \ne 0$ under
`(A1)`–`(A4)`, the efficient influence score $\varphi_{\mathrm{S3}}$ has variance $0$ (matching
`sebPaperRHS`), whereas the uncentered doubly robust score $\phi_{ij}$ has variance $12 \ne 0$. -/
theorem seb_verbatim_score_variance_ne_eifScoreS3_variance :
    ∃ (P : Measure (Fin 32)) (_ : IsProbabilityMeasure P)
      (X : Fin 32 → Bool) (Z : Fin 32 → Bool) (A : Fin 32 → Bool) (T S : Fin 32 → Bool)
      (Y : Bool → Fin 32 → ℝ) (πS : Bool → Bool → ℝ) (πA₀ : Bool → Bool → Bool → ℝ)
      (e₀ : Bool → Bool → ℝ) (m₀ : Bool → Bool → Bool → ℝ)
      (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A),
      MemLp (Y false) 2 P ∧ MemLp (Y true) 2 P ∧
      IsSamplingProb P X A S πS ∧
      IsSampleAreaProb P X Z A S πA₀ ∧
      IsSamplePropensity P X Z T S e₀ ∧
      IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀ ∧
      IsSamplingIgnorable P X Z A T S Y hX hA ∧
      IsSampleUnconfounded P X Z T S Y hX hZ ∧
      HasAreaCausalOverlap πS πA₀ e₀ ∧
      IsAreaIgnorable P X Z A T S Y hX hZ ∧
      areaATE P A Y true = 2 ∧
      Var[fun ω ↦ eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y true) true
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω); P] = 0 ∧
      sebPaperRHS P X Z S Y πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y true) true = 0 ∧
      Var[fun ω ↦ drScore πS (areaProb P A) m₀ e₀ πA₀ true
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω); P] = 12 := by
  obtain ⟨hY0, hY1, hπS, hπA₀, he₀, hm₀, hA1, hA2, hov, hA4⟩ := ce2_assumptions
  have hzero : (fun ω ↦ eifScoreS3 ce1PiS (areaProb (unifFin 32) ce1A) ce2M ce1E ce1PiA
      (areaATE (unifFin 32) ce1A ce2Y true) true
      (realizedOutcome ce1T ce2Y ω) (ce1X ω) (ce1Z ω) (ce1T ω) (ce1A ω) (ce1S ω)) = 0 := by
    ext ω
    simp only [eifScoreS3_def, varphiY_def, varphiT_def, varphiA_def, drWeight₁_def, drWeight₂_def,
      ce2_areaATE, ce1_areaProb, realizedOutcome_apply, ce2Y, ce1PiS, ce1PiA, ce1E, ce2M,
      Pi.zero_apply]
    cases ce1S ω <;> cases ce1T ω <;> cases ce1A ω <;> simp
  refine ⟨unifFin 32, inferInstance, ce1X, ce1Z, ce1A, ce1T, ce1S, ce2Y, ce1PiS, ce1PiA, ce1E,
    ce2M, Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete,
    hY0, hY1, hπS, hπA₀, he₀, hm₀, hA1, hA2, hov, hA4, ce2_areaATE true,
    by rw [hzero, variance_zero], ?_, ?_⟩
  · rw [(variance_eifScoreS3_eq_sebPaperRHS_of_piS_indep Measurable.of_discrete
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete Measurable.of_discrete hY0 hY1 hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4
      true (fun _ _ ↦ rfl)).symm, hzero, variance_zero]
  · let g : Fin 32 → ℤ := fun ω ↦ if ce1S ω && ce1A ω then 6 else -2
    have hcongr : ∀ ω : Fin 32,
        drScore ce1PiS (areaProb (unifFin 32) ce1A) ce2M ce1E ce1PiA true
          (realizedOutcome ce1T ce2Y ω) (ce1X ω) (ce1Z ω) (ce1T ω) (ce1A ω) (ce1S ω) - 2 =
          (g ω : ℝ) := by
      intro ω
      simp only [drScore_def, ce1_areaProb, realizedOutcome_apply, ce2Y, ce1PiS, ce1PiA, ce1E,
        ce2M, g]
      cases ce1S ω <;> cases ce1A ω <;> cases ce1T ω <;> simp <;> norm_num
    let g2 : Fin 32 → ℤ := fun ω ↦ if ce1S ω && ce1A ω then 36 else 4
    have hg2 : ∀ ω : Fin 32,
        ((g ω : ℝ) - (∑ ω' : Fin 32, (g ω' : ℝ)) / ((32 : ℕ) : ℝ)) ^ 2 = (g2 ω : ℝ) := by
      rw [sum_fin_int_eq_cast (fun ω ↦ (g ω : ℝ)) g (fun _ ↦ rfl),
        show ((List.finRange 32).map g).sum = 0 by decide]
      intro ω; simp only [g, g2]; cases ce1S ω <;> cases ce1A ω <;> norm_num
    rw [← variance_sub_const (memLp_two_of_finite _).aestronglyMeasurable 2, funext hcongr,
      variance_eq_integral (memLp_two_of_finite _).aemeasurable, integral_unifFin,
      integral_unifFin, Finset.sum_congr rfl (fun ω _ ↦ hg2 ω),
      sum_fin_int_eq_cast _ g2 (fun _ ↦ rfl),
      show ((List.finRange 32).map g2).sum = 384 by decide]
    norm_num

/-- **Counterexample 5** (Section 3.4, `thm:an`): under a deterministic
$O(n^{-1/3}) = o(n^{-1/4})$ probability-preserving perturbation $\widehat{\pi}_{A,n}$ taking values
in $[1/4, 3/4]$ and summing to $1$ across areas, the unorthogonalized Hájek denominator bias
$\sqrt{n}\,|\mathbb{E}[w_{ij1}(W; \widehat{\eta}_n)] - 1| \to \infty$ as $n \to \infty$, whereas
$\mathbb{E}[w_{ij1}(W; \widehat{\eta}_n) + w_{ij2}(W; \widehat{\eta}_n)] = 1$
for every $n$. -/
theorem hajek_piA_perturbation_diverges_under_quarter_rate :
    ∃ (P : Measure (Fin 32)) (_ : IsProbabilityMeasure P)
      (X : Fin 32 → Bool) (Z : Fin 32 → Bool) (A : Fin 32 → Bool) (T S : Fin 32 → Bool)
      (Y : Bool → Fin 32 → ℝ) (πS : Bool → Bool → ℝ) (πA₀ : Bool → Bool → Bool → ℝ)
      (e₀ : Bool → Bool → ℝ) (m₀ : Bool → Bool → Bool → ℝ)
      (πAHat : ℕ → Bool → Bool → Bool → ℝ)
      (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A),
      MemLp (Y false) 2 P ∧ MemLp (Y true) 2 P ∧
      IsSamplingProb P X A S πS ∧
      IsSampleAreaProb P X Z A S πA₀ ∧
      IsSamplePropensity P X Z T S e₀ ∧
      IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀ ∧
      IsSamplingIgnorable P X Z A T S Y hX hA ∧
      IsSampleUnconfounded P X Z T S Y hX hZ ∧
      HasAreaCausalOverlap πS πA₀ e₀ ∧
      IsAreaIgnorable P X Z A T S Y hX hZ ∧
      areaATE P A Y true = 2 ∧
      (∀ n j' x z, πAHat n j' x z ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) ∧
      (∀ n x z, πAHat n false x z + πAHat n true x z = 1) ∧
      (∀ j x z, Tendsto (fun n : ℕ ↦
        (n + 1 : ℝ) ^ ((1 : ℝ) / 4) * |πAHat n j x z - πA₀ j x z|)
        atTop (nhds 0)) ∧
      Tendsto (fun n : ℕ ↦
        Real.sqrt (n + 1) *
          |∫ ω, drWeight₁ πS (areaProb P A) (πAHat n) true (X ω) (Z ω) (S ω) ∂P - 1|)
        atTop atTop ∧
      ∀ n : ℕ,
        ∫ ω, (drWeight₁ πS (areaProb P A) (πAHat n) true (X ω) (Z ω) (S ω) +
          drWeight₂ πS (areaProb P A) (πAHat n) true (X ω) (Z ω) (A ω) (S ω)) ∂P = 1 := by
  let πAHat : ℕ → Bool → Bool → Bool → ℝ := fun n j _ _ ↦
    if j then 1 / 2 + 4⁻¹ * ((n + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹
    else 1 / 2 - 4⁻¹ * ((n + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹
  obtain ⟨hY0, hY1, hπS, hπA₀, he₀, hm₀, hA1, hA2, hov, hA4⟩ := ce2_assumptions
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right (atTop : Filter ℕ) (1 : ℝ) tendsto_natCast_atTop_atTop
  have hinv_bd : ∀ n : ℕ, 0 < ((n + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ ∧
      ((n + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ ≤ 1 := fun n ↦ by
    have hge1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hrpow_ge1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow hge1 (by norm_num)
    exact ⟨inv_pos.mpr (zero_lt_one.trans_le hrpow_ge1), inv_le_one_of_one_le₀ hrpow_ge1⟩
  refine ⟨unifFin 32, inferInstance, ce1X, ce1Z, ce1A, ce1T, ce1S, ce2Y, ce1PiS, ce1PiA, ce1E,
    ce2M, πAHat, Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete,
    hY0, hY1, hπS, hπA₀, he₀, hm₀, hA1, hA2, hov, hA4, ce2_areaATE true, ?_, ?_, ?_, ?_, ?_⟩
  · intro n j' x z
    obtain ⟨hlo, hhi⟩ := hinv_bd n
    cases j' <;> dsimp [πAHat] <;> constructor <;> linarith
  · intro n x z; dsimp [πAHat]; ring
  · intro j x z
    have hlim : Tendsto (fun n : ℕ ↦ 4⁻¹ * (n + 1 : ℝ) ^ (-((1 : ℝ) / 12))) atTop (nhds 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp hbase).const_mul 4⁻¹)
    refine hlim.congr fun n ↦ ?_
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hinv : 0 < ((n + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := (hinv_bd n).1
    have habs : |πAHat n j x z - ce1PiA j x z| = 4⁻¹ * ((n + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
      cases j <;> dsimp [πAHat, ce1PiA]
      · rw [show 1 / 2 - 4⁻¹ * ((n + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ - 1 / 2 =
            -(4⁻¹ * ((n + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹) by ring, abs_neg,
          abs_of_pos (mul_pos (by norm_num) hinv)]
      · rw [add_sub_cancel_left, abs_of_pos (mul_pos (by norm_num) hinv)]
    rw [habs, ← Real.rpow_neg hn.le]
    symm
    calc (n + 1 : ℝ) ^ ((1 : ℝ) / 4) * (4⁻¹ * (n + 1 : ℝ) ^ (-((1 : ℝ) / 3)))
        = 4⁻¹ * ((n + 1 : ℝ) ^ ((1 : ℝ) / 4) * (n + 1 : ℝ) ^ (-((1 : ℝ) / 3))) := by ring
      _ = 4⁻¹ * (n + 1 : ℝ) ^ ((1 : ℝ) / 4 + -((1 : ℝ) / 3)) := by rw [← Real.rpow_add hn]
      _ = 4⁻¹ * (n + 1 : ℝ) ^ (-((1 : ℝ) / 12)) := by norm_num
  · have hlim : Tendsto (fun n : ℕ ↦ 2⁻¹ * (n + 1 : ℝ) ^ ((1 : ℝ) / 6)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hbase)
    refine hlim.congr fun n ↦ ?_
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hinv : 0 < ((n + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := (hinv_bd n).1
    have hint : ∫ ω, drWeight₁ ce1PiS (areaProb (unifFin 32) ce1A) (πAHat n) true
        (ce1X ω) (ce1Z ω) (ce1S ω) ∂unifFin 32 = 1 + 2⁻¹ * ((n + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
      rw [integral_unifFin]
      have hcongr : (∑ ω : Fin 32, drWeight₁ ce1PiS (areaProb (unifFin 32) ce1A) (πAHat n) true
          (ce1X ω) (ce1Z ω) (ce1S ω)) =
          (2 + ((n + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹) *
            ∑ ω : Fin 32, if ce1S ω = true then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
        cases ce1S ω <;>
          simp [drWeight₁_def, boolInd_def, ce1_areaProb, ce1PiS, πAHat]; ring
      rw [hcongr, sum_bool_ite_eq_natCast, show ((List.finRange 32).filter ce1S).length = 16 by
        decide]
      norm_num; ring
    rw [hint, add_sub_cancel_left, abs_of_pos (mul_pos (by norm_num) hinv), Real.sqrt_eq_rpow,
      ← Real.rpow_neg hn.le]
    symm
    calc (n + 1 : ℝ) ^ ((1 : ℝ) / 2) * (2⁻¹ * (n + 1 : ℝ) ^ (-((1 : ℝ) / 3)))
        = 2⁻¹ * ((n + 1 : ℝ) ^ ((1 : ℝ) / 2) * (n + 1 : ℝ) ^ (-((1 : ℝ) / 3))) := by ring
      _ = 2⁻¹ * (n + 1 : ℝ) ^ ((1 : ℝ) / 2 + -((1 : ℝ) / 3)) := by rw [← Real.rpow_add hn]
      _ = 2⁻¹ * (n + 1 : ℝ) ^ ((1 : ℝ) / 6) := by norm_num
  · intro n
    rw [integral_unifFin]
    have hcongr : (∑ ω : Fin 32,
        (drWeight₁ ce1PiS (areaProb (unifFin 32) ce1A) (πAHat n) true (ce1X ω) (ce1Z ω) (ce1S ω) +
         drWeight₂ ce1PiS (areaProb (unifFin 32) ce1A) (πAHat n) true
           (ce1X ω) (ce1Z ω) (ce1A ω) (ce1S ω))) =
        4 * ∑ ω : Fin 32, if (ce1S ω && ce1A ω) = true then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [drWeight₁_add_drWeight₂]
      cases ce1S ω <;> cases ce1A ω <;>
        simp [boolInd_def, ce1_areaProb, ce1PiS]; norm_num
    rw [hcongr, sum_bool_ite_eq_natCast,
      show ((List.finRange 32).filter (fun ω ↦ ce1S ω && ce1A ω)).length = 8 by decide]
    norm_num

end Counterexamples2And5

/-! ### Counterexample 3: Area-varying $\pi_S$ in Theorem 2 (`thm:seb`) -/

section Counterexample3

private def ce3A (ω : Fin 32) : Bool := decide (ω.val ≥ 16)
private def ce3S (ω : Fin 32) : Bool := decide (ω.val < 12 ∨ (16 ≤ ω.val ∧ ω.val < 20))
private def ce3T (ω : Fin 32) : Bool := decide ((ω.val % 4) ≥ 2)
private def ce3Y (_ : Bool) (ω : Fin 32) : ℝ := if ω.val % 2 = 0 then -2 else 2

private lemma ce3_S_real : (unifFin 32).real {ω | ce3S ω = true} = 1 / 2 := by
  rw [unifFin_real_bool_of_len ce3S 16 (by decide)]; norm_num

private lemma ce3_S_ne_zero : unifFin 32 {ω | ce3S ω = true} ≠ 0 :=
  unifFin_ne_zero_of_real_pos (by rw [ce3_S_real]; norm_num)

private lemma ce3_ST_real (t : Bool) :
    (unifFin 32).real {ω | ce3S ω = true ∧ ce3T ω = t} = 1 / 4 := by
  rw [unifFin_real_and_eq_of_len ce3S ce3T t 8 (by cases t <;> decide)]; norm_num

private lemma ce3_ST_ne_zero (t : Bool) :
    unifFin 32 {ω | ce3S ω = true ∧ ce3T ω = t} ≠ 0 :=
  unifFin_ne_zero_of_real_pos (by rw [ce3_ST_real t]; norm_num)

private lemma ce3_areaProb (j : Bool) : areaProb (unifFin 32) ce3A j = 1 / 2 := by
  rw [areaProb_unifFin_of_len ce3A j 16 (by cases j <;> decide)]; norm_num

/-- **Counterexample 3** (Section 2.4, `thm:seb`): with area-varying sampling probabilities
$\pi_S(\cdot, \mathrm{false}) = 3/4$ and $\pi_S(\cdot, \mathrm{true}) = 1/4$ under `(A1)`–`(A4)`
and overlap $\varepsilon = 1/8$, $\mathrm{Var}[\varphi_{\mathrm{S3}}] = 32$ whereas the verbatim
Theorem 2 expression `sebPaperRHS` evaluates to $16 \ne 32$. -/
theorem sebPaperRHS_ne_variance_eifScoreS3_of_areaVarying_piS :
    ∃ (P : Measure (Fin 32)) (_ : IsProbabilityMeasure P)
      (X : Fin 32 → Bool) (Z : Fin 32 → Bool) (A : Fin 32 → Bool) (T S : Fin 32 → Bool)
      (Y : Bool → Fin 32 → ℝ) (πS : Bool → Bool → ℝ) (πA₀ : Bool → Bool → Bool → ℝ)
      (e₀ : Bool → Bool → ℝ) (m₀ : Bool → Bool → Bool → ℝ)
      (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A),
      MemLp (Y false) 2 P ∧ MemLp (Y true) 2 P ∧
      IsSamplingProb P X A S πS ∧
      IsSampleAreaProb P X Z A S πA₀ ∧
      IsSamplePropensity P X Z T S e₀ ∧
      IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀ ∧
      IsSamplingIgnorable P X Z A T S Y hX hA ∧
      IsSampleUnconfounded P X Z T S Y hX hZ ∧
      HasAreaCausalOverlap πS πA₀ e₀ ∧
      IsAreaIgnorable P X Z A T S Y hX hZ ∧
      areaATE P A Y true = 0 ∧
      Var[fun ω ↦ eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y true) true
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω); P] = 32 ∧
      sebPaperRHS P X Z S Y πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y true) true = 16 := by
  let X : Fin 32 → Bool := fun _ ↦ true
  let Z : Fin 32 → Bool := fun _ ↦ true
  let πS : Bool → Bool → ℝ := fun _ a ↦ if a then 1 / 4 else 3 / 4
  let πA₀ : Bool → Bool → Bool → ℝ := fun j _ _ ↦ if j then 1 / 4 else 3 / 4
  let e₀ : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  let m₀ : Bool → Bool → Bool → ℝ := fun _ _ _ ↦ 0
  have hτ : areaATE (unifFin 32) ce3A ce3Y true = 0 := by
    rw [areaATE_eq_integral_div Measurable.of_discrete, integral_unifFin]
    simp only [ce3Y, sub_self, mul_zero, Finset.sum_const_zero, zero_div]
  refine ⟨unifFin 32, inferInstance, X, Z, ce3A, ce3T, ce3S, ce3Y, πS, πA₀, e₀, m₀,
    Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete,
    memLp_two_of_finite _, memLp_two_of_finite _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hτ, ?_, ?_⟩
  · refine isSamplingProb_unifFin X ce3A ce3S πS fun x a ↦ ?_
    cases x <;> cases a
    · refine nat_ratio_cast _ 3 4 (by norm_num) (by norm_num [πS]) ?_; decide
    · refine nat_ratio_cast _ 1 4 (by norm_num) (by norm_num [πS]) ?_; decide
    · refine nat_ratio_cast _ 3 4 (by norm_num) (by norm_num [πS]) ?_; decide
    · refine nat_ratio_cast _ 1 4 (by norm_num) (by norm_num [πS]) ?_; decide
  · refine isSampleAreaProb_unifFin X Z ce3A ce3S ce3_S_ne_zero πA₀ fun j x z ↦ ?_
    cases j
    · cases x <;> cases z <;>
        (refine nat_ratio_cast _ 3 4 (by norm_num) (by norm_num [πA₀]) ?_; decide)
    · cases x <;> cases z <;>
        (refine nat_ratio_cast _ 1 4 (by norm_num) (by norm_num [πA₀]) ?_; decide)
  · refine isSamplePropensity_unifFin X Z ce3T ce3S ce3_S_ne_zero e₀ fun x z ↦ ?_
    cases x <;> cases z <;>
      (refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num [e₀]) ?_; decide)
  · refine isOutcomeRegression_unifFin X Z ce3T ce3S ce3Y ce3_ST_ne_zero m₀ fun t x z ↦ ?_
    rw [show (∑ ω : Fin 32, if ω ∈ {ω | ce3S ω = true ∧ ce3T ω = t} ∧ (X ω, Z ω) = (x, z)
        then realizedOutcome ce3T ce3Y ω else 0) =
        (((List.finRange 32).map (fun ω ↦ if ce3S ω = true ∧ ce3T ω = t ∧ (X ω, Z ω) = (x, z)
          then (if ω.val % 2 = 0 then (-2 : ℤ) else 2) else 0)).sum : ℤ) by
      refine sum_fin_int_eq_cast _ _ fun ω ↦ ?_
      dsimp only [Set.mem_ofPred_eq]
      by_cases hS : ce3S ω = true <;> by_cases hT : ce3T ω = t <;>
        by_cases hXZ : (X ω, Z ω) = (x, z) <;>
        simp [hS, hT, hXZ, realizedOutcome_apply, ce3Y]]
    have hs0 : ((List.finRange 32).map (fun ω ↦ if ce3S ω = true ∧ ce3T ω = t ∧
        (X ω, Z ω) = (x, z)
        then (if ω.val % 2 = 0 then (-2 : ℤ) else 2) else 0)).sum = 0 := by
      cases x <;> cases z <;> cases t <;> decide
    rw [hs0, Int.cast_zero]; simp [m₀]
  · refine isSamplingIgnorable_unifFin X Z ce3A ce3T ce3S ce3Y
      (fun ω ↦ (decide (ω.val % 2 = 1), ce3T ω))
      (fun b : Bool × Bool ↦
        ((if b.1 then (2 : ℝ) else -2), (if b.1 then (2 : ℝ) else -2), b.2, true))
      (fun _ _ ↦ 1 / 4)
      (fun ω ↦ by fin_cases ω <;> (dsimp only [Z, ce3Y]; norm_num))
      (fun s ⟨x, a⟩ ⟨y2, t⟩ ↦ ?_) (fun ⟨x, a⟩ ⟨y2, t⟩ ↦ ?_)
    · cases x <;> cases s <;> cases a <;> cases y2 <;> cases t <;>
        (refine nat_ratio_cast _ 1 4 (by norm_num) (by norm_num) ?_; decide)
    · cases x <;> cases a <;> cases y2 <;> cases t <;>
        (refine nat_ratio_cast _ 1 4 (by norm_num) (by norm_num) ?_; decide)
  · refine isSampleUnconfounded_unifFin X Z ce3T ce3S ce3Y ce3_S_ne_zero
      (fun ω ↦ decide (ω.val % 2 = 1))
      (fun y2 : Bool ↦ ((if y2 then (2 : ℝ) else -2), (if y2 then (2 : ℝ) else -2)))
      (fun _ _ ↦ 1 / 2)
      (fun ω ↦ by fin_cases ω <;> (dsimp only [ce3Y]; norm_num))
      (fun t ⟨x, z⟩ y2 ↦ ?_) (fun ⟨x, z⟩ y2 ↦ ?_)
    · cases x <;> cases z <;> cases t <;> cases y2 <;>
        (refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num) ?_; decide)
    · cases x <;> cases z <;> cases y2 <;>
        (refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num) ?_; decide)
  · refine hasAreaCausalOverlap_iff.mpr ⟨1 / 8, by norm_num, ?_, ?_, ?_⟩
    · intro j x; cases j <;>
        (simp only [πS, Bool.false_eq_true, ↓reduceIte]; exact ⟨by norm_num, by norm_num⟩)
    · intro j x z; cases j <;>
        (simp only [πA₀, Bool.false_eq_true, ↓reduceIte]; exact ⟨by norm_num, by norm_num⟩)
    · intro x z; exact ⟨by norm_num [e₀], by norm_num [e₀]⟩
  · refine isAreaIgnorable_unifFin X Z ce3A ce3T ce3S ce3Y ce3_S_ne_zero
      (fun ω ↦ (decide (ω.val % 2 = 1), ce3T ω))
      (fun b : Bool × Bool ↦
        ((if b.1 then (2 : ℝ) else -2), (if b.1 then (2 : ℝ) else -2), b.2))
      (fun _ _ ↦ 1 / 4)
      (fun ω ↦ by fin_cases ω <;> (dsimp only [ce3Y]; norm_num))
      (fun a ⟨x, z⟩ ⟨y2, t⟩ ↦ ?_) (fun ⟨x, z⟩ ⟨y2, t⟩ ↦ ?_)
    · cases x <;> cases z <;> cases a <;> cases y2 <;> cases t <;>
        (refine nat_ratio_cast _ 1 4 (by norm_num) (by norm_num) ?_; decide)
    · cases x <;> cases z <;> cases y2 <;> cases t <;>
        (refine nat_ratio_cast _ 1 4 (by norm_num) (by norm_num) ?_; decide)
  · have hval : (fun ω ↦ eifScoreS3 πS (areaProb (unifFin 32) ce3A) m₀ e₀ πA₀
        (areaATE (unifFin 32) ce3A ce3Y true) true
        (realizedOutcome ce3T ce3Y ω) (X ω) (Z ω) (ce3T ω) (ce3A ω) (ce3S ω)) =
        fun ω ↦ if ce3S ω = true
          then (if ce3T ω = true then 4 * ce3Y true ω else -4 * ce3Y false ω) else 0 := by
      ext ω
      simp only [hτ, eifScoreS3_def, varphiY_def, varphiT_def, varphiA_def, drWeight₁_def,
        drWeight₂_def, ce3_areaProb, realizedOutcome_apply, X, Z, πS, πA₀, e₀, m₀]
      cases ce3S ω <;> cases ce3T ω <;> simp <;> ring
    rw [hval, variance_unifFin_of_zero_mean _
      (fun ω ↦ if ce3S ω then (if ce3T ω then (if ω.val % 2 = 0 then (-8 : ℤ) else 8)
        else (if ω.val % 2 = 0 then (8 : ℤ) else -8)) else 0)
      (fun ω ↦ by
        by_cases hs : ce3S ω = true <;> by_cases ht : ce3T ω = true <;>
          by_cases hmod : ω.val % 2 = 0 <;> simp [hs, ht, ce3Y, hmod] <;> norm_num)
      (by decide) 64 ce3S 16
      (fun ω ↦ by
        by_cases hs : ce3S ω = true <;> by_cases ht : ce3T ω = true <;>
          by_cases hmod : ω.val % 2 = 0 <;> simp [hs, ht, ce3Y, hmod] <;> norm_num)
      (by decide)]
    norm_num
  · have hcov : ∀ (t : Bool) (ω : Fin 32),
        condOutcomeVar (unifFin 32) X Z ce3S ce3Y m₀ t ω = 4 := by
      intro t ω
      have hbot : sigmaXZ X Z = ⊥ := by
        ext s
        refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
        · rw [sigmaXZ_def, MeasurableSpace.measurableSet_comap] at hs
          rcases hs with ⟨t, _, rfl⟩
          by_cases ht : (true, true) ∈ t
          · have huniv : (fun ω ↦ (X ω, Z ω)) ⁻¹' t = Set.univ :=
              Set.eq_univ_of_forall fun ω ↦ by simpa [X, Z] using ht
            rw [huniv]; simp
          · have hempty : (fun ω ↦ (X ω, Z ω)) ⁻¹' t = ∅ :=
              Set.eq_empty_of_forall_notMem fun ω hω ↦ ht (by simpa [X, Z] using hω)
            rw [hempty]; simp
        · rw [sigmaXZ_def, MeasurableSpace.measurableSet_comap]
          rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
          · exact ⟨∅, MeasurableSet.empty, rfl⟩
          · exact ⟨Set.univ, MeasurableSet.univ, rfl⟩
      have : IsProbabilityMeasure (sampledMeasure (unifFin 32) ce3S) := by
        rw [sampledMeasure_def]; exact cond_isProbabilityMeasure ce3_S_ne_zero
      have hsq : (fun ω' : Fin 32 ↦ (ce3Y t ω' - m₀ t (X ω') (Z ω')) ^ 2) = fun _ ↦ 4 := by
        ext ω'; dsimp only [m₀]; simp only [ce3Y]; split_ifs <;> norm_num
      rw [condOutcomeVar_def, hbot, condExp_bot, hsq, integral_const, probReal_univ, one_smul]
    rw [sebPaperRHS_def]
    have hint_eq : ∫ ω,
        (πA₀ true (X ω) (Z ω)) ^ 2 / (πS (X ω) true * (areaProb (unifFin 32) ce3A true) ^ 2) *
          (condOutcomeVar (unifFin 32) X Z ce3S ce3Y m₀ true ω / e₀ (X ω) (Z ω) +
            condOutcomeVar (unifFin 32) X Z ce3S ce3Y m₀ false ω / (1 - e₀ (X ω) (Z ω))) +
        πA₀ true (X ω) (Z ω) / (πS (X ω) true * (areaProb (unifFin 32) ce3A true) ^ 2) *
          (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) -
            areaATE (unifFin 32) ce3A ce3Y true) ^ 2 ∂unifFin 32 =
        ∫ _ : Fin 32, (16 : ℝ) ∂unifFin 32 := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [hcov true ω, hcov false ω, hτ, ce3_areaProb true]
      simp only [X, Z, πS, πA₀, e₀, m₀, ↓reduceIte]
      norm_num
    rw [hint_eq, integral_const, probReal_univ, one_smul]

end Counterexample3

/-! ### Counterexample 4: Variance reduction from observed-data augmentation -/

section Counterexample4

private def ce4X (ω : Fin 16) : Bool := decide (ω.val ≥ 8)
private def ce4A (ω : Fin 16) : Bool := decide ((ω.val / 4) % 2 = 1)
private def ce4S (ω : Fin 16) : Bool := decide ((ω.val / 2) % 2 = 1)
private def ce4T (ω : Fin 16) : Bool := decide (ω.val % 2 = 1)
private def ce4Y (t : Bool) (ω : Fin 16) : ℝ := if t then (if ce4X ω then 4 else 0) else 0

private lemma ce4_S_real : (unifFin 16).real {ω | ce4S ω = true} = 1 / 2 := by
  rw [unifFin_real_bool_of_len ce4S 8 (by decide)]; norm_num

private lemma ce4_S_ne_zero : unifFin 16 {ω | ce4S ω = true} ≠ 0 :=
  unifFin_ne_zero_of_real_pos (by rw [ce4_S_real]; norm_num)

private lemma ce4_ST_real (t : Bool) :
    (unifFin 16).real {ω | ce4S ω = true ∧ ce4T ω = t} = 1 / 4 := by
  rw [unifFin_real_and_eq_of_len ce4S ce4T t 4 (by cases t <;> decide)]; norm_num

private lemma ce4_ST_ne_zero (t : Bool) :
    unifFin 16 {ω | ce4S ω = true ∧ ce4T ω = t} ≠ 0 :=
  unifFin_ne_zero_of_real_pos (by rw [ce4_ST_real t]; norm_num)

private lemma ce4_areaProb (j : Bool) : areaProb (unifFin 16) ce4A j = 1 / 2 := by
  rw [areaProb_unifFin_of_len ce4A j 8 (by cases j <;> decide)]; norm_num

/-- **Counterexample 4** (Section 2.4, `thm:seb`): on a two-covariate-stratum model satisfying
`(A1)`–`(A4)` with $\pi_S = 1/2 < 1$ and heterogeneous stratum treatment effects
($m_{1,0} - m_{0,0} \in \{0, 4\}$, $\tau_{\mathrm{true}} = 2$), subtracting the observed-data
augmentation score `obsAugScore` strictly reduces variance from $16$ to $8$. -/
theorem obsAugScore_strictly_reduces_variance :
    ∃ (P : Measure (Fin 16)) (_ : IsProbabilityMeasure P)
      (X : Fin 16 → Bool) (Z : Fin 16 → Bool) (A : Fin 16 → Bool) (T S : Fin 16 → Bool)
      (Y : Bool → Fin 16 → ℝ) (πS : Bool → Bool → ℝ) (πA₀ : Bool → Bool → Bool → ℝ)
      (e₀ : Bool → Bool → ℝ) (m₀ : Bool → Bool → Bool → ℝ) (g : Bool → ℝ)
      (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A),
      MemLp (Y false) 2 P ∧ MemLp (Y true) 2 P ∧
      IsSamplingProb P X A S πS ∧
      IsSampleAreaProb P X Z A S πA₀ ∧
      IsSamplePropensity P X Z T S e₀ ∧
      IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀ ∧
      IsSamplingIgnorable P X Z A T S Y hX hA ∧
      IsSampleUnconfounded P X Z T S Y hX hZ ∧
      HasAreaCausalOverlap πS πA₀ e₀ ∧
      IsAreaIgnorable P X Z A T S Y hX hZ ∧
      areaATE P A Y true = 2 ∧
      Var[fun ω ↦ eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y true) true
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) -
        obsAugScore πS (areaProb P A) g true (X ω) (A ω) (S ω); P] <
      Var[fun ω ↦ eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y true) true
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω); P] := by
  let Z : Fin 16 → Bool := fun _ ↦ true
  let πS : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  let πA₀ : Bool → Bool → Bool → ℝ := fun _ _ _ ↦ 1 / 2
  let e₀ : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  let m₀ : Bool → Bool → Bool → ℝ := fun t x _ ↦ if t then (if x then 4 else 0) else 0
  let g : Bool → ℝ := fun x ↦ if x then 2 else -2
  have hτ : areaATE (unifFin 16) ce4A ce4Y true = 2 := by
    rw [areaATE_unifFin_of_int ce4A ce4Y true (1 / 2) (ce4_areaProb true)
      (fun ω ↦ if ce4A ω && ce4X ω then 4 else 0)
      (fun ω ↦ by
        by_cases hA : ce4A ω = true <;> by_cases hX : ce4X ω = true <;>
          simp [hA, hX, ce4Y]) 16 (by decide)]
    norm_num
  have hvar_aug :
      Var[fun ω ↦ eifScoreS3 πS (areaProb (unifFin 16) ce4A) m₀ e₀ πA₀
        (areaATE (unifFin 16) ce4A ce4Y true) true
        (realizedOutcome ce4T ce4Y ω) (ce4X ω) (Z ω) (ce4T ω) (ce4A ω) (ce4S ω) -
        obsAugScore πS (areaProb (unifFin 16) ce4A) g true (ce4X ω) (ce4A ω) (ce4S ω);
        unifFin 16] = 8 := by
    have hval : (fun ω ↦ eifScoreS3 πS (areaProb (unifFin 16) ce4A) m₀ e₀ πA₀
        (areaATE (unifFin 16) ce4A ce4Y true) true
        (realizedOutcome ce4T ce4Y ω) (ce4X ω) (Z ω) (ce4T ω) (ce4A ω) (ce4S ω) -
        obsAugScore πS (areaProb (unifFin 16) ce4A) g true (ce4X ω) (ce4A ω) (ce4S ω)) =
        fun ω ↦ 2 * areaInd true (ce4A ω) * g (ce4X ω) := by
      ext ω
      simp only [hτ, eifScoreS3_def, varphiY_def, varphiT_def, varphiA_def, drWeight₁_def,
        drWeight₂_def, obsAugScore_def, ce4_areaProb, realizedOutcome_apply, ce4Y, Z, πS, πA₀,
        e₀, m₀, g]
      cases ce4X ω <;> cases ce4T ω <;> cases ce4A ω <;> cases ce4S ω <;>
        simp <;> norm_num
    rw [hval, variance_unifFin_of_zero_mean _
      (fun ω ↦ if ce4A ω then (if ce4X ω then (4 : ℤ) else -4) else 0)
      (fun ω ↦ by cases ce4A ω <;> cases ce4X ω <;> simp [g] <;> norm_num)
      (by decide) 16 ce4A 8
      (fun ω ↦ by cases ce4A ω <;> cases ce4X ω <;> simp [g] <;> norm_num)
      (by decide)]
    norm_num
  have hvar_orig :
      Var[fun ω ↦ eifScoreS3 πS (areaProb (unifFin 16) ce4A) m₀ e₀ πA₀
        (areaATE (unifFin 16) ce4A ce4Y true) true
        (realizedOutcome ce4T ce4Y ω) (ce4X ω) (Z ω) (ce4T ω) (ce4A ω) (ce4S ω);
        unifFin 16] = 16 := by
    have hval : (fun ω ↦ eifScoreS3 πS (areaProb (unifFin 16) ce4A) m₀ e₀ πA₀
        (areaATE (unifFin 16) ce4A ce4Y true) true
        (realizedOutcome ce4T ce4Y ω) (ce4X ω) (Z ω) (ce4T ω) (ce4A ω) (ce4S ω)) =
        fun ω ↦ 4 * boolInd (ce4S ω) * areaInd true (ce4A ω) * g (ce4X ω) := by
      ext ω
      simp only [hτ, eifScoreS3_def, varphiY_def, varphiT_def, varphiA_def, drWeight₁_def,
        drWeight₂_def, ce4_areaProb, realizedOutcome_apply, ce4Y, Z, πS, πA₀, e₀, m₀, g]
      cases ce4X ω <;> cases ce4T ω <;> cases ce4A ω <;> cases ce4S ω <;>
        simp <;> norm_num
    rw [hval, variance_unifFin_of_zero_mean _
      (fun ω ↦ if ce4S ω && ce4A ω then (if ce4X ω then (8 : ℤ) else -8) else 0)
      (fun ω ↦ by cases ce4S ω <;> cases ce4A ω <;> cases ce4X ω <;> simp [g] <;> norm_num)
      (by decide) 64 (fun ω ↦ ce4S ω && ce4A ω) 4
      (fun ω ↦ by cases ce4S ω <;> cases ce4A ω <;> cases ce4X ω <;> simp [g] <;> norm_num)
      (by decide)]
    norm_num
  refine ⟨unifFin 16, inferInstance, ce4X, Z, ce4A, ce4T, ce4S, ce4Y, πS, πA₀, e₀, m₀, g,
    Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete,
    memLp_two_of_finite _, memLp_two_of_finite _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hτ,
    by rw [hvar_aug, hvar_orig]; norm_num⟩
  · refine isSamplingProb_unifFin ce4X ce4A ce4S πS fun x a ↦ ?_
    cases x <;> cases a <;>
      (refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num [πS]) ?_; decide)
  · refine isSampleAreaProb_unifFin ce4X Z ce4A ce4S ce4_S_ne_zero πA₀ fun j x z ↦ ?_
    cases z <;> cases x <;> cases j <;>
      (refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num [πA₀]) ?_; decide)
  · refine isSamplePropensity_unifFin ce4X Z ce4T ce4S ce4_S_ne_zero e₀ fun x z ↦ ?_
    cases z <;> cases x <;>
      (refine nat_ratio_cast _ 1 2 (by norm_num) (by norm_num [e₀]) ?_; decide)
  · refine isOutcomeRegression_unifFin ce4X Z ce4T ce4S ce4Y ce4_ST_ne_zero m₀ fun t x z ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs with h
    · obtain ⟨⟨_, ht⟩, hxz⟩ := h
      simp [realizedOutcome_apply, ce4Y, m₀, ht, (Prod.mk.inj hxz).1]
    · ring
  · let pN : Bool × Bool → Bool × Bool → ℕ := fun q b ↦ if b.1 == q.1 then 1 else 0
    let pD : Bool × Bool → Bool × Bool → ℕ := fun q b ↦ if b.1 == q.1 then 2 else 1
    refine isSamplingIgnorable_unifFin ce4X Z ce4A ce4T ce4S ce4Y
      (fun ω ↦ (ce4X ω, ce4T ω))
      (fun b : Bool × Bool ↦ ((0 : ℝ), (if b.1 then (4 : ℝ) else 0), b.2, true))
      (fun q b ↦ (pN q b : ℝ) / (pD q b : ℝ)) (fun _ ↦ by simp [ce4Y, Z])
      (fun s ⟨x, a⟩ ⟨x', t⟩ ↦ ?_) (fun ⟨x, a⟩ ⟨x', t⟩ ↦ ?_)
    · cases s <;> cases x <;> cases a <;> cases x' <;> cases t <;>
        exact nat_ratio_cast_of_num_den _ _ (by decide) (by decide)
    · cases x <;> cases a <;> cases x' <;> cases t <;>
        exact nat_ratio_cast_of_num_den _ _ (by decide) (by decide)
  · let qN : Bool × Bool → Bool → ℕ := fun q x' ↦ if x' == q.1 then 1 else 0
    refine isSampleUnconfounded_unifFin ce4X Z ce4T ce4S ce4Y ce4_S_ne_zero ce4X
      (fun x : Bool ↦ ((0 : ℝ), (if x then (4 : ℝ) else 0)))
      (fun q x' ↦ (qN q x' : ℝ) / ((1 : ℕ) : ℝ)) (fun _ ↦ by simp [ce4Y])
      (fun t ⟨x, z⟩ x' ↦ ?_) (fun ⟨x, z⟩ x' ↦ ?_)
    · cases z <;> cases t <;> cases x <;> cases x' <;>
        exact nat_ratio_cast_of_num_den _ _ (by decide) (by decide)
    · cases z <;> cases x <;> cases x' <;>
        exact nat_ratio_cast_of_num_den _ _ (by decide) (by decide)
  · exact hasAreaCausalOverlap_iff.mpr ⟨1 / 4, by norm_num,
      fun _ _ ↦ ⟨by norm_num [πS], by norm_num [πS]⟩,
      fun _ _ _ ↦ ⟨by norm_num [πA₀], by norm_num [πA₀]⟩,
      fun _ _ ↦ ⟨by norm_num [e₀], by norm_num [e₀]⟩⟩
  · let rN : Bool × Bool → Bool × Bool → ℕ := fun q b ↦ if b.1 == q.1 then 1 else 0
    let rD : Bool × Bool → Bool × Bool → ℕ := fun q b ↦ if b.1 == q.1 then 2 else 1
    refine isAreaIgnorable_unifFin ce4X Z ce4A ce4T ce4S ce4Y ce4_S_ne_zero
      (fun ω ↦ (ce4X ω, ce4T ω))
      (fun b : Bool × Bool ↦ ((0 : ℝ), (if b.1 then (4 : ℝ) else 0), b.2))
      (fun q b ↦ (rN q b : ℝ) / (rD q b : ℝ)) (fun _ ↦ by simp [ce4Y])
      (fun a ⟨x, z⟩ ⟨x', t⟩ ↦ ?_) (fun ⟨x, z⟩ ⟨x', t⟩ ↦ ?_)
    · cases z <;> cases a <;> cases x <;> cases x' <;> cases t <;>
        exact nat_ratio_cast_of_num_den _ _ (by decide) (by decide)
    · cases z <;> cases x <;> cases x' <;> cases t <;>
        exact nat_ratio_cast_of_num_den _ _ (by decide) (by decide)

end Counterexample4

end

end Papers.arxiv_2605_03285

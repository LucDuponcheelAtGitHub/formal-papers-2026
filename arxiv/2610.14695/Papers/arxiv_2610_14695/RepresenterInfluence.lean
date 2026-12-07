module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2610_14695.NeumannRemainder
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2610_14695.DriftingInvertibility
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Topology.Instances.Matrix

/-!
# Influence Function, Z-Estimator Linearization, and Relevance Standard Deviation Orders

This module formalizes Section 5.3 (Theorem 5.2, eq. (18), Theorem 5.1 sd
part, eq. (19)) and Appendix C.7 and C.9 of
Michael Bücker's "The price of a weak shadow variable: inference under nonignorable missingness as
relevance vanishes" (`arXiv:2610.14695v3`):

- **Representer influence functions (eq. (18), Appendix C.7)**: `representerIFVec`,
  `representerIF`, `ridgeRepresenterIF`, finite second moments under `FourthMomentsFinite`, exact
  mean zero of `representerIF`, and exact `O(λ²)` expectation formula for `ridgeRepresenterIF`.
- **Empirical estimating equation & Step 1+3 (Appendix C.7)**: `empEstimatingFn`,
  `empRidgeRepresenterWeight`, asymptotic equivalence with the sample mean of `representerIF`, and
  multivariate Gaussian weak convergence of `n^{1/2} Ĝ_{λ_n}(β₀)` via `NeumannRemainder` and CLT.

All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped Topology ProbabilityTheory ENNReal

/-! ### 0. Shared `MemLp` and Integrability Helpers -/

private lemma memLp_comp_pi {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {f : Ω → ι → ℝ} {p : ℝ≥0∞} (hf : MemLp f p P) (i : ι) : MemLp (fun ω ↦ f ω i) p P :=
  hf.mono ((measurable_pi_apply i).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    (ae_of_all P fun ω ↦ norm_le_pi_norm (f ω) i)

private lemma memLp_two_mul_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) : MemLp (fun ω ↦ f ω * g ω) 2 P :=
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  hf.mul hg

private lemma memLp_two_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f 4 P) : MemLp f 2 P :=
  hf.mono_exponent (by norm_num)

private lemma memLp_mul_bin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    {B f : Ω → ℝ} (hB_aem : AEMeasurable B P) (hB_bin : ∀ᵐ ω ∂P, B ω = 0 ∨ B ω = 1)
    (hf : MemLp f p P) : MemLp (fun ω ↦ B ω * f ω) p P :=
  hf.mono (hB_aem.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (hB_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h])

private lemma memLp_four_linear_comb {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {b : Ω → ι → ℝ} (hb : MemLp b 4 P) (c : ι → ℝ) :
    MemLp (fun ω ↦ ∑ i : ι, c i * b ω i) 4 P :=
  (memLp_finsetSum Finset.univ fun i _ ↦ (memLp_comp_pi hb i).const_mul (c i)).ae_eq
    (Eventually.of_forall fun ω ↦ by simp)

private lemma integrable_mul_bin_four_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {R f g : Ω → ℝ} (hR_aem : AEMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    Integrable (fun ω ↦ R ω * f ω * g ω) P := by
  have h1 := memLp_mul_bin hR_aem hR_bin (memLp_two_mul_four hf hg)
  refine (h1.integrable one_le_two).congr (Eventually.of_forall fun ω ↦ by ring)

/-! ### 1. Representer Influence Functions (eq. (18), Appendix C.7) -/

section InfluenceFunction

/-- Pointwise influence-function vector evaluated at arbitrary representer matrix `Θ` and
weight vector `q`: `IF(ω) j = R ω * ψ₀ ω j + (1 - R ω) * (Θᵀ *ᵥ b ω) j +
R ω * (ψ₀ ω j - (Θᵀ *ᵥ b ω) j) * (a ω ⬝ᵥ q)`. -/
noncomputable def representerIFVec {Ω ι κ : Type*} [Fintype ι] (R : Ω → ℝ)
    (a b : Ω → ι → ℝ) (ψ₀ : Ω → κ → ℝ) (Θ : Matrix ι κ ℝ) (q : ι → ℝ)
    (ω : Ω) (j : κ) : ℝ :=
  let δ := (Θᵀ *ᵥ b ω) j
  R ω * ψ₀ ω j + (1 - R ω) * δ + R ω * (ψ₀ ω j - δ) * (a ω ⬝ᵥ q)

theorem representerIFVec_def {Ω ι κ : Type*} [Fintype ι] (R : Ω → ℝ) (a b : Ω → ι → ℝ)
    (ψ₀ : Ω → κ → ℝ) (Θ : Matrix ι κ ℝ) (q : ι → ℝ) :
    representerIFVec R a b ψ₀ Θ q = fun ω j ↦
      R ω * ψ₀ ω j + (1 - R ω) * (Θᵀ *ᵥ b ω) j +
        R ω * (ψ₀ ω j - (Θᵀ *ᵥ b ω) j) * (a ω ⬝ᵥ q) := by rfl

@[simp, grind =]
theorem representerIFVec_apply {Ω ι κ : Type*} [Fintype ι] (R : Ω → ℝ) (a b : Ω → ι → ℝ)
    (ψ₀ : Ω → κ → ℝ) (Θ : Matrix ι κ ℝ) (q : ι → ℝ) (ω : Ω) (j : κ) :
    representerIFVec R a b ψ₀ Θ q ω j =
      R ω * ψ₀ ω j + (1 - R ω) * (Θᵀ *ᵥ b ω) j +
        R ω * (ψ₀ ω j - (Θᵀ *ᵥ b ω) j) * (a ω ⬝ᵥ q) := by rfl

/-- Regularized representer influence function `IF_λ` using `Θ_λ = ridgeRepresenterCoeff` and
`q_λ = ridgeRepresenterWeight` (Appendix C.7). -/
noncomputable def ridgeRepresenterIF {Ω ι κ B : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] (P : Measure Ω) (R : Ω → ℝ) (a b : Ω → ι → ℝ) (ψ : Ω → B → κ → ℝ)
    (lam : ℝ) (β₀ : B) (ω : Ω) : κ → ℝ :=
  representerIFVec R a b (fun ω' ↦ ψ ω' β₀)
    (ridgeRepresenterCoeff P R a b ψ lam β₀) (ridgeRepresenterWeight P R a b lam) ω

theorem ridgeRepresenterIF_def {Ω ι κ B : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] (P : Measure Ω) (R : Ω → ℝ) (a b : Ω → ι → ℝ) (ψ : Ω → B → κ → ℝ)
    (lam : ℝ) (β₀ : B) :
    ridgeRepresenterIF P R a b ψ lam β₀ =
      representerIFVec R a b (fun ω' ↦ ψ ω' β₀)
        (ridgeRepresenterCoeff P R a b ψ lam β₀) (ridgeRepresenterWeight P R a b lam) := by rfl

@[simp, grind =]
theorem ridgeRepresenterIF_apply {Ω ι κ B : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] (P : Measure Ω) (R : Ω → ℝ) (a b : Ω → ι → ℝ) (ψ : Ω → B → κ → ℝ)
    (lam : ℝ) (β₀ : B) (ω : Ω) (j : κ) :
    ridgeRepresenterIF P R a b ψ lam β₀ ω j =
      representerIFVec R a b (fun ω' ↦ ψ ω' β₀)
        (ridgeRepresenterCoeff P R a b ψ lam β₀) (ridgeRepresenterWeight P R a b lam) ω j := by
  rfl

/-- Population representer influence function `IF` (eq. (18)) at `λ = 0`. -/
noncomputable def representerIF {Ω ι κ B : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] (P : Measure Ω) (R : Ω → ℝ) (a b : Ω → ι → ℝ) (ψ : Ω → B → κ → ℝ)
    (β₀ : B) (ω : Ω) : κ → ℝ :=
  representerIFVec R a b (fun ω' ↦ ψ ω' β₀)
    (representerCoeff P R a b ψ β₀) (representerWeight P R a b) ω

theorem representerIF_def {Ω ι κ B : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (R : Ω → ℝ) (a b : Ω → ι → ℝ) (ψ : Ω → B → κ → ℝ) (β₀ : B) :
    representerIF P R a b ψ β₀ =
      representerIFVec R a b (fun ω' ↦ ψ ω' β₀)
        (representerCoeff P R a b ψ β₀) (representerWeight P R a b) := by rfl

@[simp, grind =]
theorem representerIF_apply {Ω ι κ B : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] (P : Measure Ω) (R : Ω → ℝ) (a b : Ω → ι → ℝ) (ψ : Ω → B → κ → ℝ)
    (β₀ : B) (ω : Ω) (j : κ) :
    representerIF P R a b ψ β₀ ω j =
      representerIFVec R a b (fun ω' ↦ ψ ω' β₀)
        (representerCoeff P R a b ψ β₀) (representerWeight P R a b) ω j := by rfl

@[simp]
theorem ridgeRepresenterIF_zero {Ω ι κ B : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] (P : Measure Ω) (R : Ω → ℝ) (a b : Ω → ι → ℝ) (ψ : Ω → B → κ → ℝ)
    (β₀ : B) :
    ridgeRepresenterIF P R a b ψ 0 β₀ = representerIF P R a b ψ β₀ := by
  simp [ridgeRepresenterIF_def, representerIF_def]

/-- Finite second moments (`MemLp ... 2 P`) for `WithLp.toLp 2 (representerIFVec ...)`
under fourth-moment bounds on `a`, `b`, and `ψ₀`. -/
theorem memLp_two_representerIFVec {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] {P : Measure Ω} [IsFiniteMeasure P] {R : Ω → ℝ} {a b : Ω → ι → ℝ}
    {ψ₀ : Ω → κ → ℝ} (Θ : Matrix ι κ ℝ) (q : ι → ℝ) (hR_aem : AEMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) (ha : MemLp a 4 P) (hb : MemLp b 4 P)
    (hψ₀ : MemLp ψ₀ 4 P) :
    MemLp (fun ω ↦ WithLp.toLp 2 (representerIFVec R a b ψ₀ Θ q ω)) 2 P := by
  refine MemLp.of_eval_piLp fun j ↦ ?_
  have h1R_aem : AEMeasurable (fun ω ↦ 1 - R ω) P := aemeasurable_const.sub hR_aem
  have h1R_bin : ∀ᵐ ω ∂P, 1 - R ω = 0 ∨ 1 - R ω = 1 :=
    hR_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
  have hδ4 : MemLp (fun ω ↦ (Θᵀ *ᵥ b ω) j) 4 P := by
    simpa [Matrix.mulVec, dotProduct] using memLp_four_linear_comb hb (fun i ↦ Θ i j)
  have hψ4 : MemLp (fun ω ↦ ψ₀ ω j) 4 P := memLp_comp_pi hψ₀ j
  have haq4 : MemLp (fun ω ↦ a ω ⬝ᵥ q) 4 P := by
    simpa [dotProduct, mul_comm] using memLp_four_linear_comb ha q
  have h1 : MemLp (fun ω ↦ R ω * ψ₀ ω j) 2 P :=
    memLp_mul_bin hR_aem hR_bin (memLp_two_of_memLp_four hψ4)
  have h2 : MemLp (fun ω ↦ (1 - R ω) * (Θᵀ *ᵥ b ω) j) 2 P :=
    memLp_mul_bin h1R_aem h1R_bin (memLp_two_of_memLp_four hδ4)
  have h3 : MemLp (fun ω ↦ R ω * ((ψ₀ ω j - (Θᵀ *ᵥ b ω) j) * (a ω ⬝ᵥ q))) 2 P :=
    memLp_mul_bin hR_aem hR_bin (memLp_two_mul_four (hψ4.sub hδ4) haq4)
  refine ((h1.add h2).add h3).ae_eq (Eventually.of_forall fun ω ↦ ?_)
  simp [representerIFVec_apply, mul_assoc]

/-- Finite second moments (`MemLp ... 2 P`) for `WithLp.toLp 2 (representerIF ...)` under
`FourthMomentsFinite`. -/
theorem memLp_two_representerIF {Ω ι κ B : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [Fintype κ] {P : Measure Ω} [IsFiniteMeasure P] {R : Ω → ℝ}
    {a b : Ω → ι → ℝ} {ψ : Ω → B → κ → ℝ} (β₀ : B) {δ₀ : Ω → κ → ℝ}
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hmom : FourthMomentsFinite P a b (fun ω ↦ ψ ω β₀) δ₀) :
    MemLp (fun ω ↦ WithLp.toLp 2 (representerIF P R a b ψ β₀ ω)) 2 P :=
  memLp_two_representerIFVec _ _ hR_aem hR_bin hmom.1 hmom.2.1 hmom.2.2.1

/-- Finite second moments (`MemLp ... 2 P`) for `WithLp.toLp 2 (ridgeRepresenterIF ...)`
under `FourthMomentsFinite`. -/
theorem memLp_two_ridgeRepresenterIF {Ω ι κ B : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [Fintype κ] {P : Measure Ω} [IsFiniteMeasure P] {R : Ω → ℝ}
    {a b : Ω → ι → ℝ} {ψ : Ω → B → κ → ℝ} (lam : ℝ) (β₀ : B) {δ₀ : Ω → κ → ℝ}
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hmom : FourthMomentsFinite P a b (fun ω ↦ ψ ω β₀) δ₀) :
    MemLp (fun ω ↦ WithLp.toLp 2 (ridgeRepresenterIF P R a b ψ lam β₀ ω)) 2 P :=
  memLp_two_representerIFVec _ _ hR_aem hR_bin hmom.1 hmom.2.1 hmom.2.2.1

/-- Under `ShadowExclusion`, `0 < π₀` a.s., `RepresenterInSieve`, `NonSingularDesign`,
`FourthMomentsFinite`, `(Y, X)`-measurability of `a, ψ(β₀)`, `(Y, X, Z)`-measurability of `b`,
and `E[ψ(β₀)] = 0`, the population estimating equation vanishes (`G₀(β₀) = 0`) and `δ₀` solves
the representer expectation identity. -/
theorem popEstimatingFn_zero_eq_zero {Ω 𝓨 𝓧 𝓩 ι κ B : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝓨] [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → 𝓨} {X : Ω → 𝓧} {Z : Ω → 𝓩} {R : Ω → ℝ} {a b : Ω → ι → ℝ} {ψ : Ω → B → κ → ℝ}
    {β₀ : B} {δ₀ : Ω → κ → ℝ} (hYX : Measurable (fun ω ↦ (Y ω, X ω))) (hZ : Measurable Z)
    (hR : Measurable R) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hExcl : ShadowExclusion P Y X Z R hYX)
    (hπ_pos : ∀ᵐ ω ∂P,
      0 < P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] ω)
    (ha_meas : ∀ i,
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance]
        (fun ω ↦ a ω i))
    (hb_meas : ∀ i,
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance ⊔
        MeasurableSpace.comap Z inferInstance] (fun ω ↦ b ω i))
    (hψ_meas : ∀ j,
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance]
        (fun ω ↦ ψ ω β₀ j))
    (hrep : RepresenterInSieve P R Y X b (fun ω ↦ ψ ω β₀))
    (hM : NonSingularDesign (designMatrix P R a b))
    (hmom : FourthMomentsFinite P a b (fun ω ↦ ψ ω β₀) δ₀)
    (hψ_zero : ∫ ω, ψ ω β₀ ∂P = 0) :
    popEstimatingFn P R a b ψ 0 β₀ = 0 := by
  obtain ⟨C, hC_int, hC_rep⟩ := hrep
  have h1R_bin : ∀ᵐ ω ∂P, 1 - R ω = 0 ∨ 1 - R ω = 1 :=
    hR_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
  have hab_int (i k : ι) : Integrable (fun ω ↦ R ω * a ω i * b ω k) P :=
    integrable_mul_bin_four_four hR.aemeasurable hR_bin (memLp_comp_pi hmom.1 i)
      (memLp_comp_pi hmom.2.1 k)
  have hCb4 (j : κ) : MemLp (fun ω ↦ (Cᵀ *ᵥ b ω) j) 4 P := by
    simpa [Matrix.mulVec, dotProduct] using memLp_four_linear_comb hmom.2.1 (fun i ↦ C i j)
  have hRaC_int (i : ι) (j : κ) : Integrable (fun ω ↦ R ω * a ω i * (Cᵀ *ᵥ b ω) j) P :=
    integrable_mul_bin_four_four hR.aemeasurable hR_bin (memLp_comp_pi hmom.1 i) (hCb4 j)
  have hC_eq : C = representerCoeff P R a b ψ β₀ :=
    representerCoeff_eq_of_repEq hR hYX hR_bin ha_meas hab_int hC_int hRaC_int hC_rep hM
  have hψ_int : Integrable (fun ω ↦ ψ ω β₀) P := hmom.2.2.1.integrable (by norm_num)
  ext j
  have hψj_int : Integrable (fun ω ↦ ψ ω β₀ j) P :=
    (memLp_two_of_memLp_four (memLp_comp_pi hmom.2.2.1 j)).integrable one_le_two
  have hRψj_int : Integrable (fun ω ↦ R ω * ψ ω β₀ j) P :=
    (memLp_mul_bin hR.aemeasurable hR_bin
      (memLp_two_of_memLp_four (memLp_comp_pi hmom.2.2.1 j))).integrable one_le_two
  have h1Rb_int (i : ι) : Integrable (fun ω ↦ (1 - R ω) * b ω i) P :=
    (memLp_mul_bin (measurable_const.sub hR).aemeasurable h1R_bin
      (memLp_two_of_memLp_four (memLp_comp_pi hmom.2.1 i))).integrable one_le_two
  have hδ_meas : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance ⊔
      MeasurableSpace.comap Z inferInstance] (fun ω ↦ representerFn P R a b ψ β₀ ω j) := by
    simp only [representerFn_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hb_meas i).const_mul _
  have hδ_int : Integrable (fun ω ↦ representerFn P R a b ψ β₀ ω j) P := by
    simpa [representerFn_apply, hC_eq] using hC_int j
  have hrep_j : ∀ᵐ ω ∂P, R ω = 1 →
      P[(fun ω' ↦ representerFn P R a b ψ β₀ ω' j) |
        MeasurableSpace.comap (fun ω' ↦ (R ω', Y ω', X ω')) inferInstance] ω = ψ ω β₀ j := by
    simpa [representerFn_apply, hC_eq] using hC_rep j
  have hid := (integral_representer_eq_of_shadowExclusion hYX hZ hR hR_bin hExcl hπ_pos
    (hψ_meas j) hδ_meas hψj_int hδ_int hrep_j).2
  have hψj_zero : ∫ ω, ψ ω β₀ j ∂P = 0 := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm hψ_int
    simp only [ContinuousLinearMap.proj_apply] at hp
    rw [hψ_zero, Pi.zero_apply] at hp
    exact hp
  rw [popEstimatingFn_zero_eq_integral_representer P R a b ψ β₀ j hRψj_int h1Rb_int, hid,
    hψj_zero, Pi.zero_apply]

/-- Exact expectation formula for `ridgeRepresenterIF`: for any `lam` with `IsUnit (M + lam • 1)`
and finite fourth moments, `∫ ω, ridgeRepresenterIF ... ω ∂P = G_λ(β₀) + lam • (Θ_λᵀ *ᵥ q_λ)`. -/
theorem integral_ridgeRepresenterIF_eq {Ω ι κ B : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsFiniteMeasure P]
    {R : Ω → ℝ} {a b : Ω → ι → ℝ} {ψ : Ω → B → κ → ℝ} (lam : ℝ) (β₀ : B) {δ₀ : Ω → κ → ℝ}
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hmom : FourthMomentsFinite P a b (fun ω ↦ ψ ω β₀) δ₀)
    (hMlam : IsUnit (designMatrix P R a b + lam • (1 : Matrix ι ι ℝ))) :
    ∫ ω, ridgeRepresenterIF P R a b ψ lam β₀ ω ∂P =
      popEstimatingFn P R a b ψ lam β₀ +
        lam • ((ridgeRepresenterCoeff P R a b ψ lam β₀)ᵀ *ᵥ
          ridgeRepresenterWeight P R a b lam) := by
  let Θlam := ridgeRepresenterCoeff P R a b ψ lam β₀
  let qlam := ridgeRepresenterWeight P R a b lam
  have hIF_int : Integrable (fun ω ↦ ridgeRepresenterIF P R a b ψ lam β₀ ω) P :=
    ((WithLp.linearEquiv 2 ℝ (κ → ℝ)).toContinuousLinearMap.comp_memLp'
      (memLp_two_ridgeRepresenterIF lam β₀ hR_aem hR_bin hmom)).integrable one_le_two
  have h1R_aem : AEMeasurable (fun ω ↦ 1 - R ω) P := aemeasurable_const.sub hR_aem
  have h1R_bin : ∀ᵐ ω ∂P, 1 - R ω = 0 ∨ 1 - R ω = 1 :=
    hR_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
  ext j
  have hproj := (ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm hIF_int
  simp only [ContinuousLinearMap.proj_apply] at hproj
  rw [← hproj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, popEstimatingFn_apply]
  have hψj4 := memLp_comp_pi hmom.2.2.1 j
  have hδj4 : MemLp (fun ω ↦ (Θlamᵀ *ᵥ b ω) j) 4 P := by
    simpa [Matrix.mulVec, dotProduct] using memLp_four_linear_comb hmom.2.1 (fun i ↦ Θlam i j)
  have haq4 : MemLp (fun ω ↦ a ω ⬝ᵥ qlam) 4 P := by
    simpa [dotProduct, mul_comm] using memLp_four_linear_comb hmom.1 qlam
  have h1 : Integrable (fun ω ↦ R ω * ψ ω β₀ j) P :=
    (memLp_mul_bin hR_aem hR_bin (memLp_two_of_memLp_four hψj4)).integrable one_le_two
  have h2 : Integrable (fun ω ↦ (1 - R ω) * (Θlamᵀ *ᵥ b ω) j) P :=
    (memLp_mul_bin h1R_aem h1R_bin (memLp_two_of_memLp_four hδj4)).integrable one_le_two
  have h12 : Integrable (fun ω ↦ R ω * ψ ω β₀ j + (1 - R ω) * (Θlamᵀ *ᵥ b ω) j) P := h1.add h2
  have h3 : Integrable (fun ω ↦ R ω * (ψ ω β₀ j - (Θlamᵀ *ᵥ b ω) j) * (a ω ⬝ᵥ qlam)) P :=
    integrable_mul_bin_four_four hR_aem hR_bin (hψj4.sub hδj4) haq4
  simp_rw [ridgeRepresenterIF_apply, representerIFVec_apply]
  rw [integral_add h12 h3, integral_add h1 h2]
  have h2_eq : ∫ ω, (1 - R ω) * (Θlamᵀ *ᵥ b ω) j ∂P = (Θlamᵀ *ᵥ missingSieveMean P R b) j := by
    have hbi (i : ι) : Integrable (fun ω ↦ Θlam i j * ((1 - R ω) * b ω i)) P :=
      ((memLp_mul_bin h1R_aem h1R_bin
        (memLp_two_of_memLp_four (memLp_comp_pi hmom.2.1 i))).integrable one_le_two).const_mul _
    have hpt (ω : Ω) : (1 - R ω) * (Θlamᵀ *ᵥ b ω) j =
        ∑ i : ι, Θlam i j * ((1 - R ω) * b ω i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hpt, integral_finsetSum Finset.univ fun i _ ↦ hbi i, integral_const_mul]
    simp [Matrix.mulVec, dotProduct, missingSieveMean_apply]
  have h3_eq : ∫ ω, R ω * (ψ ω β₀ j - (Θlamᵀ *ᵥ b ω) j) * (a ω ⬝ᵥ qlam) ∂P =
      lam * (Θlamᵀ *ᵥ qlam) j := by
    have hai (i : ι) : Integrable (fun ω ↦
        qlam i * (R ω * a ω i * ψ ω β₀ j - ∑ k : ι, Θlam k j * (R ω * a ω i * b ω k))) P := by
      have haψ := integrable_mul_bin_four_four hR_aem hR_bin (memLp_comp_pi hmom.1 i) hψj4
      have hab (k : ι) := integrable_mul_bin_four_four hR_aem hR_bin (memLp_comp_pi hmom.1 i)
        (memLp_comp_pi hmom.2.1 k)
      exact (haψ.sub (integrable_finsetSum Finset.univ fun k _ ↦ (hab k).const_mul _)).const_mul _
    have hpt (ω : Ω) : R ω * (ψ ω β₀ j - (Θlamᵀ *ᵥ b ω) j) * (a ω ⬝ᵥ qlam) =
        ∑ i : ι, qlam i * (R ω * a ω i * ψ ω β₀ j -
          ∑ k : ι, Θlam k j * (R ω * a ω i * b ω k)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hpt, integral_finsetSum Finset.univ fun i _ ↦ hai i, integral_const_mul]
    have hrow (i : ι) : ∫ ω, R ω * a ω i * ψ ω β₀ j -
          ∑ k : ι, Θlam k j * (R ω * a ω i * b ω k) ∂P = lam * Θlam i j := by
      have haψ := integrable_mul_bin_four_four hR_aem hR_bin (memLp_comp_pi hmom.1 i) hψj4
      have hab (k : ι) := integrable_mul_bin_four_four hR_aem hR_bin (memLp_comp_pi hmom.1 i)
        (memLp_comp_pi hmom.2.1 k)
      rw [integral_sub haψ (integrable_finsetSum Finset.univ fun k _ ↦ (hab k).const_mul _),
        integral_finsetSum Finset.univ fun k _ ↦ (hab k).const_mul _]
      simp_rw [integral_const_mul]
      have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv_cancel_left
        (designMatrix P R a b + lam • (1 : Matrix ι ι ℝ)) (rhsMatrix P R a ψ β₀)
        ((Matrix.isUnit_iff_isUnit_det _).mp hMlam)) i) j
      have hMΘ : ∑ k : ι, designMatrix P R a b i k * Θlam k j =
          rhsMatrix P R a ψ β₀ i j - lam * Θlam i j := by
        have hsum : ((designMatrix P R a b + lam • (1 : Matrix ι ι ℝ)) * Θlam) i j =
            ∑ k : ι, designMatrix P R a b i k * Θlam k j + lam * Θlam i j := by
          simp [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, add_mul,
            Finset.sum_add_distrib]
        change ((designMatrix P R a b + lam • (1 : Matrix ι ι ℝ)) * Θlam) i j =
          rhsMatrix P R a ψ β₀ i j at hmul
        linarith
      have hsub : rhsMatrix P R a ψ β₀ i j - ∑ k : ι, Θlam k j * designMatrix P R a b i k =
          lam * Θlam i j := by
        have hcomm : ∑ k : ι, Θlam k j * designMatrix P R a b i k =
            ∑ k : ι, designMatrix P R a b i k * Θlam k j :=
          Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        linarith
      simpa [rhsMatrix_apply, designMatrix_apply, mul_assoc] using hsub
    simp_rw [hrow]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h2_eq, h3_eq]

/-- **Zero-mean influence function** (eq. (18), Appendix C.7): under `ShadowExclusion`,
`0 < π₀` a.s., `RepresenterInSieve`, `NonSingularDesign`, `FourthMomentsFinite`, measurability
assumptions, and `E[ψ(β₀)] = 0`, `∫ ω, representerIF P R a b ψ β₀ ω ∂P = 0`. -/
theorem integral_representerIF_eq_zero {Ω 𝓨 𝓧 𝓩 ι κ B : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝓨] [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    [Fintype ι] [DecidableEq ι] [Fintype κ] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → 𝓨} {X : Ω → 𝓧} {Z : Ω → 𝓩} {R : Ω → ℝ} {a b : Ω → ι → ℝ} {ψ : Ω → B → κ → ℝ}
    {β₀ : B} {δ₀ : Ω → κ → ℝ} (hYX : Measurable (fun ω ↦ (Y ω, X ω))) (hZ : Measurable Z)
    (hR : Measurable R) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hExcl : ShadowExclusion P Y X Z R hYX)
    (hπ_pos : ∀ᵐ ω ∂P,
      0 < P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] ω)
    (ha_meas : ∀ i,
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance]
        (fun ω ↦ a ω i))
    (hb_meas : ∀ i,
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance ⊔
        MeasurableSpace.comap Z inferInstance] (fun ω ↦ b ω i))
    (hψ_meas : ∀ j,
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance]
        (fun ω ↦ ψ ω β₀ j))
    (hrep : RepresenterInSieve P R Y X b (fun ω ↦ ψ ω β₀))
    (hM : NonSingularDesign (designMatrix P R a b))
    (hmom : FourthMomentsFinite P a b (fun ω ↦ ψ ω β₀) δ₀)
    (hψ_zero : ∫ ω, ψ ω β₀ ∂P = 0) :
    ∫ ω, representerIF P R a b ψ β₀ ω ∂P = 0 := by
  classical
  have hG0 := popEstimatingFn_zero_eq_zero hYX hZ hR hR_bin hExcl hπ_pos ha_meas hb_meas hψ_meas
    hrep hM hmom hψ_zero
  have hM0 : IsUnit (designMatrix P R a b + (0 : ℝ) • (1 : Matrix ι ι ℝ)) := by
    simpa [nonSingularDesign_def] using hM
  have hint := integral_ridgeRepresenterIF_eq 0 β₀ hR.aemeasurable hR_bin hmom hM0
  simpa [hG0] using hint

end InfluenceFunction

/-! ### 2. Empirical Estimating Function and Step 1+3 Asymptotic Normality (Appendix C.7) -/

section EmpiricalEstimatingFn

/-- Empirical ridge representer weight `q̂_λ = (M̂_n + λ I)⁻¹ᵀ v̂_n`. -/
noncomputable def empRidgeRepresenterWeight {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ℕ → Ω → ℝ) (a b : ℕ → Ω → ι → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) : ι → ℝ :=
  (empDesignMatrix R a b n ω + lam • (1 : Matrix ι ι ℝ))⁻¹ᵀ *ᵥ empMissingSieveMean R b n ω

theorem empRidgeRepresenterWeight_def {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ℕ → Ω → ℝ) (a b : ℕ → Ω → ι → ℝ) (lam : ℝ) (n : ℕ) :
    empRidgeRepresenterWeight R a b lam n = fun ω ↦
      (empDesignMatrix R a b n ω + lam • (1 : Matrix ι ι ℝ))⁻¹ᵀ *ᵥ
        empMissingSieveMean R b n ω := by rfl

@[simp, grind =]
theorem empRidgeRepresenterWeight_apply {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ℕ → Ω → ℝ) (a b : ℕ → Ω → ι → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) (i : ι) :
    empRidgeRepresenterWeight R a b lam n ω i =
      ((empDesignMatrix R a b n ω + lam • (1 : Matrix ι ι ℝ))⁻¹ᵀ *ᵥ
        empMissingSieveMean R b n ω) i := by rfl

/-- Empirical representer estimating function `Ĝ_λ(β) = n⁻¹ ∑ R_i ψ_i(β) + Θ̂_λ(β)ᵀ v̂_n`. -/
noncomputable def empEstimatingFn {Ω ι κ B : Type*} [Fintype ι] [DecidableEq ι]
    (R : ℕ → Ω → ℝ) (a b : ℕ → Ω → ι → ℝ) (ψ : ℕ → Ω → B → κ → ℝ)
    (lam : ℝ) (β : B) (n : ℕ) (ω : Ω) (j : κ) : ℝ :=
  empMean n (fun i ω' ↦ R i ω' * ψ i ω' β j) ω +
    (((empDesignMatrix R a b n ω + lam • (1 : Matrix ι ι ℝ))⁻¹ *
      empRhsMatrix R a ψ β n ω)ᵀ *ᵥ empMissingSieveMean R b n ω) j

theorem empEstimatingFn_def {Ω ι κ B : Type*} [Fintype ι] [DecidableEq ι]
    (R : ℕ → Ω → ℝ) (a b : ℕ → Ω → ι → ℝ) (ψ : ℕ → Ω → B → κ → ℝ) (lam : ℝ) (β : B) (n : ℕ) :
    empEstimatingFn R a b ψ lam β n = fun ω j ↦
      empMean n (fun i ω' ↦ R i ω' * ψ i ω' β j) ω +
        (((empDesignMatrix R a b n ω + lam • (1 : Matrix ι ι ℝ))⁻¹ *
          empRhsMatrix R a ψ β n ω)ᵀ *ᵥ empMissingSieveMean R b n ω) j := by rfl

@[simp, grind =]
theorem empEstimatingFn_apply {Ω ι κ B : Type*} [Fintype ι] [DecidableEq ι]
    (R : ℕ → Ω → ℝ) (a b : ℕ → Ω → ι → ℝ) (ψ : ℕ → Ω → B → κ → ℝ)
    (lam : ℝ) (β : B) (n : ℕ) (ω : Ω) (j : κ) :
    empEstimatingFn R a b ψ lam β n ω j =
      empMean n (fun i ω' ↦ R i ω' * ψ i ω' β j) ω +
        (((empDesignMatrix R a b n ω + lam • (1 : Matrix ι ι ℝ))⁻¹ *
          empRhsMatrix R a ψ β n ω)ᵀ *ᵥ empMissingSieveMean R b n ω) j := by rfl

theorem empEstimatingFn_eq_empMean_sum {Ω ι κ B : Type*} [Fintype ι] [DecidableEq ι]
    (R : ℕ → Ω → ℝ) (a b : ℕ → Ω → ι → ℝ) (ψ : ℕ → Ω → B → κ → ℝ)
    (lam : ℝ) (β : B) (n : ℕ) (ω : Ω) (j : κ) :
    empEstimatingFn R a b ψ lam β n ω j =
      empMean n (fun i ω' ↦ R i ω' * ψ i ω' β j + (1 - R i ω') *
        ((((empDesignMatrix R a b n ω + lam • (1 : Matrix ι ι ℝ))⁻¹ *
          empRhsMatrix R a ψ β n ω)ᵀ *ᵥ b i ω') j)) ω := by
  simp only [empEstimatingFn_apply, transpose_mulVec_empMissingSieveMean, empMean_apply,
    smul_eq_mul, ← mul_add, ← Finset.sum_add_distrib]

theorem empEstimatingFn_second_term_eq_mulVec {Ω ι κ B : Type*} [Fintype ι] [DecidableEq ι]
    (R : ℕ → Ω → ℝ) (a b : ℕ → Ω → ι → ℝ) (ψ : ℕ → Ω → B → κ → ℝ)
    (lam : ℝ) (β : B) (n : ℕ) (ω : Ω) (j : κ) :
    (((empDesignMatrix R a b n ω + lam • (1 : Matrix ι ι ℝ))⁻¹ *
        empRhsMatrix R a ψ β n ω)ᵀ *ᵥ empMissingSieveMean R b n ω) j =
      ((empRhsMatrix R a ψ β n ω)ᵀ *ᵥ empRidgeRepresenterWeight R a b lam n ω) j := by
  rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]; rfl

private lemma empMean_representerIFVec_apply {Ω ι κ B : Type*} [Fintype ι]
    (R : ℕ → Ω → ℝ) (a b : ℕ → Ω → ι → ℝ) (ψ : ℕ → Ω → B → κ → ℝ) (β₀ : B)
    (Θ : Matrix ι κ ℝ) (q : ι → ℝ) (n : ℕ) (ω : Ω) (j : κ) :
    empMean n (fun i ω' ↦
        representerIFVec (R i) (a i) (b i) (fun ω'' ↦ ψ i ω'' β₀) Θ q ω') ω j =
      empMean n (fun i ω' ↦ R i ω' * ψ i ω' β₀ j) ω +
        (Θᵀ *ᵥ empMissingSieveMean R b n ω) j +
        ((empRhsMatrix R a ψ β₀ n ω - empDesignMatrix R a b n ω * Θ)ᵀ *ᵥ q) j := by
  have hIF_sum : empMean n (fun i ω' ↦
      representerIFVec (R i) (a i) (b i) (fun ω'' ↦ ψ i ω'' β₀) Θ q ω') ω j =
      empMean n (fun i ω' ↦ R i ω' * ψ i ω' β₀ j) ω +
      empMean n (fun i ω' ↦ (1 - R i ω') * (Θᵀ *ᵥ b i ω') j) ω +
      empMean n (fun i ω' ↦ R i ω' * (ψ i ω' β₀ j - (Θᵀ *ᵥ b i ω') j) * (a i ω' ⬝ᵥ q)) ω := by
    simp only [empMean_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      representerIFVec_apply]
    simp_rw [← mul_add, ← Finset.sum_add_distrib]
  rw [hIF_sum, ← transpose_mulVec_empMissingSieveMean]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply, Matrix.mul_apply,
    empRhsMatrix_apply, empDesignMatrix_apply, empMean_apply, smul_eq_mul]
  have hpt (i : ℕ) : R i ω * (ψ i ω β₀ j - ∑ k : ι, Θ k j * b i ω k) * (∑ r : ι, a i ω r * q r) =
      ∑ r : ι, q r * (R i ω * a i ω r * ψ i ω β₀ j -
        ∑ k : ι, (R i ω * a i ω r * b i ω k) * Θ k j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hpt, Finset.sum_comm (s := Finset.range n) (t := Finset.univ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sub_mul]
  congr 1
  · ring
  · rw [Finset.sum_mul, Finset.sum_comm]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma aemeasurable_empEstimatingFn {Ω ι κ B : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [Finite κ] {P : Measure Ω} (R : ℕ → Ω → ℝ) (a b : ℕ → Ω → ι → ℝ)
    (ψ : ℕ → Ω → B → κ → ℝ) (lam : ℝ) (β : B) (n : ℕ)
    (hR : ∀ i, AEMeasurable (R i) P) (ha : ∀ i, AEMeasurable (a i) P)
    (hb : ∀ i, AEMeasurable (b i) P) (hψ : ∀ i, AEMeasurable (fun ω ↦ ψ i ω β) P) :
    AEMeasurable (fun ω ↦ WithLp.toLp 2 (empEstimatingFn R a b ψ lam β n ω)) P := by
  cases nonempty_fintype κ
  have ha_c (i : ℕ) (r : ι) : AEMeasurable (fun ω ↦ a i ω r) P :=
    (measurable_pi_apply r).comp_aemeasurable (ha i)
  have hb_c (i : ℕ) (r : ι) : AEMeasurable (fun ω ↦ b i ω r) P :=
    (measurable_pi_apply r).comp_aemeasurable (hb i)
  have hψ_c (i : ℕ) (j : κ) : AEMeasurable (fun ω ↦ ψ i ω β j) P :=
    (measurable_pi_apply j).comp_aemeasurable (hψ i)
  have hM : AEMeasurable (fun ω ↦ (empDesignMatrix R a b n ω + lam • (1 : Matrix ι ι ℝ))⁻¹) P := by
    refine TauCeti.measurable_matrix_inv.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun r ↦ aemeasurable_pi_iff.mpr fun s ↦ ?_)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      empDesignMatrix_apply, empMean_apply]
    exact ((Finset.aemeasurable_fun_sum _ fun i _ ↦
      ((hR i).mul (ha_c i r)).mul (hb_c i s)).const_mul _).add_const _
  have hr : AEMeasurable (fun ω ↦ empRhsMatrix R a ψ β n ω) P :=
    aemeasurable_pi_iff.mpr fun r ↦ aemeasurable_pi_iff.mpr fun j ↦ by
      simp only [empRhsMatrix_apply, empMean_apply, smul_eq_mul]
      exact (Finset.aemeasurable_fun_sum _ fun i _ ↦
        ((hR i).mul (ha_c i r)).mul (hψ_c i j)).const_mul _
  have hv : AEMeasurable (fun ω ↦ empMissingSieveMean R b n ω) P :=
    aemeasurable_pi_iff.mpr fun s ↦ by
      simp only [empMissingSieveMean_apply, empMean_apply, smul_eq_mul]
      exact (Finset.aemeasurable_fun_sum _ fun i _ ↦
        (aemeasurable_const.sub (hR i)).mul (hb_c i s)).const_mul _
  have hM_ent (k r : ι) :
      AEMeasurable (fun ω ↦ (empDesignMatrix R a b n ω + lam • (1 : Matrix ι ι ℝ))⁻¹ k r) P :=
    (measurable_pi_apply r).comp_aemeasurable ((measurable_pi_apply k).comp_aemeasurable hM)
  have hr_ent (k : ι) (j : κ) : AEMeasurable (fun ω ↦ empRhsMatrix R a ψ β n ω k j) P :=
    (measurable_pi_apply j).comp_aemeasurable ((measurable_pi_apply k).comp_aemeasurable hr)
  refine (PiLp.continuous_toLp 2 (fun _ : κ ↦ ℝ)).measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun j ↦ ?_)
  have ht1 : AEMeasurable (fun ω ↦ empMean n (fun i ω' ↦ R i ω' * ψ i ω' β j) ω) P := by
    simp only [empMean_apply, smul_eq_mul]
    exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hR i).mul (hψ_c i j)).const_mul _
  have ht2 : AEMeasurable (fun ω ↦ (((empDesignMatrix R a b n ω + lam • (1 : Matrix ι ι ℝ))⁻¹ *
      empRhsMatrix R a ψ β n ω)ᵀ *ᵥ empMissingSieveMean R b n ω) j) P := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
    refine Finset.aemeasurable_fun_sum _ fun r _ ↦
      (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hM_ent r k).mul (hr_ent k j)).mul
        ((measurable_pi_apply r).comp_aemeasurable hv)
  exact ht1.add ht2

private lemma spectralNorm_empMatrix_sub_le_toLp {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {P : Measure Ω} (X : ℕ → Ω → (ι₁ × ι₂) → ℝ)
    (hX_int : Integrable (X 0) P) (n : ℕ) (ω : Ω) :
    Matrix.spectralNorm (Matrix.of (fun r s ↦ empMean n (fun i ω' ↦ X i ω' (r, s)) ω) -
        Matrix.of (fun r s ↦ ∫ ω', X 0 ω' (r, s) ∂P)) ≤
      ‖WithLp.toLp 2 (empMean n X ω - ∫ ω', X 0 ω' ∂P)‖ := by
  let D : Matrix ι₁ ι₂ ℝ :=
    Matrix.of (fun r s ↦ empMean n (fun i ω' ↦ X i ω' (r, s)) ω) -
      Matrix.of (fun r s ↦ ∫ ω', X 0 ω' (r, s) ∂P)
  refine (Matrix.spectralNorm_le_frobenius_norm D).trans_eq ?_
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, EuclideanSpace.norm_eq,
    Fintype.sum_prod_type]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hμ := ((ContinuousLinearMap.proj (R := ℝ) (r, s)).integral_comp_comm hX_int).symm
  rw [ContinuousLinearMap.proj_apply] at hμ
  have hDrs : D r s = (empMean n X ω - ∫ ω', X 0 ω' ∂P) (r, s) := by
    simp only [D, Matrix.sub_apply, Matrix.of_apply, Pi.sub_apply, hμ, empMean_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply]; rfl
  rw [Real.rpow_two, hDrs, WithLp.ofLp_toLp]

private lemma memLp_two_of_coord_memLp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {f : Ω → ι → ℝ} (hcomp : ∀ j : ι, MemLp (fun ω ↦ f ω j) 2 P) :
    MemLp f 2 P := by
  have hm := (aemeasurable_pi_iff.mpr fun j ↦ (hcomp j).aemeasurable).aestronglyMeasurable
  refine (memLp_finsetSum Finset.univ fun j _ ↦ (hcomp j).norm).of_le hm
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr
    fun j ↦ Finset.single_le_sum (fun q _ ↦ norm_nonneg (f ω q)) (Finset.mem_univ j)

private lemma memLp_two_bin_mul_four_prod {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁]
    [Fintype ι₂] {P : Measure Ω} {R : Ω → ℝ} {f : Ω → ι₁ → ℝ} {g : Ω → ι₂ → ℝ}
    (hR_ae : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω (p : ι₁ × ι₂) ↦ R ω * f ω p.1 * g ω p.2) 2 P := by
  refine memLp_two_of_coord_memLp fun p ↦
    (memLp_two_mul_four (memLp_comp_pi hf p.1) (memLp_comp_pi hg p.2)).of_le
      ((hR_ae.aestronglyMeasurable.mul (memLp_comp_pi hf p.1).aestronglyMeasurable).mul
        (memLp_comp_pi hg p.2).aestronglyMeasurable) ?_
  filter_upwards [hR_bin] with ω hω
  rcases hω with h0 | h1
  · rw [h0, zero_mul, zero_mul, norm_zero]; positivity
  · rw [h1, one_mul]

private lemma norm_toLp_mulVec_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A : Matrix ι₁ ι₂ ℝ) (x : ι₂ → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ Matrix.spectralNorm A * ‖WithLp.toLp 2 x‖ :=
  Matrix.norm_toEuclideanLin_le_spectralNorm A (WithLp.toLp 2 x)

private lemma norm_toLp_add7_le {κ : Type*} [Fintype κ] (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : κ → ℝ) :
    ‖WithLp.toLp 2 (x₁ + x₂ + x₃ + (-x₄) + (-x₅) + x₆ + x₇)‖ ≤
      ‖WithLp.toLp 2 x₁‖ + ‖WithLp.toLp 2 x₂‖ + ‖WithLp.toLp 2 x₃‖ +
      ‖WithLp.toLp 2 x₄‖ + ‖WithLp.toLp 2 x₅‖ + ‖WithLp.toLp 2 x₆‖ + ‖WithLp.toLp 2 x₇‖ := by
  simp only [WithLp.toLp_add, WithLp.toLp_neg]
  calc ‖WithLp.toLp 2 x₁ + WithLp.toLp 2 x₂ + WithLp.toLp 2 x₃ + (-WithLp.toLp 2 x₄) +
        (-WithLp.toLp 2 x₅) + WithLp.toLp 2 x₆ + WithLp.toLp 2 x₇‖
      ≤ ‖WithLp.toLp 2 x₁ + WithLp.toLp 2 x₂ + WithLp.toLp 2 x₃ + (-WithLp.toLp 2 x₄) +
          (-WithLp.toLp 2 x₅) + WithLp.toLp 2 x₆‖ + ‖WithLp.toLp 2 x₇‖ := norm_add_le _ _
    _ ≤ ‖WithLp.toLp 2 x₁ + WithLp.toLp 2 x₂ + WithLp.toLp 2 x₃ + (-WithLp.toLp 2 x₄) +
          (-WithLp.toLp 2 x₅)‖ + ‖WithLp.toLp 2 x₆‖ + ‖WithLp.toLp 2 x₇‖ := by
        linarith [norm_add_le (WithLp.toLp 2 x₁ + WithLp.toLp 2 x₂ + WithLp.toLp 2 x₃ +
          (-WithLp.toLp 2 x₄) + (-WithLp.toLp 2 x₅)) (WithLp.toLp 2 x₆)]
    _ ≤ ‖WithLp.toLp 2 x₁ + WithLp.toLp 2 x₂ + WithLp.toLp 2 x₃ + (-WithLp.toLp 2 x₄)‖ +
          ‖WithLp.toLp 2 x₅‖ + ‖WithLp.toLp 2 x₆‖ + ‖WithLp.toLp 2 x₇‖ := by
        linarith [norm_add_le (WithLp.toLp 2 x₁ + WithLp.toLp 2 x₂ + WithLp.toLp 2 x₃ +
          (-WithLp.toLp 2 x₄)) (-WithLp.toLp 2 x₅), norm_neg (WithLp.toLp 2 x₅)]
    _ ≤ ‖WithLp.toLp 2 x₁ + WithLp.toLp 2 x₂ + WithLp.toLp 2 x₃‖ +
          ‖WithLp.toLp 2 x₄‖ + ‖WithLp.toLp 2 x₅‖ + ‖WithLp.toLp 2 x₆‖ + ‖WithLp.toLp 2 x₇‖ := by
        linarith [norm_add_le (WithLp.toLp 2 x₁ + WithLp.toLp 2 x₂ + WithLp.toLp 2 x₃)
          (-WithLp.toLp 2 x₄), norm_neg (WithLp.toLp 2 x₄)]
    _ ≤ _ := by
        linarith [norm_add_le (WithLp.toLp 2 x₁ + WithLp.toLp 2 x₂) (WithLp.toLp 2 x₃),
          norm_add_le (WithLp.toLp 2 x₁) (WithLp.toLp 2 x₂)]

/-- **Step 1+3 asymptotic equivalence (Appendix C.7)**: under i.i.d. observations,
`FourthMomentsFinite`, `NonSingularDesign`, `0 ≤ λ_n`, and `√n * λ_n → 0`,
`√n • (Ĝ_{λ_n}(β₀) - n⁻¹ ∑ IF_i) → 0` in probability. -/
theorem tendstoInMeasure_sqrt_empEstimatingFn_sub_empMean_IF {Ω ι κ B : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {R : ℕ → Ω → ℝ} {a b : ℕ → Ω → ι → ℝ} {ψ : ℕ → Ω → B → κ → ℝ} (β₀ : B) {δ₀ : Ω → κ → ℝ}
    (h_indep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (R i ω, a i ω, b i ω, ψ i ω β₀))
        (fun ω ↦ (R j ω, a j ω, b j ω, ψ j ω β₀)) P)
    (h_ident : ∀ i, IdentDistrib (fun ω ↦ (R i ω, a i ω, b i ω, ψ i ω β₀))
      (fun ω ↦ (R 0 ω, a 0 ω, b 0 ω, ψ 0 ω β₀)) P P)
    (hR_bin : ∀ᵐ ω ∂P, R 0 ω = 0 ∨ R 0 ω = 1)
    (hmom : FourthMomentsFinite P (a 0) (b 0) (fun ω ↦ ψ 0 ω β₀) δ₀)
    (hM : NonSingularDesign (designMatrix P (R 0) (a 0) (b 0)))
    {lam : ℕ → ℝ} (hlam_nn : ∀ n, 0 ≤ lam n)
    (hlam_sqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ) * lam n) atTop (𝓝 0)) :
    let Θ := representerCoeff P (R 0) (a 0) (b 0) (ψ 0) β₀
    let q := representerWeight P (R 0) (a 0) (b 0)
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ √(n : ℝ) • WithLp.toLp 2 (empEstimatingFn R a b ψ (lam n) β₀ n ω -
        empMean n (fun i ω' ↦
          representerIFVec (R i) (a i) (b i) (fun ω'' ↦ ψ i ω'' β₀) Θ q ω') ω))
      atTop 0 := by
  classical
  dsimp only
  set M := designMatrix P (R 0) (a 0) (b 0)
  set r := rhsMatrix P (R 0) (a 0) (ψ 0) β₀
  set v := missingSieveMean P (R 0) (b 0)
  set Θ := representerCoeff P (R 0) (a 0) (b 0) (ψ 0) β₀
  set q := representerWeight P (R 0) (a 0) (b 0)
  set s := M.singularValue (Fintype.card ι - 1)
  have hs_nn : 0 ≤ s / 4 := div_nonneg (Matrix.singularValue_nonneg M _) (by norm_num)
  have h0b := neumann_remainder_bound (Δr := r) (hatr := r) (M := M) (ΔM := 0) (lam := 0)
    hM le_rfl (div_nonneg (Matrix.singularValue_nonneg M _) (by norm_num))
    (by simpa [Matrix.spectralNorm_zero] using hs_nn)
  have hs_pos : 0 < s := h0b.1
  have hMinv_le : Matrix.spectralNorm M⁻¹ ≤ 2 / s := by simpa using h0b.2.2.1
  have hlam_zero : Tendsto lam atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlam_sqrt
      (Eventually.of_forall hlam_nn) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have h1 : (1 : ℝ) ≤ √(n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    exact le_mul_of_one_le_left (hlam_nn n) h1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hlam_zero.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < s / 2)))
  let lam' : ℕ → ℝ := fun n ↦ if n < N₀ then 0 else lam n
  have hlam'_nn : ∀ n, 0 ≤ lam' n := fun n ↦ by
    dsimp [lam']; split_ifs <;> [exact le_rfl; exact hlam_nn n]
  have hlam'_le : ∀ n, lam' n ≤ s / 2 := fun n ↦ by
    dsimp [lam']; split_ifs with hlt
    · exact (by positivity : (0 : ℝ) ≤ s / 2)
    · exact hN₀ n (not_lt.mp hlt)
  obtain ⟨_, _, hRem_v, hΘΔv⟩ := neumann_remainder_Op_inv_n β₀ h_indep h_ident hR_bin hmom
    hM hlam'_nn hlam'_le
  have hR_ae : AEMeasurable (R 0) P := measurable_fst.comp_aemeasurable (h_ident 0).aemeasurable_snd
  let φM : ℝ × (ι → ℝ) × (ι → ℝ) × (κ → ℝ) → (ι × ι) → ℝ := fun t p ↦ t.1 * t.2.1 p.1 * t.2.2.1 p.2
  let φr : ℝ × (ι → ℝ) × (ι → ℝ) × (κ → ℝ) → (ι × κ) → ℝ := fun t p ↦ t.1 * t.2.1 p.1 * t.2.2.2 p.2
  let φv : ℝ × (ι → ℝ) × (ι → ℝ) × (κ → ℝ) → ι → ℝ := fun t j ↦ (1 - t.1) * t.2.2.1 j
  have hφM : Measurable φM := Measurable.of_eval fun _ ↦ by dsimp only [φM]; fun_prop
  have hφr : Measurable φr := Measurable.of_eval fun _ ↦ by dsimp only [φr]; fun_prop
  have hφv : Measurable φv := Measurable.of_eval fun _ ↦ by dsimp only [φv]; fun_prop
  let XM : ℕ → Ω → (ι × ι) → ℝ := fun i ω ↦ φM (R i ω, a i ω, b i ω, ψ i ω β₀)
  let Xr : ℕ → Ω → (ι × κ) → ℝ := fun i ω ↦ φr (R i ω, a i ω, b i ω, ψ i ω β₀)
  let Xv : ℕ → Ω → ι → ℝ := fun i ω ↦ φv (R i ω, a i ω, b i ω, ψ i ω β₀)
  have hXM_mem : MemLp (XM 0) 2 P := memLp_two_bin_mul_four_prod hR_ae hR_bin hmom.1 hmom.2.1
  have hXr_mem : MemLp (Xr 0) 2 P := memLp_two_bin_mul_four_prod hR_ae hR_bin hmom.1 hmom.2.2.1
  have hXv_mem : MemLp (Xv 0) 2 P := memLp_two_of_coord_memLp fun j ↦ by
    have hb2 := memLp_two_of_memLp_four (memLp_comp_pi hmom.2.1 j)
    refine hb2.of_le (((measurable_const.sub measurable_id).comp_aemeasurable
      hR_ae).aestronglyMeasurable.mul hb2.aestronglyMeasurable) ?_
    filter_upwards [hR_bin] with ω hω
    rcases hω with h0 | h1
    · rw [show Xv 0 ω j = b 0 ω j by dsimp [Xv, φv]; rw [h0]; ring]
    · rw [show Xv 0 ω j = 0 by dsimp [Xv, φv]; rw [h1]; ring, norm_zero]; exact norm_nonneg _
  have hOpM := (tendsto_measureReal_norm_empMean_sub_gt (X := XM)
    (fun _ _ hne ↦ (h_indep hne).comp hφM hφM) (fun i ↦ (h_ident i).comp hφM) hXM_mem).1
  have hOpr := (tendsto_measureReal_norm_empMean_sub_gt (X := Xr)
    (fun _ _ hne ↦ (h_indep hne).comp hφr hφr) (fun i ↦ (h_ident i).comp hφr) hXr_mem).1
  have hOpv := (tendsto_measureReal_norm_empMean_sub_gt (X := Xv)
    (fun _ _ hne ↦ (h_indep hne).comp hφv hφv) (fun i ↦ (h_ident i).comp hφv) hXv_mem).1
  have hM_int : M = Matrix.of (fun r' s' ↦ ∫ ω', XM 0 ω' (r', s') ∂P) := by
    ext r' s'; simp [M, designMatrix_apply, XM, φM]
  have hr_int : r = Matrix.of (fun r' j' ↦ ∫ ω', Xr 0 ω' (r', j') ∂P) := by
    ext r' j'; simp [r, rhsMatrix_apply, Xr, φr]
  have hv_eq : v = ∫ ω', Xv 0 ω' ∂P := by
    ext j
    have hproj := ((ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm
      (hXv_mem.integrable one_le_two)).symm
    rw [ContinuousLinearMap.proj_apply] at hproj
    simpa [v, missingSieveMean_apply, Xv, φv] using hproj.symm
  have hMΘ : M * Θ = r := by
    dsimp [Θ]; rw [representerCoeff_def, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (M.isUnit_iff_isUnit_det.mp hM), Matrix.one_mul]
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  have hreal : Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
      ‖√(n : ℝ) • WithLp.toLp 2 (empEstimatingFn R a b ψ (lam n) β₀ n ω -
        empMean n (fun i ω' ↦
          representerIFVec (R i) (a i) (b i) (fun ω'' ↦ ψ i ω'' β₀) Θ q ω') ω)‖})
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨CM, hCM_pos, hCM⟩ := hOpM (η / 6) (by positivity)
    obtain ⟨Cr, hCr_pos, hCr⟩ := hOpr (η / 6) (by positivity)
    obtain ⟨Cv, hCv_pos, hCv⟩ := hOpv (η / 6) (by positivity)
    obtain ⟨CR1, hCR1_pos, hCR1⟩ := hRem_v (η / 6) (by positivity)
    obtain ⟨CR2, hCR2_pos, hCR2⟩ := hΘΔv (η / 6) (by positivity)
    let K1 : ℝ := (2 / s) * Matrix.spectralNorm r * ‖WithLp.toLp 2 q‖
    let K2 : ℝ := (2 / s) * (2 / s) * Matrix.spectralNorm r * Cv
    let K3 : ℝ := (2 / s) * ‖WithLp.toLp 2 q‖ * Cr
    let K4 : ℝ := (2 / s) * (2 / s) * Matrix.spectralNorm r * ((2 / s) * ‖WithLp.toLp 2 v‖) * CM
    let K5 : ℝ := (2 / s) * ‖WithLp.toLp 2 q‖ * Matrix.spectralNorm Θ * CM
    have hK_lim : Tendsto (fun n : ℕ ↦ √(n : ℝ) * lam n * K1 +
        lam n * (K2 + K3 + K4 + K5) + CR1 / √(n : ℝ) + CR2 / √(n : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ CR1 / √(n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h1 : Tendsto (fun n : ℕ ↦ CR2 / √(n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using (((hlam_sqrt.mul_const K1).add (hlam_zero.mul_const (K2 + K3 + K4 + K5))).add
        h0).add h1
    have hbad_M : Tendsto (fun n ↦ P.real {ω | s / 4 <
        Matrix.spectralNorm (empDesignMatrix R a b n ω - M)}) atTop (𝓝 0) := by
      have ht := (tendsto_measureReal_norm_empMean_sub_gt (X := XM)
        (fun _ _ hne ↦ (h_indep hne).comp hφM hφM) (fun i ↦ (h_ident i).comp hφM) hXM_mem).2
        (s / 4) (by positivity)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦
          measureReal_mono fun ω hω ↦ lt_of_lt_of_le (Set.mem_ofPred.mp hω) ?_)
      simpa only [empDesignMatrix_def, hM_int] using
        spectralNorm_empMatrix_sub_le_toLp XM (hXM_mem.integrable one_le_two) n ω
    filter_upwards [eventually_ge_atTop (max 1 N₀), hK_lim.eventually (gt_mem_nhds hδ),
      hbad_M.eventually (gt_mem_nhds (by positivity : 0 < η / 6)), hCR1, hCR2] with
        n hn_ge hK_lt hB1 hB5_raw hB6_raw
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_ge
    have hn0 : N₀ ≤ n := le_trans (le_max_right _ _) hn_ge
    have hlam_eq : lam' n = lam n := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hn0)
    have hlam_s2 : lam n ≤ s / 2 := hN₀ n hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    let ΔM := fun ω ↦ empDesignMatrix R a b n ω - M
    let Δr := fun ω ↦ empRhsMatrix R a ψ β₀ n ω - r
    let Δv := fun ω ↦ empMissingSieveMean R b n ω - v
    let B1 : Set Ω := {ω | s / 4 < Matrix.spectralNorm (ΔM ω)}
    let B2 : Set Ω := {ω | CM / √(n : ℝ) < Matrix.spectralNorm (ΔM ω)}
    let B3 : Set Ω := {ω | Cr / √(n : ℝ) < Matrix.spectralNorm (Δr ω)}
    let B4 : Set Ω := {ω | Cv / √(n : ℝ) < ‖WithLp.toLp 2 (Δv ω)‖}
    let A := M + lam n • (1 : Matrix ι ι ℝ)
    let hatA := fun ω ↦ empDesignMatrix R a b n ω + lam n • (1 : Matrix ι ι ℝ)
    let Rem := fun ω ↦ neumannRemainder A (hatA ω) (ΔM ω) (Δr ω) (empRhsMatrix R a ψ β₀ n ω)
    let Θlam := A⁻¹ * r
    let hatΘ := fun ω ↦ (hatA ω)⁻¹ * empRhsMatrix R a ψ β₀ n ω
    let B5 : Set Ω := {ω | CR1 / (n : ℝ) < ‖WithLp.toLp 2 ((Rem ω)ᵀ *ᵥ v)‖}
    let B6 : Set Ω := {ω | CR2 / (n : ℝ) < ‖WithLp.toLp 2 ((hatΘ ω - Θlam)ᵀ *ᵥ Δv ω)‖}
    have hB2 : P.real B2 < η / 6 := lt_of_le_of_lt (measureReal_mono fun ω hω ↦ by
      refine lt_of_lt_of_le (Set.mem_ofPred.mp hω) ?_
      simpa only [ΔM, empDesignMatrix_def, hM_int, XM, φM] using
        spectralNorm_empMatrix_sub_le_toLp XM (hXM_mem.integrable one_le_two) n ω) (hCM n hn1)
    have hB3 : P.real B3 < η / 6 := lt_of_le_of_lt (measureReal_mono fun ω hω ↦ by
      refine lt_of_lt_of_le (Set.mem_ofPred.mp hω) ?_
      simpa only [Δr, empRhsMatrix_def, hr_int, Xr, φr] using
        spectralNorm_empMatrix_sub_le_toLp Xr (hXr_mem.integrable one_le_two) n ω) (hCr n hn1)
    have hB4 : P.real B4 < η / 6 := lt_of_le_of_lt (measureReal_mono fun ω hω ↦ by
      have hXv_emp : empMean n Xv ω = empMissingSieveMean R b n ω := by
        ext j; simp [empMean_apply, empMissingSieveMean_apply, Finset.sum_apply, Xv, φv]
      change Cv / √(n : ℝ) < ‖WithLp.toLp 2 (empMean n Xv ω - ∫ ω', Xv 0 ω' ∂P)‖
      rw [hXv_emp, ← hv_eq]; exact Set.mem_ofPred.mp hω) (hCv n hn1)
    have hB5 : P.real B5 < η / 6 := by simpa [B5, Rem, hatA, A, ΔM, Δr, hlam_eq] using hB5_raw
    have hB6 : P.real B6 < η / 6 := by simpa [B6, hatΘ, Θlam, hatA, A, Δv, hlam_eq] using hB6_raw
    have hU : P.real (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6) < η := by
      have hu := MeasureTheory.measureReal_union_le (μ := P) (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) B6
      have hu5 := MeasureTheory.measureReal_union_le (μ := P) (B1 ∪ B2 ∪ B3 ∪ B4) B5
      have hu4 := MeasureTheory.measureReal_union_le (μ := P) (B1 ∪ B2 ∪ B3) B4
      have hu3 := MeasureTheory.measureReal_union_le (μ := P) (B1 ∪ B2) B3
      have hu2 := MeasureTheory.measureReal_union_le (μ := P) B1 B2
      linarith
    obtain ⟨_, hA_unit, hAinv_le, _, _, _⟩ := neumann_remainder_bound (M := M) (ΔM := 0)
      r r hM (hlam_nn n) hlam_s2 (by simpa [Matrix.spectralNorm_zero] using hs_nn)
    have hcomm : A⁻¹ * M⁻¹ = M⁻¹ * A⁻¹ := by
      rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev]; congr 1
      simp [A, Matrix.mul_add, Matrix.add_mul]
    have hinv_diff : A⁻¹ - M⁻¹ = (-lam n) • (M⁻¹ * A⁻¹) := by
      rw [Matrix.inv_sub_inv (by exact ⟨fun _ ↦ hM, fun _ ↦ hA_unit⟩),
        show M - A = (-lam n) • (1 : Matrix ι ι ℝ) by simp [A, sub_eq_add_neg, neg_smul],
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hcomm]
    have hΘlam_norm : Matrix.spectralNorm Θlam ≤ (2 / s) * Matrix.spectralNorm r :=
      (Matrix.spectralNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right hAinv_le (Matrix.spectralNorm_nonneg _))
    have hΘ_diff_eq : Θlam - Θ = (-lam n) • (M⁻¹ * Θlam) := by
      change A⁻¹ * r - M⁻¹ * r = _
      rw [← Matrix.sub_mul, hinv_diff, Matrix.smul_mul, Matrix.mul_assoc]
    have hΘ_diff_norm : Matrix.spectralNorm (Θlam - Θ) ≤
        lam n * ((2 / s) * ((2 / s) * Matrix.spectralNorm r)) := by
      rw [hΘ_diff_eq, Matrix.spectralNorm_smul, abs_neg, abs_of_nonneg (hlam_nn n)]
      exact mul_le_mul_of_nonneg_left ((Matrix.spectralNorm_mul_le _ _).trans
        (mul_le_mul hMinv_le hΘlam_norm (Matrix.spectralNorm_nonneg _) (by positivity))) (hlam_nn n)
    let qlam := A⁻¹ᵀ *ᵥ v
    have hqlam_norm : ‖WithLp.toLp 2 qlam‖ ≤ (2 / s) * ‖WithLp.toLp 2 v‖ := by
      have h1 := norm_toLp_mulVec_le A⁻¹ᵀ v; rw [Matrix.spectralNorm_transpose] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hAinv_le (norm_nonneg _))
    have hq_diff_eq : qlam - q = (-lam n) • (A⁻¹ᵀ *ᵥ q) := by
      change A⁻¹ᵀ *ᵥ v - M⁻¹ᵀ *ᵥ v = _
      rw [← Matrix.sub_mulVec, ← Matrix.transpose_sub, hinv_diff, Matrix.transpose_smul,
        Matrix.transpose_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]; rfl
    have hq_diff_norm : ‖WithLp.toLp 2 (qlam - q)‖ ≤ lam n * ((2 / s) * ‖WithLp.toLp 2 q‖) := by
      rw [hq_diff_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (hlam_nn n)]
      have h1 := norm_toLp_mulVec_le A⁻¹ᵀ q; rw [Matrix.spectralNorm_transpose] at h1
      exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hAinv_le
        (norm_nonneg _))) (hlam_nn n)
    have hΘv_norm : ‖WithLp.toLp 2 ((Θlam - Θ)ᵀ *ᵥ v)‖ ≤ lam n * K1 := by
      have heq : (Θlam - Θ)ᵀ *ᵥ v = (-lam n) • (Θlamᵀ *ᵥ q) := by
        rw [hΘ_diff_eq, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mulVec,
          ← Matrix.mulVec_mulVec]; rfl
      rw [heq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hlam_nn n)]
      have h1 := norm_toLp_mulVec_le Θlamᵀ q; rw [Matrix.spectralNorm_transpose] at h1
      exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hΘlam_norm
        (norm_nonneg _))) (hlam_nn n)
    have hsub : {ω | δ ≤ ‖√(n : ℝ) • WithLp.toLp 2 (empEstimatingFn R a b ψ (lam n) β₀ n ω -
        empMean n (fun i ω' ↦
          representerIFVec (R i) (a i) (b i) (fun ω'' ↦ ψ i ω'' β₀) Θ q ω') ω)‖} ⊆
        B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 := by
      intro ω hω; by_contra hnot
      have hM1 : Matrix.spectralNorm (ΔM ω) ≤ s / 4 :=
        not_lt.mp fun h ↦ hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      have hM2 : Matrix.spectralNorm (ΔM ω) ≤ CM / √(n : ℝ) :=
        not_lt.mp fun h ↦ hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      have hr2 : Matrix.spectralNorm (Δr ω) ≤ Cr / √(n : ℝ) :=
        not_lt.mp fun h ↦ hnot (Or.inl (Or.inl (Or.inl (Or.inr h))))
      have hv2 : ‖WithLp.toLp 2 (Δv ω)‖ ≤ Cv / √(n : ℝ) :=
        not_lt.mp fun h ↦ hnot (Or.inl (Or.inl (Or.inr h)))
      have hrem1 : ‖WithLp.toLp 2 ((Rem ω)ᵀ *ᵥ v)‖ ≤ CR1 / (n : ℝ) :=
        not_lt.mp fun h ↦ hnot (Or.inl (Or.inr h))
      have hrem2 : ‖WithLp.toLp 2 ((hatΘ ω - Θlam)ᵀ *ᵥ Δv ω)‖ ≤ CR2 / (n : ℝ) :=
        not_lt.mp fun h ↦ hnot (Or.inr h)
      obtain ⟨_, _, _, hhatA_unit, _, _⟩ := neumann_remainder_bound (Δr ω)
        (empRhsMatrix R a ψ β₀ n ω) hM (hlam_nn n) hlam_s2 hM1
      have hA_eq : hatA ω = A + ΔM ω := by dsimp [hatA, A, ΔM]; abel
      have hr_eq : empRhsMatrix R a ψ β₀ n ω = r + Δr ω := by dsimp [Δr]; abel
      have hv_eq' : empMissingSieveMean R b n ω = v + Δv ω := by dsimp [Δv]; abel
      rw [← hA_eq] at hhatA_unit
      have hcross := neumann_cross_term_identity hA_eq hr_eq hv_eq' hA_unit hhatA_unit
      have hdecomp : empEstimatingFn R a b ψ (lam n) β₀ n ω -
          empMean n (fun i ω' ↦
            representerIFVec (R i) (a i) (b i) (fun ω'' ↦ ψ i ω'' β₀) Θ q ω') ω =
          ((Θlam - Θ)ᵀ *ᵥ v) + ((Θlam - Θ)ᵀ *ᵥ Δv ω) + ((Δr ω)ᵀ *ᵥ (qlam - q)) +
          (-((ΔM ω * (Θlam - Θ))ᵀ *ᵥ qlam)) + (-((ΔM ω * Θ)ᵀ *ᵥ (qlam - q))) +
          ((Rem ω)ᵀ *ᵥ v) + ((hatΘ ω - Θlam)ᵀ *ᵥ Δv ω) := by
        ext j
        have hIF := empMean_representerIFVec_apply R a b ψ β₀ Θ q n ω j
        have hMr : empRhsMatrix R a ψ β₀ n ω - empDesignMatrix R a b n ω * Θ =
            Δr ω - ΔM ω * Θ := by
          dsimp [Δr, ΔM]; simp only [Matrix.sub_mul, hMΘ]; abel
        rw [hMr] at hIF
        have hcj := congrFun hcross j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, empEstimatingFn_apply,
          Matrix.transpose_sub, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mul_sub] at hcj ⊢
        have h7 : ((hatΘ ω)ᵀ *ᵥ empMissingSieveMean R b n ω) j = (Θlamᵀ *ᵥ v) j +
            (Θlamᵀ *ᵥ Δv ω) j + ((Δr ω)ᵀ *ᵥ qlam - (ΔM ω * Θlam)ᵀ *ᵥ qlam) j +
            ((Rem ω)ᵀ *ᵥ v) j + ((hatΘ ω - Θlam)ᵀ *ᵥ Δv ω) j := by
          simpa [hatΘ, Θlam, qlam, Rem, Matrix.transpose_sub, Matrix.sub_mulVec] using hcj
        rw [hv_eq', Matrix.mulVec_add, Pi.add_apply] at hIF
        rw [hIF, h7]
        simp only [Pi.sub_apply, Matrix.transpose_sub, Matrix.sub_mulVec]; ring
      have hnorm_sum := hdecomp ▸ norm_toLp_add7_le ((Θlam - Θ)ᵀ *ᵥ v) ((Θlam - Θ)ᵀ *ᵥ Δv ω)
        ((Δr ω)ᵀ *ᵥ (qlam - q)) ((ΔM ω * (Θlam - Θ))ᵀ *ᵥ qlam) ((ΔM ω * Θ)ᵀ *ᵥ (qlam - q))
        ((Rem ω)ᵀ *ᵥ v) ((hatΘ ω - Θlam)ᵀ *ᵥ Δv ω)
      have hln := hlam_nn n
      have hsr : 0 ≤ Matrix.spectralNorm r := Matrix.spectralNorm_nonneg _
      have hsΘ : 0 ≤ Matrix.spectralNorm Θ := Matrix.spectralNorm_nonneg _
      have ht2 : ‖WithLp.toLp 2 ((Θlam - Θ)ᵀ *ᵥ Δv ω)‖ ≤ lam n * K2 / √(n : ℝ) := by
        have hvec := norm_toLp_mulVec_le (Θlam - Θ)ᵀ (Δv ω)
        rw [Matrix.spectralNorm_transpose] at hvec
        exact (hvec.trans (mul_le_mul hΘ_diff_norm hv2 (norm_nonneg _)
          (mul_nonneg hln (by positivity)))).trans_eq (by dsimp [K2]; ring)
      have ht3 : ‖WithLp.toLp 2 ((Δr ω)ᵀ *ᵥ (qlam - q))‖ ≤ lam n * K3 / √(n : ℝ) := by
        have hvec := norm_toLp_mulVec_le (Δr ω)ᵀ (qlam - q)
        rw [Matrix.spectralNorm_transpose] at hvec
        exact (hvec.trans (mul_le_mul hr2 hq_diff_norm (norm_nonneg _) (by positivity))).trans_eq
          (by dsimp [K3]; ring)
      have ht4 : ‖WithLp.toLp 2 ((ΔM ω * (Θlam - Θ))ᵀ *ᵥ qlam)‖ ≤ lam n * K4 / √(n : ℝ) := by
        have hvec := norm_toLp_mulVec_le (ΔM ω * (Θlam - Θ))ᵀ qlam
        rw [Matrix.spectralNorm_transpose] at hvec
        have hm := (Matrix.spectralNorm_mul_le (ΔM ω) (Θlam - Θ)).trans
          (mul_le_mul hM2 hΘ_diff_norm (Matrix.spectralNorm_nonneg _) (by positivity))
        exact (hvec.trans (mul_le_mul hm hqlam_norm (norm_nonneg _)
          (mul_nonneg (by positivity) (mul_nonneg hln (by positivity))))).trans_eq
          (by dsimp [K4]; ring)
      have ht5 : ‖WithLp.toLp 2 ((ΔM ω * Θ)ᵀ *ᵥ (qlam - q))‖ ≤ lam n * K5 / √(n : ℝ) := by
        have hvec := norm_toLp_mulVec_le (ΔM ω * Θ)ᵀ (qlam - q)
        rw [Matrix.spectralNorm_transpose] at hvec
        have hm := (Matrix.spectralNorm_mul_le (ΔM ω) Θ).trans
          (mul_le_mul_of_nonneg_right hM2 hsΘ)
        exact (hvec.trans (mul_le_mul hm hq_diff_norm (norm_nonneg _) (by positivity))).trans_eq
          (by dsimp [K5]; ring)
      have hscaled : ‖√(n : ℝ) • WithLp.toLp 2 (empEstimatingFn R a b ψ (lam n) β₀ n ω -
          empMean n (fun i ω' ↦
            representerIFVec (R i) (a i) (b i) (fun ω'' ↦ ψ i ω'' β₀) Θ q ω') ω)‖ ≤
          √(n : ℝ) * lam n * K1 + lam n * (K2 + K3 + K4 + K5) +
            CR1 / √(n : ℝ) + CR2 / √(n : ℝ) := by
        rw [norm_smul, Real.norm_of_nonneg hsq_pos.le]
        have hmul := mul_le_mul_of_nonneg_left hnorm_sum hsq_pos.le
        have hdiv_inv : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
          conv_lhs => rhs; rw [← Real.mul_self_sqrt hn_pos.le]
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul]
        have hmul_le : √(n : ℝ) * (lam n * K1 + lam n * K2 / √(n : ℝ) + lam n * K3 / √(n : ℝ) +
            lam n * K4 / √(n : ℝ) + lam n * K5 / √(n : ℝ) + CR1 / (n : ℝ) + CR2 / (n : ℝ)) =
            √(n : ℝ) * lam n * K1 + lam n * (K2 + K3 + K4 + K5) +
              CR1 / √(n : ℝ) + CR2 / √(n : ℝ) := by
          simp only [mul_add, div_eq_mul_inv]
          have hc1 : ∀ x : ℝ, √(n : ℝ) * (x * (√(n : ℝ))⁻¹) = x := fun x ↦ by
            rw [← mul_assoc, mul_comm √(n : ℝ) x, mul_assoc, mul_inv_cancel₀ hsq_pos.ne', mul_one]
          have hc2 : ∀ x : ℝ, √(n : ℝ) * (x * (n : ℝ)⁻¹) = x * (√(n : ℝ))⁻¹ := fun x ↦ by
            rw [mul_left_comm, hdiv_inv]
          rw [hc1 (lam n * K2), hc1 (lam n * K3), hc1 (lam n * K4), hc1 (lam n * K5),
            hc2 CR1, hc2 CR2]
          ring
        refine hmul.trans ((mul_le_mul_of_nonneg_left (by linarith) hsq_pos.le).trans_eq hmul_le)
      linarith [Set.mem_ofPred.mp hω]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono hsub).trans_lt hU
  refine (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (P.real {ω | δ ≤ _})) atTop (𝓝 0)).congr fun n ↦ ?_
  rw [MeasureTheory.ofReal_measureReal]; congr 1; ext ω; simp [dist_zero_right]

/-- **Step 1+3 asymptotic normality (Appendix C.7)**: under i.i.d. observations, `R_0 ∈ {0, 1}`
a.s., `FourthMomentsFinite`, `NonSingularDesign`, `G_0(β₀) = 0`, `0 ≤ λ_n`, and `√n * λ_n → 0`,
`√n • Ĝ_{λ_n}(β₀) ⇒ N(0, Σ_IF)`. -/
theorem tendstoInDistribution_sqrt_empEstimatingFn {Ω Ω' ι κ B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {R : ℕ → Ω → ℝ} {a b : ℕ → Ω → ι → ℝ} {ψ : ℕ → Ω → B → κ → ℝ} (β₀ : B) {δ₀ : Ω → κ → ℝ}
    {Z : Ω' → EuclideanSpace ℝ κ}
    (h_indep : iIndepFun (fun i ω ↦ (R i ω, a i ω, b i ω, ψ i ω β₀)) P)
    (h_ident : ∀ i, IdentDistrib (fun ω ↦ (R i ω, a i ω, b i ω, ψ i ω β₀))
      (fun ω ↦ (R 0 ω, a 0 ω, b 0 ω, ψ 0 ω β₀)) P P)
    (hR_bin : ∀ᵐ ω ∂P, R 0 ω = 0 ∨ R 0 ω = 1)
    (hmom : FourthMomentsFinite P (a 0) (b 0) (fun ω ↦ ψ 0 ω β₀) δ₀)
    (hM : NonSingularDesign (designMatrix P (R 0) (a 0) (b 0)))
    (hG0 : popEstimatingFn P (R 0) (a 0) (b 0) (ψ 0) 0 β₀ = 0)
    {lam : ℕ → ℝ} (hlam_nn : ∀ n, 0 ≤ lam n)
    (hlam_sqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ) * lam n) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0
      (TauCeti.covMatrix (P.map fun ω ↦
        WithLp.toLp 2 (representerIF P (R 0) (a 0) (b 0) (ψ 0) β₀ ω)))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • WithLp.toLp 2 (empEstimatingFn R a b ψ (lam n) β₀ n ω))
      atTop Z (fun _ ↦ P) P' := by
  set Θ := representerCoeff P (R 0) (a 0) (b 0) (ψ 0) β₀
  set q := representerWeight P (R 0) (a 0) (b 0)
  let φ : ℝ × (ι → ℝ) × (ι → ℝ) × (κ → ℝ) → EuclideanSpace ℝ κ := fun t ↦
    WithLp.toLp 2 (fun j ↦ let δ := (Θᵀ *ᵥ t.2.2.1) j
      t.1 * t.2.2.2 j + (1 - t.1) * δ + t.1 * (t.2.2.2 j - δ) * (t.2.1 ⬝ᵥ q))
  have hφ_meas : Measurable φ := (PiLp.continuous_toLp 2 (fun _ : κ ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ by
      dsimp only; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; fun_prop)
  let X : ℕ → Ω → EuclideanSpace ℝ κ := fun i ω ↦ φ (R i ω, a i ω, b i ω, ψ i ω β₀)
  have hX0_eq : X 0 = fun ω ↦ WithLp.toLp 2 (representerIF P (R 0) (a 0) (b 0) (ψ 0) β₀ ω) := by
    ext ω j; rfl
  have hR_ae : AEMeasurable (R 0) P := measurable_fst.comp_aemeasurable (h_ident 0).aemeasurable_snd
  have hX_mem : MemLp (X 0) 2 P := by
    rw [hX0_eq]; exact memLp_two_representerIF β₀ hR_ae hR_bin hmom
  have hX_zero : ∫ ω', X 0 ω' ∂P = 0 := by
    have hint := integral_ridgeRepresenterIF_eq 0 β₀ hR_ae hR_bin hmom
      (by simpa [nonSingularDesign_def] using hM)
    simp only [ridgeRepresenterIF_zero, hG0, zero_smul, add_zero] at hint
    have hIF_int : Integrable (fun ω ↦ representerIF P (R 0) (a 0) (b 0) (ψ 0) β₀ ω) P :=
      ((WithLp.linearEquiv 2 ℝ (κ → ℝ)).toContinuousLinearMap.comp_memLp'
        (hX0_eq ▸ hX_mem)).integrable one_le_two
    have he := ((WithLp.linearEquiv 2 ℝ (κ → ℝ)).symm.toContinuousLinearMap).integral_comp_comm
      hIF_int
    simpa [hX0_eq, hint] using he
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (h_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas))
    (fun i ↦ (h_ident i).comp hφ_meas) hX_mem (hX0_eq ▸ hZ)
  have hclt' : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      WithLp.toLp 2 (empMean n (fun i ω' ↦
        representerIFVec (R i) (a i) (b i) (fun ω'' ↦ ψ i ω'' β₀) Θ q ω') ω))
      atTop Z (fun _ ↦ P) P' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt (fun n ↦ ?_) fun ε hε ↦ ?_
    · simp only [empMean_apply]
      refine (measurable_const_smul √(n : ℝ)).comp_aemeasurable
        ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
          (aemeasurable_pi_iff.mpr fun j ↦ ?_))
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      refine (Finset.aemeasurable_fun_sum _ fun i _ ↦ ?_).const_mul _
      have hi := (h_ident i).aemeasurable_fst
      have hRi : AEMeasurable (R i) P := measurable_fst.comp_aemeasurable hi
      have hai : AEMeasurable (a i) P := (measurable_fst.comp measurable_snd).comp_aemeasurable hi
      have hbi : AEMeasurable (b i) P :=
        (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp_aemeasurable hi
      have hψi : AEMeasurable (fun ω ↦ ψ i ω β₀) P :=
        (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp_aemeasurable hi
      exact (((continuous_apply j).measurable.comp
        (PiLp.continuous_ofLp 2 (fun _ : κ ↦ ℝ)).measurable).comp hφ_meas).comp_aemeasurable
        (hRi.prodMk (hai.prodMk (hbi.prodMk hψi)))
    · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hpt (ω : Ω) : √(n : ℝ) • WithLp.toLp 2 (empMean n (fun i ω' ↦
          representerIFVec (R i) (a i) (b i) (fun ω'' ↦ ψ i ω'' β₀) Θ q ω') ω) =
          (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • ∫ ω', X 0 ω' ∂P) := by
        ext j
        rw [hX_zero, smul_zero, sub_zero, PiLp.smul_apply, PiLp.smul_apply, WithLp.ofLp_toLp,
          empMean_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Finset.sum_apply, ← mul_assoc]
        have hcoef : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
          conv_lhs => rhs; rw [← Real.mul_self_sqrt hn_pos.le]
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul]
        rw [hcoef]; congr 1
        have hsum_ofLp (s : Finset ℕ) : (∑ k ∈ s, X k ω).ofLp j =
            ∑ k ∈ s, representerIFVec (R k) (a k) (b k) (fun ω'' ↦ ψ k ω'' β₀) Θ q ω j := by
          induction s using Finset.induction with
          | empty => simp
          | insert k s hk ih =>
            rw [Finset.sum_insert hk, Finset.sum_insert hk, PiLp.add_apply, ih]; rfl
        exact (hsum_ofLp (Finset.range n)).symm
      dsimp only [Function.comp_def]; simp_rw [hpt]; dsimp only [X]
      simp [dist_self, not_le.mpr hε]
  have hdiff := tendstoInMeasure_sqrt_empEstimatingFn_sub_empMean_IF β₀
    (fun _ _ hne ↦ h_indep.indepFun hne) h_ident hR_bin hmom hM hlam_nn hlam_sqrt
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt' (fun n ↦ ?_) fun ε hε ↦ ?_
  · refine (measurable_const_smul √(n : ℝ)).comp_aemeasurable
      (aemeasurable_empEstimatingFn R a b ψ (lam n) β₀ n
        (fun i ↦ measurable_fst.comp_aemeasurable (h_ident i).aemeasurable_fst)
        (fun i ↦ (measurable_fst.comp measurable_snd).comp_aemeasurable
          (h_ident i).aemeasurable_fst)
        (fun i ↦ (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp_aemeasurable
          (h_ident i).aemeasurable_fst)
        (fun i ↦ (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp_aemeasurable
          (h_ident i).aemeasurable_fst))
  · have hm := (tendstoInMeasure_iff_dist.mp hdiff) ε hε
    refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hm).congr fun n ↦ ?_
    simp only [Measure.real, Function.comp_def, dist_eq_norm, Pi.zero_apply, sub_zero]
    congr 2; ext ω
    simp [WithLp.toLp_sub, smul_sub, Θ, q]

end EmpiricalEstimatingFn

end Papers.arxiv_2610_14695

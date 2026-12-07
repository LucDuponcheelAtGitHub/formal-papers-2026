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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2610_14695.Model

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.Independence.Integration

/-!
# Representer Population Setup, Regularity Conditions, and Identification

This module formalizes Sections 5.1 and Appendix B of Michael Bücker's
"The price of a weak shadow variable: inference under nonignorable missingness as relevance
vanishes" (`arXiv:2610.14695v3`):

- **Population quantities**: `designMatrix`, `rhsMatrix`, `missingSieveMean`, `representerCoeff`,
  `ridgeRepresenterCoeff`, `representerFn`, `representerWeight`, `ridgeRepresenterWeight`, and
  `popEstimatingFn`, together with the exact ridge bias identities.
- **Regularity conditions** (Appendix Condition B.1, Appendix Condition B.2, Appendix Condition B.3,
  Appendix Condition B.4, Appendix Condition B.5, Appendix Condition B.6): `NonSingularDesign`,
  `RepresenterInSieve`, `DerivativeRepresenterInSieve`, `FourthMomentsFinite`,
  `EstimatingFnDifferentiable`, and `EstimatorConsistent`.
- **Population representer identity** (eq. (15)): under `ShadowExclusion` and positivity,
  the conditional expectation reduces to the complete-data moment and `representerCoeff` is
  uniquely determined.

All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter MeasureTheory ProbabilityTheory Real Set Matrix
open scoped Topology ProbabilityTheory

/-- For centered noise `ν` independent of `g`, `ν * h(g)` is integrable with zero integral. -/
theorem integral_relevanceNoise_mul_eq_zero {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {P : Measure Ω} {ν : Ω → ℝ} {g : Ω → γ} {h : γ → ℝ}
    (hν_indep : ν ⟂ᵢ[P] g) (hν_int : Integrable ν P) (hν_mean : ∫ ω, ν ω ∂P = 0)
    (hh_meas : Measurable h) (hhg_int : Integrable (fun ω ↦ h (g ω)) P) :
    Integrable (fun ω ↦ ν ω * h (g ω)) P ∧ ∫ ω, ν ω * h (g ω) ∂P = 0 := by
  have hind : ν ⟂ᵢ[P] (h ∘ g) := hν_indep.comp measurable_id hh_meas
  refine ⟨hind.integrable_mul hν_int hhg_int, ?_⟩
  have heq := hind.integral_fun_mul_eq_mul_integral hν_int.aestronglyMeasurable
    hhg_int.aestronglyMeasurable
  simp only [Function.comp_apply, hν_mean, zero_mul] at heq
  exact heq

/-! ### 1. Population Quantities -/

section MatrixDefs

variable {Ω ι κ B : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  (R : Ω → ℝ) (a b : Ω → ι → ℝ) (ψ : Ω → B → κ → ℝ)

/-- Population design matrix $M = E[R a b^{\mathrm{T}}]$. -/
@[expose] noncomputable def designMatrix : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ ω, R ω * a ω i * b ω j ∂P

theorem designMatrix_def :
    designMatrix P R a b = Matrix.of fun i j ↦ ∫ ω, R ω * a ω i * b ω j ∂P := rfl

@[simp, grind =]
theorem designMatrix_apply (i j : ι) :
    designMatrix P R a b i j = ∫ ω, R ω * a ω i * b ω j ∂P := rfl

/-- Population right-hand side matrix $r(\beta) = E[R a \psi(\beta)^{\mathrm{T}}]$. -/
@[expose] noncomputable def rhsMatrix (β : B) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ ∫ ω, R ω * a ω i * ψ ω β j ∂P

theorem rhsMatrix_def (β : B) :
    rhsMatrix P R a ψ β = Matrix.of fun i j ↦ ∫ ω, R ω * a ω i * ψ ω β j ∂P := rfl

@[simp, grind =]
theorem rhsMatrix_apply (β : B) (i : ι) (j : κ) :
    rhsMatrix P R a ψ β i j = ∫ ω, R ω * a ω i * ψ ω β j ∂P := rfl

/-- Missingness-weighted sieve mean $v = E[(1 - R) b]$. -/
@[expose] noncomputable def missingSieveMean : ι → ℝ :=
  fun j ↦ ∫ ω, (1 - R ω) * b ω j ∂P

theorem missingSieveMean_def :
    missingSieveMean P R b = fun j ↦ ∫ ω, (1 - R ω) * b ω j ∂P := rfl

@[simp, grind =]
theorem missingSieveMean_apply (j : ι) :
    missingSieveMean P R b j = ∫ ω, (1 - R ω) * b ω j ∂P := rfl

variable [Fintype ι] [DecidableEq ι]

/-- Population sieve representer coefficient matrix $\Theta(\beta) = M^{-1} r(\beta)$. -/
@[expose] noncomputable def representerCoeff (β : B) : Matrix ι κ ℝ :=
  (designMatrix P R a b)⁻¹ * rhsMatrix P R a ψ β

theorem representerCoeff_def (β : B) :
    representerCoeff P R a b ψ β = (designMatrix P R a b)⁻¹ * rhsMatrix P R a ψ β := rfl

@[simp, grind =]
theorem representerCoeff_apply (β : B) (i : ι) (j : κ) :
    representerCoeff P R a b ψ β i j =
      ((designMatrix P R a b)⁻¹ * rhsMatrix P R a ψ β) i j := rfl

/-- Regularized representer coefficient matrix $\Theta_\lambda(\beta) = (M + \lambda I)^{-1}
r(\beta)$. -/
@[expose] noncomputable def ridgeRepresenterCoeff (lam : ℝ) (β : B) : Matrix ι κ ℝ :=
  (designMatrix P R a b + lam • (1 : Matrix ι ι ℝ))⁻¹ * rhsMatrix P R a ψ β

theorem ridgeRepresenterCoeff_def (lam : ℝ) (β : B) :
    ridgeRepresenterCoeff P R a b ψ lam β =
      (designMatrix P R a b + lam • (1 : Matrix ι ι ℝ))⁻¹ * rhsMatrix P R a ψ β := rfl

@[simp, grind =]
theorem ridgeRepresenterCoeff_apply (lam : ℝ) (β : B) (i : ι) (j : κ) :
    ridgeRepresenterCoeff P R a b ψ lam β i j =
      ((designMatrix P R a b + lam • (1 : Matrix ι ι ℝ))⁻¹ * rhsMatrix P R a ψ β) i j := rfl

/-- Sieve representer function $\delta_0(\omega; \beta) = \Theta(\beta)^{\mathrm{T}} b(\omega)$. -/
@[expose] noncomputable def representerFn (β : B) (ω : Ω) : κ → ℝ :=
  (representerCoeff P R a b ψ β)ᵀ *ᵥ b ω

theorem representerFn_def (β : B) :
    representerFn P R a b ψ β = fun ω ↦ (representerCoeff P R a b ψ β)ᵀ *ᵥ b ω := rfl

@[simp, grind =]
theorem representerFn_apply (β : B) (ω : Ω) (j : κ) :
    representerFn P R a b ψ β ω j = ((representerCoeff P R a b ψ β)ᵀ *ᵥ b ω) j := rfl

/-- Population representer weight $q = M^{-\mathrm{T}} v$. -/
@[expose] noncomputable def representerWeight : ι → ℝ :=
  (designMatrix P R a b)⁻¹ᵀ *ᵥ missingSieveMean P R b

theorem representerWeight_def :
    representerWeight P R a b = (designMatrix P R a b)⁻¹ᵀ *ᵥ missingSieveMean P R b := rfl

@[simp, grind =]
theorem representerWeight_apply (i : ι) :
    representerWeight P R a b i = ((designMatrix P R a b)⁻¹ᵀ *ᵥ missingSieveMean P R b) i := rfl

/-- Regularized representer weight $q_\lambda = (M + \lambda I)^{-\mathrm{T}} v$. -/
@[expose] noncomputable def ridgeRepresenterWeight (lam : ℝ) : ι → ℝ :=
  (designMatrix P R a b + lam • (1 : Matrix ι ι ℝ))⁻¹ᵀ *ᵥ missingSieveMean P R b

theorem ridgeRepresenterWeight_def (lam : ℝ) :
    ridgeRepresenterWeight P R a b lam =
      (designMatrix P R a b + lam • (1 : Matrix ι ι ℝ))⁻¹ᵀ *ᵥ missingSieveMean P R b := rfl

@[simp, grind =]
theorem ridgeRepresenterWeight_apply (lam : ℝ) (i : ι) :
    ridgeRepresenterWeight P R a b lam i =
      ((designMatrix P R a b + lam • (1 : Matrix ι ι ℝ))⁻¹ᵀ *ᵥ missingSieveMean P R b) i := rfl

@[simp]
theorem ridgeRepresenterCoeff_zero (β : B) :
    ridgeRepresenterCoeff P R a b ψ 0 β = representerCoeff P R a b ψ β := by
  simp [ridgeRepresenterCoeff, representerCoeff]

@[simp]
theorem ridgeRepresenterWeight_zero :
    ridgeRepresenterWeight P R a b 0 = representerWeight P R a b := by
  simp [ridgeRepresenterWeight, representerWeight]

variable [Fintype κ] [DecidableEq κ]

/-- Population estimating function $G_\lambda(\beta) = E[R \psi(\beta)] +
\Theta_\lambda(\beta)^{\mathrm{T}} v$. -/
@[expose] noncomputable def popEstimatingFn (lam : ℝ) (β : B) : κ → ℝ :=
  fun j ↦ ∫ ω, R ω * ψ ω β j ∂P +
    dotProduct ((ridgeRepresenterCoeff P R a b ψ lam β)ᵀ *ᵥ missingSieveMean P R b)
      (Pi.single j 1)

theorem popEstimatingFn_def (lam : ℝ) (β : B) :
    popEstimatingFn P R a b ψ lam β =
      fun j ↦ ∫ ω, R ω * ψ ω β j ∂P +
        dotProduct ((ridgeRepresenterCoeff P R a b ψ lam β)ᵀ *ᵥ missingSieveMean P R b)
          (Pi.single j 1) := rfl

@[simp, grind =]
theorem popEstimatingFn_apply (lam : ℝ) (β : B) (j : κ) :
    popEstimatingFn P R a b ψ lam β j =
      ∫ ω, R ω * ψ ω β j ∂P +
        ((ridgeRepresenterCoeff P R a b ψ lam β)ᵀ *ᵥ missingSieveMean P R b) j := by
  simp [popEstimatingFn, dotProduct_single]

theorem popEstimatingFn_zero_apply (β : B) (j : κ) :
    popEstimatingFn P R a b ψ 0 β j =
      ∫ ω, R ω * ψ ω β j ∂P + ((representerCoeff P R a b ψ β)ᵀ *ᵥ missingSieveMean P R b) j := by
  simp

theorem popEstimatingFn_zero_eq_integral_representer (β : B) (j : κ)
    (hRψ : Integrable (fun ω ↦ R ω * ψ ω β j) P)
    (hb : ∀ i, Integrable (fun ω ↦ (1 - R ω) * b ω i) P) :
    popEstimatingFn P R a b ψ 0 β j =
      ∫ ω, R ω * ψ ω β j + (1 - R ω) * representerFn P R a b ψ β ω j ∂P := by
  have hint_fn : Integrable (fun ω ↦ (1 - R ω) * representerFn P R a b ψ β ω j) P := by
    refine Integrable.congr (integrable_finsetSum Finset.univ fun i _ ↦
      (hb i).const_mul (representerCoeff P R a b ψ β i j)) ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    simp only [representerFn_apply, mulVec, dotProduct, transpose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm : ((representerCoeff P R a b ψ β)ᵀ *ᵥ missingSieveMean P R b) j =
      ∫ ω, (1 - R ω) * representerFn P R a b ψ β ω j ∂P := by
    simp only [mulVec, dotProduct, transpose_apply, missingSieveMean_apply, representerFn_apply]
    have hmul : ∀ i, (representerCoeff P R a b ψ β i j) * ∫ ω, (1 - R ω) * b ω i ∂P =
        ∫ ω, (1 - R ω) * (representerCoeff P R a b ψ β i j * b ω i) ∂P := fun i ↦ by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    simp_rw [hmul]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      ((hb i).const_mul _).congr (Filter.Eventually.of_forall fun ω ↦ by ring)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Finset.mul_sum]
  rw [popEstimatingFn_zero_apply, hterm, integral_add hRψ hint_fn]

/-- Exact ridge bias identity: when `G_0(β₀) = 0`, `M` is nonsingular, and `M + λ I` is
nonsingular, `G_λ(β₀) = -λ • Θ(β₀)ᵀ *ᵥ q_λ = -λ • Θ_λ(β₀)ᵀ *ᵥ q`. -/
theorem popEstimatingFn_eq_neg_smul_representerCoeff_mulVec_ridgeWeight
    {lam : ℝ} {β₀ : B}
    (hG0 : popEstimatingFn P R a b ψ 0 β₀ = 0)
    (hM : IsUnit (designMatrix P R a b))
    (hMlam : IsUnit (designMatrix P R a b + lam • (1 : Matrix ι ι ℝ))) :
    popEstimatingFn P R a b ψ lam β₀ =
      (-lam) • ((representerCoeff P R a b ψ β₀)ᵀ *ᵥ ridgeRepresenterWeight P R a b lam) ∧
    popEstimatingFn P R a b ψ lam β₀ =
      (-lam) • ((ridgeRepresenterCoeff P R a b ψ lam β₀)ᵀ *ᵥ representerWeight P R a b) := by
  let M := designMatrix P R a b
  let Mlam := M + lam • (1 : Matrix ι ι ℝ)
  let r₀ := rhsMatrix P R a ψ β₀
  let v := missingSieveMean P R b
  have hdiff : popEstimatingFn P R a b ψ lam β₀ =
      ((ridgeRepresenterCoeff P R a b ψ lam β₀ - representerCoeff P R a b ψ β₀)ᵀ *ᵥ v) := by
    ext j
    have hj0 := congrFun hG0 j
    rw [popEstimatingFn_zero_apply, Pi.zero_apply] at hj0
    rw [popEstimatingFn_apply, show ∫ ω, R ω * ψ ω β₀ j ∂P =
      -((representerCoeff P R a b ψ β₀)ᵀ *ᵥ v) j by linarith, transpose_sub, sub_mulVec,
      Pi.sub_apply]
    ring
  have hinv_diff : Mlam⁻¹ - M⁻¹ = -lam • (Mlam⁻¹ * M⁻¹) := by
    rw [Matrix.inv_sub_inv (by exact ⟨fun _ ↦ hM, fun _ ↦ hMlam⟩),
      show M - Mlam = -lam • (1 : Matrix ι ι ℝ) by simp [Mlam, sub_eq_add_neg, neg_smul],
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hcomm : Mlam⁻¹ * M⁻¹ = M⁻¹ * Mlam⁻¹ := by
    rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev]
    congr 1; simp [Mlam, Matrix.mul_add, Matrix.add_mul]
  have h1 : ridgeRepresenterCoeff P R a b ψ lam β₀ - representerCoeff P R a b ψ β₀ =
      (-lam) • (Mlam⁻¹ * representerCoeff P R a b ψ β₀) := by
    change Mlam⁻¹ * r₀ - M⁻¹ * r₀ = _
    rw [← Matrix.sub_mul, hinv_diff, Matrix.smul_mul, Matrix.mul_assoc]; rfl
  have h2 : ridgeRepresenterCoeff P R a b ψ lam β₀ - representerCoeff P R a b ψ β₀ =
      (-lam) • (M⁻¹ * ridgeRepresenterCoeff P R a b ψ lam β₀) := by
    change Mlam⁻¹ * r₀ - M⁻¹ * r₀ = _
    rw [← Matrix.sub_mul, hinv_diff, hcomm, Matrix.smul_mul, Matrix.mul_assoc]; rfl
  refine ⟨?_, ?_⟩
  · rw [hdiff, h1, transpose_smul, smul_mulVec, transpose_mul, ← mulVec_mulVec]; rfl
  · rw [hdiff, h2, transpose_smul, smul_mulVec, transpose_mul, ← mulVec_mulVec]; rfl

end MatrixDefs

/-! ### 2. Regularity Conditions -/

section RegularityConditions

/-- Regularity condition (Appendix Condition B.1): the design matrix `M` is nonsingular. -/
@[expose] def NonSingularDesign {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    Prop :=
  IsUnit M

theorem nonSingularDesign_def {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    NonSingularDesign M ↔ IsUnit M := Iff.rfl

theorem nonSingularDesign_iff_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : NonSingularDesign M ↔ M.det ≠ 0 := by
  simp [NonSingularDesign, Matrix.isUnit_iff_isUnit_det]

/-- Regularity condition (Appendix Condition B.2): the representer equation admits a solution in
the linear span of the sieve `b`. -/
@[expose] def RepresenterInSieve {Ω 𝓨 𝓧 ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓧] [Fintype ι] (P : Measure Ω) (R : Ω → ℝ) (Y : Ω → 𝓨) (X : Ω → 𝓧)
    (b : Ω → ι → ℝ) (ψ₀ : Ω → κ → ℝ) : Prop :=
  ∃ C : Matrix ι κ ℝ,
    (∀ j, Integrable (fun ω ↦ (Cᵀ *ᵥ b ω) j) P) ∧
    ∀ j, ∀ᵐ ω ∂P, R ω = 1 →
      P[(fun ω' ↦ (Cᵀ *ᵥ b ω') j) |
        MeasurableSpace.comap (fun ω' ↦ (R ω', Y ω', X ω')) inferInstance] ω = ψ₀ ω j

theorem representerInSieve_def {Ω 𝓨 𝓧 ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓧] [Fintype ι] (P : Measure Ω) (R : Ω → ℝ) (Y : Ω → 𝓨) (X : Ω → 𝓧)
    (b : Ω → ι → ℝ) (ψ₀ : Ω → κ → ℝ) :
    RepresenterInSieve P R Y X b ψ₀ ↔
      ∃ C : Matrix ι κ ℝ,
        (∀ j, Integrable (fun ω ↦ (Cᵀ *ᵥ b ω) j) P) ∧
        ∀ j, ∀ᵐ ω ∂P, R ω = 1 →
          P[(fun ω' ↦ (Cᵀ *ᵥ b ω') j) |
            MeasurableSpace.comap (fun ω' ↦ (R ω', Y ω', X ω')) inferInstance] ω = ψ₀ ω j :=
  Iff.rfl

/-- Regularity condition (Appendix Condition B.3): each column of the derivative
$\partial\psi/\partial\beta^{\mathrm{T}}$ admits a representer in the span of `b` on a
neighborhood of `β₀`. -/
@[expose] def DerivativeRepresenterInSieve {Ω 𝓨 𝓧 ι : Type*} {p : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓧] [Fintype ι] (P : Measure Ω) (R : Ω → ℝ)
    (Y : Ω → 𝓨) (X : Ω → 𝓧) (b : Ω → ι → ℝ) (ψ : Ω → (Fin p → ℝ) → (Fin p → ℝ))
    (β₀ : Fin p → ℝ) : Prop :=
  ∃ N ∈ 𝓝 β₀, ∀ β ∈ N, ∀ k : Fin p,
    RepresenterInSieve P R Y X b
      (fun ω j ↦ fderiv ℝ (fun β' ↦ ψ ω β' j) β (Pi.single k 1))

theorem derivativeRepresenterInSieve_def {Ω 𝓨 𝓧 ι : Type*} {p : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓧] [Fintype ι] (P : Measure Ω) (R : Ω → ℝ)
    (Y : Ω → 𝓨) (X : Ω → 𝓧) (b : Ω → ι → ℝ) (ψ : Ω → (Fin p → ℝ) → (Fin p → ℝ))
    (β₀ : Fin p → ℝ) :
    DerivativeRepresenterInSieve P R Y X b ψ β₀ ↔
      ∃ N ∈ 𝓝 β₀, ∀ β ∈ N, ∀ k : Fin p,
        RepresenterInSieve P R Y X b
          (fun ω j ↦ fderiv ℝ (fun β' ↦ ψ ω β' j) β (Pi.single k 1)) :=
  Iff.rfl

/-- Regularity condition (Appendix Condition B.4): finite fourth moments of `a`, `b`, `ψ(β₀)`, and
`δ₀`. -/
@[expose] def FourthMomentsFinite {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (P : Measure Ω) (a b : Ω → ι → ℝ) (ψ₀ δ₀ : Ω → κ → ℝ) : Prop :=
  MemLp a 4 P ∧ MemLp b 4 P ∧ MemLp ψ₀ 4 P ∧ MemLp δ₀ 4 P

theorem fourthMomentsFinite_def {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (P : Measure Ω) (a b : Ω → ι → ℝ) (ψ₀ δ₀ : Ω → κ → ℝ) :
    FourthMomentsFinite P a b ψ₀ δ₀ ↔
      MemLp a 4 P ∧ MemLp b 4 P ∧ MemLp ψ₀ 4 P ∧ MemLp δ₀ 4 P := Iff.rfl

/-- Regularity condition (Appendix Condition B.5): `ψ` is $C^1$ near `β₀` with $L^4$-envelope `D`
and nonsingular complete-data Jacobian `H`. -/
@[expose] def EstimatingFnDifferentiable {Ω : Type*} {p : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (ψ : Ω → (Fin p → ℝ) → (Fin p → ℝ)) (β₀ : Fin p → ℝ) : Prop :=
  ∃ (N : Set (Fin p → ℝ)) (D : Ω → ℝ),
    N ∈ 𝓝 β₀ ∧
    (∀ ω, ContDiffOn ℝ 1 (fun β ↦ ψ ω β) N) ∧
    MemLp D 4 P ∧
    (∀ ω, ∀ β ∈ N, ‖fderiv ℝ (fun β' ↦ ψ ω β') β‖ ≤ D ω) ∧
    IsUnit (Matrix.of fun j k ↦ ∫ ω, fderiv ℝ (fun β' ↦ ψ ω β' j) β₀ (Pi.single k 1) ∂P)

theorem estimatingFnDifferentiable_def {Ω : Type*} {p : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (ψ : Ω → (Fin p → ℝ) → (Fin p → ℝ)) (β₀ : Fin p → ℝ) :
    EstimatingFnDifferentiable P ψ β₀ ↔
      ∃ (N : Set (Fin p → ℝ)) (D : Ω → ℝ),
        N ∈ 𝓝 β₀ ∧
        (∀ ω, ContDiffOn ℝ 1 (fun β ↦ ψ ω β) N) ∧
        MemLp D 4 P ∧
        (∀ ω, ∀ β ∈ N, ‖fderiv ℝ (fun β' ↦ ψ ω β') β‖ ≤ D ω) ∧
        IsUnit (Matrix.of fun j k ↦ ∫ ω, fderiv ℝ (fun β' ↦ ψ ω β' j) β₀ (Pi.single k 1) ∂P) :=
  Iff.rfl

/-- Regularity condition (Appendix Condition B.6): consistency $\hat{\beta}_\lambda \to \beta_0$ in
probability. -/
@[expose] def EstimatorConsistent {Ω E : Type*} [MeasurableSpace Ω] [EDist E]
    (P : Measure Ω) (βHat : ℕ → Ω → E) (β₀ : E) : Prop :=
  TendstoInMeasure P βHat atTop (fun _ ↦ β₀)

theorem estimatorConsistent_def {Ω E : Type*} [MeasurableSpace Ω] [EDist E]
    (P : Measure Ω) (βHat : ℕ → Ω → E) (β₀ : E) :
    EstimatorConsistent P βHat β₀ ↔ TendstoInMeasure P βHat atTop (fun _ ↦ β₀) := Iff.rfl

theorem fourthMomentsFinite_integrable_mul {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] {P : Measure Ω} [IsFiniteMeasure P] {a b : Ω → ι → ℝ} {ψ₀ δ₀ : Ω → κ → ℝ}
    (hmom : FourthMomentsFinite P a b ψ₀ δ₀) (i j : ι) :
    Integrable (fun ω ↦ a ω i * b ω j) P := by
  have hcomp : ∀ {f : Ω → ι → ℝ}, MemLp f 4 P → ∀ k, MemLp (fun ω ↦ f ω k) 2 P :=
    fun {f} hf k ↦
      (hf.mono ((measurable_pi_apply k).comp_aemeasurable hf.aemeasurable |>.aestronglyMeasurable)
        (ae_of_all P fun ω ↦ norm_le_pi_norm (f ω) k)).mono_exponent (by norm_num)
  exact (hcomp hmom.1 i).integrable_mul (hcomp hmom.2.1 j)

end RegularityConditions

/-! ### 3. Population Representer Identity and Coefficient Uniqueness -/

section RepresenterIdentity

private abbrev sigmaYX {Ω 𝓨 𝓧 : Type*} [MeasurableSpace 𝓨] [MeasurableSpace 𝓧]
    (Y : Ω → 𝓨) (X : Ω → 𝓧) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance

private abbrev sigmaZ {Ω 𝓩 : Type*} [MeasurableSpace 𝓩] (Z : Ω → 𝓩) : MeasurableSpace Ω :=
  MeasurableSpace.comap Z inferInstance

private abbrev sigmaYXZ {Ω 𝓨 𝓧 𝓩 : Type*} [MeasurableSpace 𝓨] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓩] (Y : Ω → 𝓨) (X : Ω → 𝓧) (Z : Ω → 𝓩) : MeasurableSpace Ω :=
  sigmaYX Y X ⊔ sigmaZ Z

private abbrev sigmaRYX {Ω 𝓨 𝓧 : Type*} [MeasurableSpace 𝓨] [MeasurableSpace 𝓧]
    (R : Ω → ℝ) (Y : Ω → 𝓨) (X : Ω → 𝓧) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ (R ω, Y ω, X ω)) inferInstance

private lemma integrable_of_ae_eq_zero_or_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {R : Ω → ℝ} (hR : Measurable R)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) : Integrable R P := by
  refine (integrable_const (1 : ℝ)).mono' hR.aestronglyMeasurable ?_
  filter_upwards [hR_bin] with ω hω
  rcases hω with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma integrable_mul_of_ae_eq_zero_or_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R f : Ω → ℝ} (hR : Measurable R) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hf : Integrable f P) : Integrable (fun ω ↦ R ω * f ω) P := by
  refine hf.mono (hR.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hR_bin] with ω hω
  rcases hω with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Under `ShadowExclusion` and binary response `R ∈ {0, 1}`, the conditional expectation of `R`
given `(Y, X, Z)` equals the `(Y, X)`-propensity `P[R | (Y, X)]` a.s. -/
theorem condExp_response_eq_of_shadowExclusion {Ω 𝓨 𝓧 𝓩 : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝓨] [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → 𝓨} {X : Ω → 𝓧} {Z : Ω → 𝓩} {R : Ω → ℝ}
    (hYX : Measurable (fun ω ↦ (Y ω, X ω))) (hZ : Measurable Z) (hR : Measurable R)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) (hExcl : ShadowExclusion P Y X Z R hYX) :
    P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance ⊔
        MeasurableSpace.comap Z inferInstance] =ᵐ[P]
      P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] := by
  change P[R | sigmaYXZ Y X Z] =ᵐ[P] P[R | sigmaYX Y X]
  have hmYX : sigmaYX Y X ≤ _ := hYX.comap_le
  have hmZ : sigmaZ Z ≤ _ := hZ.comap_le
  have hmYXZ : sigmaYXZ Y X Z ≤ _ := sup_le hmYX hmZ
  have hR_int : Integrable R P := integrable_of_ae_eq_zero_or_one hR hR_bin
  have hcond_int : Integrable (P[R | sigmaYX Y X]) P := integrable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmYXZ hR_int (fun _ _ _ ↦ hcond_int.integrableOn)
    ?_ ((stronglyMeasurable_condExp (m := sigmaYX Y X)).mono
      (le_sup_left : sigmaYX Y X ≤ sigmaYXZ Y X Z)).aestronglyMeasurable
    ).symm
  let S_inter : Set (Set Ω) := { u | ∃ B C, MeasurableSet[sigmaYX Y X] B ∧
    MeasurableSet[sigmaZ Z] C ∧ u = B ∩ C }
  have h_gen : sigmaYXZ Y X Z = MeasurableSpace.generateFrom S_inter := by
    refine le_antisymm (sup_le (fun B hB ↦ ?_) (fun C hC ↦ ?_)) (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨B, Set.univ, hB, MeasurableSet.univ, (Set.inter_univ B).symm⟩
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, C, MeasurableSet.univ, hC, (Set.univ_inter C).symm⟩
    · rintro u ⟨B, C, hB, hC, rfl⟩
      exact ((le_sup_left : sigmaYX Y X ≤ sigmaYXZ Y X Z) B hB).inter
        ((le_sup_right : sigmaZ Z ≤ sigmaYXZ Y X Z) C hC)
  have h_pi : IsPiSystem S_inter := by
    rintro _ ⟨B₁, C₁, hB₁, hC₁, rfl⟩ _ ⟨B₂, C₂, hB₂, hC₂, rfl⟩ _
    exact ⟨B₁ ∩ B₂, C₁ ∩ C₂, hB₁.inter hB₂, hC₁.inter hC₂, Set.inter_inter_inter_comm _ _ _ _⟩
  intro s hs _
  induction s, hs using MeasurableSpace.induction_on_inter h_gen h_pi with
  | empty => simp
  | basic u hu =>
    rcases hu with ⟨B, C, hB, ⟨T, hT, rfl⟩, rfl⟩
    let E_R : Set Ω := R ⁻¹' ({1} : Set ℝ)
    have hE_R_meas : MeasurableSet E_R := hR (measurableSet_singleton 1)
    have hC_meas : MeasurableSet (Z ⁻¹' T) := hZ hT
    have hR_ae : R =ᵐ[P] E_R.indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hR_bin] with ω hω
      by_cases h1 : ω ∈ E_R
      · simp [show R ω = 1 from h1, h1]
      · simp [hω.resolve_right h1, h1]
    have hind : P[(Z ⁻¹' T ∩ E_R).indicator (fun _ ↦ (1 : ℝ)) | sigmaYX Y X] =ᵐ[P]
        P[(Z ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) | sigmaYX Y X] *
          P[E_R.indicator (fun _ ↦ (1 : ℝ)) | sigmaYX Y X] :=
      (condIndepFun_iff_condExp_inter_preimage_eq_mul hZ hR).mp hExcl T {1} hT
        (measurableSet_singleton 1)
    have hER_cond : P[E_R.indicator (fun _ ↦ (1 : ℝ)) | sigmaYX Y X] =ᵐ[P]
        P[R | sigmaYX Y X] := condExp_congr_ae hR_ae.symm
    have hC_bound : ∀ᵐ ω ∂P, ‖(Z ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1 :=
      Filter.Eventually.of_forall fun ω ↦ by rw [Set.indicator]; split_ifs <;> simp
    have hpull : P[(Z ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) * P[R | sigmaYX Y X] | sigmaYX Y X] =ᵐ[P]
        P[(Z ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) | sigmaYX Y X] * P[R | sigmaYX Y X] := by
      have hm := condExp_mul_of_stronglyMeasurable_left
        (stronglyMeasurable_condExp (m := sigmaYX Y X))
        (hcond_int.mul_bdd ((integrable_indicator_iff hC_meas).mpr integrableOn_const).1 hC_bound)
        ((integrable_indicator_iff hC_meas).mpr integrableOn_const)
      exact (condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)).trans
        (hm.trans (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _))
    have h_eq : P[(Z ⁻¹' T ∩ E_R).indicator (fun _ ↦ (1 : ℝ)) | sigmaYX Y X] =ᵐ[P]
        P[fun ω ↦ (Z ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω * P[R | sigmaYX Y X] ω |
          sigmaYX Y X] :=
      (hind.trans (EventuallyEq.mul EventuallyEq.rfl hER_cond)).trans hpull.symm
    have hset1 : ∫ ω in B ∩ Z ⁻¹' T, P[R | sigmaYX Y X] ω ∂P =
        ∫ ω in B, (Z ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω * P[R | sigmaYX Y X] ω ∂P := by
      rw [← integral_indicator ((hmYX B hB).inter hC_meas), ← integral_indicator (hmYX B hB)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases h1 : ω ∈ B <;> by_cases h2 : ω ∈ Z ⁻¹' T <;> simp [h1, h2]
    have hset2 : ∫ ω in B ∩ Z ⁻¹' T, R ω ∂P =
        ∫ ω in B, (Z ⁻¹' T ∩ E_R).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      rw [← integral_indicator ((hmYX B hB).inter hC_meas), ← integral_indicator (hmYX B hB)]
      refine integral_congr_ae (hR_ae.mono fun ω hω ↦ ?_)
      by_cases h1 : ω ∈ B <;> by_cases h2 : ω ∈ Z ⁻¹' T <;> by_cases h3 : ω ∈ E_R <;>
        simp [h1, h2, h3, hω]
    rw [hset1, hset2, ← setIntegral_condExp hmYX
      (hcond_int.bdd_mul ((stronglyMeasurable_const.indicator hC_meas).aestronglyMeasurable.mono
        le_rfl) hC_bound) hB,
      ← setIntegral_condExp hmYX ((integrable_indicator_iff (hC_meas.inter hE_R_meas)).mpr
        integrableOn_const) hB]
    exact setIntegral_congr_ae (hmYX B hB) (by filter_upwards [h_eq.symm] with ω hω _ using hω)
  | compl s hs ih =>
    have h_univ : ∫ ω, P[R | sigmaYX Y X] ω ∂P = ∫ ω, R ω ∂P := integral_condExp hmYX
    have hs' : MeasurableSet s := hmYXZ s hs
    rw [setIntegral_compl hs' hcond_int, setIntegral_compl hs' hR_int, h_univ,
      ih (measure_lt_top P s)]
  | iUnion f hdisj hf ih =>
    have hf' : ∀ n, MeasurableSet (f n) := fun n ↦ hmYXZ (f n) (hf n)
    rw [integral_iUnion hf' hdisj hcond_int.integrableOn,
      integral_iUnion hf' hdisj hR_int.integrableOn]
    exact tsum_congr fun n ↦ ih n (measure_lt_top P (f n))

/-- **Population representer identity** (eq. (15)): if `δ₀` is `(Y, X, Z)`-measurable,
`ψ₀` is `(Y, X)`-measurable, `P[R | (Y, X, Z)] = P[R | (Y, X)] > 0` a.s., and `E[δ₀ | R=1, X, Y]
= ψ₀` a.s., then `P[δ₀ | Y, X] = ψ₀` a.s. and `E[R ψ₀ + (1 - R) δ₀] = E[ψ₀]`. -/
theorem integral_representer_eq_of_condExp {Ω 𝓨 𝓧 𝓩 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → 𝓨} {X : Ω → 𝓧} {Z : Ω → 𝓩} {R : Ω → ℝ}
    {ψ₀ δ₀ : Ω → ℝ}
    (hYX : Measurable (fun ω ↦ (Y ω, X ω))) (hZ : Measurable Z) (hR : Measurable R)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hπ : P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance ⊔
        MeasurableSpace.comap Z inferInstance] =ᵐ[P]
      P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance])
    (hπ_pos : ∀ᵐ ω ∂P,
      0 < P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] ω)
    (hψ_meas : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] ψ₀)
    (hδ_meas : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance ⊔
      MeasurableSpace.comap Z inferInstance] δ₀)
    (hψ_int : Integrable ψ₀ P) (hδ_int : Integrable δ₀ P)
    (hrep : ∀ᵐ ω ∂P, R ω = 1 →
      P[δ₀ | MeasurableSpace.comap (fun ω' ↦ (R ω', Y ω', X ω')) inferInstance] ω = ψ₀ ω) :
    P[δ₀ | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] =ᵐ[P] ψ₀ ∧
      ∫ ω, R ω * ψ₀ ω + (1 - R ω) * δ₀ ω ∂P = ∫ ω, ψ₀ ω ∂P := by
  change P[δ₀ | sigmaYX Y X] =ᵐ[P] ψ₀ ∧ _
  have hmYX : sigmaYX Y X ≤ _ := hYX.comap_le
  have hmZ : sigmaZ Z ≤ _ := hZ.comap_le
  have hmYXZ : sigmaYXZ Y X Z ≤ _ := sup_le hmYX hmZ
  have hRYX : Measurable (fun ω ↦ (R ω, Y ω, X ω)) := hR.prodMk hYX
  have hmRYX : sigmaRYX R Y X ≤ _ := hRYX.comap_le
  have hR_int : Integrable R P := integrable_of_ae_eq_zero_or_one hR hR_bin
  have hRδ_int : Integrable (fun ω ↦ R ω * δ₀ ω) P :=
    integrable_mul_of_ae_eq_zero_or_one hR hR_bin hδ_int
  have hRψ_int : Integrable (fun ω ↦ R ω * ψ₀ ω) P :=
    integrable_mul_of_ae_eq_zero_or_one hR hR_bin hψ_int
  have hπ_sm : AEStronglyMeasurable (P[R | sigmaYX Y X]) P :=
    ((stronglyMeasurable_condExp (m := sigmaYX Y X)).mono hmYX).aestronglyMeasurable
  have hπ_bdd : ∀ᵐ ω ∂P, ‖P[R | sigmaYX Y X] ω‖ ≤ 1 := by
    have h0 : (0 : Ω → ℝ) ≤ᵐ[P] P[R | sigmaYX Y X] :=
      condExp_nonneg (hR_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h])
    have h1 : P[R | sigmaYX Y X] ≤ᵐ[P] (fun _ ↦ (1 : ℝ)) :=
      (condExp_mono hR_int (integrable_const (1 : ℝ))
        (hR_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h])).trans_eq
        (Filter.EventuallyEq.of_eq (condExp_const (μ := P) hmYX (1 : ℝ)))
    filter_upwards [h0, h1] with ω h0ω h1ω
    exact Real.norm_of_nonneg h0ω |>.trans_le h1ω
  have h_drop_R : ∀ (f : Ω → ℝ), StronglyMeasurable[sigmaYXZ Y X Z] f → Integrable f P →
      ∫ ω, f ω * R ω ∂P = ∫ ω, f ω * P[R | sigmaYX Y X] ω ∂P := by
    intro f hf hf_int
    have hfR_int : Integrable (fun ω ↦ f ω * R ω) P :=
      (integrable_mul_of_ae_eq_zero_or_one hR hR_bin hf_int).congr
        (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := sigmaYXZ Y X Z) hf hfR_int hR_int
    rw [← integral_condExp hmYXZ]
    exact integral_congr_ae (h1.trans (EventuallyEq.mul EventuallyEq.rfl hπ))
  have h_ind_mul : ∀ (B : Set Ω) (f g : Ω → ℝ),
      (fun ω ↦ B.indicator (fun ω' ↦ g ω' * f ω') ω) = fun ω ↦ B.indicator f ω * g ω := by
    intro B f g; ext ω; by_cases hω : ω ∈ B <;> simp [hω, mul_comm]
  have h_set_eq : ∀ B : Set Ω, MeasurableSet[sigmaYX Y X] B →
      ∫ ω in B, P[R | sigmaYX Y X] ω * P[δ₀ | sigmaYX Y X] ω ∂P =
        ∫ ω in B, P[R | sigmaYX Y X] ω * ψ₀ ω ∂P := by
    intro B hB
    have hB_meas : MeasurableSet B := hmYX B hB
    have hB_RYX : MeasurableSet[sigmaRYX R Y X] B := by
      rcases hB with ⟨T, hT, rfl⟩
      exact ⟨Set.univ ×ˢ T, MeasurableSet.univ.prod hT, by ext ω; simp⟩
    have hR1_RYX : MeasurableSet[sigmaRYX R Y X] (R ⁻¹' {1}) :=
      ⟨({1} : Set ℝ) ×ˢ Set.univ, (measurableSet_singleton 1).prod MeasurableSet.univ,
        by ext ω; simp⟩
    have h_ind_R : ∀ (f : Ω → ℝ), ∫ ω in B, R ω * f ω ∂P = ∫ ω in B ∩ R ⁻¹' {1}, f ω ∂P := by
      intro f
      rw [← integral_indicator hB_meas,
        ← integral_indicator (hB_meas.inter (hR (measurableSet_singleton 1)))]
      refine integral_congr_ae (hR_bin.mono fun ω hω ↦ ?_)
      rcases hω with h0 | h1
      · by_cases hBω : ω ∈ B <;> simp [hBω, h0]
      · by_cases hBω : ω ∈ B <;> simp [hBω, h1]
    have hLHS : ∫ ω in B, P[R | sigmaYX Y X] ω * P[δ₀ | sigmaYX Y X] ω ∂P =
        ∫ ω in B, R ω * δ₀ ω ∂P := by
      have hpull := condExp_mul_of_stronglyMeasurable_left
        (stronglyMeasurable_condExp (m := sigmaYX Y X)) (hδ_int.bdd_mul hπ_sm hπ_bdd) hδ_int
      have hLHS1 : ∫ ω in B, P[R | sigmaYX Y X] ω * P[δ₀ | sigmaYX Y X] ω ∂P =
          ∫ ω in B, P[fun ω ↦ P[R | sigmaYX Y X] ω * δ₀ ω | sigmaYX Y X] ω ∂P :=
        (setIntegral_congr_ae hB_meas (hpull.mono fun ω hω _ ↦ hω)).symm
      rw [hLHS1, setIntegral_condExp hmYX (hδ_int.bdd_mul hπ_sm hπ_bdd) hB,
        ← integral_indicator hB_meas, ← integral_indicator hB_meas, h_ind_mul, h_ind_mul]
      exact (h_drop_R (B.indicator δ₀) (hδ_meas.indicator ((le_sup_left : sigmaYX Y X ≤
        sigmaYXZ Y X Z) B hB)) (hδ_int.indicator hB_meas)).symm
    have hMID : ∫ ω in B, R ω * δ₀ ω ∂P = ∫ ω in B, R ω * ψ₀ ω ∂P := by
      rw [h_ind_R δ₀, h_ind_R ψ₀, ← setIntegral_condExp hmRYX hδ_int (hB_RYX.inter hR1_RYX)]
      refine setIntegral_congr_ae (hB_meas.inter (hR (measurableSet_singleton 1))) ?_
      filter_upwards [hrep] with ω hω hmem
      exact hω hmem.2
    have hRHS : ∫ ω in B, R ω * ψ₀ ω ∂P =
        ∫ ω in B, P[R | sigmaYX Y X] ω * ψ₀ ω ∂P := by
      rw [← integral_indicator hB_meas, ← integral_indicator hB_meas, h_ind_mul, h_ind_mul]
      exact h_drop_R (B.indicator ψ₀) ((hψ_meas.mono le_sup_left).indicator
        ((le_sup_left : sigmaYX Y X ≤ sigmaYXZ Y X Z) B hB)) (hψ_int.indicator hB_meas)
    exact (hLHS.trans hMID).trans hRHS
  have hprod_ae : (fun ω ↦ P[R | sigmaYX Y X] ω * P[δ₀ | sigmaYX Y X] ω) =ᵐ[P]
      fun ω ↦ P[R | sigmaYX Y X] ω * ψ₀ ω := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hmYX
      (fun _ _ _ ↦ ((integrable_condExp : Integrable (P[δ₀ | sigmaYX Y X]) P).bdd_mul
        hπ_sm hπ_bdd).integrableOn)
      (fun _ _ _ ↦ (hψ_int.bdd_mul hπ_sm hπ_bdd).integrableOn)
      (fun s hs _ ↦ h_set_eq s hs)
      ((stronglyMeasurable_condExp (m := sigmaYX Y X)).mul
        (stronglyMeasurable_condExp (m := sigmaYX Y X))).aestronglyMeasurable
      ((stronglyMeasurable_condExp (m := sigmaYX Y X)).mul hψ_meas).aestronglyMeasurable
  have hcond_ae : P[δ₀ | sigmaYX Y X] =ᵐ[P] ψ₀ := by
    filter_upwards [hprod_ae, hπ_pos] with ω hω hpos
    exact mul_left_cancel₀ hpos.ne' hω
  refine ⟨hcond_ae, ?_⟩
  have hRδ_eq : ∫ ω, R ω * δ₀ ω ∂P = ∫ ω, R ω * ψ₀ ω ∂P := by
    have hswap : ∀ f g : Ω → ℝ, ∫ ω, f ω * g ω ∂P = ∫ ω, g ω * f ω ∂P := fun f g ↦
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
    have hpull : P[fun ω ↦ P[R | sigmaYX Y X] ω * δ₀ ω | sigmaYX Y X] =ᵐ[P]
        fun ω ↦ P[R | sigmaYX Y X] ω * P[δ₀ | sigmaYX Y X] ω :=
      condExp_mul_of_stronglyMeasurable_left
        (stronglyMeasurable_condExp (m := sigmaYX Y X)) (hδ_int.bdd_mul hπ_sm hπ_bdd) hδ_int
    rw [hswap R δ₀, h_drop_R δ₀ hδ_meas hδ_int, hswap R ψ₀,
      h_drop_R ψ₀ (hψ_meas.mono le_sup_left) hψ_int, hswap δ₀ _, hswap ψ₀ _,
      ← integral_condExp hmYX, integral_congr_ae hpull]
    exact integral_congr_ae (EventuallyEq.mul EventuallyEq.rfl hcond_ae)
  have hδ_eq : ∫ ω, δ₀ ω ∂P = ∫ ω, ψ₀ ω ∂P := by
    rw [← integral_condExp hmYX, integral_congr_ae hcond_ae]
  have hsplit : (fun ω ↦ R ω * ψ₀ ω + (1 - R ω) * δ₀ ω) =
      fun ω ↦ (fun ω' ↦ R ω' * ψ₀ ω') ω + (δ₀ - fun ω' ↦ R ω' * δ₀ ω') ω := by
    ext ω; dsimp only [Pi.sub_apply]; ring
  rw [hsplit, integral_add hRψ_int (hδ_int.sub hRδ_int)]
  dsimp only [Pi.sub_apply]
  rw [integral_sub hδ_int hRδ_int, hRδ_eq, hδ_eq]
  ring

/-- **Population representer identity under `ShadowExclusion`** (eq. (15)). -/
theorem integral_representer_eq_of_shadowExclusion {Ω 𝓨 𝓧 𝓩 : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝓨] [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → 𝓨} {X : Ω → 𝓧} {Z : Ω → 𝓩} {R : Ω → ℝ}
    {ψ₀ δ₀ : Ω → ℝ}
    (hYX : Measurable (fun ω ↦ (Y ω, X ω))) (hZ : Measurable Z) (hR : Measurable R)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) (hExcl : ShadowExclusion P Y X Z R hYX)
    (hπ_pos : ∀ᵐ ω ∂P,
      0 < P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] ω)
    (hψ_meas : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] ψ₀)
    (hδ_meas : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance ⊔
      MeasurableSpace.comap Z inferInstance] δ₀)
    (hψ_int : Integrable ψ₀ P) (hδ_int : Integrable δ₀ P)
    (hrep : ∀ᵐ ω ∂P, R ω = 1 →
      P[δ₀ | MeasurableSpace.comap (fun ω' ↦ (R ω', Y ω', X ω')) inferInstance] ω = ψ₀ ω) :
    P[δ₀ | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] =ᵐ[P] ψ₀ ∧
      ∫ ω, R ω * ψ₀ ω + (1 - R ω) * δ₀ ω ∂P = ∫ ω, ψ₀ ω ∂P :=
  integral_representer_eq_of_condExp hYX hZ hR hR_bin
    (condExp_response_eq_of_shadowExclusion hYX hZ hR hR_bin hExcl)
    hπ_pos hψ_meas hδ_meas hψ_int hδ_int hrep

/-- Uniqueness of sieve representer coefficients: if `C` solves the representer conditional
expectation equation and `M = designMatrix P R a b` is nonsingular, then
`C = representerCoeff P R a b ψ β₀`. -/
theorem representerCoeff_eq_of_repEq {Ω 𝓨 𝓧 ι κ B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓧] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {R : Ω → ℝ} {Y : Ω → 𝓨} {X : Ω → 𝓧}
    {a b : Ω → ι → ℝ} {ψ : Ω → B → κ → ℝ} {β₀ : B} {C : Matrix ι κ ℝ}
    (hR : Measurable R) (hYX : Measurable (fun ω ↦ (Y ω, X ω)))
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha_meas : ∀ i, StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance]
      (fun ω ↦ a ω i))
    (hab_int : ∀ i k, Integrable (fun ω ↦ R ω * a ω i * b ω k) P)
    (hC_int : ∀ j, Integrable (fun ω ↦ (Cᵀ *ᵥ b ω) j) P)
    (hRaC_int : ∀ i j, Integrable (fun ω ↦ R ω * a ω i * (Cᵀ *ᵥ b ω) j) P)
    (hC_rep : ∀ j, ∀ᵐ ω ∂P, R ω = 1 →
      P[(fun ω' ↦ (Cᵀ *ᵥ b ω') j) |
        MeasurableSpace.comap (fun ω' ↦ (R ω', Y ω', X ω')) inferInstance] ω = ψ ω β₀ j)
    (hM : NonSingularDesign (designMatrix P R a b)) :
    C = representerCoeff P R a b ψ β₀ := by
  let hRYX : Measurable (fun ω ↦ (R ω, Y ω, X ω)) := hR.prodMk hYX
  have hmRYX : sigmaRYX R Y X ≤ _ := hRYX.comap_le
  have hmYX_RYX : sigmaYX Y X ≤ sigmaRYX R Y X := by
    rintro s ⟨T, hT, rfl⟩
    exact ⟨Set.univ ×ˢ T, MeasurableSet.univ.prod hT, by ext ω; simp⟩
  have hMC : designMatrix P R a b * C = rhsMatrix P R a ψ β₀ := by
    ext i j
    rw [Matrix.mul_apply, rhsMatrix_apply]
    have hsum : ∑ k : ι, designMatrix P R a b i k * C k j =
        ∫ ω, (R ω * a ω i) * (Cᵀ *ᵥ b ω) j ∂P := by
      have hterm : ∀ k : ι, designMatrix P R a b i k * C k j =
          ∫ ω, (R ω * a ω i * b ω k) * C k j ∂P := fun k ↦ by
        rw [designMatrix_apply, integral_mul_const]
      simp_rw [hterm]
      rw [← integral_finsetSum Finset.univ fun k _ ↦ (hab_int i k).mul_const (C k j)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, ← integral_condExp hmRYX]
    have hRa_sm : StronglyMeasurable[sigmaRYX R Y X] (fun ω ↦ R ω * a ω i) :=
      (measurable_fst.comp (comap_measurable _)).stronglyMeasurable.mul
        ((ha_meas i).mono hmYX_RYX)
    have hpull : P[(fun ω ↦ R ω * a ω i * (Cᵀ *ᵥ b ω) j) | sigmaRYX R Y X] =ᵐ[P]
        fun ω ↦ (R ω * a ω i) * P[(fun ω' ↦ (Cᵀ *ᵥ b ω') j) | sigmaRYX R Y X] ω :=
      condExp_mul_of_stronglyMeasurable_left (m := sigmaRYX R Y X) hRa_sm (hRaC_int i j) (hC_int j)
    rw [integral_congr_ae hpull]
    refine integral_congr_ae ?_
    filter_upwards [hR_bin, hC_rep j] with ω hω hrepω
    rcases hω with h0 | h1
    · simp [h0]
    · have hr1 : P[(fun ω' ↦ (Cᵀ *ᵥ b ω') j) | sigmaRYX R Y X] ω = ψ ω β₀ j := hrepω h1
      rw [h1, hr1, one_mul]
  rw [representerCoeff_def, ← hMC, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((designMatrix P R a b).isUnit_iff_isUnit_det.mp hM), Matrix.one_mul]

end RepresenterIdentity

end Papers.arxiv_2610_14695

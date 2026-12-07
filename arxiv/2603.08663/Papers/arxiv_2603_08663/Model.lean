module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyin Ma, Xinxin Zhang, "Optimal Savings
   under Transition Uncertainty and Learning Dynamics", arXiv:2603.08663 (v1),
   https://arxiv.org/abs/2603.08663. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08663.UtilityAndBeliefs
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Bayesian Optimal Savings Model under Transition Uncertainty

Formalizes the primitives, assumptions, function spaces, time iteration operators, and canonical
Markov trajectory law for the optimal consumption and savings problem under transition uncertainty
and Bayesian learning (`arXiv:2603.08663v1`).

## Main declarations

* `Papers.arxiv_2603_08663.SavingsModel`: exogenous Markov state space, candidate transition
  matrices, innovation distribution, period utility, and discounting, return, and income maps.
* `Papers.arxiv_2603_08663.SavingsModel.FiniteExpectationAssump`,
  `Papers.arxiv_2603_08663.SavingsModel.ExpectedMonotoneAssump`, and
  `Papers.arxiv_2603_08663.SavingsModel.UniformSpectralAssump`: Assumptions 2.2 and 2.3.
* `Papers.arxiv_2603_08663.SavingsModel.CandidatePolicy` and
  `Papers.arxiv_2603_08663.SavingsModel.ConjugateFn`: candidate consumption policy space `(𝒞, ρ)`
  and conjugate marginal-utility space `(ℋ, d)`.
* `Papers.arxiv_2603_08663.SavingsModel.timeIterRaw` and
  `Papers.arxiv_2603_08663.SavingsModel.conjIterRaw`: raw time iteration operator `T` and
  conjugate operator `T̃`.
* `Papers.arxiv_2603_08663.SavingsModel.pathLaw`,
  `Papers.arxiv_2603_08663.SavingsModel.finiteHorizonUtility`,
  `Papers.arxiv_2603_08663.SavingsModel.Overtakes`,
  `Papers.arxiv_2603_08663.SavingsModel.EulerCondition`, and
  `Papers.arxiv_2603_08663.SavingsModel.TransversalityCondition`: trajectory law,
  finite-horizon objective, overtaking criterion, first-order and transversality conditions.
-/

public section

open Convexity Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2603_08663

/-! ## Model Primitives and Regularity Assumptions -/

/-- Primitives of the optimal savings model under transition uncertainty and Bayesian learning:
finite partially ordered exogenous state space `Z`, `N` candidate Markov transition matrices `P`,
innovation space `(E, π)`, period utility `u`, and measurable nonnegative discounting `β`, gross
return `R`, and nonfinancial income `Y`. -/
structure SavingsModel (Z : Type*) (N : ℕ) (E : Type*)
    [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E] where
  /-- Candidate transition matrices `{P_1, …, P_N}` on `Z`. -/
  P : Fin N → Matrix Z Z ℝ
  /-- Each candidate transition matrix is row-stochastic. -/
  stochastic_P : ∀ i, ProbabilityTheory.IsStochasticMatrix (P i)
  /-- Marginal probability distribution `π` of the i.i.d. innovations `ε_t`. -/
  π : Measure E
  /-- `π` is a probability measure. -/
  prob_π : IsProbabilityMeasure π
  /-- Period utility function `u`. -/
  u : UtilityFn
  /-- Period discount factor `β(z, ε)`. -/
  β : Z → E → ℝ
  /-- Gross return on wealth `R(z, ε)`. -/
  R : Z → E → ℝ
  /-- Nonfinancial income `Y(z, ε)`. -/
  Y : Z → E → ℝ
  /-- Measurability of `β` in `ε`. -/
  measurable_β : ∀ z, Measurable (β z)
  /-- Measurability of `R` in `ε`. -/
  measurable_R : ∀ z, Measurable (R z)
  /-- Measurability of `Y` in `ε`. -/
  measurable_Y : ∀ z, Measurable (Y z)
  /-- Nonnegativity of `β`. -/
  nonneg_β : ∀ z ε, 0 ≤ β z ε
  /-- Nonnegativity of `R`. -/
  nonneg_R : ∀ z ε, 0 ≤ R z ε
  /-- Nonnegativity of `Y`. -/
  nonneg_Y : ∀ z ε, 0 ≤ Y z ε

namespace SavingsModel

section Primitives

variable {Z : Type*} {N : ℕ} {E : Type*}
  [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]
  (M : SavingsModel Z N E)

scoped instance instIsProbabilityMeasurePi : IsProbabilityMeasure M.π := M.prob_π

/-- Expected discounted gross return entry `D_α(z) = 𝔼_z[β R^α]` for `α ∈ {0, 1}`. -/
@[expose] noncomputable def diagEntry (α : Fin 2) (z : Z) : ℝ :=
  if α = 0 then ∫ ε, M.β z ε ∂M.π else ∫ ε, M.β z ε * M.R z ε ∂M.π

lemma diagEntry_def (α : Fin 2) (z : Z) :
    M.diagEntry α z = if α = 0 then ∫ ε, M.β z ε ∂M.π else ∫ ε, M.β z ε * M.R z ε ∂M.π := rfl

@[simp]
lemma diagEntry_zero (z : Z) : M.diagEntry 0 z = ∫ ε, M.β z ε ∂M.π := rfl

@[simp]
lemma diagEntry_one (z : Z) : M.diagEntry 1 z = ∫ ε, M.β z ε * M.R z ε ∂M.π := by
  simp [diagEntry]

lemma diagEntry_nonneg (α : Fin 2) (z : Z) : 0 ≤ M.diagEntry α z := by
  rw [diagEntry_def]
  split_ifs
  · exact integral_nonneg fun ε ↦ M.nonneg_β z ε
  · exact integral_nonneg fun ε ↦ mul_nonneg (M.nonneg_β z ε) (M.nonneg_R z ε)

/-- Diagonal matrix `D_α = diag{𝔼_{z_1}[β R^α], …, 𝔼_{z_M}[β R^α]}` for `α ∈ {0, 1}`. -/
@[expose] noncomputable def diagMat (α : Fin 2) : Matrix Z Z ℝ := by
  classical
  exact Matrix.diagonal (M.diagEntry α)

@[simp]
lemma diagMat_apply_self (α : Fin 2) (z : Z) : M.diagMat α z z = M.diagEntry α z := by
  classical
  simp [diagMat]

@[simp]
lemma diagMat_apply_ne (α : Fin 2) {z z' : Z} (h : z ≠ z') : M.diagMat α z z' = 0 := by
  classical
  simp [diagMat, h]

/-- Candidate operator matrix `K_i^α = P_i D_α`. -/
@[expose] noncomputable def candidateKernelMat (i : Fin N) (α : Fin 2) : Matrix Z Z ℝ :=
  M.P i * M.diagMat α

lemma candidateKernelMat_def (i : Fin N) (α : Fin 2) :
    M.candidateKernelMat i α = M.P i * M.diagMat α := rfl

/-- Subjective operator matrix `K_θ^α = P_θ D_α`. -/
@[expose] noncomputable def subjectiveKernelMat (θ : StdSimplex ℝ (Fin N)) (α : Fin 2) :
    Matrix Z Z ℝ :=
  subjectiveTransition M.P θ * M.diagMat α

lemma subjectiveKernelMat_def (θ : StdSimplex ℝ (Fin N)) (α : Fin 2) :
    M.subjectiveKernelMat θ α = subjectiveTransition M.P θ * M.diagMat α := rfl

lemma mulVec_diagMat (α : Fin 2) (h : Z → ℝ) (z : Z) :
    (M.diagMat α *ᵥ h) z = M.diagEntry α z * h z := by
  classical
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single z ?_ ?_).trans ?_
  · intro b _ hb
    rw [M.diagMat_apply_ne α hb.symm, zero_mul]
  · intro hz
    exact absurd (Finset.mem_univ z) hz
  · rw [M.diagMat_apply_self]

lemma mulVec_candidateKernelMat (i : Fin N) (α : Fin 2) (h : Z → ℝ) (z : Z) :
    (M.candidateKernelMat i α *ᵥ h) z = ∑ z', M.P i z z' * (M.diagEntry α z' * h z') := by
  rw [candidateKernelMat_def, ← Matrix.mulVec_mulVec]
  simp_rw [Matrix.mulVec, dotProduct, M.mulVec_diagMat]

lemma mulVec_subjectiveKernelMat (θ : StdSimplex ℝ (Fin N)) (α : Fin 2) (h : Z → ℝ) (z : Z) :
    (M.subjectiveKernelMat θ α *ᵥ h) z =
      ∑ z', subjectiveTransition M.P θ z z' * (M.diagEntry α z' * h z') := by
  rw [subjectiveKernelMat_def, ← Matrix.mulVec_mulVec]
  simp_rw [Matrix.mulVec, dotProduct, M.mulVec_diagMat]

/-- Expected-return-monotone regularity assumption on `(β, R, Y)`, differing from
`FiniteExpectationAssump` (Assumption 2.2) only by replacing pointwise monotonicity `mono_β, mono_R`
with monotonicity of the expected diagonal entries `D_α(z) = 𝔼_z[β R^α]`. -/
structure ExpectedMonotoneAssump : Prop where
  /-- Strict positivity of `β(z, ε)`. -/
  pos_β : ∀ z ε, 0 < M.β z ε
  /-- Strict positivity of `R(z, ε)`. -/
  pos_R : ∀ z ε, 0 < M.R z ε
  /-- Monotonicity of expected discounted returns `D_α(z) = 𝔼_z[β R^α]` in `z`. -/
  diagEntry_mono : ∀ α : Fin 2, Monotone (M.diagEntry α)
  /-- Finite expected discount factor `𝔼_z[β] < ∞`. -/
  integrable_β : ∀ z, Integrable (fun ε ↦ M.β z ε) M.π
  /-- Finite expected discounted return `𝔼_z[β R] < ∞`. -/
  integrable_βR : ∀ z, Integrable (fun ε ↦ M.β z ε * M.R z ε) M.π
  /-- Finite expected discounted nonfinancial income `𝔼_z[β Y] < ∞`. -/
  integrable_βY : ∀ z, Integrable (fun ε ↦ M.β z ε * M.Y z ε) M.π
  /-- Finite expected discounted marginal utility of income `𝔼_z[β u'_+(Y)] < ∞`. -/
  lintegral_β_marginalY_lt_top :
    ∀ z, (∫⁻ ε, ENNReal.ofReal (M.β z ε) * M.u.marginal (M.Y z ε) ∂M.π) < ⊤
  /-- Finite expected discounted return-weighted marginal utility `𝔼_z[β R u'_+(Y)] < ∞`. -/
  lintegral_βR_marginalY_lt_top :
    ∀ z, (∫⁻ ε, ENNReal.ofReal (M.β z ε * M.R z ε) * M.u.marginal (M.Y z ε) ∂M.π) < ⊤

theorem ExpectedMonotoneAssump.diagEntry_pos {M : SavingsModel Z N E}
    (hfin : M.ExpectedMonotoneAssump) (α : Fin 2) (z : Z) : 0 < M.diagEntry α z := by
  let _ := M.prob_π
  rw [diagEntry_def]
  split_ifs
  · have hpos_lint : 0 < ∫⁻ ε, ENNReal.ofReal (M.β z ε) ∂M.π := by
      refine (lintegral_pos_iff_support
        (ENNReal.continuous_ofReal.measurable.comp (M.measurable_β z))).mpr ?_
      have hsupp : Function.support (ENNReal.ofReal ∘ M.β z) = Set.univ := by
        ext ε
        simp [hfin.pos_β z ε]
      rw [hsupp]
      simp
    rw [← ofReal_integral_eq_lintegral_ofReal (hfin.integrable_β z)
      (ae_of_all M.π (M.nonneg_β z))] at hpos_lint
    exact ENNReal.ofReal_pos.mp hpos_lint
  · have hpos_lint : 0 < ∫⁻ ε, ENNReal.ofReal (M.β z ε * M.R z ε) ∂M.π := by
      refine (lintegral_pos_iff_support
        (ENNReal.continuous_ofReal.measurable.comp ((M.measurable_β z).mul (M.measurable_R z)))).mpr
        ?_
      have hsupp : Function.support (ENNReal.ofReal ∘ (M.β z * M.R z)) = Set.univ := by
        ext ε
        simp [hfin.pos_β z ε, hfin.pos_R z ε]
      rw [hsupp]
      simp
    rw [← ofReal_integral_eq_lintegral_ofReal (hfin.integrable_βR z)
      (ae_of_all M.π fun ε ↦ mul_nonneg (M.nonneg_β z ε) (M.nonneg_R z ε))] at hpos_lint
    exact ENNReal.ofReal_pos.mp hpos_lint

theorem ExpectedMonotoneAssump.ae_income_pos {M : SavingsModel Z N E}
    (hfin : M.ExpectedMonotoneAssump) (htop : M.u.marginalAtZero = ⊤) (z : Z) :
    ∀ᵐ ε ∂M.π, 0 < M.Y z ε := by
  have hm : Measurable (fun ε ↦ ENNReal.ofReal (M.β z ε) * M.u.marginal (M.Y z ε)) :=
    (ENNReal.continuous_ofReal.measurable.comp (M.measurable_β z)).mul
      (M.u.marginal_antitone.measurable.comp (M.measurable_Y z))
  filter_upwards [ae_lt_top' hm.aemeasurable (hfin.lintegral_β_marginalY_lt_top z).ne] with ε hlt
  by_contra! hle
  rw [M.u.marginal_of_nonpos hle, htop] at hlt
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (M.β z ε) :=
    ENNReal.ofReal_pos.mpr (hfin.pos_β z ε)
  rw [ENNReal.mul_top hpos.ne'] at hlt
  exact (lt_irrefl ⊤) hlt

/-- Positivity, monotonicity in `z`, and finite expectations assumption on `(β, R, Y)`
(Assumption 2.2, `ifp_bayes.tex:481–490`). -/
structure FiniteExpectationAssump : Prop where
  /-- Strict positivity of `β(z, ε)`. -/
  pos_β : ∀ z ε, 0 < M.β z ε
  /-- Strict positivity of `R(z, ε)`. -/
  pos_R : ∀ z ε, 0 < M.R z ε
  /-- Monotonicity of `β(z, ε)` in `z`. -/
  mono_β : ∀ ε, Monotone (fun z ↦ M.β z ε)
  /-- Monotonicity of `R(z, ε)` in `z`. -/
  mono_R : ∀ ε, Monotone (fun z ↦ M.R z ε)
  /-- Finite expected discount factor `𝔼_z[β] < ∞`. -/
  integrable_β : ∀ z, Integrable (fun ε ↦ M.β z ε) M.π
  /-- Finite expected discounted return `𝔼_z[β R] < ∞`. -/
  integrable_βR : ∀ z, Integrable (fun ε ↦ M.β z ε * M.R z ε) M.π
  /-- Finite expected discounted nonfinancial income `𝔼_z[β Y] < ∞`. -/
  integrable_βY : ∀ z, Integrable (fun ε ↦ M.β z ε * M.Y z ε) M.π
  /-- Finite expected discounted marginal utility of income `𝔼_z[β u'_+(Y)] < ∞`. -/
  lintegral_β_marginalY_lt_top :
    ∀ z, (∫⁻ ε, ENNReal.ofReal (M.β z ε) * M.u.marginal (M.Y z ε) ∂M.π) < ⊤
  /-- Finite expected discounted return-weighted marginal utility `𝔼_z[β R u'_+(Y)] < ∞`. -/
  lintegral_βR_marginalY_lt_top :
    ∀ z, (∫⁻ ε, ENNReal.ofReal (M.β z ε * M.R z ε) * M.u.marginal (M.Y z ε) ∂M.π) < ⊤

theorem FiniteExpectationAssump.diagEntry_mono {M : SavingsModel Z N E}
    (hfin : M.FiniteExpectationAssump) (α : Fin 2) : Monotone (M.diagEntry α) := by
  intro z₁ z₂ hz
  rw [diagEntry_def, diagEntry_def]
  split_ifs
  · exact integral_mono (hfin.integrable_β z₁) (hfin.integrable_β z₂) (fun ε ↦ hfin.mono_β ε hz)
  · exact integral_mono (hfin.integrable_βR z₁) (hfin.integrable_βR z₂) fun ε ↦
      mul_le_mul (hfin.mono_β ε hz) (hfin.mono_R ε hz) (M.nonneg_R z₁ ε) (M.nonneg_β z₂ ε)

theorem FiniteExpectationAssump.toExpectedMonotoneAssump {M : SavingsModel Z N E}
    (hfin : M.FiniteExpectationAssump) : M.ExpectedMonotoneAssump where
  pos_β := hfin.pos_β
  pos_R := hfin.pos_R
  diagEntry_mono := hfin.diagEntry_mono
  integrable_β := hfin.integrable_β
  integrable_βR := hfin.integrable_βR
  integrable_βY := hfin.integrable_βY
  lintegral_β_marginalY_lt_top := hfin.lintegral_β_marginalY_lt_top
  lintegral_βR_marginalY_lt_top := hfin.lintegral_βR_marginalY_lt_top

theorem FiniteExpectationAssump.diagEntry_pos {M : SavingsModel Z N E}
    (hfin : M.FiniteExpectationAssump) (α : Fin 2) (z : Z) : 0 < M.diagEntry α z :=
  hfin.toExpectedMonotoneAssump.diagEntry_pos α z

theorem FiniteExpectationAssump.ae_income_pos {M : SavingsModel Z N E}
    (hfin : M.FiniteExpectationAssump) (htop : M.u.marginalAtZero = ⊤) (z : Z) :
    ∀ᵐ ε ∂M.π, 0 < M.Y z ε :=
  hfin.toExpectedMonotoneAssump.ae_income_pos htop z

/-- Uniform spectral radius stability assumption: there exists an
irreducible monotone stochastic matrix `P*` dominating every candidate matrix `P_i` in
first-order stochastic dominance with `r(P* D_α) < 1` for `α ∈ {0, 1}`. -/
@[expose] def UniformSpectralAssump : Prop :=
  ∃ PStar : Matrix Z Z ℝ,
    ProbabilityTheory.IsStochasticMatrix PStar ∧
    PStar.IsIrreducible ∧
    IsMonotoneMatrix PStar ∧
    (∀ i, FOSD (M.P i) PStar) ∧
    (∀ α : Fin 2, spectralRadius ℂ ((PStar * M.diagMat α).map (↑) : Matrix Z Z ℂ) < 1)

/-- Strict version of the uniform spectral radius stability assumption requiring `P* ∈ 𝒫`. -/
@[expose] def UniformSpectralAssumpInFamily : Prop :=
  ∃ i₀ : Fin N,
    (M.P i₀).IsIrreducible ∧
    IsMonotoneMatrix (M.P i₀) ∧
    (∀ i, FOSD (M.P i) (M.P i₀)) ∧
    (∀ α : Fin 2, spectralRadius ℂ ((M.P i₀ * M.diagMat α).map (↑) : Matrix Z Z ℂ) < 1)

theorem UniformSpectralAssumpInFamily.toUniformSpectralAssump
    {M : SavingsModel Z N E} (h : M.UniformSpectralAssumpInFamily) :
    M.UniformSpectralAssump := by
  obtain ⟨i₀, hirr, hmono, hfosd, hsr⟩ := h
  exact ⟨M.P i₀, M.stochastic_P i₀, hirr, hmono, hfosd, hsr⟩

end Primitives

/-! ## State Space, Candidate Space `(𝒞, ρ)`, and Conjugate Space `(ℋ, d)` -/

section StateAndSpaces

variable {Z : Type*} {N : ℕ} {E : Type*}
  [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]
  (M : SavingsModel Z N E)

/-- Wealth state domain: `(0, ∞)` when `u'(0) = ∞`, and `[0, ∞)` otherwise. -/
@[expose] noncomputable def wealthDomain : Set ℝ :=
  if M.u.marginalAtZero = ⊤ then Set.Ioi 0 else Set.Ici 0

lemma wealthDomain_def :
    M.wealthDomain = if M.u.marginalAtZero = ⊤ then Set.Ioi 0 else Set.Ici 0 := rfl

lemma nonneg_of_mem_wealthDomain {M : SavingsModel Z N E} {w : ℝ}
    (hw : w ∈ M.wealthDomain) : 0 ≤ w := by
  rw [wealthDomain_def] at hw
  split_ifs at hw
  · exact hw.le
  · exact hw

lemma pos_of_mem_wealthDomain_of_eq_top {M : SavingsModel Z N E} {w : ℝ}
    (hw : w ∈ M.wealthDomain) (htop : M.u.marginalAtZero = ⊤) : 0 < w := by
  rw [wealthDomain_def] at hw
  split_ifs at hw
  exact hw

lemma mem_wealthDomain_of_pos {w : ℝ} (hw : 0 < w) : w ∈ M.wealthDomain := by
  rw [wealthDomain_def]
  split_ifs
  · exact hw
  · exact hw.le

lemma mem_wealthDomain_of_nonneg_of_lt_top {w : ℝ} (hw : 0 ≤ w)
    (hlt : M.u.marginalAtZero < ⊤) : w ∈ M.wealthDomain := by
  rw [wealthDomain_def]
  split_ifs with h
  · exact absurd h hlt.ne
  · exact hw

lemma measurableSet_wealthDomain : MeasurableSet M.wealthDomain := by
  rw [wealthDomain_def]
  split_ifs
  · exact measurableSet_Ioi
  · exact measurableSet_Ici

/-- State space `S = wealthDomain × Z × Θ` of wealth, exogenous state, and posterior belief. -/
abbrev StateSpace := M.wealthDomain × Z × StdSimplex ℝ (Fin N)

noncomputable scoped instance instNonemptyStateSpace : Nonempty M.StateSpace :=
  ⟨⟨⟨1, M.mem_wealthDomain_of_pos zero_lt_one⟩, Classical.arbitrary Z, StdSimplex.single 0⟩⟩

/-- Totalized evaluation of a state-space function `f : S → ℝ` on `(w, z, θ) ∈ ℝ × Z × Θ`,
returning `0` when `w ∉ wealthDomain`. -/
@[expose] noncomputable def evalPolicyAt (f : M.StateSpace → ℝ) (w : ℝ) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) : ℝ := by
  classical
  exact if hw : w ∈ M.wealthDomain then f (⟨w, hw⟩, z, θ) else 0

lemma evalPolicyAt_def (f : M.StateSpace → ℝ) (w : ℝ) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.evalPolicyAt f w z θ =
      @dite ℝ (w ∈ M.wealthDomain) (Classical.propDecidable _)
        (fun hw ↦ f (⟨w, hw⟩, z, θ)) (fun _ ↦ 0) := rfl

@[simp]
lemma evalPolicyAt_of_mem (f : M.StateSpace → ℝ) {w : ℝ} (hw : w ∈ M.wealthDomain)
    (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.evalPolicyAt f w z θ = f (⟨w, hw⟩, z, θ) := by
  classical
  simp [evalPolicyAt, hw]

@[simp]
lemma evalPolicyAt_of_notMem (f : M.StateSpace → ℝ) {w : ℝ} (hw : w ∉ M.wealthDomain)
    (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.evalPolicyAt f w z θ = 0 := by
  classical
  simp [evalPolicyAt, hw]

/-- Candidate consumption policy space `𝒞`: continuous functions `c : S → ℝ` increasing in wealth,
satisfying `0 ≤ c(w, z, θ) ≤ w`, with `sup_S |(u'_+ ∘ c)(w, z, θ) - u'_+(w)| < ∞`. -/
structure CandidatePolicy where
  /-- Policy map `c(w, z, θ)`. -/
  toFun : M.StateSpace → ℝ
  /-- Continuity of `c` on the state space `S`. -/
  continuous_toFun : Continuous toFun
  /-- Monotonicity of `w ↦ c(w, z, θ)` for fixed `(z, θ)`. -/
  monotone_wealth : ∀ z θ ⦃w₁ w₂ : M.wealthDomain⦄, w₁ ≤ w₂ → toFun (w₁, z, θ) ≤ toFun (w₂, z, θ)
  /-- Nonnegativity of consumption `0 ≤ c(w, z, θ)`. -/
  nonneg : ∀ s : M.StateSpace, 0 ≤ toFun s
  /-- Borrowing constraint `c(w, z, θ) ≤ w`. -/
  le_wealth : ∀ s : M.StateSpace, toFun s ≤ s.1.1
  /-- Bounded marginal-utility deviation `sup_S |u'_+(c(w, z, θ)) - u'_+(w)| < ∞`. -/
  bddAbove_marginal_diff :
    ∃ B : ℝ, ∀ s : M.StateSpace,
      (M.u.marginal (toFun s)).toReal - (M.u.marginal s.1.1).toReal ≤ B ∧
      M.u.marginal (toFun s) < ⊤

attribute [coe] CandidatePolicy.toFun

instance : CoeFun (CandidatePolicy M) (fun _ ↦ M.StateSpace → ℝ) := ⟨CandidatePolicy.toFun⟩

@[ext]
theorem CandidatePolicy.ext {c₁ c₂ : M.CandidatePolicy} (h : ∀ s, c₁ s = c₂ s) : c₁ = c₂ := by
  cases c₁
  cases c₂
  congr 1
  exact funext h

namespace CandidatePolicy

variable {M}

theorem pos_of_marginalAtZero_eq_top (c : M.CandidatePolicy)
    (htop : M.u.marginalAtZero = ⊤) (s : M.StateSpace) : 0 < c s := by
  by_contra! hle
  have hlt := (c.bddAbove_marginal_diff).choose_spec s |>.2
  rw [M.u.marginal_of_nonpos hle, htop] at hlt
  exact (lt_irrefl ⊤) hlt

theorem marginal_le_marginal_wealth (c : M.CandidatePolicy) (s : M.StateSpace) :
    M.u.marginal s.1.1 ≤ M.u.marginal (c s) :=
  M.u.marginal_antitone (c.le_wealth s)

theorem marginal_wealth_lt_top (c : M.CandidatePolicy) (s : M.StateSpace) :
    M.u.marginal s.1.1 < ⊤ :=
  lt_of_le_of_lt (c.marginal_le_marginal_wealth s) (c.bddAbove_marginal_diff.choose_spec s).2

/-- Real-valued marginal utility `(u'_+ ∘ c)(s).toReal` on `S`. -/
@[expose] noncomputable def marginalReal (c : M.CandidatePolicy) (s : M.StateSpace) : ℝ :=
  (M.u.marginal (c s)).toReal

lemma marginalReal_def (c : M.CandidatePolicy) (s : M.StateSpace) :
    c.marginalReal s = (M.u.marginal (c s)).toReal := rfl

theorem continuous_marginalReal (c : M.CandidatePolicy) : Continuous c.marginalReal := by
  rcases eq_or_lt_of_le (le_top : M.u.marginalAtZero ≤ ⊤) with htop | hlt
  · have hpos : ∀ s : M.StateSpace, 0 < c s := c.pos_of_marginalAtZero_eq_top htop
    have hcont : Continuous (fun s : M.StateSpace ↦ (ENNReal.ofReal (deriv M.u (c s))).toReal) :=
      ENNReal.continuousOn_toReal.comp_continuous
        (ENNReal.continuous_ofReal.comp
          (M.u.continuousOn_deriv_pos.comp_continuous c.continuous_toFun hpos))
        (fun _ ↦ ENNReal.ofReal_ne_top)
    refine hcont.congr fun s ↦ ?_
    rw [marginalReal_def, M.u.marginal_of_pos (hpos s)]
  · have hm : Continuous (fun x : Set.Ici (0 : ℝ) ↦ (M.u.marginal x.1).toReal) := by
      rw [continuous_iff_continuousAt]
      intro x
      rcases x with ⟨xval, hxval⟩
      rcases eq_or_lt_of_le hxval with rfl | hxpos
      · exact (continuousWithinAt_iff_continuousAt_domRestrict
          (fun y : ℝ ↦ (M.u.marginal y).toReal) hxval).mp
          (M.u.continuousWithinAt_marginal_zero_of_lt_top hlt)
      · have hopen : IsOpen ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' Set.Ioi 0) :=
          isOpen_Ioi.preimage continuous_subtype_val
        have hcont_pos : ContinuousOn
            (fun y : Set.Ici (0 : ℝ) ↦ (ENNReal.ofReal (deriv M.u y.1)).toReal)
            ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' Set.Ioi 0) :=
          ENNReal.continuousOn_toReal.comp
            (ENNReal.continuous_ofReal.comp_continuousOn
              (M.u.continuousOn_deriv_pos.comp continuous_subtype_val.continuousOn fun _ hy ↦ hy))
            (fun _ _ ↦ ENNReal.ofReal_ne_top)
        have hcongr : Set.EqOn
            (fun y : Set.Ici (0 : ℝ) ↦ (M.u.marginal y.1).toReal)
            (fun y : Set.Ici (0 : ℝ) ↦ (ENNReal.ofReal (deriv M.u y.1)).toReal)
            ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' Set.Ioi 0) := fun y hy ↦ by
          dsimp only
          rw [M.u.marginal_of_pos hy]
        exact (hcont_pos.congr hcongr).continuousAt (hopen.mem_nhds hxpos)
    have hcomp : Continuous (fun s : M.StateSpace ↦ (⟨c s, c.nonneg s⟩ : Set.Ici (0 : ℝ))) :=
      c.continuous_toFun.subtype_mk c.nonneg
    exact hm.comp hcomp

end CandidatePolicy

/-- Uniform marginal-utility metric `ρ(c₁, c₂) = sup_S |(u'_+ ∘ c₁)(s) - (u'_+ ∘ c₂)(s)|` on
candidate policies. -/
@[expose] noncomputable def policyDist (c₁ c₂ : M.CandidatePolicy) : ℝ :=
  ⨆ s : M.StateSpace, |c₁.marginalReal s - c₂.marginalReal s|

lemma policyDist_def (c₁ c₂ : M.CandidatePolicy) :
    M.policyDist c₁ c₂ = ⨆ s : M.StateSpace, |c₁.marginalReal s - c₂.marginalReal s| := rfl

theorem bddAbove_abs_marginalReal_sub (c₁ c₂ : M.CandidatePolicy) :
    BddAbove (Set.range fun s : M.StateSpace ↦ |c₁.marginalReal s - c₂.marginalReal s|) := by
  obtain ⟨B₁, hB₁⟩ := c₁.bddAbove_marginal_diff
  obtain ⟨B₂, hB₂⟩ := c₂.bddAbove_marginal_diff
  refine ⟨max B₁ 0 + max B₂ 0, ?_⟩
  rintro _ ⟨s, rfl⟩
  have h1 : 0 ≤ c₁.marginalReal s - (M.u.marginal s.1.1).toReal :=
    sub_nonneg.mpr (ENNReal.toReal_mono (c₁.bddAbove_marginal_diff.choose_spec s).2.ne
      (c₁.marginal_le_marginal_wealth s))
  have h2 : 0 ≤ c₂.marginalReal s - (M.u.marginal s.1.1).toReal :=
    sub_nonneg.mpr (ENNReal.toReal_mono (c₂.bddAbove_marginal_diff.choose_spec s).2.ne
      (c₂.marginal_le_marginal_wealth s))
  have hb1 : c₁.marginalReal s - (M.u.marginal s.1.1).toReal ≤ max B₁ 0 :=
    (hB₁ s).1.trans (le_max_left _ _)
  have hb2 : c₂.marginalReal s - (M.u.marginal s.1.1).toReal ≤ max B₂ 0 :=
    (hB₂ s).1.trans (le_max_left _ _)
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem abs_marginalReal_sub_le_policyDist (c₁ c₂ : M.CandidatePolicy) (s : M.StateSpace) :
    |c₁.marginalReal s - c₂.marginalReal s| ≤ M.policyDist c₁ c₂ :=
  le_ciSup (M.bddAbove_abs_marginalReal_sub c₁ c₂) s

noncomputable instance instMetricSpaceCandidatePolicy : MetricSpace M.CandidatePolicy where
  dist := M.policyDist
  dist_self c := by
    simp only [policyDist_def, sub_self, abs_zero]
    exact ciSup_const
  dist_comm c₁ c₂ := by
    simp only [policyDist_def, abs_sub_comm]
  dist_triangle c₁ c₂ c₃ := by
    simp only [policyDist_def]
    refine ciSup_le fun s ↦ ?_
    have htri : |c₁.marginalReal s - c₃.marginalReal s| ≤
        |c₁.marginalReal s - c₂.marginalReal s| + |c₂.marginalReal s - c₃.marginalReal s| :=
      abs_sub_le _ _ _
    exact htri.trans (add_le_add
      (le_ciSup (M.bddAbove_abs_marginalReal_sub c₁ c₂) s)
      (le_ciSup (M.bddAbove_abs_marginalReal_sub c₂ c₃) s))
  eq_of_dist_eq_zero {c₁ c₂} h := by
    ext s
    have hle : |c₁.marginalReal s - c₂.marginalReal s| ≤ 0 :=
      h ▸ M.abs_marginalReal_sub_le_policyDist c₁ c₂ s
    have heq : c₁.marginalReal s = c₂.marginalReal s :=
      sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    have hm_eq : M.u.marginal (c₁ s) = M.u.marginal (c₂ s) := by
      rwa [CandidatePolicy.marginalReal_def, CandidatePolicy.marginalReal_def,
        ENNReal.toReal_eq_toReal_iff' (c₁.bddAbove_marginal_diff.choose_spec s).2.ne
          (c₂.bddAbove_marginal_diff.choose_spec s).2.ne] at heq
    rcases eq_or_lt_of_le (le_top : M.u.marginalAtZero ≤ ⊤) with htop | hfin
    · have h1 := M.u.invMarginal_marginal_of_pos (c₁.pos_of_marginalAtZero_eq_top htop s)
      have h2 := M.u.invMarginal_marginal_of_pos (c₂.pos_of_marginalAtZero_eq_top htop s)
      rw [← h1, ← h2, hm_eq]
    · rcases eq_or_lt_of_le (c₁.nonneg s) with h10 | h1pos <;>
        rcases eq_or_lt_of_le (c₂.nonneg s) with h20 | h2pos
      · rw [← h10, ← h20]
      · exfalso
        rw [← h10, M.u.marginal_zero, M.u.marginal_of_pos h2pos] at hm_eq
        have hhalf : 0 < c₂ s / 2 := div_pos h2pos zero_lt_two
        have hlt1 : ENNReal.ofReal (deriv M.u (c₂ s)) < ENNReal.ofReal (deriv M.u (c₂ s / 2)) :=
          (ENNReal.ofReal_lt_ofReal_iff (M.u.deriv_pos hhalf)).2
            (M.u.deriv_strictAntiOn hhalf h2pos (half_lt_self h2pos))
        have hlt2 : ENNReal.ofReal (deriv M.u (c₂ s / 2)) ≤ M.u.marginalAtZero :=
          le_iSup (fun x : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (deriv M.u x.1)) ⟨c₂ s / 2, hhalf⟩
        exact (lt_of_lt_of_le hlt1 hlt2).ne hm_eq.symm
      · exfalso
        rw [← h20, M.u.marginal_zero, M.u.marginal_of_pos h1pos] at hm_eq
        have hhalf : 0 < c₁ s / 2 := div_pos h1pos zero_lt_two
        have hlt1 : ENNReal.ofReal (deriv M.u (c₁ s)) < ENNReal.ofReal (deriv M.u (c₁ s / 2)) :=
          (ENNReal.ofReal_lt_ofReal_iff (M.u.deriv_pos hhalf)).2
            (M.u.deriv_strictAntiOn hhalf h1pos (half_lt_self h1pos))
        have hlt2 : ENNReal.ofReal (deriv M.u (c₁ s / 2)) ≤ M.u.marginalAtZero :=
          le_iSup (fun x : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (deriv M.u x.1)) ⟨c₁ s / 2, hhalf⟩
        exact (lt_of_lt_of_le hlt1 hlt2).ne hm_eq
      · have h1 := M.u.invMarginal_marginal_of_pos h1pos
        have h2 := M.u.invMarginal_marginal_of_pos h2pos
        rw [← h1, ← h2, hm_eq]

/-- Extended conjugate space `ℋ_ext` of continuous functions `h : S → ℝ` decreasing in wealth
with `0 ≤ h(w, z, θ) - u'_+(w)` uniformly bounded on `S`. -/
structure ExtConjugateFn where
  /-- Function value `h(w, z, θ)`. -/
  toFun : M.StateSpace → ℝ
  /-- Continuity of `h` on `S`. -/
  continuous_toFun : Continuous toFun
  /-- Antitonicity of `w ↦ h(w, z, θ)`. -/
  antitone_wealth : ∀ z θ ⦃w₁ w₂ : M.wealthDomain⦄, w₁ ≤ w₂ → toFun (w₂, z, θ) ≤ toFun (w₁, z, θ)
  /-- Lower bound `u'_+(w) ≤ h(w, z, θ)`. -/
  wealth_marginal_le : ∀ s : M.StateSpace, (M.u.marginal s.1.1).toReal ≤ toFun s
  /-- Uniform upper bound on `h(w, z, θ) - u'_+(w)`. -/
  bddAbove_diff : ∃ B : ℝ, ∀ s : M.StateSpace, toFun s - (M.u.marginal s.1.1).toReal ≤ B

instance : CoeFun (ExtConjugateFn M) (fun _ ↦ M.StateSpace → ℝ) := ⟨ExtConjugateFn.toFun⟩

@[ext]
theorem ExtConjugateFn.ext {h₁ h₂ : M.ExtConjugateFn} (h : ∀ s, h₁ s = h₂ s) : h₁ = h₂ := by
  cases h₁
  cases h₂
  congr 1
  exact funext h

/-- Uniform supremum metric `d(h₁, h₂) = sup_S |h₁(s) - h₂(s)|` on `ℋ_ext`. -/
@[expose] noncomputable def extConjDist (h₁ h₂ : M.ExtConjugateFn) : ℝ :=
  ⨆ s : M.StateSpace, |h₁ s - h₂ s|

lemma extConjDist_def (h₁ h₂ : M.ExtConjugateFn) :
    M.extConjDist h₁ h₂ = ⨆ s : M.StateSpace, |h₁ s - h₂ s| := rfl

theorem bddAbove_abs_extConj_sub (h₁ h₂ : M.ExtConjugateFn) :
    BddAbove (Set.range fun s : M.StateSpace ↦ |h₁ s - h₂ s|) := by
  obtain ⟨B₁, hB₁⟩ := h₁.bddAbove_diff
  obtain ⟨B₂, hB₂⟩ := h₂.bddAbove_diff
  refine ⟨max B₁ 0 + max B₂ 0, ?_⟩
  rintro _ ⟨s, rfl⟩
  have h1 : 0 ≤ h₁ s - (M.u.marginal s.1.1).toReal := sub_nonneg.mpr (h₁.wealth_marginal_le s)
  have h2 : 0 ≤ h₂ s - (M.u.marginal s.1.1).toReal := sub_nonneg.mpr (h₂.wealth_marginal_le s)
  have hb1 : h₁ s - (M.u.marginal s.1.1).toReal ≤ max B₁ 0 := (hB₁ s).trans (le_max_left _ _)
  have hb2 : h₂ s - (M.u.marginal s.1.1).toReal ≤ max B₂ 0 := (hB₂ s).trans (le_max_left _ _)
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem abs_extConj_sub_le_extConjDist (h₁ h₂ : M.ExtConjugateFn) (s : M.StateSpace) :
    |h₁ s - h₂ s| ≤ M.extConjDist h₁ h₂ :=
  le_ciSup (M.bddAbove_abs_extConj_sub h₁ h₂) s

noncomputable instance instMetricSpaceExtConjugateFn : MetricSpace M.ExtConjugateFn where
  dist := M.extConjDist
  dist_self h := by
    simp only [extConjDist_def, sub_self, abs_zero]
    exact ciSup_const
  dist_comm h₁ h₂ := by
    simp only [extConjDist_def, abs_sub_comm]
  dist_triangle h₁ h₂ h₃ := by
    simp only [extConjDist_def]
    refine ciSup_le fun s ↦ ?_
    exact (abs_sub_le _ _ _).trans (add_le_add
      (le_ciSup (M.bddAbove_abs_extConj_sub h₁ h₂) s)
      (le_ciSup (M.bddAbove_abs_extConj_sub h₂ h₃) s))
  eq_of_dist_eq_zero {h₁ h₂} h := by
    ext s
    have hle : |h₁ s - h₂ s| ≤ 0 := h ▸ M.abs_extConj_sub_le_extConjDist h₁ h₂ s
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- Conjugate marginal-utility space `ℋ ⊆ ℋ_ext` of functions satisfying
`ENNReal.ofReal (h s) ≤ u'_+(0)`. -/
structure ConjugateFn : Type _ extends toExtConjugateFn : M.ExtConjugateFn where
  /-- Upper bound by marginal utility at zero: `ENNReal.ofReal (h s) ≤ u'_+(0)`. -/
  le_marginalAtZero : ∀ s : M.StateSpace, ENNReal.ofReal (toFun s) ≤ M.u.marginalAtZero

instance : CoeFun (ConjugateFn M) (fun _ ↦ M.StateSpace → ℝ) :=
  ⟨fun h ↦ h.toExtConjugateFn.toFun⟩

@[ext]
theorem ConjugateFn.ext {h₁ h₂ : M.ConjugateFn} (h : ∀ s, h₁ s = h₂ s) : h₁ = h₂ := by
  cases h₁
  cases h₂
  congr 1
  exact ExtConjugateFn.ext M h

noncomputable instance instMetricSpaceConjugateFn : MetricSpace M.ConjugateFn :=
  MetricSpace.induced ConjugateFn.toExtConjugateFn
    (fun _ _ h ↦ ConjugateFn.ext M fun s ↦ congrArg (fun f : M.ExtConjugateFn ↦ f s) h)
    M.instMetricSpaceExtConjugateFn

/-- Forward conjugacy bijection `H : 𝒞 → ℋ` sending `c` to `(u'_+ ∘ c).toReal`. -/
@[expose] noncomputable def toConjugate (c : M.CandidatePolicy) : M.ConjugateFn where
  toFun := c.marginalReal
  continuous_toFun := c.continuous_marginalReal
  antitone_wealth z θ _ _ hw :=
    ENNReal.toReal_mono (c.bddAbove_marginal_diff.choose_spec _).2.ne
      (M.u.marginal_antitone (c.monotone_wealth z θ hw))
  wealth_marginal_le s :=
    ENNReal.toReal_mono (c.bddAbove_marginal_diff.choose_spec s).2.ne
      (c.marginal_le_marginal_wealth s)
  bddAbove_diff :=
    ⟨c.bddAbove_marginal_diff.choose, fun s ↦ (c.bddAbove_marginal_diff.choose_spec s).1⟩
  le_marginalAtZero s := by
    rw [CandidatePolicy.marginalReal_def, ENNReal.ofReal_toReal
      (c.bddAbove_marginal_diff.choose_spec s).2.ne]
    exact (M.u.marginal_antitone (c.nonneg s)).trans_eq M.u.marginal_zero

@[simp]
lemma toConjugate_apply (c : M.CandidatePolicy) (s : M.StateSpace) :
    M.toConjugate c s = c.marginalReal s := rfl

lemma dist_toConjugate (c₁ c₂ : M.CandidatePolicy) :
    dist (M.toConjugate c₁) (M.toConjugate c₂) = dist c₁ c₂ := rfl

end StateAndSpaces

/-! ## Time Iteration Operators `T` and `T̃` -/

section Operators

variable {Z : Type*} {N : ℕ} {E : Type*}
  [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]
  (M : SavingsModel Z N E)

/-- Extended evaluation of `(u'_+ ∘ c)(y, z, θ)` for real wealth `y : ℝ`, clamping at `u'_+(0)`
when `y ∉ wealthDomain`. -/
@[expose] noncomputable def evalMarginalPolicy (c : M.StateSpace → ℝ) (y : ℝ) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) : ℝ≥0∞ := by
  classical
  exact if hy : y ∈ M.wealthDomain then M.u.marginal (c (⟨y, hy⟩, z, θ))
  else M.u.marginalAtZero

lemma evalMarginalPolicy_def (c : M.StateSpace → ℝ) (y : ℝ) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) :
    M.evalMarginalPolicy c y z θ =
      @dite ℝ≥0∞ (y ∈ M.wealthDomain) (Classical.propDecidable _)
        (fun hy ↦ M.u.marginal (c (⟨y, hy⟩, z, θ))) (fun _ ↦ M.u.marginalAtZero) := rfl

@[simp]
lemma evalMarginalPolicy_of_mem (c : M.StateSpace → ℝ) {y : ℝ} (hy : y ∈ M.wealthDomain)
    (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.evalMarginalPolicy c y z θ = M.u.marginal (c (⟨y, hy⟩, z, θ)) := by
  classical
  simp [evalMarginalPolicy, hy]

@[simp]
lemma evalMarginalPolicy_of_notMem (c : M.StateSpace → ℝ) {y : ℝ} (hy : y ∉ M.wealthDomain)
    (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.evalMarginalPolicy c y z θ = M.u.marginalAtZero := by
  classical
  simp [evalMarginalPolicy, hy]

lemma evalMarginalPolicy_le_marginalAtZero (c : M.CandidatePolicy) (y : ℝ) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) :
    M.evalMarginalPolicy c y z θ ≤ M.u.marginalAtZero := by
  classical
  rw [evalMarginalPolicy]
  split_ifs with hy
  · exact (M.u.marginal_antitone (c.nonneg (⟨y, hy⟩, z, θ))).trans_eq M.u.marginal_zero
  · exact le_rfl

lemma marginal_le_evalMarginalPolicy (c : M.CandidatePolicy) {y : ℝ} (hy0 : 0 ≤ y) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) :
    M.u.marginal y ≤ M.evalMarginalPolicy c y z θ := by
  classical
  rw [evalMarginalPolicy]
  split_ifs with hy
  · exact M.u.marginal_antitone (c.le_wealth (⟨y, hy⟩, z, θ))
  · exact (M.u.marginal_antitone hy0).trans_eq M.u.marginal_zero

/-- Expected next-period return-weighted marginal utility
`g_c(ξ, w, z, θ) = 𝔼_{z,θ}[β̂ R̂ (u'_+ ∘ c)(R̂(w - ξ) + Ŷ, Ẑ, θ̂)]`. -/
@[expose] noncomputable def expectedNextMarginal (c : M.StateSpace → ℝ)
    (ξ : ℝ) (w : M.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)) : ℝ≥0∞ :=
  ∑ z', ENNReal.ofReal (subjectiveTransition M.P θ z z') *
    ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
      M.evalMarginalPolicy c (M.R z' ε' * (w.1 - ξ) + M.Y z' ε') z'
        (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z') ∂M.π

lemma expectedNextMarginal_def (c : M.StateSpace → ℝ)
    (ξ : ℝ) (w : M.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.expectedNextMarginal c ξ w z θ =
      ∑ z', ENNReal.ofReal (subjectiveTransition M.P θ z z') *
        ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
          M.evalMarginalPolicy c (M.R z' ε' * (w.1 - ξ) + M.Y z' ε') z'
            (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z') ∂M.π := rfl

/-- Clamped Euler right-hand side
`ψ_c(ξ, w, z, θ) = min(max(g_c(ξ, w, z, θ), u'_+(w)), u'_+(0))`. -/
@[expose] noncomputable def eulerRHS (c : M.StateSpace → ℝ)
    (ξ : ℝ) (w : M.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)) : ℝ≥0∞ :=
  min (max (M.expectedNextMarginal c ξ w z θ) (M.u.marginal w.1)) M.u.marginalAtZero

lemma eulerRHS_def (c : M.StateSpace → ℝ) (ξ : ℝ) (w : M.wealthDomain)
    (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.eulerRHS c ξ w z θ =
      min (max (M.expectedNextMarginal c ξ w z θ) (M.u.marginal w.1)) M.u.marginalAtZero := rfl

lemma marginal_wealth_le_eulerRHS (c : M.StateSpace → ℝ) (ξ : ℝ) (w : M.wealthDomain)
    (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.u.marginal w.1 ≤ M.eulerRHS c ξ w z θ := by
  rw [eulerRHS_def]
  refine le_min (le_max_right _ _) ?_
  exact (M.u.marginal_antitone (M.nonneg_of_mem_wealthDomain w.2)).trans_eq M.u.marginal_zero

lemma eulerRHS_le_marginalAtZero (c : M.StateSpace → ℝ) (ξ : ℝ) (w : M.wealthDomain)
    (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.eulerRHS c ξ w z θ ≤ M.u.marginalAtZero :=
  min_le_right _ _

/-- Raw time iteration operator `(Tc)(w, z, θ) = inf { ξ ∈ [0, w] | u'_+(ξ) ≤ ψ_c(ξ, w, z, θ) }`. -/
@[expose] noncomputable def timeIterRaw (c : M.CandidatePolicy) (s : M.StateSpace) : ℝ :=
  sInf { ξ : ℝ | 0 ≤ ξ ∧ ξ ≤ s.1.1 ∧ M.u.marginal ξ ≤ M.eulerRHS c ξ s.1 s.2.1 s.2.2 }

lemma timeIterRaw_def (c : M.CandidatePolicy) (s : M.StateSpace) :
    M.timeIterRaw c s =
      sInf { ξ : ℝ | 0 ≤ ξ ∧ ξ ≤ s.1.1 ∧ M.u.marginal ξ ≤ M.eulerRHS c ξ s.1 s.2.1 s.2.2 } := rfl

/-- Extended evaluation of `h ∈ ℋ_ext` on real wealth `y : ℝ` in `ℝ≥0∞`, defaulting to `u'_+(0)`
when `y ∉ wealthDomain`. -/
@[expose] noncomputable def evalExtConjugate (h : M.ExtConjugateFn) (y : ℝ) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) : ℝ≥0∞ := by
  classical
  exact if hy : y ∈ M.wealthDomain then ENNReal.ofReal (h (⟨y, hy⟩, z, θ))
  else M.u.marginalAtZero

lemma evalExtConjugate_def (h : M.ExtConjugateFn) (y : ℝ) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) :
    M.evalExtConjugate h y z θ =
      @dite ℝ≥0∞ (y ∈ M.wealthDomain) (Classical.propDecidable _)
        (fun hy ↦ ENNReal.ofReal (h (⟨y, hy⟩, z, θ))) (fun _ ↦ M.u.marginalAtZero) := rfl

@[simp]
lemma evalExtConjugate_of_mem (h : M.ExtConjugateFn) {y : ℝ} (hy : y ∈ M.wealthDomain)
    (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.evalExtConjugate h y z θ = ENNReal.ofReal (h (⟨y, hy⟩, z, θ)) := by
  classical
  simp [evalExtConjugate, hy]

@[simp]
lemma evalExtConjugate_of_notMem (h : M.ExtConjugateFn) {y : ℝ} (hy : y ∉ M.wealthDomain)
    (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.evalExtConjugate h y z θ = M.u.marginalAtZero := by
  classical
  simp [evalExtConjugate, hy]

/-- Conjugate Bellman-Euler right-hand side for `h ∈ ℋ_ext` and trial marginal utility `κ`. -/
@[expose] noncomputable def conjEulerRHS (h : M.ExtConjugateFn)
    (κ : ℝ≥0∞) (w : M.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)) : ℝ≥0∞ :=
  min (max
    (∑ z', ENNReal.ofReal (subjectiveTransition M.P θ z z') *
      ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
        M.evalExtConjugate h (M.R z' ε' * (w.1 - M.u.invMarginal κ) + M.Y z' ε') z'
          (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z') ∂M.π)
    (M.u.marginal w.1)) M.u.marginalAtZero

lemma conjEulerRHS_def (h : M.ExtConjugateFn)
    (κ : ℝ≥0∞) (w : M.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.conjEulerRHS h κ w z θ =
      min (max
        (∑ z', ENNReal.ofReal (subjectiveTransition M.P θ z z') *
          ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
            M.evalExtConjugate h (M.R z' ε' * (w.1 - M.u.invMarginal κ) + M.Y z' ε') z'
              (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z') ∂M.π)
        (M.u.marginal w.1)) M.u.marginalAtZero := rfl

lemma marginal_wealth_le_conjEulerRHS (h : M.ExtConjugateFn)
    (κ : ℝ≥0∞) (w : M.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.u.marginal w.1 ≤ M.conjEulerRHS h κ w z θ := by
  rw [conjEulerRHS_def]
  refine le_min (le_max_right _ _) ?_
  exact (M.u.marginal_antitone (M.nonneg_of_mem_wealthDomain w.2)).trans_eq M.u.marginal_zero

lemma conjEulerRHS_le_marginalAtZero (h : M.ExtConjugateFn)
    (κ : ℝ≥0∞) (w : M.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.conjEulerRHS h κ w z θ ≤ M.u.marginalAtZero :=
  min_le_right _ _

/-- Raw conjugate operator `T̃ h` on `ℋ_ext`. -/
@[expose] noncomputable def conjIterRaw (h : M.ExtConjugateFn) (s : M.StateSpace) : ℝ :=
  (sSup { κ : ℝ≥0∞ | M.u.marginal s.1.1 ≤ κ ∧ κ ≤ M.u.marginalAtZero ∧
    κ ≤ M.conjEulerRHS h κ s.1 s.2.1 s.2.2 }).toReal

lemma conjIterRaw_def (h : M.ExtConjugateFn) (s : M.StateSpace) :
    M.conjIterRaw h s =
      (sSup { κ : ℝ≥0∞ | M.u.marginal s.1.1 ≤ κ ∧ κ ≤ M.u.marginalAtZero ∧
        κ ≤ M.conjEulerRHS h κ s.1 s.2.1 s.2.2 }).toReal := rfl

end Operators

/-! ## Canonical Markov Trajectory Law, Objective, FOC, and TVC -/

section StochasticProcess

/-- One-step state space `Z × Θ × E` of the canonical exogenous Markov chain. -/
abbrev ExogStep (Z : Type*) (N : ℕ) (E : Type*) := Z × StdSimplex ℝ (Fin N) × E

/-- Canonical trajectory sample space `Ω = ℕ → Z × Θ × E`. -/
abbrev TrajectorySpace (Z : Type*) (N : ℕ) (E : Type*) := ℕ → ExogStep Z N E

/-- Coordinate process `Z_t(ω)` on the canonical trajectory space. -/
@[expose] def stateProc {Z : Type*} {N : ℕ} {E : Type*}
    (t : ℕ) (ω : TrajectorySpace Z N E) : Z := (ω t).1

@[simp]
lemma stateProc_apply {Z : Type*} {N : ℕ} {E : Type*}
    (t : ℕ) (ω : TrajectorySpace Z N E) : stateProc t ω = (ω t).1 := rfl

/-- Coordinate process `θ_t(ω)` on the canonical trajectory space. -/
@[expose] def beliefProc {Z : Type*} {N : ℕ} {E : Type*}
    (t : ℕ) (ω : TrajectorySpace Z N E) : StdSimplex ℝ (Fin N) := (ω t).2.1

@[simp]
lemma beliefProc_apply {Z : Type*} {N : ℕ} {E : Type*}
    (t : ℕ) (ω : TrajectorySpace Z N E) : beliefProc t ω = (ω t).2.1 := rfl

/-- Coordinate process `ε_t(ω)` on the canonical trajectory space. -/
@[expose] def innovProc {Z : Type*} {N : ℕ} {E : Type*}
    (t : ℕ) (ω : TrajectorySpace Z N E) : E := (ω t).2.2

@[simp]
lemma innovProc_apply {Z : Type*} {N : ℕ} {E : Type*}
    (t : ℕ) (ω : TrajectorySpace Z N E) : innovProc t ω = (ω t).2.2 := rfl

variable {Z : Type*} {N : ℕ} {E : Type*}
  [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]
  (M : SavingsModel Z N E)

private lemma measurable_stepKernel_map (z₀ z' : Z) {s : Set (ExogStep Z N E)}
    (hs : MeasurableSet s) :
    Measurable (fun θ : StdSimplex ℝ (Fin N) ↦
      (M.π.map (fun ε' ↦
        (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z₀ z', ε'))) s) := by
  have hfun : (fun θ : StdSimplex ℝ (Fin N) ↦
      (M.π.map (fun ε' ↦
        (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z₀ z', ε'))) s) =
      fun θ : StdSimplex ℝ (Fin N) ↦
        ∫⁻ ε', s.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z₀ z', ε')
          ∂M.π := by
    ext θ
    have hm : Measurable (fun ε' : E ↦
        (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z₀ z', ε')) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hm hs)]
    rfl
  rw [hfun]
  refine Measurable.lintegral_prod_right ?_
  exact (measurable_const.indicator hs).comp
    (measurable_const.prodMk
      ((measurable_bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) z₀ z').comp
        measurable_fst |>.prodMk measurable_snd))

private lemma measurable_eval_fst_fintype {Z₀ α : Type*} [Finite Z₀] [MeasurableSpace Z₀]
    [MeasurableSingletonClass Z₀] [MeasurableSpace α]
    (g : Z₀ → Z₀ × α → ℝ≥0∞) (hg : ∀ z₀, Measurable (g z₀)) :
    Measurable (fun x : Z₀ × α ↦ g x.1 x) := by
  classical
  have := Fintype.ofFinite Z₀
  have hfun : (fun x : Z₀ × α ↦ g x.1 x) =
      fun x : Z₀ × α ↦ ∑ z₀ : Z₀, (Prod.fst ⁻¹' ({z₀} : Set Z₀)).indicator (g z₀) x := by
    ext x
    rw [Finset.sum_eq_single x.1]
    · exact (Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton x.1)) _).symm
    · intro z₀ _ hz₀
      exact Set.indicator_of_notMem (s := Prod.fst ⁻¹' ({z₀} : Set Z₀)) (a := x)
        (fun h ↦ hz₀ (Set.mem_singleton_iff.mp (Set.mem_preimage.mp h)).symm) (g z₀)
    · intro hx
      exact absurd (Finset.mem_univ x.1) hx
  rw [hfun]
  exact Finset.measurable_sum Finset.univ fun z₀ _ ↦
    (hg z₀).indicator ((measurableSet_singleton z₀).preimage measurable_fst)

/-- Measurability of the one-step transition kernel on `Z × Θ × E`. -/
theorem measurable_stepKernel :
    Measurable (fun x : ExogStep Z N E ↦
      Measure.sum fun z' : Z ↦
        ENNReal.ofReal (subjectiveTransition M.P x.2.1 x.1 z') •
          M.π.map (fun ε' ↦ (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b)
            x.2.1 x.1 z', ε'))) := by
  refine Measure.measurable_of_measurable_coe
    (fun x : ExogStep Z N E ↦
      Measure.sum fun z' : Z ↦
        ENNReal.ofReal (subjectiveTransition M.P x.2.1 x.1 z') •
          M.π.map (fun ε' ↦ (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b)
            x.2.1 x.1 z', ε')))
    fun s hs ↦ ?_
  have hsum : (fun x : ExogStep Z N E ↦
      (Measure.sum fun z' : Z ↦
        ENNReal.ofReal (subjectiveTransition M.P x.2.1 x.1 z') •
          M.π.map (fun ε' ↦
            (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b)
              x.2.1 x.1 z', ε'))) s) =
      fun x : ExogStep Z N E ↦
        ∑ z' : Z, ENNReal.ofReal (subjectiveTransition M.P x.2.1 x.1 z') *
          (M.π.map (fun ε' ↦
            (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b)
              x.2.1 x.1 z', ε'))) s := by
    ext x
    rw [Measure.sum_apply _ hs, tsum_fintype]
    rfl
  rw [hsum]
  have hθ : Measurable (fun x : ExogStep Z N E ↦ x.2.1) :=
    measurable_fst.comp measurable_snd
  refine Finset.measurable_sum Finset.univ fun z' _ ↦ Measurable.mul ?_ ?_
  · exact measurable_eval_fst_fintype
      (fun z₀ (x : ExogStep Z N E) ↦ ENNReal.ofReal (subjectiveTransition M.P x.2.1 z₀ z'))
      fun z₀ ↦ (ENNReal.continuous_ofReal.measurable.comp
        (continuous_subjectiveTransition M.P z₀ z').measurable).comp hθ
  · exact measurable_eval_fst_fintype
      (fun z₀ (x : ExogStep Z N E) ↦
        (M.π.map (fun ε' ↦
          (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b)
            x.2.1 z₀ z', ε'))) s)
      fun z₀ ↦ (measurable_stepKernel_map M z₀ z' hs).comp hθ

/-- Transition Markov kernel on `Z × Θ × E` advancing `(z, θ, ε) ↦ (z', bayesUpdate P θ z z', ε')`
with `z' ~ P_θ(z, ·)` and `ε' ~ π`. -/
@[expose] noncomputable def stepKernel : Kernel (ExogStep Z N E) (ExogStep Z N E) where
  toFun x :=
    Measure.sum fun z' : Z ↦
      ENNReal.ofReal (subjectiveTransition M.P x.2.1 x.1 z') •
        M.π.map (fun ε' ↦ (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b)
          x.2.1 x.1 z', ε'))
  measurable' := measurable_stepKernel M

lemma stepKernel_apply (x : ExogStep Z N E) :
    M.stepKernel x = Measure.sum fun z' : Z ↦
      ENNReal.ofReal (subjectiveTransition M.P x.2.1 x.1 z') •
        M.π.map (fun ε' ↦ (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b)
          x.2.1 x.1 z', ε')) := rfl

scoped instance instIsMarkovKernelStepKernel : IsMarkovKernel M.stepKernel := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [stepKernel_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul]
  have hmap_univ : ∀ z' : Z,
      (M.π.map (fun ε' ↦
        (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b)
          x.2.1 x.1 z', ε'))) Set.univ = 1 := by
    intro z'
    have hm : Measurable (fun ε' : E ↦
        (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b)
          x.2.1 x.1 z', ε')) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  simp_rw [hmap_univ, mul_one, tsum_fintype]
  have hst := isStochasticMatrix_subjectiveTransition M.P M.stochastic_P x.2.1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z' _ ↦ hst.1 x.1 z'), hst.2 x.1, ENNReal.ofReal_one]

/-- Canonical Ionescu-Tulcea trajectory probability measure `ℙ_{z, θ}` on `ℕ → Z × Θ × E` started
from initial exogenous state `z`, initial belief `θ`, and initial innovation distribution `π`. -/
@[expose] noncomputable def pathLaw (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    Measure (TrajectorySpace Z N E) :=
  TauCeti.Probability.markovChainLaw ((Measure.dirac z).prod ((Measure.dirac θ).prod M.π))
    M.stepKernel

lemma pathLaw_def (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.pathLaw z θ =
      TauCeti.Probability.markovChainLaw ((Measure.dirac z).prod ((Measure.dirac θ).prod M.π))
        M.stepKernel := rfl

scoped instance instIsProbabilityMeasurePathLaw (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    IsProbabilityMeasure (M.pathLaw z θ) :=
  inferInstanceAs (IsProbabilityMeasure
    (TauCeti.Probability.markovChainLaw ((Measure.dirac z).prod ((Measure.dirac θ).prod M.π))
      M.stepKernel))

/-- Discount factor process `β_t(ω) = β(Z_t(ω), ε_t(ω))`. -/
@[expose] def discountProc (t : ℕ) (ω : TrajectorySpace Z N E) : ℝ := M.β (ω t).1 (ω t).2.2

@[simp]
lemma discountProc_apply (t : ℕ) (ω : TrajectorySpace Z N E) :
    M.discountProc t ω = M.β (stateProc t ω) (innovProc t ω) := rfl

/-- Gross return process `R_t(ω) = R(Z_t(ω), ε_t(ω))`. -/
@[expose] def returnProc (t : ℕ) (ω : TrajectorySpace Z N E) : ℝ := M.R (ω t).1 (ω t).2.2

@[simp]
lemma returnProc_apply (t : ℕ) (ω : TrajectorySpace Z N E) :
    M.returnProc t ω = M.R (stateProc t ω) (innovProc t ω) := rfl

/-- Nonfinancial income process `Y_t(ω) = Y(Z_t(ω), ε_t(ω))`. -/
@[expose] def incomeProc (t : ℕ) (ω : TrajectorySpace Z N E) : ℝ := M.Y (ω t).1 (ω t).2.2

@[simp]
lemma incomeProc_apply (t : ℕ) (ω : TrajectorySpace Z N E) :
    M.incomeProc t ω = M.Y (stateProc t ω) (innovProc t ω) := rfl

/-- Cumulative discount product `∏_{i=1}^t β_i(ω)` (with `β_0 = 1`). -/
@[expose] def cumDiscount (t : ℕ) (ω : TrajectorySpace Z N E) : ℝ :=
  ∏ i ∈ Finset.Icc 1 t, M.discountProc i ω

lemma cumDiscount_def (t : ℕ) (ω : TrajectorySpace Z N E) :
    M.cumDiscount t ω = ∏ i ∈ Finset.Icc 1 t, M.discountProc i ω := rfl

@[simp]
lemma cumDiscount_zero (ω : TrajectorySpace Z N E) : M.cumDiscount 0 ω = 1 := by
  simp [cumDiscount_def]

lemma cumDiscount_succ (t : ℕ) (ω : TrajectorySpace Z N E) :
    M.cumDiscount (t + 1) ω = M.cumDiscount t ω * M.discountProc (t + 1) ω := by
  rw [cumDiscount_def, cumDiscount_def, Finset.prod_Icc_succ_top (Nat.succ_pos t)]

/-- Multi-period discounted return expectation `f_t^α(z, θ) = 𝔼_{z,θ}[∏_{i=1}^t β_i R_i^α]`
for `α ∈ {0, 1}`. -/
@[expose] noncomputable def discountPower (α : Fin 2) (t : ℕ) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) : ℝ :=
  ∫ ω, M.cumDiscount t ω * (if α = 0 then 1 else ∏ i ∈ Finset.Icc 1 t, M.returnProc i ω)
    ∂(M.pathLaw z θ)

lemma discountPower_def (α : Fin 2) (t : ℕ) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.discountPower α t z θ =
      ∫ ω, M.cumDiscount t ω * (if α = 0 then 1 else ∏ i ∈ Finset.Icc 1 t, M.returnProc i ω)
        ∂(M.pathLaw z θ) := rfl

/-- Maximal asset path `w̃_t` with zero consumption:
`w̃_0 = w`, `w̃_{t+1} = R_{t+1} w̃_t + Y_{t+1}`. -/
@[expose] def maxWealthPath (w : ℝ) : ℕ → TrajectorySpace Z N E → ℝ
  | 0, _ => w
  | t + 1, ω => M.returnProc (t + 1) ω * maxWealthPath w t ω + M.incomeProc (t + 1) ω

@[simp]
lemma maxWealthPath_zero (w : ℝ) (ω : TrajectorySpace Z N E) :
    M.maxWealthPath w 0 ω = w := rfl

@[simp]
lemma maxWealthPath_succ (w : ℝ) (t : ℕ) (ω : TrajectorySpace Z N E) :
    M.maxWealthPath w (t + 1) ω =
      M.returnProc (t + 1) ω * M.maxWealthPath w t ω + M.incomeProc (t + 1) ω := rfl

/-- Feasible consumption policy `c : S → ℝ` (Borel measurable with `0 ≤ c(w, z, θ) ≤ w`). -/
structure FeasiblePolicy where
  /-- Consumption rule `c(w, z, θ)`. -/
  toFun : M.StateSpace → ℝ
  /-- Borel measurability on `S`. -/
  measurable_toFun : Measurable toFun
  /-- Nonnegativity `0 ≤ c(w, z, θ)`. -/
  nonneg : ∀ s : M.StateSpace, 0 ≤ toFun s
  /-- Borrowing constraint `c(w, z, θ) ≤ w`. -/
  le_wealth : ∀ s : M.StateSpace, toFun s ≤ s.1.1

instance : CoeFun (FeasiblePolicy M) (fun _ ↦ M.StateSpace → ℝ) := ⟨FeasiblePolicy.toFun⟩

@[ext]
theorem FeasiblePolicy.ext {c₁ c₂ : M.FeasiblePolicy} (h : ∀ s, c₁ s = c₂ s) : c₁ = c₂ := by
  cases c₁
  cases c₂
  congr 1
  exact funext h

/-- Every continuous candidate policy `c ∈ 𝒞` is a feasible policy. -/
@[expose] def CandidatePolicy.toFeasiblePolicy {M : SavingsModel Z N E} (c : M.CandidatePolicy) :
    M.FeasiblePolicy where
  toFun := c.toFun
  measurable_toFun := c.continuous_toFun.measurable
  nonneg := c.nonneg
  le_wealth := c.le_wealth

@[simp]
lemma CandidatePolicy.toFeasiblePolicy_apply {M : SavingsModel Z N E} (c : M.CandidatePolicy)
    (s : M.StateSpace) :
    c.toFeasiblePolicy s = c s := rfl

mutual
  /-- Induced wealth process `w_t(ω)` starting from `s₀ = (w, z, θ) ∈ S` under feasible policy
  `c` along trajectory `ω`. -/
  noncomputable def inducedWealth (c : M.FeasiblePolicy) (s₀ : M.StateSpace) :
      ℕ → TrajectorySpace Z N E → ℝ
    | 0, _ => s₀.1.1
    | t + 1, ω =>
        M.returnProc (t + 1) ω * (inducedWealth c s₀ t ω - inducedConsumption c s₀ t ω) +
          M.incomeProc (t + 1) ω

  /-- Induced consumption process `c_t(ω) = evalPolicyAt c w_t(ω) Z_t(ω) θ_t(ω)` along trajectory
  `ω`. -/
  noncomputable def inducedConsumption (c : M.FeasiblePolicy) (s₀ : M.StateSpace)
      (t : ℕ) (ω : TrajectorySpace Z N E) : ℝ :=
    M.evalPolicyAt c (inducedWealth c s₀ t ω) (stateProc t ω) (beliefProc t ω)
end

@[simp]
lemma inducedWealth_zero (c : M.FeasiblePolicy) (s₀ : M.StateSpace)
    (ω : TrajectorySpace Z N E) :
    M.inducedWealth c s₀ 0 ω = s₀.1.1 := by
  simp [inducedWealth]

@[simp]
lemma inducedWealth_succ (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (t : ℕ)
    (ω : TrajectorySpace Z N E) :
    M.inducedWealth c s₀ (t + 1) ω =
      M.returnProc (t + 1) ω * (M.inducedWealth c s₀ t ω - M.inducedConsumption c s₀ t ω) +
        M.incomeProc (t + 1) ω := by
  simp [inducedWealth]

lemma inducedConsumption_def (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (t : ℕ)
    (ω : TrajectorySpace Z N E) :
    M.inducedConsumption c s₀ t ω =
      M.evalPolicyAt c (M.inducedWealth c s₀ t ω) (stateProc t ω) (beliefProc t ω) := by
  simp [inducedConsumption]

theorem inducedWealth_nonneg_and_consumption_bounds (c : M.FeasiblePolicy)
    (s₀ : M.StateSpace) (t : ℕ) (ω : TrajectorySpace Z N E) :
    0 ≤ M.inducedWealth c s₀ t ω ∧
      0 ≤ M.inducedConsumption c s₀ t ω ∧
      M.inducedConsumption c s₀ t ω ≤ M.inducedWealth c s₀ t ω := by
  induction t with
  | zero =>
    have hw : 0 ≤ M.inducedWealth c s₀ 0 ω := by
      rw [inducedWealth_zero]
      exact M.nonneg_of_mem_wealthDomain s₀.1.2
    have hc_eq : M.inducedConsumption c s₀ 0 ω = c (s₀.1, stateProc 0 ω, beliefProc 0 ω) := by
      rw [inducedConsumption_def, inducedWealth_zero, M.evalPolicyAt_of_mem c s₀.1.2]
    refine ⟨hw, ?_, ?_⟩
    · rw [hc_eq]
      exact c.nonneg _
    · rw [hc_eq, inducedWealth_zero]
      exact c.le_wealth _
  | succ t ih =>
    obtain ⟨hw_t, _, hcw_t⟩ := ih
    have hw_next : 0 ≤ M.inducedWealth c s₀ (t + 1) ω := by
      rw [inducedWealth_succ]
      exact add_nonneg
        (mul_nonneg (M.nonneg_R _ _) (sub_nonneg.mpr hcw_t))
        (M.nonneg_Y _ _)
    refine ⟨hw_next, ?_, ?_⟩
    · rw [inducedConsumption_def]
      by_cases hmem : M.inducedWealth c s₀ (t + 1) ω ∈ M.wealthDomain
      · rw [M.evalPolicyAt_of_mem c hmem]
        exact c.nonneg _
      · rw [M.evalPolicyAt_of_notMem c hmem]
    · rw [inducedConsumption_def]
      by_cases hmem : M.inducedWealth c s₀ (t + 1) ω ∈ M.wealthDomain
      · rw [M.evalPolicyAt_of_mem c hmem]
        exact c.le_wealth _
      · rw [M.evalPolicyAt_of_notMem c hmem]
        exact hw_next

theorem inducedWealth_nonneg (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (t : ℕ)
    (ω : TrajectorySpace Z N E) : 0 ≤ M.inducedWealth c s₀ t ω :=
  (M.inducedWealth_nonneg_and_consumption_bounds c s₀ t ω).1

theorem inducedConsumption_nonneg (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (t : ℕ)
    (ω : TrajectorySpace Z N E) : 0 ≤ M.inducedConsumption c s₀ t ω :=
  (M.inducedWealth_nonneg_and_consumption_bounds c s₀ t ω).2.1

theorem inducedConsumption_le_inducedWealth (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (t : ℕ)
    (ω : TrajectorySpace Z N E) : M.inducedConsumption c s₀ t ω ≤ M.inducedWealth c s₀ t ω :=
  (M.inducedWealth_nonneg_and_consumption_bounds c s₀ t ω).2.2

/-- Finite-horizon expected discounted utility `V_{c, L}(w, z, θ)` up to period `L` in `EReal`,
defined as `∫^+ pos - ∫^+ neg`. -/
@[expose] noncomputable def finiteHorizonUtility (c : M.FeasiblePolicy) (s₀ : M.StateSpace)
    (L : ℕ) : EReal :=
  let sumTerm : TrajectorySpace Z N E → EReal := fun ω ↦
    ∑ t ∈ Finset.range (L + 1),
      ((M.cumDiscount t ω : ℝ) : EReal) * M.u.eval (M.inducedConsumption c s₀ t ω)
  ((∫⁻ ω, erealPosPart (sumTerm ω) ∂(M.pathLaw s₀.2.1 s₀.2.2) : ℝ≥0∞) : EReal) -
    ((∫⁻ ω, erealNegPart (sumTerm ω) ∂(M.pathLaw s₀.2.1 s₀.2.2) : ℝ≥0∞) : EReal)

lemma finiteHorizonUtility_def (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (L : ℕ) :
    M.finiteHorizonUtility c s₀ L =
      let sumTerm : TrajectorySpace Z N E → EReal := fun ω ↦
        ∑ t ∈ Finset.range (L + 1),
          ((M.cumDiscount t ω : ℝ) : EReal) * M.u.eval (M.inducedConsumption c s₀ t ω)
      ((∫⁻ ω, erealPosPart (sumTerm ω) ∂(M.pathLaw s₀.2.1 s₀.2.2) : ℝ≥0∞) : EReal) -
        ((∫⁻ ω, erealNegPart (sumTerm ω) ∂(M.pathLaw s₀.2.1 s₀.2.2) : ℝ≥0∞) : EReal) := rfl

/-- Overtaking criterion: `c₁` overtakes `c₂` when
`limsup_{L → ∞} (V_{c₂, L}(s) - V_{c₁, L}(s)) ≤ 0` for all initial states `s ∈ S`. -/
@[expose] def Overtakes (c₁ c₂ : M.FeasiblePolicy) : Prop :=
  ∀ s : M.StateSpace,
    limsup (fun L ↦ M.finiteHorizonUtility c₂ s L - M.finiteHorizonUtility c₁ s L) atTop ≤ 0

lemma overtakes_def (c₁ c₂ : M.FeasiblePolicy) :
    M.Overtakes c₁ c₂ ↔
      ∀ s : M.StateSpace,
        limsup (fun L ↦ M.finiteHorizonUtility c₂ s L - M.finiteHorizonUtility c₁ s L)
          atTop ≤ 0 := Iff.rfl

/-- Optimal policy under the overtaking criterion: `c*` overtakes every feasible policy `c`. -/
@[expose] def IsOptimalPolicy (cStar : M.FeasiblePolicy) : Prop :=
  ∀ c : M.FeasiblePolicy, M.Overtakes cStar c

lemma isOptimalPolicy_def (cStar : M.FeasiblePolicy) :
    M.IsOptimalPolicy cStar ↔ ∀ c : M.FeasiblePolicy, M.Overtakes cStar c := Iff.rfl

/-- First-order optimality condition (Eq. (5), `ifp_bayes.tex:436–444`) for a policy `c : S → ℝ`. -/
@[expose] def EulerCondition (c : M.StateSpace → ℝ) : Prop :=
  ∀ s : M.StateSpace,
    M.u.marginal (c s) = M.eulerRHS c (c s) s.1 s.2.1 s.2.2

lemma eulerCondition_def (c : M.StateSpace → ℝ) :
    M.EulerCondition c ↔
      ∀ s : M.StateSpace, M.u.marginal (c s) = M.eulerRHS c (c s) s.1 s.2.1 s.2.2 := Iff.rfl

/-- Transversality condition (Eq. (7), `ifp_bayes.tex:457–461`) for a feasible policy `c`. -/
@[expose] def TransversalityCondition (c : M.FeasiblePolicy) : Prop :=
  ∀ s₀ : M.StateSpace,
    Tendsto (fun t : ℕ ↦
      ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω) *
        M.u.marginal (M.inducedConsumption c s₀ t ω) *
        ENNReal.ofReal (M.inducedWealth c s₀ t ω)
        ∂(M.pathLaw s₀.2.1 s₀.2.2))
      atTop (𝓝 0)

lemma transversalityCondition_def (c : M.FeasiblePolicy) :
    M.TransversalityCondition c ↔
      ∀ s₀ : M.StateSpace,
        Tendsto (fun t : ℕ ↦
          ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω) *
            M.u.marginal (M.inducedConsumption c s₀ t ω) *
            ENNReal.ofReal (M.inducedWealth c s₀ t ω)
            ∂(M.pathLaw s₀.2.1 s₀.2.2))
          atTop (𝓝 0) := Iff.rfl

end StochasticProcess

end SavingsModel

end Papers.arxiv_2603_08663

end

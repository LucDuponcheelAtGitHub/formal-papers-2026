module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Zhu, Yassine Bohafid, Omar Kadir,
   Dimitris Bertsimas, "Robust Optimization for Green Ammonia Production", arXiv:2606.08335,
   https://arxiv.org/abs/2606.08335. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.EllipsoidalGuarantee
public import Papers.arxiv_2606_08335.OperationalAARC

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Probabilistic Guarantees for the Operational Ellipsoidal--Box AARC

This module formalizes Appendix B.1 ("Probabilistic Guarantees", `main.tex:1130–1218`) of
*Robust Optimization for Green Ammonia Production*, establishing the Gaussian ellipsoidal robust
counterpart chance guarantee (`Lemma B.1`), the box-truncated conditional Gaussian guarantee
(`Proposition B.2`), the repaired distribution-free Hoeffding sub-Gaussian guarantees over
`[-1, 1]` (`Lemma B.3`) and `[-\overline{v}, 1 - \overline{v}]` (`Proposition B.4`) under Loewner
covariance lower bounds, the sharpness of `ε ≤ 1 / 2` in `Lemma B.1`, joint non-vacuity of the
repaired distribution-free guarantees, and two genuine-carrier counterexamples witnessing the
discrepancies in the unconditioned event bound of `Proposition B.2`'s proof and the omitted
covariance lower-bound hypothesis in `Lemma B.3` and `Proposition B.4`, all under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Standard normal quantile and constraint events**: `stdNormalQuantile`,
   `genericConstraintEvent`, `genericConstraintEventEuclid`, and `operationalBoxEuclid`.
2. **Gaussian ellipsoidal chance guarantee (`Lemma B.1`)**:
   `lemma_1_gaussian_ellipsoidal_rc_guarantee`, `lemma_1_ellipsoidal_rc_iff`, and
   `lemma_1_ellipsoidal_rc_iff_false_of_one_half_lt`.
3. **Truncated Gaussian conditional chance guarantee (`Proposition B.2`)**:
   `proposition_4_truncated_gaussian_guarantee` and
   `proposition_4_truncated_gaussian_guarantee_cond_real`.
4. **Repaired distribution-free sub-Gaussian guarantees (`Lemma B.3`, `Proposition B.4`)**:
   `repaired_lemma_2_dist_free_guarantee`, `repaired_lemma_2_dist_free_guarantee_log`,
   `repaired_proposition_5_dist_free_bounded_guarantee`,
   `repaired_proposition_5_dist_free_bounded_guarantee_of_one_le`, and
   `repaired_lemma2_prop5_nonvacuity_witness`.
5. **Discrepancy counterexamples**: `erratum_prop4_unconditioned_event_counterexample` and
   `erratum_lemma2_prop5_general_sigma_counterexample`.
-/

namespace Papers.arxiv_2606_08335

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix MatrixOrder

public section

noncomputable section

/-! ### Standard normal quantile and operational constraint events -/

/-- The `p`-quantile `Φ⁻¹(p)` of the standard univariate normal distribution `𝒩(0, 1)`. -/
def stdNormalQuantile (p : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).quantile p

theorem stdNormalQuantile_def :
    stdNormalQuantile = fun p ↦ (ProbabilityTheory.gaussianReal 0 1).quantile p := by
  ext p; rw [stdNormalQuantile]

@[simp, grind =]
theorem stdNormalQuantile_apply (p : ℝ) :
    stdNormalQuantile p = (ProbabilityTheory.gaussianReal 0 1).quantile p := by
  rw [stdNormalQuantile]

/-- Satisfaction event `{u | genericConstraintLHS D rule psi C u ≤ C.b}` in coordinate space
`OperationalIndex T → ℝ`. -/
def genericConstraintEvent {T : ℕ} (D : OperationalData T) (rule : FullAffineRule T)
    (psi : ℝ) (C : GenericConstraint T) : Set (OperationalIndex T → ℝ) :=
  {u | genericConstraintLHS D rule psi C u ≤ C.b}

theorem genericConstraintEvent_def {T : ℕ} (D : OperationalData T) (rule : FullAffineRule T)
    (psi : ℝ) (C : GenericConstraint T) :
    genericConstraintEvent D rule psi C =
      {u | genericConstraintLHS D rule psi C u ≤ C.b} := by
  exact (by rw [genericConstraintEvent] : genericConstraintEvent D rule psi C = _)

@[simp, grind =]
theorem mem_genericConstraintEvent_iff {T : ℕ} {D : OperationalData T} {rule : FullAffineRule T}
    {psi : ℝ} {C : GenericConstraint T} {u : OperationalIndex T → ℝ} :
    u ∈ genericConstraintEvent D rule psi C ↔ genericConstraintLHS D rule psi C u ≤ C.b := by
  rw [genericConstraintEvent_def]; rfl

/-- Satisfaction event `{u | genericConstraintLHS D rule psi C u.ofLp ≤ C.b}` on
`EuclideanSpace ℝ (OperationalIndex T)`. -/
def genericConstraintEventEuclid {T : ℕ} (D : OperationalData T) (rule : FullAffineRule T)
    (psi : ℝ) (C : GenericConstraint T) : Set (EuclideanSpace ℝ (OperationalIndex T)) :=
  {u | genericConstraintLHS D rule psi C u.ofLp ≤ C.b}

theorem genericConstraintEventEuclid_def {T : ℕ} (D : OperationalData T)
    (rule : FullAffineRule T) (psi : ℝ) (C : GenericConstraint T) :
    genericConstraintEventEuclid D rule psi C =
      {u | genericConstraintLHS D rule psi C u.ofLp ≤ C.b} := by
  exact (by rw [genericConstraintEventEuclid] : genericConstraintEventEuclid D rule psi C = _)

@[simp, grind =]
theorem mem_genericConstraintEventEuclid_iff {T : ℕ} {D : OperationalData T}
    {rule : FullAffineRule T} {psi : ℝ} {C : GenericConstraint T}
    {u : EuclideanSpace ℝ (OperationalIndex T)} :
    u ∈ genericConstraintEventEuclid D rule psi C ↔
      genericConstraintLHS D rule psi C u.ofLp ≤ C.b := by
  rw [genericConstraintEventEuclid_def]; rfl

/-- Capacity-factor perturbation box `[-\overline{v}, 1 - \overline{v}]` on
`EuclideanSpace ℝ (OperationalIndex T)`. -/
def operationalBoxEuclid {T : ℕ} (D : OperationalData T) :
    Set (EuclideanSpace ℝ (OperationalIndex T)) :=
  {u | ∀ idx, -forecastVec D idx ≤ u idx ∧ u idx ≤ 1 - forecastVec D idx}

theorem operationalBoxEuclid_def {T : ℕ} (D : OperationalData T) :
    operationalBoxEuclid D =
      {u | ∀ idx, -forecastVec D idx ≤ u idx ∧ u idx ≤ 1 - forecastVec D idx} := by
  exact (by rw [operationalBoxEuclid] : operationalBoxEuclid D = _)

@[grind =]
theorem mem_operationalBoxEuclid_iff {T : ℕ} {D : OperationalData T}
    {u : EuclideanSpace ℝ (OperationalIndex T)} :
    u ∈ operationalBoxEuclid D ↔
      ∀ idx, -forecastVec D idx ≤ u idx ∧ u idx ≤ 1 - forecastVec D idx := by
  rw [operationalBoxEuclid_def]; rfl

private lemma dotProduct_ofLp_eq_inner {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (u : EuclideanSpace ℝ ι) :
    q ⬝ᵥ u.ofLp = ⟪WithLp.toLp 2 q, u⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

private lemma genericConstraintEventEuclid_eq_halfspace {T : ℕ} (D : OperationalData T)
    (rule : FullAffineRule T) (psi : ℝ) (C : GenericConstraint T) :
    genericConstraintEventEuclid D rule psi C =
      {u : EuclideanSpace ℝ (OperationalIndex T) |
        constraintConstTerm D rule psi C +
          ⟪WithLp.toLp 2 (constraintUncertCoeff D rule C), u⟫_ℝ ≤ C.b} := by
  ext u
  rw [mem_genericConstraintEventEuclid_iff, genericConstraintLHS_eq_const_add_dotProduct,
    dotProduct_ofLp_eq_inner]
  rfl

/-! ### Gaussian ellipsoidal robust counterpart guarantee -/

/-- **Gaussian ellipsoidal chance guarantee**: if `u ~ 𝒩(0, Σ)` with `Σ` positive semidefinite
and the standard-quantile ellipsoidal robust counterpart holds at level `1 - ε` (`0 < ε < 1`),
then the generic operational constraint is satisfied with probability at least `1 - ε`. -/
theorem lemma_1_gaussian_ellipsoidal_rc_guarantee {T : ℕ} {D : OperationalData T}
    (hSigma : D.sigma.PosSemidef) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (rule : FullAffineRule T) (psi : ℝ) (C : GenericConstraint T)
    (hbound : constraintConstTerm D rule psi C +
      stdNormalQuantile (1 - ε) *
        ‖WithLp.toLp 2 (CFC.sqrt D.sigma *ᵥ constraintUncertCoeff D rule C)‖ ≤ C.b) :
    1 - ε ≤
      (ProbabilityTheory.multivariateGaussian
        (0 : EuclideanSpace ℝ (OperationalIndex T)) D.sigma).real
        (genericConstraintEventEuclid D rule psi C) := by
  rw [genericConstraintEventEuclid_eq_halfspace D rule psi C]
  rw [stdNormalQuantile_apply] at hbound
  exact ChanceConstrained.gaussian_halfspace_chance_of_quantile_le hSigma hε0 hε1 hbound

/-- **Ellipsoidal robust counterpart equivalence**: for `0 < ε ≤ 1 / 2` and positive-semidefinite
`D.sigma`, the standard-quantile margin `c_l + Φ⁻¹(1 - ε) ‖Σ^{1/2} q_l‖₂ ≤ b_l` is equivalent to
robust satisfaction over the whitened ball `{ξ : ‖ξ‖₂ ≤ Φ⁻¹(1 - ε)}`. -/
theorem lemma_1_ellipsoidal_rc_iff {T : ℕ} {D : OperationalData T}
    (hSigma : D.sigma.PosSemidef) {ε : ℝ} (hε0 : 0 < ε) (hεHalf : ε ≤ 1 / 2)
    (rule : FullAffineRule T) (psi : ℝ) (C : GenericConstraint T) :
    (constraintConstTerm D rule psi C +
      stdNormalQuantile (1 - ε) *
        ‖WithLp.toLp 2 (CFC.sqrt D.sigma *ᵥ constraintUncertCoeff D rule C)‖ ≤ C.b) ↔
    (∀ ξ : OperationalIndex T → ℝ,
      ‖WithLp.toLp 2 ξ‖ ≤ stdNormalQuantile (1 - ε) →
      genericConstraintLHS D rule psi C (CFC.sqrt D.sigma *ᵥ ξ) ≤ C.b) := by
  rw [stdNormalQuantile_apply]
  have hiff := ChanceConstrained.gaussian_halfspace_ellipsoid_iff
    (q := constraintUncertCoeff D rule C) (c := constraintConstTerm D rule psi C)
    (b := C.b) hSigma hε0 hεHalf
  have hdec : (let _ : DecidableEq (OperationalIndex T) :=
      Classical.decEq (OperationalIndex T); CFC.sqrt D.sigma) = CFC.sqrt D.sigma := by
    congr 1
  rw [hdec] at hiff
  refine hiff.trans (forall₂_congr fun ξ _ ↦ ?_)
  rw [genericConstraintLHS_eq_const_add_dotProduct]

/-! ### Truncated Gaussian conditional chance guarantee -/

/-- **Truncated Gaussian chance guarantee**: let `P = 𝒩(0, Σ)` with `Σ` positive semidefinite and
`p_B = P.real [-\overline{v}, 1 - \overline{v}] > 0`. If `AARCFeasible D rule psi C` holds with
`D.omega = Φ⁻¹(1 - ε p_B)` for `0 < ε < 1`, then the conditional probability of constraint
satisfaction given the capacity-factor box `B = [-\overline{v}, 1 - \overline{v}]` is at least
`1 - ε`, in both real-ratio and `ProbabilityTheory.cond` forms. -/
theorem proposition_4_truncated_gaussian_guarantee {T : ℕ} {D : OperationalData T}
    (hSigma : D.sigma.PosSemidef) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hpB : 0 < (ProbabilityTheory.multivariateGaussian
      (0 : EuclideanSpace ℝ (OperationalIndex T)) D.sigma).real (operationalBoxEuclid D))
    (hOmega : D.omega = stdNormalQuantile (1 - ε *
      (ProbabilityTheory.multivariateGaussian
        (0 : EuclideanSpace ℝ (OperationalIndex T)) D.sigma).real (operationalBoxEuclid D)))
    (rule : FullAffineRule T) (psi : ℝ) (C : GenericConstraint T)
    (haarc : AARCFeasible D rule psi C) :
    (1 - ε ≤
      (ProbabilityTheory.multivariateGaussian
        (0 : EuclideanSpace ℝ (OperationalIndex T)) D.sigma).real
        (genericConstraintEventEuclid D rule psi C ∩ operationalBoxEuclid D) /
      (ProbabilityTheory.multivariateGaussian
        (0 : EuclideanSpace ℝ (OperationalIndex T)) D.sigma).real (operationalBoxEuclid D)) ∧
    (ENNReal.ofReal (1 - ε) ≤
      (ProbabilityTheory.cond
        (ProbabilityTheory.multivariateGaussian
          (0 : EuclideanSpace ℝ (OperationalIndex T)) D.sigma)
        (operationalBoxEuclid D))
        (genericConstraintEventEuclid D rule psi C)) := by
  rw [AARCFeasible_def, hOmega, stdNormalQuantile_apply] at haarc
  rw [operationalBoxEuclid_def] at hpB haarc ⊢
  rw [genericConstraintEventEuclid_eq_halfspace]
  exact ⟨ChanceConstrained.gaussian_cond_ellipsoidalBox_chance_guarantee
      hSigma hε0 hε1 hpB haarc,
    ChanceConstrained.gaussian_cond_ellipsoidalBox_chance_guarantee_cond
      hSigma hε0 hε1 hpB haarc⟩

/-- Real-valued conditional probability corollary of `proposition_4_truncated_gaussian_guarantee`.
-/
theorem proposition_4_truncated_gaussian_guarantee_cond_real {T : ℕ} {D : OperationalData T}
    (hSigma : D.sigma.PosSemidef) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hpB : 0 < (ProbabilityTheory.multivariateGaussian
      (0 : EuclideanSpace ℝ (OperationalIndex T)) D.sigma).real (operationalBoxEuclid D))
    (hOmega : D.omega = stdNormalQuantile (1 - ε *
      (ProbabilityTheory.multivariateGaussian
        (0 : EuclideanSpace ℝ (OperationalIndex T)) D.sigma).real (operationalBoxEuclid D)))
    (rule : FullAffineRule T) (psi : ℝ) (C : GenericConstraint T)
    (haarc : AARCFeasible D rule psi C) :
    1 - ε ≤
      (ProbabilityTheory.cond
        (ProbabilityTheory.multivariateGaussian
          (0 : EuclideanSpace ℝ (OperationalIndex T)) D.sigma)
        (operationalBoxEuclid D)).real
        (genericConstraintEventEuclid D rule psi C) := by
  rw [AARCFeasible_def, hOmega, stdNormalQuantile_apply] at haarc
  rw [operationalBoxEuclid_def] at hpB haarc ⊢
  rw [genericConstraintEventEuclid_eq_halfspace D rule psi C]
  exact ChanceConstrained.gaussian_cond_ellipsoidalBox_chance_guarantee_cond_real
    hSigma hε0 hε1 hpB haarc

/-! ### Repaired distribution-free sub-Gaussian guarantees -/

/-- **Repaired distribution-free Hoeffding guarantee on `[-1, 1]`**: for independent zero-mean
uncertainties supported in `[-1, 1]`, if the scaling matrix `D.sigma` dominates the identity
in the Loewner order (`1 ≤ D.sigma`) and the `L = -1, U = 1` AARC holds with radius `0 ≤ D.omega`,
then the generic operational constraint holds with probability at least `1 - exp(-Ω² / 2)`. -/
theorem repaired_lemma_2_dist_free_guarantee {Ω₀ : Type*} {T : ℕ}
    [MeasurableSpace Ω₀] {μ : MeasureTheory.Measure Ω₀} [IsProbabilityMeasure μ]
    {D : OperationalData T} {u : OperationalIndex T → Ω₀ → ℝ}
    (hindep : ProbabilityTheory.iIndepFun u μ)
    (hmeas : ∀ idx, AEMeasurable (u idx) μ)
    (hmean : ∀ idx, μ[u idx] = 0)
    (hbdd : ∀ idx, ∀ᵐ ω ∂μ, u idx ω ∈ Set.Icc (-1 : ℝ) 1)
    (hSigma : (1 : Matrix (OperationalIndex T) (OperationalIndex T) ℝ) ≤ D.sigma)
    (hOmega : 0 ≤ D.omega)
    (rule : FullAffineRule T) (psi : ℝ) (C : GenericConstraint T)
    (hcert : ∃ α β : OperationalIndex T → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      constraintConstTerm D rule psi C + ∑ idx, β idx + ∑ idx, α idx +
        D.omega *
          ‖WithLp.toLp 2 (CFC.sqrt D.sigma *ᵥ (constraintUncertCoeff D rule C - β + α))‖ ≤ C.b) :
    1 - Real.exp (-D.omega ^ 2 / 2) ≤
      μ.real {ω | genericConstraintLHS D rule psi C (fun idx ↦ u idx ω) ≤ C.b} := by
  have hset : {ω | genericConstraintLHS D rule psi C (fun idx ↦ u idx ω) ≤ C.b} =
      {ω | constraintConstTerm D rule psi C +
        ∑ idx, constraintUncertCoeff D rule C idx * u idx ω ≤ C.b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, genericConstraintLHS_eq_const_add_dotProduct, dotProduct]
  rw [hset]
  exact ChanceConstrained.hoeffding_ellipsoidalBox_chance_guarantee_of_one_le
    hindep hmeas hmean hbdd hSigma hOmega hcert

/-- Logarithmic risk-level specialization of `repaired_lemma_2_dist_free_guarantee` with
`D.omega = √(2 * Real.log ε⁻¹)` for `ε ∈ (0, 1]`. -/
theorem repaired_lemma_2_dist_free_guarantee_log {Ω₀ : Type*} {T : ℕ}
    [MeasurableSpace Ω₀] {μ : MeasureTheory.Measure Ω₀} [IsProbabilityMeasure μ]
    {D : OperationalData T} {u : OperationalIndex T → Ω₀ → ℝ}
    (hindep : ProbabilityTheory.iIndepFun u μ)
    (hmeas : ∀ idx, AEMeasurable (u idx) μ)
    (hmean : ∀ idx, μ[u idx] = 0)
    (hbdd : ∀ idx, ∀ᵐ ω ∂μ, u idx ω ∈ Set.Icc (-1 : ℝ) 1)
    (hSigma : (1 : Matrix (OperationalIndex T) (OperationalIndex T) ℝ) ≤ D.sigma)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hOmega : D.omega = √(2 * Real.log ε⁻¹))
    (rule : FullAffineRule T) (psi : ℝ) (C : GenericConstraint T)
    (hcert : ∃ α β : OperationalIndex T → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      constraintConstTerm D rule psi C + ∑ idx, β idx + ∑ idx, α idx +
        D.omega *
          ‖WithLp.toLp 2 (CFC.sqrt D.sigma *ᵥ (constraintUncertCoeff D rule C - β + α))‖ ≤ C.b) :
    1 - ε ≤
      μ.real {ω | genericConstraintLHS D rule psi C (fun idx ↦ u idx ω) ≤ C.b} := by
  have h := repaired_lemma_2_dist_free_guarantee hindep hmeas hmean hbdd hSigma
    (hOmega ▸ Real.sqrt_nonneg _) rule psi C hcert
  rw [hOmega] at h
  have hlog_nn : 0 ≤ 2 * Real.log ε⁻¹ :=
    mul_nonneg zero_le_two (Real.log_nonneg ((one_le_inv₀ hε.1).mpr hε.2))
  have hexp : Real.exp (-(√(2 * Real.log ε⁻¹)) ^ 2 / 2) = ε := by
    rw [Real.sq_sqrt hlog_nn]
    have hdiv : -(2 * Real.log ε⁻¹) / 2 = Real.log ε := by
      rw [Real.log_inv]; ring
    rw [hdiv, Real.exp_log hε.1]
  rwa [hexp] at h

/-- **Repaired distribution-free sub-Gaussian guarantee on `[-\overline{v}, 1 - \overline{v}]`**:
for independent zero-mean uncertainties supported in `[-\overline{v}, 1 - \overline{v}]` with
`0 ≤ \overline{v} ≤ 1` (interval width `1`, half-width `1 / 2`), if `(1 / 4 : ℝ) • 1 ≤ D.sigma` in
the Loewner order and `AARCFeasible D rule psi C` holds with `D.omega = √(2 * Real.log ε⁻¹)` for
`ε ∈ (0, 1]`, then the generic operational constraint holds with probability at least `1 - ε`. -/
theorem repaired_proposition_5_dist_free_bounded_guarantee {Ω₀ : Type*} {T : ℕ}
    [MeasurableSpace Ω₀] {μ : MeasureTheory.Measure Ω₀} [IsProbabilityMeasure μ]
    {D : OperationalData T} {u : OperationalIndex T → Ω₀ → ℝ}
    (hindep : ProbabilityTheory.iIndepFun u μ)
    (hmeas : ∀ idx, AEMeasurable (u idx) μ)
    (hmean : ∀ idx, μ[u idx] = 0)
    (hbdd : ∀ idx, ∀ᵐ ω ∂μ, u idx ω ∈ Set.Icc (-forecastVec D idx) (1 - forecastVec D idx))
    (hSigma : (1 / 4 : ℝ) • (1 : Matrix (OperationalIndex T) (OperationalIndex T) ℝ) ≤ D.sigma)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hOmega : D.omega = √(2 * Real.log ε⁻¹))
    (rule : FullAffineRule T) (psi : ℝ) (C : GenericConstraint T)
    (haarc : AARCFeasible D rule psi C) :
    1 - ε ≤
      μ.real {ω | genericConstraintLHS D rule psi C (fun idx ↦ u idx ω) ≤ C.b} := by
  have hLU : ∀ idx, (-forecastVec D) idx ≤ (1 - forecastVec D) idx := fun idx ↦ by
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.one_apply]
    linarith
  have hwidth : ∀ idx, (1 - forecastVec D) idx - (-forecastVec D) idx ≤ 1 := fun idx ↦ by
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.one_apply]
    linarith
  have hset : {ω | genericConstraintLHS D rule psi C (fun idx ↦ u idx ω) ≤ C.b} =
      {ω | constraintConstTerm D rule psi C +
        ∑ idx, constraintUncertCoeff D rule C idx * u idx ω ≤ C.b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, genericConstraintLHS_eq_const_add_dotProduct, dotProduct]
  rw [AARCFeasible_def, hOmega] at haarc
  rw [hset]
  have h := ChanceConstrained.hoeffding_ellipsoidalBox_chance_guarantee_of_quarter_one_le
    hindep hmeas hmean hLU hwidth hbdd hSigma (Real.sqrt_nonneg _) haarc
  have hlog_nn : 0 ≤ 2 * Real.log ε⁻¹ :=
    mul_nonneg zero_le_two (Real.log_nonneg ((one_le_inv₀ hε.1).mpr hε.2))
  have hexp : Real.exp (-(√(2 * Real.log ε⁻¹)) ^ 2 / 2) = ε := by
    rw [Real.sq_sqrt hlog_nn]
    have hdiv : -(2 * Real.log ε⁻¹) / 2 = Real.log ε := by
      rw [Real.log_inv]; ring
    rw [hdiv, Real.exp_log hε.1]
  rwa [hexp] at h

/-- Corollary of `repaired_proposition_5_dist_free_bounded_guarantee` under the stronger Loewner
bound `(1 : Matrix (OperationalIndex T) (OperationalIndex T) ℝ) ≤ D.sigma`. -/
theorem repaired_proposition_5_dist_free_bounded_guarantee_of_one_le {Ω₀ : Type*} {T : ℕ}
    [MeasurableSpace Ω₀] {μ : MeasureTheory.Measure Ω₀} [IsProbabilityMeasure μ]
    {D : OperationalData T} {u : OperationalIndex T → Ω₀ → ℝ}
    (hindep : ProbabilityTheory.iIndepFun u μ)
    (hmeas : ∀ idx, AEMeasurable (u idx) μ)
    (hmean : ∀ idx, μ[u idx] = 0)
    (hbdd : ∀ idx, ∀ᵐ ω ∂μ, u idx ω ∈ Set.Icc (-forecastVec D idx) (1 - forecastVec D idx))
    (hSigma : (1 : Matrix (OperationalIndex T) (OperationalIndex T) ℝ) ≤ D.sigma)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hOmega : D.omega = √(2 * Real.log ε⁻¹))
    (rule : FullAffineRule T) (psi : ℝ) (C : GenericConstraint T)
    (haarc : AARCFeasible D rule psi C) :
    1 - ε ≤
      μ.real {ω | genericConstraintLHS D rule psi C (fun idx ↦ u idx ω) ≤ C.b} := by
  have hquarter :
      (1 / 4 : ℝ) • (1 : Matrix (OperationalIndex T) (OperationalIndex T) ℝ) ≤ D.sigma :=
    le_trans (by
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v ↦ ?_⟩
      · ext i j; by_cases h : i = j <;> simp [h, eq_comm]
      · simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul]
        have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun idx _ ↦ mul_self_nonneg (v idx)
        linarith) hSigma
  exact repaired_proposition_5_dist_free_bounded_guarantee
    hindep hmeas hmean hbdd hquarter hε hOmega rule psi C haarc

/-! ### Compiling genuine-carrier discrepancy counterexamples -/

private noncomputable def errataUnitWindSigma :
    Matrix (OperationalIndex 1) (OperationalIndex 1) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦ match idx₁.1, idx₂.1 with | .wind, .wind => 1 | _, _ => 0

private lemma errataUnitWindSigma_posSemidef : errataUnitWindSigma.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext ⟨s₁, t₁⟩ ⟨s₂, t₂⟩
    fin_cases t₁; fin_cases t₂; cases s₁ <;> cases s₂ <;> simp [errataUnitWindSigma]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_unique,
      sum_operationalSource, errataUnitWindSigma, Matrix.of_apply]
    have hnn : 0 ≤ (1 : ℝ) * x (.wind, default) ^ 2 := by positivity
    linarith

private def errataEWind : OperationalIndex 1 → ℝ :=
  fun idx ↦ match idx.1 with | .wind => 1 | .solar => 0

private def errataESolar : OperationalIndex 1 → ℝ :=
  fun idx ↦ match idx.1 with | .solar => 1 | .wind => 0

private def errataSimpleConstraint (b : ℝ) : GenericConstraint 1 where
  aBar := 0; deltaPsi := 0; deltaE := 1; tEnergy := 0
  dX _ _ := 0; dW _ _ := 0; b := b

private def errataZeroRule : FullAffineRule 1 where
  zX _ _ := 0; vX _ _ _ := 0; zW _ _ := 0; vW _ _ _ := 0

private noncomputable def errataOperationalData (vWind : ℝ)
    (sigma : Matrix (OperationalIndex 1) (OperationalIndex 1) ℝ) (omega : ℝ) :
    OperationalData 1 where
  vBarSolar := fun _ ↦ 0; vBarWind := fun _ ↦ vWind
  xBInit := 0; wH2Init := 0
  K | .solar => 0 | .wind => 1 | _ => 1
  deltaB := 1; deltaE := 1; yearIdx := 0; hoursYear := 1
  etaRTE := 1; etaHeat := 1; sBMax := 1; sH2Max := 1
  lambdaB := 1; lambdaH2 := 1
  phiEH2Comp := 1; phiEH2 := 1; phiEN2 := 1; phiEH2O := 1; phiENH3 := 1
  phiMH2H2O := 1; phiMNH3N2 := 1; phiMNH3H2 := 1
  lambdaHBMin := 0; lambdaHBE := 0
  kB := 0; kH := 0; mGrid := 0
  sigma := sigma; omega := omega

/-- **Counterexample for the unconditioned event bound in the truncated Gaussian proof**:
with `T = 1`, `vBar = (0, 1)`, `Σ = diag(0, 1)`, `ε = 1 / 2`, `p_B = P.real [-\overline{v}, 1 -
\overline{v}] > 0`, and `Ω = Φ⁻¹(1 - ε p_B)`, `AARCFeasible` holds for `u_w ≤ 0` (via the upper
box multiplier `β_w = 1`), yet the unconditioned Gaussian probability `P.real {u | u_w ≤ 0}`
equals `1 / 2`, which is strictly less than `1 - ε p_B`. -/
theorem erratum_prop4_unconditioned_event_counterexample :
    ∃ (D : OperationalData 1) (rule : FullAffineRule 1) (C : GenericConstraint 1),
      let P := ProbabilityTheory.multivariateGaussian
        (0 : EuclideanSpace ℝ (OperationalIndex 1)) D.sigma
      let pB := P.real (operationalBoxEuclid D)
      D.sigma.PosSemidef ∧
      0 ≤ forecastVec D ∧ forecastVec D ≤ 1 ∧
      0 < pB ∧
      D.omega = stdNormalQuantile (1 - (1 / 2 : ℝ) * pB) ∧
      AARCFeasible D rule 0 C ∧
      P.real (genericConstraintEventEuclid D rule 0 C) = 1 / 2 ∧
      P.real (genericConstraintEventEuclid D rule 0 C) < 1 - (1 / 2 : ℝ) * pB := by
  let P := ProbabilityTheory.multivariateGaussian
    (0 : EuclideanSpace ℝ (OperationalIndex 1)) errataUnitWindSigma
  let coordW : EuclideanSpace ℝ (OperationalIndex 1) → ℝ :=
    fun u ↦ ⟪WithLp.toLp 2 errataEWind, u⟫_ℝ
  let coordS : EuclideanSpace ℝ (OperationalIndex 1) → ℝ :=
    fun u ↦ ⟪WithLp.toLp 2 errataESolar, u⟫_ℝ
  have hmeasW : Measurable coordW := (innerSL ℝ (WithLp.toLp 2 errataEWind)).continuous.measurable
  have hmeasS : Measurable coordS :=
    (innerSL ℝ (WithLp.toLp 2 errataESolar)).continuous.measurable
  have hcoordW_apply : ∀ u : EuclideanSpace ℝ (OperationalIndex 1), coordW u = u (.wind, 0) := by
    intro u
    simp [coordW, PiLp.inner_apply, Fintype.sum_prod_type, sum_operationalSource, errataEWind]
  have hcoordS_apply : ∀ u : EuclideanSpace ℝ (OperationalIndex 1), coordS u = u (.solar, 0) := by
    intro u
    simp [coordS, PiLp.inner_apply, Fintype.sum_prod_type, sum_operationalSource, errataESolar]
  have hmapW : P.map coordW = ProbabilityTheory.gaussianReal 0 1 := by
    have h := TauCeti.Probability.map_inner_multivariateGaussian
      (0 : EuclideanSpace ℝ (OperationalIndex 1)) (WithLp.toLp 2 errataEWind)
      errataUnitWindSigma_posSemidef
    have hvar : ⟪WithLp.toLp 2 errataEWind,
        WithLp.toLp 2 (errataUnitWindSigma *ᵥ errataEWind)⟫_ℝ = 1 := by
      simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        sum_operationalSource, errataEWind, errataUnitWindSigma]
    simpa [P, coordW, hvar] using h
  have hmapS : P.map coordS = ProbabilityTheory.gaussianReal 0 0 := by
    have h := TauCeti.Probability.map_inner_multivariateGaussian
      (0 : EuclideanSpace ℝ (OperationalIndex 1)) (WithLp.toLp 2 errataESolar)
      errataUnitWindSigma_posSemidef
    have hvar : ⟪WithLp.toLp 2 errataESolar,
        WithLp.toLp 2 (errataUnitWindSigma *ᵥ errataESolar)⟫_ℝ = 0 := by
      simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        sum_operationalSource, errataESolar, errataUnitWindSigma]
    simpa [P, coordS, hvar] using h
  let B0 : Set (EuclideanSpace ℝ (OperationalIndex 1)) :=
    {u | ∀ idx, -forecastVec (errataOperationalData 1 errataUnitWindSigma 0) idx ≤ u idx ∧
      u idx ≤ 1 - forecastVec (errataOperationalData 1 errataUnitWindSigma 0) idx}
  have hB0_eq : B0 = (coordS ⁻¹' Set.Icc 0 1) ∩ (coordW ⁻¹' Set.Icc (-1) 0) := by
    ext u
    simp only [B0, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc,
      hcoordS_apply, hcoordW_apply, Prod.forall, Fin.forall_fin_one, forecastVec_def,
      errataOperationalData]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h a ↦ ?_⟩
    · simpa using h .solar
    · simpa using h .wind
    · cases a <;> simp [h]
  have hS_null : P (coordS ⁻¹' Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    have hmap_compl : (P.map coordS) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [hmapS, gaussianReal_zero_var, Measure.dirac_apply' _ measurableSet_Icc.compl]
      simp
    rwa [Measure.map_apply hmeasS measurableSet_Icc.compl] at hmap_compl
  have hpB0_eq : P.real B0 = (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 0) := by
    have hmeas_inter : P.real ((coordS ⁻¹' Set.Icc 0 1) ∩ (coordW ⁻¹' Set.Icc (-1) 0)) =
        P.real (coordW ⁻¹' Set.Icc (-1) 0) := by
      rw [measureReal_def, measureReal_def]
      congr 1
      refine measure_eq_measure_of_null_sdiff Set.inter_subset_right ?_
      have hdiff : coordW ⁻¹' Set.Icc (-1 : ℝ) 0 \
          (coordS ⁻¹' Set.Icc 0 1 ∩ coordW ⁻¹' Set.Icc (-1) 0) ⊆
          (coordS ⁻¹' Set.Icc 0 1)ᶜ := by
        intro u hu; exact fun hs ↦ hu.2 ⟨hs, hu.1⟩
      exact measure_mono_null hdiff hS_null
    rw [hB0_eq, hmeas_inter, ← map_measureReal_apply hmeasW measurableSet_Icc, hmapW]
  let pB := P.real B0
  let D := errataOperationalData 1 errataUnitWindSigma (stdNormalQuantile (1 - (1 / 2 : ℝ) * pB))
  let rule := errataZeroRule
  let C := errataSimpleConstraint 0
  have hB_eq : operationalBoxEuclid D = B0 := by
    ext u
    simp [operationalBoxEuclid_def, B0, D, errataOperationalData, forecastVec_def]
  have hpB_pos : 0 < pB := by
    dsimp only [pB]
    rw [hpB0_eq]
    refine TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
      (by norm_num : ((-1 : ℝ) : EReal) < (0 : ℝ)) fun x hx ↦ ?_
    have hx' : (-1 : ℝ) < x ∧ x < 0 :=
      ⟨EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hx.2⟩
    exact ⟨hx'.1.le, hx'.2.le⟩
  have hE_eq : genericConstraintEventEuclid D rule 0 C = coordW ⁻¹' Set.Iic 0 := by
    ext u
    rw [mem_genericConstraintEventEuclid_iff, genericConstraintLHS_apply]
    simp [rule, C, D, errataZeroRule, errataSimpleConstraint, errataOperationalData,
      dotProduct_constraintKSource, hcoordW_apply]
  have hPE : P.real (genericConstraintEventEuclid D rule 0 C) = 1 / 2 := by
    rw [hE_eq, ← map_measureReal_apply hmeasW measurableSet_Iic, hmapW,
      ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have hpB_le : pB ≤ 1 / 2 := by
    have hsub : B0 ⊆ genericConstraintEventEuclid D rule 0 C := by
      intro u hu
      rw [hB0_eq] at hu
      rw [hE_eq]
      exact hu.2.2
    exact (measureReal_mono hsub).trans_eq hPE
  have hv0 : 0 ≤ forecastVec D := by
    rintro ⟨s, t⟩; fin_cases t; cases s <;> norm_num [D, errataOperationalData, forecastVec_def]
  have hv1 : forecastVec D ≤ 1 := by
    rintro ⟨s, t⟩; fin_cases t; cases s <;> norm_num [D, errataOperationalData, forecastVec_def]
  have haarc : AARCFeasible D rule 0 C := by
    rw [AARCFeasible_def]
    refine ⟨0, errataEWind, le_rfl, fun ⟨s, _⟩ ↦ by cases s <;> norm_num [errataEWind], ?_⟩
    have hq : constraintUncertCoeff D rule C = errataEWind := by
      ext ⟨s, t⟩; fin_cases t
      cases s <;> simp [rule, C, D, errataZeroRule, errataSimpleConstraint,
        errataOperationalData, errataEWind, constraintUncertCoeff_apply]
    have hsub : constraintUncertCoeff D rule C - errataEWind + 0 = 0 := by
      rw [hq]; simp
    have hconst : constraintConstTerm D rule 0 C = 0 := by
      simp [rule, C, D, errataZeroRule, errataSimpleConstraint, errataOperationalData,
        constraintConstTerm_def]
    have hdotU : (1 - forecastVec D) ⬝ᵥ errataEWind = 0 := by
      simp [dotProduct, Fintype.sum_prod_type, sum_operationalSource,
        D, errataOperationalData, errataEWind]
    rw [hconst, hdotU, hsub]
    simp [C, errataSimpleConstraint]
  have hsigma_eq : D.sigma = errataUnitWindSigma := rfl
  refine ⟨D, rule, C, errataUnitWindSigma_posSemidef, hv0, hv1, ?_, ?_, haarc, ?_, ?_⟩
  · rw [hsigma_eq, hB_eq]
    exact hpB_pos
  · rw [hsigma_eq, hB_eq]
    rfl
  · rw [hsigma_eq]
    exact hPE
  · rw [hsigma_eq, hB_eq]
    change P.real (genericConstraintEventEuclid D rule 0 C) < 1 - (1 / 2 : ℝ) * pB
    linarith

private noncomputable def errataSmallWindSigma :
    Matrix (OperationalIndex 1) (OperationalIndex 1) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦ match idx₁.1, idx₂.1 with | .wind, .wind => 9 / 100 | _, _ => 0

private noncomputable def errataSmallWindSqrtSigma :
    Matrix (OperationalIndex 1) (OperationalIndex 1) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦ match idx₁.1, idx₂.1 with | .wind, .wind => 3 / 10 | _, _ => 0

private lemma errataSmallWindSigma_posSemidef : errataSmallWindSigma.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext ⟨s₁, t₁⟩ ⟨s₂, t₂⟩
    fin_cases t₁; fin_cases t₂; cases s₁ <;> cases s₂ <;> simp [errataSmallWindSigma]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_unique,
      sum_operationalSource, errataSmallWindSigma, Matrix.of_apply]
    have hnn : 0 ≤ (9 / 100 : ℝ) * x (.wind, default) ^ 2 := by positivity
    linarith

private lemma cfcSqrt_errataSmallWindSigma :
    CFC.sqrt errataSmallWindSigma = errataSmallWindSqrtSigma := by
  let R := CFC.sqrt errataSmallWindSigma
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg errataSmallWindSigma)
  have hS_nn : (0 : Matrix (OperationalIndex 1) (OperationalIndex 1) ℝ) ≤ errataSmallWindSigma :=
    Matrix.nonneg_iff_posSemidef.mpr errataSmallWindSigma_posSemidef
  have hsq : R * R = errataSmallWindSigma := CFC.sqrt_mul_sqrt_self errataSmallWindSigma hS_nn
  have hsym : R (.solar, 0) (.wind, 0) = R (.wind, 0) (.solar, 0) :=
    hR_psd.isHermitian.isSymm.apply (.wind, 0) (.solar, 0)
  have hd : (default : Fin 1) = 0 := rfl
  have h00_eq : R (.solar, 0) (.solar, 0) * R (.solar, 0) (.solar, 0) +
      R (.wind, 0) (.solar, 0) * R (.wind, 0) (.solar, 0) = 0 := by
    have h := congrFun (congrFun hsq (.solar, 0)) (.solar, 0)
    simp only [errataSmallWindSigma, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique,
      sum_operationalSource, Matrix.of_apply, hd, hsym] at h
    exact h
  have hss : R (.solar, 0) (.solar, 0) = 0 := by
    nlinarith [sq_nonneg (R (.solar, 0) (.solar, 0)), sq_nonneg (R (.wind, 0) (.solar, 0))]
  have hws : R (.wind, 0) (.solar, 0) = 0 := by
    nlinarith [sq_nonneg (R (.solar, 0) (.solar, 0)), sq_nonneg (R (.wind, 0) (.solar, 0))]
  have hsw : R (.solar, 0) (.wind, 0) = 0 := hsym.trans hws
  have hww_sq : R (.wind, 0) (.wind, 0) * R (.wind, 0) (.wind, 0) = 9 / 100 := by
    have h := congrFun (congrFun hsq (.wind, 0)) (.wind, 0)
    simp only [errataSmallWindSigma, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique,
      sum_operationalSource, Matrix.of_apply, hd, hsw, hws] at h
    linarith
  have hww_nn : 0 ≤ R (.wind, 0) (.wind, 0) := hR_psd.diag_nonneg
  have hww : R (.wind, 0) (.wind, 0) = 3 / 10 := by nlinarith
  ext ⟨s₁, t₁⟩ ⟨s₂, t₂⟩
  have ht₁ : t₁ = 0 := Subsingleton.elim t₁ 0
  have ht₂ : t₂ = 0 := Subsingleton.elim t₂ 0
  subst ht₁ ht₂
  cases s₁ <;> cases s₂
  · simpa [errataSmallWindSqrtSigma] using hss
  · simpa [errataSmallWindSqrtSigma] using hsw
  · simpa [errataSmallWindSqrtSigma] using hws
  · simpa [errataSmallWindSqrtSigma] using hww

private lemma iIndepFun_solarZero_wind (μ : MeasureTheory.Measure ℝ) [IsProbabilityMeasure μ] :
    ProbabilityTheory.iIndepFun
      (fun (idx : OperationalIndex 1) (ω : ℝ) ↦
        match idx.1 with | .solar => (0 : ℝ) | .wind => ω) μ := by
  let u : OperationalIndex 1 → ℝ → ℝ :=
    fun idx ω ↦ match idx.1 with | .solar => 0 | .wind => ω
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  let iS : OperationalIndex 1 := (.solar, 0)
  let iW : OperationalIndex 1 := (.wind, 0)
  by_cases hs : iS ∈ S
  · by_cases h0 : (0 : ℝ) ∈ sets iS
    · have hpreS : u iS ⁻¹' sets iS = Set.univ := by ext ω; simp [u, iS, h0]
      have hinter : (⋂ idx ∈ S, u idx ⁻¹' sets idx) =
          ⋂ idx ∈ S.erase iS, u idx ⁻¹' sets idx := by
        ext ω
        simp only [Set.mem_iInter, Finset.mem_erase]
        refine ⟨fun h idx hidx ↦ h idx hidx.2, fun h idx hidx ↦ ?_⟩
        by_cases heq : idx = iS
        · subst heq; simp [u, iS, h0]
        · exact h idx ⟨heq, hidx⟩
      have hprod : ∏ idx ∈ S, μ (u idx ⁻¹' sets idx) =
          ∏ idx ∈ S.erase iS, μ (u idx ⁻¹' sets idx) := by
        rw [← Finset.mul_prod_erase S _ hs, hpreS, measure_univ, one_mul]
      rw [hinter, hprod]
      have hsub : S.erase iS ⊆ {iW} := by
        intro ⟨s, t⟩ hmem
        have ht : t = 0 := Subsingleton.elim t 0
        subst ht
        cases s
        · exact absurd rfl (Finset.mem_erase.mp hmem).1
        · exact Finset.mem_singleton.mpr rfl
      rcases Finset.subset_singleton_iff.mp hsub with hemp | hsing
      · rw [hemp]; simp
      · rw [hsing]; simp
    · have hpreS : u iS ⁻¹' sets iS = ∅ := by ext ω; simp [u, iS, h0]
      have hinter : (⋂ idx ∈ S, u idx ⁻¹' sets idx) = ∅ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨iS, hs, by simp [u, iS, h0]⟩
      have hprod : ∏ idx ∈ S, μ (u idx ⁻¹' sets idx) = 0 :=
        Finset.prod_eq_zero hs (by rw [hpreS, measure_empty])
      rw [hinter, measure_empty, hprod]
  · have hsub : S ⊆ {iW} := by
      intro ⟨s, t⟩ hmem
      have ht : t = 0 := Subsingleton.elim t 0
      subst ht
      cases s
      · exact absurd hmem hs
      · exact Finset.mem_singleton.mpr rfl
    rcases Finset.subset_singleton_iff.mp hsub with hemp | hsing
    · rw [hemp]; simp
    · rw [hsing]; simp

/-- **Counterexample for the unguarded distribution-free guarantees**: on `(ℝ, μ)` where
`μ` puts mass `1 / 10` at `9 / 10` and `9 / 10` at `-1 / 10`, with `T = 1`, `vBar = (0, 1 / 10)`,
and `u = (0, ω)`, the random vector `u` has measurable, `MemLp 2`, independent zero-mean
coordinates supported in both `[-\overline{v}, 1 - \overline{v}]` and `[-1, 1]`, and its exact
covariance matrix `Σ = diag(0, 9 / 100)` satisfies `Σ.PosSemidef`. Yet at `ε = 1 / 20` and
`Ω = √(2 log(1 / ε))`, both `AARCFeasible` and the `[-1, 1]` AARC hold for `u_w ≤ Ω (3 / 10)` while
the true satisfaction probability is `9 / 10 < 19 / 20 = 1 - ε`. -/
theorem erratum_lemma2_prop5_general_sigma_counterexample :
    ∃ (D : OperationalData 1) (rule : FullAffineRule 1) (C : GenericConstraint 1)
      (μ : MeasureTheory.Measure ℝ) (u : OperationalIndex 1 → ℝ → ℝ),
      IsProbabilityMeasure μ ∧
      ProbabilityTheory.iIndepFun u μ ∧
      (∀ idx, AEMeasurable (u idx) μ) ∧
      (∀ idx, MemLp (u idx) 2 μ) ∧
      (∀ idx, μ[u idx] = 0) ∧
      (∀ idx, ∀ᵐ ω ∂μ, u idx ω ∈ Set.Icc (-forecastVec D idx) (1 - forecastVec D idx)) ∧
      (∀ idx, ∀ᵐ ω ∂μ, u idx ω ∈ Set.Icc (-1 : ℝ) 1) ∧
      0 ≤ forecastVec D ∧ forecastVec D ≤ 1 ∧
      D.sigma.PosSemidef ∧
      (∀ i j, cov[u i, u j; μ] = D.sigma i j) ∧
      D.omega = √(2 * Real.log ((1 / 20 : ℝ)⁻¹)) ∧
      AARCFeasible D rule 0 C ∧
      (∃ α β : OperationalIndex 1 → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
        constraintConstTerm D rule 0 C + ∑ idx, β idx + ∑ idx, α idx +
          D.omega *
            ‖WithLp.toLp 2 (CFC.sqrt D.sigma *ᵥ (constraintUncertCoeff D rule C - β + α))‖ ≤
            C.b) ∧
      μ.real {ω | genericConstraintLHS D rule 0 C (fun idx ↦ u idx ω) ≤ C.b} = 9 / 10 ∧
      μ.real {ω | genericConstraintLHS D rule 0 C (fun idx ↦ u idx ω) ≤ C.b} <
        1 - (1 / 20 : ℝ) := by
  let p0 : unitInterval := ⟨1 / 10, by norm_num⟩
  let μ : Measure ℝ := ProbabilityTheory.bernoulliMeasure (9 / 10 : ℝ) (-(1 / 10 : ℝ)) p0
  let u : OperationalIndex 1 → ℝ → ℝ :=
    fun idx ω ↦ match idx.1 with | .solar => 0 | .wind => ω
  let omega0 : ℝ := √(2 * Real.log ((1 / 20 : ℝ)⁻¹))
  let D := errataOperationalData (1 / 10) errataSmallWindSigma omega0
  let rule := errataZeroRule
  let C := errataSimpleConstraint (omega0 * (3 / 10))
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hindep : ProbabilityTheory.iIndepFun u μ := iIndepFun_solarZero_wind μ
  have hmeas : ∀ idx, AEMeasurable (u idx) μ := by
    rintro ⟨s, _⟩
    cases s
    · exact aemeasurable_const
    · exact measurable_id.aemeasurable
  have hmean : ∀ idx, μ[u idx] = 0 := by
    rintro ⟨s, t⟩
    fin_cases t
    cases s
    · simp [u]
    · dsimp only [u, μ]
      rw [ProbabilityTheory.integral_bernoulliMeasure]
      norm_num [p0]
  have hv0 : 0 ≤ forecastVec D := by
    rintro ⟨s, t⟩; fin_cases t; cases s <;> norm_num [D, errataOperationalData, forecastVec_def]
  have hv1 : forecastVec D ≤ 1 := by
    rintro ⟨s, t⟩; fin_cases t; cases s <;> norm_num [D, errataOperationalData, forecastVec_def]
  have hbdd_box :
      ∀ idx, ∀ᵐ ω ∂μ, u idx ω ∈ Set.Icc (-forecastVec D idx) (1 - forecastVec D idx) := by
    rintro ⟨s, t⟩
    fin_cases t
    cases s
    · exact Filter.Eventually.of_forall fun _ ↦ by
        simp [u, D, errataOperationalData]
    · rw [ae_iff]
      refine ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem _
        measurableSet_Icc.compl ?_ ?_ <;>
        simp [D, errataOperationalData] <;> norm_num
  have hbdd_unit : ∀ idx, ∀ᵐ ω ∂μ, u idx ω ∈ Set.Icc (-1 : ℝ) 1 := by
    intro idx
    have hv0' : 0 ≤ forecastVec D idx := hv0 idx
    have hv1' : forecastVec D idx ≤ 1 := hv1 idx
    filter_upwards [hbdd_box idx] with ω hω
    exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
  have hmemLp : ∀ idx, MemLp (u idx) 2 μ := by
    intro idx
    refine MemLp.of_bound (hmeas idx).aestronglyMeasurable 1 ?_
    filter_upwards [hbdd_unit idx] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    exact hω
  have hcov : ∀ i j, cov[u i, u j; μ] = D.sigma i j := by
    rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩
    fin_cases t₁; fin_cases t₂
    have huS : u (.solar, 0) = 0 := rfl
    cases s₁ <;> cases s₂
    · rw [huS, ProbabilityTheory.covariance_zero_left]
      simp [D, errataOperationalData, errataSmallWindSigma]
    · rw [huS, ProbabilityTheory.covariance_zero_left]
      simp [D, errataOperationalData, errataSmallWindSigma]
    · rw [huS, ProbabilityTheory.covariance_zero_right]
      simp [D, errataOperationalData, errataSmallWindSigma]
    · rw [ProbabilityTheory.covariance_eq_sub (hmemLp (.wind, 0)) (hmemLp (.wind, 0)),
        hmean (.wind, 0), mul_zero, sub_zero]
      have hsq : μ[u (.wind, 0) * u (.wind, 0)] =
          (p0 : ℝ) • ((9 / 10 : ℝ) * (9 / 10)) +
            (1 - (p0 : ℝ)) • ((-(1 / 10 : ℝ)) * -(1 / 10)) :=
        ProbabilityTheory.integral_bernoulliMeasure (9 / 10 : ℝ) (-(1 / 10 : ℝ)) p0
          (u (.wind, 0) * u (.wind, 0))
      rw [hsq]
      simp [D, errataOperationalData, errataSmallWindSigma, p0]
      norm_num
  have hq : constraintUncertCoeff D rule C = errataEWind := by
    ext ⟨s, t⟩; fin_cases t
    cases s <;> simp [rule, C, D, errataZeroRule, errataSimpleConstraint,
      errataOperationalData, errataEWind, constraintUncertCoeff_apply]
  have hconst : constraintConstTerm D rule 0 C = 0 := by
    simp [rule, C, D, errataZeroRule, errataSimpleConstraint, errataOperationalData,
      constraintConstTerm_def]
  have hnorm : ‖WithLp.toLp 2 (CFC.sqrt D.sigma *ᵥ constraintUncertCoeff D rule C)‖ = 3 / 10 := by
    have hsig : D.sigma = errataSmallWindSigma := rfl
    rw [hq, hsig, cfcSqrt_errataSmallWindSigma]
    have hmv : errataSmallWindSqrtSigma *ᵥ errataEWind = (3 / 10 : ℝ) • errataEWind := by
      ext ⟨s, t⟩; fin_cases t
      cases s <;> simp [errataSmallWindSqrtSigma, errataEWind, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, sum_operationalSource]
    have hvec : WithLp.toLp 2 (errataSmallWindSqrtSigma *ᵥ errataEWind) =
        (3 / 10 : ℝ) • WithLp.toLp 2 errataEWind := by
      ext ⟨s, t⟩; simp [hmv]
    have henorm : ‖WithLp.toLp 2 errataEWind‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp [Fintype.sum_prod_type, sum_operationalSource, errataEWind]
    rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num), henorm, mul_one]
  have haarc : AARCFeasible D rule 0 C := by
    rw [AARCFeasible_def]
    refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    simp only [sub_zero, add_zero, dotProduct_zero]
    rw [hconst, hnorm]
    simp [C, errataSimpleConstraint, D, errataOperationalData]
  have hcert_unit : ∃ α β : OperationalIndex 1 → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      constraintConstTerm D rule 0 C + ∑ idx, β idx + ∑ idx, α idx +
        D.omega *
          ‖WithLp.toLp 2 (CFC.sqrt D.sigma *ᵥ (constraintUncertCoeff D rule C - β + α))‖ ≤
          C.b := by
    refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero, sub_zero]
    rw [hconst, hnorm]
    simp [C, errataSimpleConstraint, D, errataOperationalData]
  have homega_nn : 0 ≤ omega0 := Real.sqrt_nonneg _
  have homega_lt : omega0 < 3 := by
    have h20 : (20 : ℝ) < Real.exp 4 := by
      have he : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      have hpow : (3 / 2 : ℝ) ^ 8 < (Real.exp (1 / 2)) ^ 8 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith
    have hlog : Real.log ((1 / 20 : ℝ)⁻¹) < 4 := by
      have hinv : ((1 / 20 : ℝ)⁻¹) = 20 := by norm_num
      rw [hinv, Real.log_lt_iff_lt_exp (by norm_num)]
      exact h20
    dsimp only [omega0]
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hreal_prob :
      μ.real {ω | genericConstraintLHS D rule 0 C (fun idx ↦ u idx ω) ≤ C.b} = 9 / 10 := by
    have hset : {ω | genericConstraintLHS D rule 0 C (fun idx ↦ u idx ω) ≤ C.b} =
        Set.Iic C.b := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_Iic, genericConstraintLHS_eq_const_add_dotProduct,
        hconst, hq, zero_add]
      have hdot : errataEWind ⬝ᵥ (fun idx ↦ u idx ω) = ω := by
        simp [dotProduct, Fintype.sum_prod_type, sum_operationalSource, errataEWind, u]
      rw [hdot]
    rw [hset, ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem p0 measurableSet_Iic
      (by simp only [Set.mem_Iic, not_le, C, errataSimpleConstraint]; linarith)
      (by simp only [Set.mem_Iic, C, errataSimpleConstraint]; linarith)]
    norm_num [p0]
  refine ⟨D, rule, C, μ, u, hprob, hindep, hmeas, hmemLp, hmean, hbdd_box, hbdd_unit, hv0, hv1,
    errataSmallWindSigma_posSemidef, hcov, rfl, haarc, hcert_unit, hreal_prob, ?_⟩
  linarith

/-! ### Sharpness of `ε ≤ 1 / 2` in `Lemma B.1` and non-vacuity of repaired guarantees -/

/-- **Sharpness of `ε ≤ 1 / 2` in `lemma_1_ellipsoidal_rc_iff`**: for every `ε ∈ (1 / 2, 1)`,
`stdNormalQuantile (1 - ε) < 0`, so the whitened-ball robust counterpart holds vacuously while
the standard-quantile margin inequality fails on a positive-semidefinite `T = 1` instance. -/
theorem lemma_1_ellipsoidal_rc_iff_false_of_one_half_lt {ε : ℝ} (hεHalf : 1 / 2 < ε)
    (hε1 : ε < 1) :
    ∃ (D : OperationalData 1) (rule : FullAffineRule 1) (C : GenericConstraint 1),
      D.sigma.PosSemidef ∧
      ¬ ((constraintConstTerm D rule 0 C +
          stdNormalQuantile (1 - ε) *
            ‖WithLp.toLp 2 (CFC.sqrt D.sigma *ᵥ constraintUncertCoeff D rule C)‖ ≤ C.b) ↔
        (∀ ξ : OperationalIndex 1 → ℝ,
          ‖WithLp.toLp 2 ξ‖ ≤ stdNormalQuantile (1 - ε) →
          genericConstraintLHS D rule 0 C (CFC.sqrt D.sigma *ᵥ ξ) ≤ C.b)) := by
  let D := errataOperationalData 0 errataUnitWindSigma 0
  let rule := errataZeroRule
  let C : GenericConstraint 1 :=
    { aBar := 0, deltaPsi := 0, deltaE := 0, tEnergy := 0,
      dX := fun _ _ ↦ 0, dW := fun _ _ ↦ 0, b := -1 }
  have hu01 : (1 - ε) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hy : 2 * (1 - ε) - 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hq_neg : stdNormalQuantile (1 - ε) < 0 := by
    rw [stdNormalQuantile_apply, TauCeti.Probability.quantile_gaussianReal_zero_one hu01]
    refine mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr zero_lt_two) ?_
    rw [Real.erfInv_lt_iff hy, TauCeti.Real.erf_zero]
    linarith
  have hconst : constraintConstTerm D rule 0 C = 0 := by
    simp [rule, C, D, errataZeroRule, errataOperationalData, constraintConstTerm_def]
  have hcoeff : constraintUncertCoeff D rule C = 0 := by
    ext ⟨s, t⟩; fin_cases t
    cases s <;> simp [rule, C, D, errataZeroRule, errataOperationalData,
      constraintUncertCoeff_apply]
  refine ⟨D, rule, C, errataUnitWindSigma_posSemidef, fun hiff ↦ ?_⟩
  have hrhs : ∀ ξ : OperationalIndex 1 → ℝ,
      ‖WithLp.toLp 2 ξ‖ ≤ stdNormalQuantile (1 - ε) →
      genericConstraintLHS D rule 0 C (CFC.sqrt D.sigma *ᵥ ξ) ≤ C.b := fun ξ hξ ↦
    absurd (le_trans (norm_nonneg (WithLp.toLp 2 ξ)) hξ) (not_le_of_gt hq_neg)
  have hlhs := hiff.mpr hrhs
  rw [hconst, hcoeff] at hlhs
  simp only [Matrix.mulVec_zero, WithLp.toLp_zero, norm_zero, mul_zero, add_zero] at hlhs
  norm_num [C] at hlhs

private lemma cfcSqrt_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ℝ} (ha : 0 ≤ a) :
    CFC.sqrt (a • (1 : Matrix ι ι ℝ)) = √a • (1 : Matrix ι ι ℝ) := by
  have hnn_a : (0 : Matrix ι ι ℝ) ≤ a • (1 : Matrix ι ι ℝ) :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul ha)
  have hnn_s : (0 : Matrix ι ι ℝ) ≤ √a • (1 : Matrix ι ι ℝ) :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg a))
  refine (CFC.sqrt_eq_iff (a • (1 : Matrix ι ι ℝ)) (√a • (1 : Matrix ι ι ℝ))
    hnn_a hnn_s).mpr ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Real.mul_self_sqrt ha]

private lemma pi_bernoulli_stats {r : ℝ} (hr : 0 ≤ r) :
    let μ₀ : MeasureTheory.Measure ℝ :=
      ProbabilityTheory.bernoulliMeasure r (-r) ⟨1 / 2, by norm_num⟩
    let μ : MeasureTheory.Measure (OperationalIndex 1 → ℝ) :=
      MeasureTheory.Measure.pi (fun _ : OperationalIndex 1 ↦ μ₀)
    let u : OperationalIndex 1 → (OperationalIndex 1 → ℝ) → ℝ := fun idx ω ↦ ω idx
    IsProbabilityMeasure μ ∧
      ProbabilityTheory.iIndepFun u μ ∧
      (∀ idx, AEMeasurable (u idx) μ) ∧
      (∀ idx, μ[u idx] = 0) ∧
      (∀ idx, ∀ᵐ ω ∂μ, u idx ω ∈ Set.Icc (-r) r) ∧
      (∀ i j, cov[u i, u j; μ] = (r ^ 2 • (1 : Matrix (OperationalIndex 1)
        (OperationalIndex 1) ℝ)) i j) := by
  intro μ₀ μ u
  have hprob0 : IsProbabilityMeasure μ₀ := inferInstance
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hindep : ProbabilityTheory.iIndepFun u μ :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hmeas : ∀ idx, AEMeasurable (u idx) μ := fun idx ↦ (measurable_pi_apply idx).aemeasurable
  have hmp : ∀ idx, MeasureTheory.MeasurePreserving (u idx) μ μ₀ :=
    fun idx ↦ MeasureTheory.measurePreserving_eval (fun _ : OperationalIndex 1 ↦ μ₀) idx
  have hmean : ∀ idx, μ[u idx] = 0 := fun idx ↦ by
    have hint : μ[u idx] = ∫ x : ℝ, x ∂μ₀ := by
      have h1 : ∫ x : ℝ, x ∂(μ.map (u idx)) = ∫ ω, u idx ω ∂μ :=
        integral_map (hmeas idx) measurable_id.aestronglyMeasurable
      rw [(hmp idx).map_eq] at h1
      exact h1.symm
    rw [hint, ProbabilityTheory.integral_bernoulliMeasure]
    norm_num
  have hbdd0 : ∀ᵐ x ∂μ₀, x ∈ Set.Icc (-r) r := by
    rw [ae_iff]
    refine ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem _
      measurableSet_Icc.compl ?_ ?_ <;> simp [hr]
  have hbdd : ∀ idx, ∀ᵐ ω ∂μ, u idx ω ∈ Set.Icc (-r) r := fun idx ↦ by
    have hmp_ae : ∀ᵐ ω ∂(μ.map (u idx)), ω ∈ Set.Icc (-r) r := by
      rwa [(hmp idx).map_eq]
    exact ae_of_ae_map (hmeas idx) hmp_ae
  have hmemLp : ∀ idx, MemLp (u idx) 2 μ := fun idx ↦ by
    refine MemLp.of_bound (measurable_pi_apply idx).aestronglyMeasurable r ?_
    filter_upwards [hbdd idx] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    exact hω
  have hcov : ∀ i j, cov[u i, u j; μ] =
      (r ^ 2 • (1 : Matrix (OperationalIndex 1) (OperationalIndex 1) ℝ)) i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ProbabilityTheory.covariance_eq_sub (hmemLp i) (hmemLp i), hmean i, mul_zero, sub_zero]
      have hint2 : μ[u i * u i] = ∫ x : ℝ, x * x ∂μ₀ := by
        have h1 : ∫ x : ℝ, x * x ∂(μ.map (u i)) = ∫ ω, u i ω * u i ω ∂μ :=
          integral_map (hmeas i) (measurable_id.mul measurable_id).aestronglyMeasurable
        rw [(hmp i).map_eq] at h1
        exact h1.symm
      rw [hint2, ProbabilityTheory.integral_bernoulliMeasure r (-r) ⟨1 / 2, by norm_num⟩
        (fun x : ℝ ↦ x * x)]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      norm_num; ring
    · rw [(hindep.indepFun hij).covariance_eq_zero (hmemLp i) (hmemLp j)]
      rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
  exact ⟨hprob, hindep, hmeas, hmean, hbdd, hcov⟩

/-- **Joint non-vacuity witness for the repaired distribution-free guarantees**:
1. For independent symmetric `±1/2` perturbations on `OperationalIndex 1 → ℝ`, `vBar = (1/2, 1/2)`,
   `Σ = (1/4) • 1 = Cov(u)`, and `Ω = √(2 log 20)`, all hypotheses of
   `repaired_proposition_5_dist_free_bounded_guarantee` (including `(1 / 4 : ℝ) • 1 ≤ D.sigma`,
   `0 ≤ forecastVec D ≤ 1`, and `AARCFeasible`) hold simultaneously, yielding `1 - 1 / 20 ≤ P`.
2. For independent symmetric `±1` perturbations and `Σ = 1 = Cov(u)`, all hypotheses of
   `repaired_lemma_2_dist_free_guarantee` and `repaired_lemma_2_dist_free_guarantee_log`
   (including `1 ≤ D.sigma` and the `[-1, 1]` AARC certificate) hold simultaneously. -/
theorem repaired_lemma2_prop5_nonvacuity_witness :
    (∃ (D : OperationalData 1) (rule : FullAffineRule 1) (C : GenericConstraint 1)
        (μ : MeasureTheory.Measure (OperationalIndex 1 → ℝ))
        (u : OperationalIndex 1 → (OperationalIndex 1 → ℝ) → ℝ),
        IsProbabilityMeasure μ ∧
        ProbabilityTheory.iIndepFun u μ ∧
        (∀ idx, AEMeasurable (u idx) μ) ∧
        (∀ idx, μ[u idx] = 0) ∧
        (∀ idx, ∀ᵐ ω ∂μ, u idx ω ∈ Set.Icc (-forecastVec D idx) (1 - forecastVec D idx)) ∧
        0 ≤ forecastVec D ∧ forecastVec D ≤ 1 ∧
        (1 / 4 : ℝ) • (1 : Matrix (OperationalIndex 1) (OperationalIndex 1) ℝ) ≤ D.sigma ∧
        (∀ i j, cov[u i, u j; μ] = D.sigma i j) ∧
        D.omega = √(2 * Real.log ((1 / 20 : ℝ)⁻¹)) ∧
        AARCFeasible D rule 0 C ∧
        1 - (1 / 20 : ℝ) ≤
          μ.real {ω | genericConstraintLHS D rule 0 C (fun idx ↦ u idx ω) ≤ C.b}) ∧
    (∃ (D : OperationalData 1) (rule : FullAffineRule 1) (C : GenericConstraint 1)
        (μ : MeasureTheory.Measure (OperationalIndex 1 → ℝ))
        (u : OperationalIndex 1 → (OperationalIndex 1 → ℝ) → ℝ),
        IsProbabilityMeasure μ ∧
        ProbabilityTheory.iIndepFun u μ ∧
        (∀ idx, AEMeasurable (u idx) μ) ∧
        (∀ idx, μ[u idx] = 0) ∧
        (∀ idx, ∀ᵐ ω ∂μ, u idx ω ∈ Set.Icc (-1 : ℝ) 1) ∧
        (1 : Matrix (OperationalIndex 1) (OperationalIndex 1) ℝ) ≤ D.sigma ∧
        (∀ i j, cov[u i, u j; μ] = D.sigma i j) ∧
        D.omega = √(2 * Real.log ((1 / 20 : ℝ)⁻¹)) ∧
        (∃ α β : OperationalIndex 1 → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
          constraintConstTerm D rule 0 C + ∑ idx, β idx + ∑ idx, α idx +
            D.omega *
              ‖WithLp.toLp 2 (CFC.sqrt D.sigma *ᵥ (constraintUncertCoeff D rule C - β + α))‖ ≤
              C.b) ∧
        1 - (1 / 20 : ℝ) ≤
          μ.real {ω | genericConstraintLHS D rule 0 C (fun idx ↦ u idx ω) ≤ C.b}) := by
  let omega0 : ℝ := √(2 * Real.log ((1 / 20 : ℝ)⁻¹))
  have henorm : ‖WithLp.toLp 2 errataEWind‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [Fintype.sum_prod_type, sum_operationalSource, errataEWind]
  have hq : ∀ (D : OperationalData 1) (b : ℝ),
      D.K .solar = 0 → D.K .wind = 1 →
      constraintUncertCoeff D errataZeroRule (errataSimpleConstraint b) = errataEWind := by
    intro D b hKs hKw
    ext ⟨s, t⟩; fin_cases t
    cases s <;> simp [errataZeroRule, errataSimpleConstraint, errataEWind,
      constraintUncertCoeff_apply, hKs, hKw]
  have hconst : ∀ (D : OperationalData 1) (b : ℝ),
      constraintConstTerm D errataZeroRule 0 (errataSimpleConstraint b) = 0 := by
    intro D b
    simp [errataZeroRule, errataSimpleConstraint, constraintConstTerm_def]
  constructor
  · obtain ⟨hprob, hindep, hmeas, hmean, hbdd, hcov⟩ := pi_bernoulli_stats (r := (1 / 2 : ℝ))
      (by norm_num)
    let μ₀ : MeasureTheory.Measure ℝ :=
      ProbabilityTheory.bernoulliMeasure (1 / 2 : ℝ) (-(1 / 2 : ℝ)) ⟨1 / 2, by norm_num⟩
    let μ : MeasureTheory.Measure (OperationalIndex 1 → ℝ) :=
      MeasureTheory.Measure.pi (fun _ : OperationalIndex 1 ↦ μ₀)
    let u : OperationalIndex 1 → (OperationalIndex 1 → ℝ) → ℝ := fun idx ω ↦ ω idx
    let D0 := errataOperationalData (1 / 2)
      ((1 / 4 : ℝ) • (1 : Matrix (OperationalIndex 1) (OperationalIndex 1) ℝ)) omega0
    let D : OperationalData 1 := { D0 with vBarSolar := fun _ ↦ 1 / 2 }
    let rule := errataZeroRule
    let C := errataSimpleConstraint (omega0 * (1 / 2))
    have hv0 : 0 ≤ forecastVec D := by
      rintro ⟨s, t⟩; fin_cases t
      cases s
      · rw [forecastVec_solar]; norm_num [D]
      · rw [forecastVec_wind]; norm_num [D, D0, errataOperationalData]
    have hv1 : forecastVec D ≤ 1 := by
      rintro ⟨s, t⟩; fin_cases t
      cases s
      · rw [forecastVec_solar]; norm_num [D]
      · rw [forecastVec_wind]; norm_num [D, D0, errataOperationalData]
    have hbdd_box :
        ∀ idx, ∀ᵐ ω ∂μ, u idx ω ∈ Set.Icc (-forecastVec D idx) (1 - forecastVec D idx) := by
      intro idx
      have hEq : Set.Icc (-forecastVec D idx) (1 - forecastVec D idx) =
          Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
        rcases idx with ⟨s, t⟩; fin_cases t
        cases s
        · rw [forecastVec_solar]; norm_num [D]
        · rw [forecastVec_wind]; norm_num [D, D0, errataOperationalData]
      rw [hEq]
      exact hbdd idx
    have hcov' : ∀ i j, cov[u i, u j; μ] = D.sigma i j := by
      intro i j
      rw [hcov i j]
      have hr : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
      rw [hr]
      rfl
    have hnorm : ‖WithLp.toLp 2 (CFC.sqrt D.sigma *ᵥ constraintUncertCoeff D rule C)‖ = 1 / 2 := by
      have hsig : D.sigma = (1 / 4 : ℝ) • (1 : Matrix (OperationalIndex 1)
          (OperationalIndex 1) ℝ) := rfl
      rw [hq D _ rfl rfl, hsig, cfcSqrt_smul_one (by norm_num)]
      have hsqrt14 : √(1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hmv : ((1 / 2 : ℝ) • (1 : Matrix (OperationalIndex 1) (OperationalIndex 1) ℝ)) *ᵥ
          errataEWind = (1 / 2 : ℝ) • errataEWind := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      have hvec : WithLp.toLp 2 (((1 / 2 : ℝ) •
          (1 : Matrix (OperationalIndex 1) (OperationalIndex 1) ℝ)) *ᵥ errataEWind) =
          (1 / 2 : ℝ) • WithLp.toLp 2 errataEWind := by
        rw [hmv]; rfl
      rw [hsqrt14, hvec, norm_smul, Real.norm_of_nonneg (by norm_num), henorm, mul_one]
    have haarc : AARCFeasible D rule 0 C := by
      rw [AARCFeasible_def]
      refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
      simp only [sub_zero, add_zero, dotProduct_zero]
      rw [hconst, hnorm]
      simp [C, errataSimpleConstraint, D, D0, errataOperationalData]
    have hprob_guar := repaired_proposition_5_dist_free_bounded_guarantee
      hindep hmeas hmean hbdd_box le_rfl (ε := 1 / 20) ⟨by norm_num, by norm_num⟩ rfl
      rule 0 C haarc
    exact ⟨D, rule, C, μ, u, hprob, hindep, hmeas, hmean, hbdd_box, hv0, hv1, le_rfl, hcov', rfl,
      haarc, hprob_guar⟩
  · obtain ⟨hprob, hindep, hmeas, hmean, hbdd, hcov⟩ := pi_bernoulli_stats (r := (1 : ℝ))
      zero_le_one
    let μ₀ : MeasureTheory.Measure ℝ :=
      ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1 : ℝ) ⟨1 / 2, by norm_num⟩
    let μ : MeasureTheory.Measure (OperationalIndex 1 → ℝ) :=
      MeasureTheory.Measure.pi (fun _ : OperationalIndex 1 ↦ μ₀)
    let u : OperationalIndex 1 → (OperationalIndex 1 → ℝ) → ℝ := fun idx ω ↦ ω idx
    let D := errataOperationalData 0
      (1 : Matrix (OperationalIndex 1) (OperationalIndex 1) ℝ) omega0
    let rule := errataZeroRule
    let C := errataSimpleConstraint omega0
    have hcov' : ∀ i j, cov[u i, u j; μ] = D.sigma i j := by
      intro i j
      rw [hcov i j, one_pow, one_smul]
      rfl
    have hnorm : ‖WithLp.toLp 2 (CFC.sqrt D.sigma *ᵥ constraintUncertCoeff D rule C)‖ = 1 := by
      have hsig : D.sigma = (1 : Matrix (OperationalIndex 1) (OperationalIndex 1) ℝ) := rfl
      rw [hq D _ rfl rfl, hsig, CFC.sqrt_one, Matrix.one_mulVec, henorm]
    have hcert : ∃ α β : OperationalIndex 1 → ℝ, 0 ≤ α ∧ 0 ≤ β ∧
        constraintConstTerm D rule 0 C + ∑ idx, β idx + ∑ idx, α idx +
          D.omega *
            ‖WithLp.toLp 2 (CFC.sqrt D.sigma *ᵥ (constraintUncertCoeff D rule C - β + α))‖ ≤
            C.b := by
      refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
      simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero, sub_zero]
      rw [hconst, hnorm]
      simp [C, errataSimpleConstraint, D, errataOperationalData]
    have hprob_guar := repaired_lemma_2_dist_free_guarantee_log
      hindep hmeas hmean hbdd le_rfl (ε := 1 / 20) ⟨by norm_num, by norm_num⟩ rfl
      rule 0 C hcert
    exact ⟨D, rule, C, μ, u, hprob, hindep, hmeas, hmean, hbdd, le_rfl, hcov', rfl, hcert,
      hprob_guar⟩

end

end

end Papers.arxiv_2606_08335

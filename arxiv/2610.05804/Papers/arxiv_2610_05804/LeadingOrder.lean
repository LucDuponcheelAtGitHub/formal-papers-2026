module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden,
"Multi-type branching diffusions with small mutation rates", arXiv:2610.05804,
https://arxiv.org/abs/2610.05804. Original paper copyright (c) 2026 Conrad J. Burden,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2610_05804.LeadingOrderFlow

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Supercritical Leading-Order Two-Phase Measures, Asymptotics, and Parent-Independent Example

This module formalizes the pre-critical product measure and post-critical pushforward probability
measure of the small-mutation-rate supercritical branching diffusion, their explicit interior
Lebesgue densities and Jacobian-determinant change of variables, their wedge support and exact
multivariate Laplace transforms, the parent-independent rate matrix example, and the sharp
asymptotic comparison between the exact characteristic flow (and any forward-equation solution) and
both branches of the leading-order approximation for Conrad J. Burden, *Multi-type branching
diffusions with small mutation rates* (`arXiv:2610.05804`), under standard Lean axioms.

## Main declarations

* `leadingOrderPreMeasure`,
  `isProbabilityMeasure_leadingOrderPreMeasure`,
  `leadingOrderPreMeasure_restrict_posOrthant`,
  `integral_leadingOrderPreMeasure_posOrthant`,
  `integral_exp_neg_leadingOrderPreMeasure`,
  `leadingOrderPostMeasure`,
  `isProbabilityMeasure_leadingOrderPostMeasure`,
  `det_exp_neg_sub_smul`, `vecMul_vecMul_exp_neg_sub_smul`,
  `leadingOrderPostWedge`,
  `leadingOrderPostWedge_subset_nonneg`,
  `measure_compl_leadingOrderPostWedge`,
  `support_leadingOrderPostMeasure_subset_wedge`,
  `leadingOrderPostMeasure_restrict_openWedge`,
  `integral_leadingOrderPostMeasure_openWedge`,
  `integral_exp_neg_leadingOrderPostMeasure`: genuine product and
  matrix-exponential pushforward probability measures on `Fin d → ℝ`, exact interior Lebesgue
  densities matching Eq. (12), Jacobian determinant, wedge support bounded by hyperplanes
  $(\mathbf{z}^{\rm T} e^{-\gamma(t - t_{\rm c})})_i = 0$, and exact multivariate Laplace
  transforms.
* `parentIndepMutationGenerator`,
  `isNormalizedMutationGenerator_parentIndepMutationGenerator`,
  `isLeftStationaryDist_parentIndepMutationGenerator`,
  `mutationRateMatrix_parentIndepMutationGenerator`,
  `sq_parentIndepMutationGenerator`, `exp_smul_parentIndepMutationGenerator`,
  `exp_smul_mutationRateMatrix_parentIndep`,
  `det_exp_neg_parentIndep`, `vecMul_exp_neg_parentIndep`,
  `vecMul_exp_neg_parentIndep_eq_paper_iff`,
  `parentIndep_vecMul_exp_ne_paper_formula`: parent-independent mutation
  generator $Q_{ij} = p_j - \delta_{ij}$, idempotence $Q^2 = -Q$, closed-form matrix exponential,
  determinant, vector-exponential action, and $d = 3$ discrepancy witness.
* `isBigO_exactBranchingLT_sub_leadingOrderPreMeasure`,
  `isBigO_exactBranchingLT_sub_leadingOrderPostMeasure`,
  `isBigO_forwardMeasure_LT_sub_leadingOrderPreMeasure`,
  `isBigO_forwardMeasure_LT_sub_leadingOrderPostMeasure`,
  `symmTwoAlleleGenerator`,
  `not_isBigO_theta_leadingOrderPost_counterexample`: fixed-time pre-critical
  $\mathcal{O}(\theta)$ Laplace-transform approximation, uniform post-critical
  $\mathcal{O}(\theta |\log\theta|)$ Laplace-transform approximation for $t(\theta) \ge t_{\rm c}$,
  corollaries for any forward-equation measure solution, and explicit two-allele counterexample to
  an $\mathcal{O}(\theta)$ post-critical remainder.

## Source correspondence

`Multitype_branching_paper_ArXiv.tex`:
* Section 3 (lines 262–316) and Appendix A (lines 695–731): `leadingOrderPreMeasure`,
  `leadingOrderPostMeasure`,
  `leadingOrderPreMeasure_restrict_posOrthant`,
  `leadingOrderPostMeasure_restrict_openWedge`,
  `integral_exp_neg_leadingOrderPreMeasure`,
  `integral_exp_neg_leadingOrderPostMeasure`,
  `isBigO_exactBranchingLT_sub_leadingOrderPreMeasure`,
  `isBigO_exactBranchingLT_sub_leadingOrderPostMeasure`,
  `isBigO_forwardMeasure_LT_sub_leadingOrderPreMeasure`,
  `isBigO_forwardMeasure_LT_sub_leadingOrderPostMeasure`.
* Section 3 parent-independent example (lines 318–336):
  `parentIndepMutationGenerator` and associated exponential/determinant/pushforward
  theorems.

## Formalization Notes

Three points in Section 3 are documented and resolved here (together with the rescaled
characteristic sign note in `LeadingOrderFlow.lean`):
1. *Measure and Laplace-transform formulation of Proposition 1 (Eq. (12))*: Because
   $f_{\text{1-allele}}$ has a Dirac $\delta$-atom at $0$, `leadingOrderPreMeasure` and
   `leadingOrderPostMeasure` are probability measures carrying boundary-atom mass on the axes and
   wedge boundary hyperplanes $(\mathbf{z}^{\rm T} e^{-\gamma(t - t_{\rm c})})_i = 0$ while having
   the exact printed densities (including the Jacobian factor $\det e^{-\gamma(t - t_{\rm c})}$) on
   the open orthant and open wedge interior (`leadingOrderPreMeasure_restrict_posOrthant`,
   `leadingOrderPostMeasure_restrict_openWedge`). For $t > t_{\rm c}$, a measure concentrated on
   rotated wedge hyperplanes cannot be $\mathcal{O}(\theta)$-close in total variation or pointwise
   density to a positive-$\theta$ diffusion; matching the paper's Appendix A proof, approximation
   is proved at the Laplace-transform level (including directly for any forward-equation solution
   via `integral_exp_neg_eq_exactBranchingLT_of_forward`).
2. *Post-critical remainder order (Eq. (12), $t > t_{\rm c}$)*: Integrating the omitted
   mutation coupling $-\frac{1}{2}\theta \sum_j Q_{ij}\phi_j(s)$ across the pre-critical interval
   $[0, t_{\rm c}]$ of length $t_{\rm c} = -\alpha^{-1}\log\theta$ produces a logarithmic factor,
   giving a remainder of order $\mathcal{O}(\theta |\log\theta|)$ rather than $\mathcal{O}(\theta)$.
   `isBigO_exactBranchingLT_sub_leadingOrderPostMeasure` establishes the sharp
   $\mathcal{O}(\theta |\log\theta|)$ bound uniformly for all $t(\theta) \ge t_{\rm c}$, while
   `not_isBigO_theta_leadingOrderPost_counterexample` proves that the difference
   is not $\mathcal{O}(\theta)$ for $d = 2$, $\alpha = 1$, symmetric $Q$, $\mathbf{x}(0) = (1, 0)$,
   $\bm{\phi} = (2, 1)$, and $t(\theta) = t_{\rm c} + 1$.
3. *Parent-independent vector-exponential formula (Section 3, line 334)*: Since $Q^2 = -Q$ has
   nonzero eigenvalue $-1$ independent of $d$, the exponential factor in
   $(\mathbf{z}^{\rm T} e^{-\gamma(t - t_{\rm c})})_i$ is $e^{\frac{1}{2}\theta(t - t_{\rm c})}$
   rather than the determinant exponent $e^{\frac{1}{2}(d - 1)\theta(t - t_{\rm c})}$ from line 330.
   `vecMul_exp_neg_parentIndep` proves the exact identity,
   `vecMul_exp_neg_parentIndep_eq_paper_iff` characterizes when the two
   expressions coincide ($d = 2$, $\theta = 0$, $t = t_{\rm c}$, or $z_i = |\mathbf{z}| p_i$), and
   `parentIndep_vecMul_exp_ne_paper_formula` gives a concrete $d = 3$ witness.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ENNReal Matrix NNReal Topology

/-! ## Section 1: Pre-Critical and Post-Critical Leading-Order Measures and Laplace Transforms -/

namespace Papers.arxiv_2610_05804

open ProbabilityTheory

section LeadingOrderMeasures

/-- Pre-critical ($t < t_{\rm c}$) leading-order probability measure on `Fin d → ℝ`
(Eq. (12), first branch): product of independent scaled 1-allele Feller measures
`scaledFellerMeasure α (x₀ i) t`. -/
noncomputable def leadingOrderPreMeasure {d : ℕ} (α t : ℝ) (x₀ : Fin d → ℝ) :
    Measure (Fin d → ℝ) :=
  Measure.pi fun i ↦ scaledFellerMeasure α (x₀ i) t

/-- Definitional expansion of `leadingOrderPreMeasure`. -/
theorem leadingOrderPreMeasure_def {d : ℕ} (α t : ℝ) (x₀ : Fin d → ℝ) :
    leadingOrderPreMeasure α t x₀ = Measure.pi fun i ↦ scaledFellerMeasure α (x₀ i) t := by rfl

/-- For `0 < t` and `0 ≤ x₀ i`, `leadingOrderPreMeasure α t x₀` is a probability measure on
`Fin d → ℝ`. -/
theorem isProbabilityMeasure_leadingOrderPreMeasure {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    {x₀ : Fin d → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    IsProbabilityMeasure (leadingOrderPreMeasure α t x₀) := by
  have hprob : ∀ i, IsProbabilityMeasure (scaledFellerMeasure α (x₀ i) t) :=
    fun i ↦ isProbabilityMeasure_scaledFellerMeasure α (hx₀ i) ht
  rw [leadingOrderPreMeasure_def]
  infer_instance

/-- Exact multivariate Laplace transform of `leadingOrderPreMeasure α t x₀` (Appendix A,
lines 696–699): for `0 < t`, `0 ≤ x₀ i`, and `0 ≤ φ i`,
`∫ z, exp (-∑ i, φ i * z i) ∂(leadingOrderPreMeasure α t x₀) = ∏ i, zetaOneAllele α (x₀ i) t (φ i)`.
-/
theorem integral_exp_neg_leadingOrderPreMeasure {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    {x₀ φ : Fin d → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) (hφ : ∀ i, 0 ≤ φ i) :
    ∫ z, Real.exp (-∑ i, φ i * z i) ∂(leadingOrderPreMeasure α t x₀) =
      ∏ i, zetaOneAllele α (x₀ i) t (φ i) := by
  have hprob : ∀ i, IsProbabilityMeasure (scaledFellerMeasure α (x₀ i) t) :=
    fun i ↦ isProbabilityMeasure_scaledFellerMeasure α (hx₀ i) ht
  have hfun : (fun z : Fin d → ℝ ↦ Real.exp (-∑ i, φ i * z i)) =
      fun z ↦ ∏ i, (fun j u ↦ Real.exp (-φ j * u)) i (z i) := funext fun z ↦ by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← neg_mul]
  rw [hfun, leadingOrderPreMeasure_def,
    integral_fintype_prod_eq_prod (fun j u ↦ Real.exp (-φ j * u))]
  exact Finset.prod_congr rfl fun i _ ↦ integral_exp_neg_scaledFellerMeasure α (hx₀ i) ht (hφ i)

/-- Post-critical ($t > t_{\rm c}$) leading-order probability measure on `Fin d → ℝ`
(Eq. (12), second branch): pushforward of the product of supercritical limit laws
`scaledFellerLimitMeasure α (x₀ i)` under the linear transport
`zTilde ↦ zTilde ᵥ* exp ((t - tc) • γ)`. -/
noncomputable def leadingOrderPostMeasure {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (t tc : ℝ) (x₀ : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  (Measure.pi fun i ↦ scaledFellerLimitMeasure α (x₀ i)).map
    (fun zTilde ↦ Matrix.vecMul zTilde (NormedSpace.exp ((t - tc) • γ)))

/-- Definitional expansion of `leadingOrderPostMeasure`. -/
theorem leadingOrderPostMeasure_def {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (t tc : ℝ) (x₀ : Fin d → ℝ) :
    leadingOrderPostMeasure α γ t tc x₀ =
      (Measure.pi fun i ↦ scaledFellerLimitMeasure α (x₀ i)).map
        (fun zTilde ↦ Matrix.vecMul zTilde (NormedSpace.exp ((t - tc) • γ))) := by rfl

private lemma continuous_vecMul_const {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun z : Fin d → ℝ ↦ Matrix.vecMul z M) := by
  refine continuous_pi fun j ↦ ?_
  change Continuous (fun z : Fin d → ℝ ↦ ∑ i : Fin d, z i * M i j)
  fun_prop

/-- For `0 < α` and `0 ≤ x₀ i`, `leadingOrderPostMeasure α γ t tc x₀` is a probability measure
on `Fin d → ℝ`. -/
theorem isProbabilityMeasure_leadingOrderPostMeasure {d : ℕ} {α : ℝ} (hα : 0 < α)
    (γ : Matrix (Fin d) (Fin d) ℝ) (t tc : ℝ) {x₀ : Fin d → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    IsProbabilityMeasure (leadingOrderPostMeasure α γ t tc x₀) := by
  have hprob : ∀ i, IsProbabilityMeasure (scaledFellerLimitMeasure α (x₀ i)) :=
    fun i ↦ isProbabilityMeasure_scaledFellerLimitMeasure hα (hx₀ i)
  rw [leadingOrderPostMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_vecMul_const _).measurable.aemeasurable).mpr inferInstance

/-- Jacobian determinant identity for the inverse post-critical transport (Eq. (12),
line 277; Section 3 line 330): `det (exp (-((t - tc) • γ))) = exp (-((t - tc) * γ.trace)) > 0`. -/
theorem det_exp_neg_sub_smul {d : ℕ} (γ : Matrix (Fin d) (Fin d) ℝ) (t tc : ℝ) :
    Matrix.det (NormedSpace.exp (-((t - tc) • γ))) = Real.exp (-((t - tc) * γ.trace)) ∧
      0 < Matrix.det (NormedSpace.exp (-((t - tc) • γ))) := by
  have hdet : Matrix.det (NormedSpace.exp (-((t - tc) • γ))) =
      Real.exp (-((t - tc) * γ.trace)) := by
    rw [Matrix.det_exp, ← Real.exp_eq_exp_ℝ, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  exact ⟨hdet, hdet ▸ Real.exp_pos _⟩

/-- Inverse coordinate recovery for the post-critical linear map (Appendix A, line 723):
`(zTilde ᵥ* exp ((t - tc) • γ)) ᵥ* exp (-((t - tc) • γ)) = zTilde`. -/
theorem vecMul_vecMul_exp_neg_sub_smul {d : ℕ} (γ : Matrix (Fin d) (Fin d) ℝ)
    (t tc : ℝ) (zTilde : Fin d → ℝ) :
    Matrix.vecMul (Matrix.vecMul zTilde (NormedSpace.exp ((t - tc) • γ)))
        (NormedSpace.exp (-((t - tc) • γ))) = zTilde := by
  rw [Matrix.vecMul_vecMul, Matrix.exp_mul_exp_neg, Matrix.vecMul_one]

/-- Forward-inverse coordinate recovery:
`(z ᵥ* exp (-((t - tc) • γ))) ᵥ* exp ((t - tc) • γ) = z`. -/
private lemma vecMul_exp_neg_sub_smul_vecMul {d : ℕ} (γ : Matrix (Fin d) (Fin d) ℝ)
    (t tc : ℝ) (z : Fin d → ℝ) :
    Matrix.vecMul (Matrix.vecMul z (NormedSpace.exp (-((t - tc) • γ))))
        (NormedSpace.exp ((t - tc) • γ)) = z := by
  rw [Matrix.vecMul_vecMul, Matrix.exp_neg_mul_exp, Matrix.vecMul_one]

/-- Post-critical conical wedge `{z | ∀ i, 0 ≤ (z ᵥ* exp (-((t - tc) • γ))) i}` bounded by the
hyperplanes $(\mathbf{z}^{\rm T} e^{-\gamma(t - t_{\rm c})})_i = 0$ (Section 3, lines 306–310). -/
def leadingOrderPostWedge {d : ℕ} (γ : Matrix (Fin d) (Fin d) ℝ) (t tc : ℝ) : Set (Fin d → ℝ) :=
  {z : Fin d → ℝ | ∀ i, 0 ≤ (Matrix.vecMul z (NormedSpace.exp (-((t - tc) • γ)))) i}

/-- Definitional expansion of `leadingOrderPostWedge`. -/
theorem leadingOrderPostWedge_def {d : ℕ} (γ : Matrix (Fin d) (Fin d) ℝ) (t tc : ℝ) :
    leadingOrderPostWedge γ t tc =
      {z : Fin d → ℝ | ∀ i, 0 ≤ (Matrix.vecMul z (NormedSpace.exp (-((t - tc) • γ)))) i} := by rfl

@[simp, grind =] theorem mem_leadingOrderPostWedge {d : ℕ} {γ : Matrix (Fin d) (Fin d) ℝ}
    {t tc : ℝ} {z : Fin d → ℝ} :
    z ∈ leadingOrderPostWedge γ t tc ↔
      ∀ i, 0 ≤ (Matrix.vecMul z (NormedSpace.exp (-((t - tc) • γ)))) i := Iff.rfl

/-- For a Markov generator `γ` and `tc ≤ t`, the post-critical wedge `leadingOrderPostWedge γ t tc`
is contained in the nonnegative orthant `{z | ∀ i, 0 ≤ z i}` (Section 3, lines 306–308). -/
theorem leadingOrderPostWedge_subset_nonneg {d : ℕ} {γ : Matrix (Fin d) (Fin d) ℝ}
    (hγ : γ.IsMarkovGenerator) {t tc : ℝ} (ht : tc ≤ t) :
    leadingOrderPostWedge γ t tc ⊆ {z : Fin d → ℝ | ∀ i, 0 ≤ z i} := by
  intro z hz j
  have hstoch := Matrix.isStochasticMatrix_exp_smul hγ (sub_nonneg.mpr ht)
  rw [← vecMul_exp_neg_sub_smul_vecMul γ t tc z]
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hz i) (hstoch.nonneg i j)

private lemma isClosed_leadingOrderPostWedge {d : ℕ} (γ : Matrix (Fin d) (Fin d) ℝ) (t tc : ℝ) :
    IsClosed (leadingOrderPostWedge γ t tc) := by
  have heq : leadingOrderPostWedge γ t tc =
      ⋂ i : Fin d, {z : Fin d → ℝ |
        0 ≤ (Matrix.vecMul z (NormedSpace.exp (-((t - tc) • γ)))) i} := by
    ext z; simp [leadingOrderPostWedge_def]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const
    ((continuous_apply i).comp (continuous_vecMul_const _))

private lemma scaledFellerLimitMeasure_Iio_zero (α x₀ : ℝ) :
    scaledFellerLimitMeasure α x₀ (Set.Iio 0) = 0 := by
  rw [scaledFellerLimitMeasure_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Iio,
    Set.indicator_of_notMem (by simp : (0 : ℝ) ∉ Set.Iio 0), mul_zero, zero_add,
    withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hempty : Set.Iio (0 : ℝ) ∩ Set.Ioi 0 = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ lt_asymm hz.1 hz.2
  simp [hempty]

/-- Exact concentration of `leadingOrderPostMeasure` on the wedge `leadingOrderPostWedge γ t tc`:
its complement has measure zero for `0 < α` and `0 ≤ x₀ i`. -/
theorem measure_compl_leadingOrderPostWedge {d : ℕ} {α : ℝ} (hα : 0 < α)
    (γ : Matrix (Fin d) (Fin d) ℝ) (t tc : ℝ) {x₀ : Fin d → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    leadingOrderPostMeasure α γ t tc x₀ (leadingOrderPostWedge γ t tc)ᶜ = 0 := by
  have hprob : ∀ i, IsProbabilityMeasure (scaledFellerLimitMeasure α (x₀ i)) :=
    fun i ↦ isProbabilityMeasure_scaledFellerLimitMeasure hα (hx₀ i)
  have hclosed := isClosed_leadingOrderPostWedge γ t tc
  rw [leadingOrderPostMeasure_def,
    Measure.map_apply (continuous_vecMul_const _).measurable hclosed.isOpen_compl.measurableSet]
  have hpre : (fun zTilde ↦ Matrix.vecMul zTilde (NormedSpace.exp ((t - tc) • γ))) ⁻¹'
      (leadingOrderPostWedge γ t tc)ᶜ = ⋃ i : Fin d, Function.eval i ⁻¹' Set.Iio (0 : ℝ) := by
    ext zTilde; simp [leadingOrderPostWedge_def]
  rw [hpre, measure_iUnion_null_iff]
  intro i
  exact Measure.pi_eval_preimage_null (μ := fun j ↦ scaledFellerLimitMeasure α (x₀ j)) (i := i)
    (scaledFellerLimitMeasure_Iio_zero α (x₀ i))

/-- Topological support containment (Section 3, lines 306–310): for `0 < α` and `0 ≤ x₀ i`, the
support of `leadingOrderPostMeasure α γ t tc x₀` is contained in the wedge
`leadingOrderPostWedge γ t tc` bounded by `(z ᵥ* exp (-((t - tc) • γ))) i = 0`. -/
theorem support_leadingOrderPostMeasure_subset_wedge {d : ℕ} {α : ℝ} (hα : 0 < α)
    (γ : Matrix (Fin d) (Fin d) ℝ) (t tc : ℝ) {x₀ : Fin d → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    (leadingOrderPostMeasure α γ t tc x₀).support ⊆ leadingOrderPostWedge γ t tc :=
  Measure.support_subset_of_isClosed (isClosed_leadingOrderPostWedge γ t tc)
    (mem_ae_iff.mpr (measure_compl_leadingOrderPostWedge hα γ t tc hx₀))

/-- Exact multivariate Laplace transform of `leadingOrderPostMeasure α γ t tc x₀`
(Appendix A, lines 717–730): for `0 < α`, `γ.IsMarkovGenerator`, `tc ≤ t`,
`0 ≤ x₀ i`, and `0 ≤ φ i`,
`∫ z, exp (-∑ i, φ i * z i) ∂(leadingOrderPostMeasure α γ t tc x₀) =
∏ i, zetaOneAlleleLimit α (x₀ i) ((exp ((t - tc) • γ) *ᵥ φ) i)`. -/
theorem integral_exp_neg_leadingOrderPostMeasure {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Matrix (Fin d) (Fin d) ℝ} (hγ : γ.IsMarkovGenerator) {t tc : ℝ} (ht : tc ≤ t)
    {x₀ φ : Fin d → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) (hφ : ∀ i, 0 ≤ φ i) :
    ∫ z, Real.exp (-∑ i, φ i * z i) ∂(leadingOrderPostMeasure α γ t tc x₀) =
      ∏ i, zetaOneAlleleLimit α (x₀ i) ((NormedSpace.exp ((t - tc) • γ) *ᵥ φ) i) := by
  have hprob : ∀ i, IsProbabilityMeasure (scaledFellerLimitMeasure α (x₀ i)) :=
    fun i ↦ isProbabilityMeasure_scaledFellerLimitMeasure hα (hx₀ i)
  set P : Matrix (Fin d) (Fin d) ℝ := NormedSpace.exp ((t - tc) • γ)
  have hstoch : IsStochasticMatrix P := Matrix.isStochasticMatrix_exp_smul hγ (sub_nonneg.mpr ht)
  have hPφ : ∀ i : Fin d, 0 ≤ (P *ᵥ φ) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hstoch.nonneg i j) (hφ j)
  rw [leadingOrderPostMeasure_def,
    integral_map (continuous_vecMul_const P).measurable.aemeasurable
      (by fun_prop : Continuous fun z : Fin d → ℝ ↦
        Real.exp (-∑ i, φ i * z i)).aestronglyMeasurable]
  have hdot : ∀ zTilde : Fin d → ℝ,
      (∑ j : Fin d, φ j * (Matrix.vecMul zTilde P) j) = ∑ i : Fin d, (P *ᵥ φ) i * zTilde i :=
    fun zTilde ↦ by
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hfun : (fun zTilde : Fin d → ℝ ↦ Real.exp (-∑ j, φ j * (Matrix.vecMul zTilde P) j)) =
      fun zTilde ↦ ∏ i, (fun j u ↦ Real.exp (-(P *ᵥ φ) j * u)) i (zTilde i) :=
    funext fun zTilde ↦ by
      rw [hdot zTilde, ← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [← neg_mul]
  rw [hfun, integral_fintype_prod_eq_prod (fun j u ↦ Real.exp (-(P *ᵥ φ) j * u))]
  exact Finset.prod_congr rfl fun i _ ↦ integral_exp_neg_scaledFellerLimitMeasure hα (hx₀ i) (hPφ i)

private lemma lintegral_fin_prod {d : ℕ} {μ : Fin d → Measure ℝ}
    [∀ i, SigmaFinite (μ i)] {f : Fin d → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin d → ℝ, (∏ i, f i (x i)) ∂(Measure.pi μ) =
      ∏ i, ∫⁻ u, f i u ∂(μ i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
    have he_mp : MeasurePreserving e ((μ 0).prod (Measure.pi fun j : Fin d ↦ μ j.succ))
        (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ 0).symm
    have hl : ∫⁻ x : Fin (d + 1) → ℝ, (∏ i, f i (x i)) ∂(Measure.pi μ) =
        ∫⁻ p : ℝ × (Fin d → ℝ), (∏ i, f i (e p i))
          ∂((μ 0).prod (Measure.pi fun j : Fin d ↦ μ j.succ)) := by
      rw [← he_mp.map_eq, lintegral_map (by fun_prop) e.measurable]
    rw [hl]
    have hsplit : ∀ p : ℝ × (Fin d → ℝ),
        (∏ i : Fin (d + 1), f i (e p i)) = f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := by
      intro p
      rw [Fin.prod_univ_succ]
      simp [e]
    simp_rw [hsplit]
    rw [lintegral_prod _ (by fun_prop)]
    have hinner : ∀ u : ℝ,
        ∫⁻ y : Fin d → ℝ, f 0 u * ∏ j : Fin d, f j.succ (y j)
          ∂(Measure.pi fun j : Fin d ↦ μ j.succ) =
          f 0 u * ∏ j : Fin d, ∫⁻ v, f j.succ v ∂(μ j.succ) := fun u ↦ by
      rw [lintegral_const_mul _ (by fun_prop), ih (fun j ↦ hf j.succ)]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

private lemma measure_pi_withDensity {d : ℕ} (f : Fin d → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (hfin : ∀ i, SigmaFinite (volume.withDensity (f i))) :
    Measure.pi (fun i ↦ volume.withDensity (f i)) =
      (volume : Measure (Fin d → ℝ)).withDensity (fun x ↦ ∏ i, f i (x i)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hcongr : ∫⁻ x in Set.pi Set.univ s, (∏ i, f i (x i)) ∂volume =
      ∫⁻ x : Fin d → ℝ, (∏ i, (s i).indicator (f i) (x i))
        ∂(Measure.pi fun _ ↦ volume) := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs), volume_pi]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hcongr, lintegral_fin_prod (fun i ↦ (hf i).indicator (hs i))]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

private lemma measure_pi_restrict_univ_pi {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (s : Fin d → Set ℝ) :
    (Measure.pi μ).restrict (Set.pi Set.univ s) = Measure.pi fun i ↦ (μ i).restrict (s i) := by
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [Measure.restrict_apply (MeasurableSet.univ_pi ht)]
  have hinter : Set.pi Set.univ t ∩ Set.pi Set.univ s = Set.pi Set.univ fun i ↦ t i ∩ s i := by
    ext x; simp [forall_and]
  rw [hinter, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.restrict_apply (ht i)).symm

private lemma scaledFellerMeasure_restrict_Ioi (α x₀ t : ℝ) :
    (scaledFellerMeasure α x₀ t).restrict (Set.Ioi 0) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (scaledFellerContDensity α x₀ t z)) := by
  rw [scaledFellerMeasure_def, Measure.restrict_add, Measure.restrict_smul]
  have hdirac : (Measure.dirac (0 : ℝ)).restrict (Set.Ioi 0) = 0 :=
    Measure.restrict_eq_zero.mpr (by simp)
  rw [hdirac, smul_zero, zero_add, restrict_withDensity measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Set.inter_self,
    ← withDensity_indicator measurableSet_Ioi]
  congr 1; ext z
  by_cases hz0 : 0 < z
  · simp [hz0]
  · simp [hz0, scaledFellerContDensity_of_nonpos α x₀ t (not_lt.mp hz0)]

private lemma scaledFellerLimitMeasure_restrict_Ioi (α x₀ : ℝ) :
    (scaledFellerLimitMeasure α x₀).restrict (Set.Ioi 0) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (scaledFellerLimitContDensity α x₀ z)) := by
  rw [scaledFellerLimitMeasure_def, Measure.restrict_add, Measure.restrict_smul]
  have hdirac : (Measure.dirac (0 : ℝ)).restrict (Set.Ioi 0) = 0 :=
    Measure.restrict_eq_zero.mpr (by simp)
  rw [hdirac, smul_zero, zero_add, restrict_withDensity measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Set.inter_self,
    ← withDensity_indicator measurableSet_Ioi]
  congr 1; ext z
  by_cases hz0 : 0 < z
  · simp [hz0]
  · have hvan : scaledFellerLimitContDensity α x₀ z = 0 := by
      simp [scaledFellerLimitContDensity_def, hz0]
    simp [hz0, hvan]

private lemma scaledFellerContDensity_nonneg (α : ℝ) {x₀ t : ℝ} (hx₀ : 0 ≤ x₀) (ht : 0 < t)
    (z : ℝ) : 0 ≤ scaledFellerContDensity α x₀ t z := by
  rw [scaledFellerContDensity_def]
  exact mul_nonneg (Real.exp_pos _).le (fellerContDensity_nonneg α hx₀ ht _)

private lemma scaledFellerLimitContDensity_nonneg {α x₀ : ℝ} (hα : 0 < α) (hx₀ : 0 ≤ x₀)
    (z : ℝ) : 0 ≤ scaledFellerLimitContDensity α x₀ z := by
  rw [scaledFellerLimitContDensity_def]
  split_ifs with hz
  · exact tsum_nonneg fun l ↦ by rw [fellerMixtureTerm_apply]; positivity
  · exact le_rfl

/-- Explicit interior Lebesgue density of the pre-critical leading-order measure
`leadingOrderPreMeasure α t x₀` (Eq. (12), first branch): on the open positive orthant
`{z : Fin d → ℝ | ∀ i, 0 < z i}`, its restriction has density
`∏ i, scaledFellerContDensity α (x₀ i) t (z i)` with respect to Lebesgue measure. -/
theorem leadingOrderPreMeasure_restrict_posOrthant {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    {x₀ : Fin d → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    (leadingOrderPreMeasure α t x₀).restrict {z : Fin d → ℝ | ∀ i, 0 < z i} =
      (volume.restrict {z : Fin d → ℝ | ∀ i, 0 < z i}).withDensity
        (fun z ↦ ENNReal.ofReal (∏ i : Fin d, scaledFellerContDensity α (x₀ i) t (z i))) := by
  have hprob : ∀ i, IsProbabilityMeasure (scaledFellerMeasure α (x₀ i) t) :=
    fun i ↦ isProbabilityMeasure_scaledFellerMeasure α (hx₀ i) ht
  have hS_eq : {z : Fin d → ℝ | ∀ i, 0 < z i} = Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioi 0) := by
    ext z; simp
  have hS_meas : MeasurableSet {z : Fin d → ℝ | ∀ i, 0 < z i} := by
    rw [hS_eq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  rw [leadingOrderPreMeasure_def, hS_eq, measure_pi_restrict_univ_pi]
  simp_rw [scaledFellerMeasure_restrict_Ioi]
  have hfin : ∀ i : Fin d,
      SigmaFinite (volume.withDensity fun z ↦
        ENNReal.ofReal (scaledFellerContDensity α (x₀ i) t z)) :=
    fun i ↦ by rw [← scaledFellerMeasure_restrict_Ioi]; infer_instance
  rw [measure_pi_withDensity _
    (fun i ↦ (measurable_scaledFellerContDensity α (x₀ i) t).ennreal_ofReal) hfin, ← hS_eq,
    ← withDensity_indicator hS_meas]
  congr 1; ext z
  by_cases hzS : z ∈ {z : Fin d → ℝ | ∀ i, 0 < z i}
  · have hprod : (∏ i : Fin d, ENNReal.ofReal (scaledFellerContDensity α (x₀ i) t (z i))) =
        ENNReal.ofReal (∏ i : Fin d, scaledFellerContDensity α (x₀ i) t (z i)) :=
      (ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        scaledFellerContDensity_nonneg α (hx₀ i) ht (z i)).symm
    simp [hzS, hprod]
  · simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hzS
    obtain ⟨i, hi⟩ := hzS
    have hzero : scaledFellerContDensity α (x₀ i) t (z i) = 0 :=
      scaledFellerContDensity_of_nonpos α (x₀ i) t hi
    have hprod0 : (∏ j : Fin d, ENNReal.ofReal (scaledFellerContDensity α (x₀ j) t (z j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hzero])
    have hzS' : z ∉ {z : Fin d → ℝ | ∀ j, 0 < z j} := by
      intro hmem; exact absurd (hmem i) (not_lt.mpr hi)
    simp [hzS', hprod0]

/-- Integral representation on the open positive orthant for `leadingOrderPreMeasure`: for `0 < t`,
`0 ≤ x₀ i`, and any `g : (Fin d → ℝ) → ℝ`, integrating `g` over
`{z | ∀ i, 0 < z i}` against `leadingOrderPreMeasure α t x₀` equals integrating
`(∏ i, scaledFellerContDensity α (x₀ i) t (z i)) * g z` against Lebesgue measure. -/
theorem integral_leadingOrderPreMeasure_posOrthant {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    {x₀ : Fin d → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) (g : (Fin d → ℝ) → ℝ) :
    ∫ z in {z : Fin d → ℝ | ∀ i, 0 < z i}, g z ∂(leadingOrderPreMeasure α t x₀) =
      ∫ z in {z : Fin d → ℝ | ∀ i, 0 < z i},
        (∏ i : Fin d, scaledFellerContDensity α (x₀ i) t (z i)) * g z := by
  have hdens_meas : Measurable (fun z : Fin d → ℝ ↦
      ∏ i : Fin d, scaledFellerContDensity α (x₀ i) t (z i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_scaledFellerContDensity α (x₀ i) t).comp (continuous_apply i).measurable
  have htop : ∀ᵐ z ∂(volume.restrict {z : Fin d → ℝ | ∀ i, 0 < z i}),
      ENNReal.ofReal (∏ i : Fin d, scaledFellerContDensity α (x₀ i) t (z i)) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [leadingOrderPreMeasure_restrict_posOrthant α ht hx₀,
    integral_withDensity_eq_integral_toReal_smul hdens_meas.ennreal_ofReal htop]
  refine setIntegral_congr_fun (measurableSet_pi_lt_helper (d := d)) fun z _ ↦ ?_
  · rw [smul_eq_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦
      scaledFellerContDensity_nonneg α (hx₀ i) ht (z i))]
where
  measurableSet_pi_lt_helper {d : ℕ} :
      MeasurableSet {z : Fin d → ℝ | ∀ i, 0 < z i} := by
    rw [show {z : Fin d → ℝ | ∀ i, 0 < z i} = Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioi 0) by
      ext z; simp]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi

/-- Explicit interior Lebesgue density and Jacobian-determinant change of variables for the
post-critical leading-order measure `leadingOrderPostMeasure α γ t tc x₀` (Eq. (12),
second branch): on the open wedge `{z : Fin d → ℝ | ∀ i, 0 < (z ᵥ* exp (-((t - tc) • γ))) i}`,
its restriction has density
`det (exp (-((t - tc) • γ))) *`
`∏ i, scaledFellerLimitContDensity α (x₀ i) ((z ᵥ* exp (-((t - tc) • γ))) i)`
with respect to Lebesgue measure. -/
theorem leadingOrderPostMeasure_restrict_openWedge {d : ℕ} {α : ℝ} (hα : 0 < α)
    (γ : Matrix (Fin d) (Fin d) ℝ) (t tc : ℝ) {x₀ : Fin d → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    let Pinv : Matrix (Fin d) (Fin d) ℝ := NormedSpace.exp (-((t - tc) • γ))
    let openWedge : Set (Fin d → ℝ) := {z : Fin d → ℝ | ∀ i, 0 < (Matrix.vecMul z Pinv) i}
    (leadingOrderPostMeasure α γ t tc x₀).restrict openWedge =
      (volume.restrict openWedge).withDensity (fun z ↦
        ENNReal.ofReal (Matrix.det Pinv *
          ∏ i : Fin d, scaledFellerLimitContDensity α (x₀ i) ((Matrix.vecMul z Pinv) i))) := by
  intro Pinv openWedge
  set P : Matrix (Fin d) (Fin d) ℝ := NormedSpace.exp ((t - tc) • γ)
  have hprob : ∀ i, IsProbabilityMeasure (scaledFellerLimitMeasure α (x₀ i)) :=
    fun i ↦ isProbabilityMeasure_scaledFellerLimitMeasure hα (hx₀ i)
  have hW_meas : MeasurableSet openWedge := by
    have heq : openWedge = (fun z ↦ Matrix.vecMul z Pinv) ⁻¹'
        Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioi 0) := by
      ext z; simp [openWedge]
    rw [heq]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi).preimage
      (continuous_vecMul_const Pinv).measurable
  have hPPinv : P * Pinv = 1 := Matrix.exp_mul_exp_neg ((t - tc) • γ)
  have hA_eq : (fun zTilde ↦ Matrix.vecMul zTilde P) ⁻¹' openWedge =
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioi 0) := by
    ext zTilde
    simp [openWedge, Matrix.vecMul_vecMul, hPPinv]
  rw [leadingOrderPostMeasure_def,
    Measure.restrict_map (continuous_vecMul_const P).measurable hW_meas, hA_eq,
    measure_pi_restrict_univ_pi]
  simp_rw [scaledFellerLimitMeasure_restrict_Ioi]
  have hfin : ∀ i : Fin d,
      SigmaFinite (volume.withDensity fun z ↦
        ENNReal.ofReal (scaledFellerLimitContDensity α (x₀ i) z)) :=
    fun i ↦ by rw [← scaledFellerLimitMeasure_restrict_Ioi]; infer_instance
  rw [measure_pi_withDensity _
    (fun i ↦ (measurable_scaledFellerLimitContDensity α (x₀ i)).ennreal_ofReal) hfin]
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' Pᵀ
  have hL_apply : ∀ zTilde : Fin d → ℝ, L zTilde = Matrix.vecMul zTilde P := fun zTilde ↦ by
    ext j
    dsimp only [L]
    rw [Matrix.toLin'_apply]
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hdet_inv : P.det * Pinv.det = 1 := by
    rw [← Matrix.det_mul, hPPinv, Matrix.det_one]
  have hdet_pos : 0 < Pinv.det := (det_exp_neg_sub_smul γ t tc).2
  have hL_det_ne : LinearMap.det L ≠ 0 := by
    rw [show L = Matrix.toLin' Pᵀ from rfl, LinearMap.det_toLin', Matrix.det_transpose]
    exact left_ne_zero_of_mul_eq_one hdet_inv
  have hL_det_inv_abs : |(LinearMap.det L)⁻¹| = Pinv.det := by
    have hinv : (LinearMap.det L)⁻¹ = Pinv.det := by
      rw [show L = Matrix.toLin' Pᵀ from rfl, LinearMap.det_toLin', Matrix.det_transpose]
      exact inv_eq_of_mul_eq_one_right hdet_inv
    rw [hinv, abs_of_pos hdet_pos]
  have hvol_map : Measure.map (fun zTilde ↦ Matrix.vecMul zTilde P) volume =
      ENNReal.ofReal Pinv.det • (volume : Measure (Fin d → ℝ)) := by
    rw [show (fun zTilde ↦ Matrix.vecMul zTilde P) = L from funext fun z ↦ (hL_apply z).symm,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL_det_ne, hL_det_inv_abs]
  ext A hA
  rw [Measure.map_apply (continuous_vecMul_const P).measurable hA,
    withDensity_apply _ ((continuous_vecMul_const P).measurable hA),
    ← withDensity_indicator hW_meas, withDensity_apply _ hA,
    ← lintegral_indicator ((continuous_vecMul_const P).measurable hA), ← lintegral_indicator hA]
  have hpre_eq : ((fun zTilde ↦ Matrix.vecMul zTilde P) ⁻¹' A).indicator
      (fun zTilde ↦
        ∏ i : Fin d, ENNReal.ofReal (scaledFellerLimitContDensity α (x₀ i) (zTilde i))) =
      fun zTilde ↦ A.indicator
        (fun z ↦ ∏ i : Fin d, ENNReal.ofReal
          (scaledFellerLimitContDensity α (x₀ i) ((Matrix.vecMul z Pinv) i)))
        (Matrix.vecMul zTilde P) := by
    ext zTilde
    by_cases hz : Matrix.vecMul zTilde P ∈ A
    · have hm : zTilde ∈ (fun zTilde ↦ Matrix.vecMul zTilde P) ⁻¹' A := hz
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hz,
        vecMul_vecMul_exp_neg_sub_smul γ t tc zTilde]
    · have hm : zTilde ∉ (fun zTilde ↦ Matrix.vecMul zTilde P) ⁻¹' A := hz
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hz]
  rw [hpre_eq]
  have hmeas_ind : Measurable (A.indicator fun z : Fin d → ℝ ↦
      ∏ i : Fin d, ENNReal.ofReal
        (scaledFellerLimitContDensity α (x₀ i) ((Matrix.vecMul z Pinv) i))) := by
    refine Measurable.indicator (Finset.measurable_prod Finset.univ fun i _ ↦ ?_) hA
    exact ((measurable_scaledFellerLimitContDensity α (x₀ i)).comp
      ((continuous_apply i).comp (continuous_vecMul_const Pinv)).measurable).ennreal_ofReal
  rw [← lintegral_map hmeas_ind (continuous_vecMul_const P).measurable, hvol_map,
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hmeas_ind]
  refine lintegral_congr fun z ↦ ?_
  by_cases hzA : z ∈ A
  · by_cases hzW : z ∈ openWedge
    · have hprod : ENNReal.ofReal (Pinv.det *
          ∏ i : Fin d, scaledFellerLimitContDensity α (x₀ i) ((Matrix.vecMul z Pinv) i)) =
          ENNReal.ofReal Pinv.det *
            ∏ i : Fin d, ENNReal.ofReal
              (scaledFellerLimitContDensity α (x₀ i) ((Matrix.vecMul z Pinv) i)) := by
        rw [ENNReal.ofReal_mul hdet_pos.le,
          ENNReal.ofReal_prod_of_nonneg fun i _ ↦
            scaledFellerLimitContDensity_nonneg hα (hx₀ i) _]
      simp [hzA, hzW, hprod]
    · simp only [openWedge, Set.mem_ofPred_eq, not_forall, not_lt] at hzW
      obtain ⟨i, hi⟩ := hzW
      have hvan : scaledFellerLimitContDensity α (x₀ i) ((Matrix.vecMul z Pinv) i) = 0 := by
        simp [scaledFellerLimitContDensity_def, not_lt.mpr hi]
      have hprod0 : (∏ j : Fin d, ENNReal.ofReal
          (scaledFellerLimitContDensity α (x₀ j) ((Matrix.vecMul z Pinv) j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hvan])
      have hzW' : z ∉ openWedge := by
        intro hmem; exact absurd (hmem i) (not_lt.mpr hi)
      simp [hzA, hzW', hprod0]
  · simp [hzA]

/-- Integral representation on the open wedge interior for `leadingOrderPostMeasure`: for `0 < α`,
`0 ≤ x₀ i`, and any `g : (Fin d → ℝ) → ℝ`, integrating `g` over the open wedge
`{z | ∀ i, 0 < (z ᵥ* exp (-((t - tc) • γ))) i}` against `leadingOrderPostMeasure α γ t tc x₀`
equals integrating `det (exp (-((t - tc) • γ))) * (∏ i, scaledFellerLimitContDensity α (x₀ i)
((z ᵥ* exp (-((t - tc) • γ))) i)) * g z` against Lebesgue measure (Eq. (12), second
branch). -/
theorem integral_leadingOrderPostMeasure_openWedge {d : ℕ} {α : ℝ} (hα : 0 < α)
    (γ : Matrix (Fin d) (Fin d) ℝ) (t tc : ℝ) {x₀ : Fin d → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i)
    (g : (Fin d → ℝ) → ℝ) :
    let Pinv : Matrix (Fin d) (Fin d) ℝ := NormedSpace.exp (-((t - tc) • γ))
    let openWedge : Set (Fin d → ℝ) := {z : Fin d → ℝ | ∀ i, 0 < (Matrix.vecMul z Pinv) i}
    ∫ z in openWedge, g z ∂(leadingOrderPostMeasure α γ t tc x₀) =
      ∫ z in openWedge,
        (Matrix.det Pinv *
          ∏ i : Fin d, scaledFellerLimitContDensity α (x₀ i) ((Matrix.vecMul z Pinv) i)) * g z := by
  intro Pinv openWedge
  have hW_meas : MeasurableSet openWedge := by
    have heq : openWedge = (fun z ↦ Matrix.vecMul z Pinv) ⁻¹'
        Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioi 0) := by
      ext z; simp [openWedge]
    rw [heq]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi).preimage
      (continuous_vecMul_const Pinv).measurable
  have hdens_meas : Measurable (fun z : Fin d → ℝ ↦
      Matrix.det Pinv *
        ∏ i : Fin d, scaledFellerLimitContDensity α (x₀ i) ((Matrix.vecMul z Pinv) i)) :=
    measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_scaledFellerLimitContDensity α (x₀ i)).comp
        ((continuous_apply i).comp (continuous_vecMul_const Pinv)).measurable)
  have htop : ∀ᵐ z ∂(volume.restrict openWedge),
      ENNReal.ofReal (Matrix.det Pinv *
        ∏ i : Fin d, scaledFellerLimitContDensity α (x₀ i) ((Matrix.vecMul z Pinv) i)) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [leadingOrderPostMeasure_restrict_openWedge hα γ t tc hx₀,
    integral_withDensity_eq_integral_toReal_smul hdens_meas.ennreal_ofReal htop]
  refine setIntegral_congr_fun hW_meas fun z _ ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (det_exp_neg_sub_smul γ t tc).2.le
    (Finset.prod_nonneg fun i _ ↦ scaledFellerLimitContDensity_nonneg hα (hx₀ i) _))]

end LeadingOrderMeasures

/-! ## Section 2: Parent-Independent Mutation Generator Example and Erratum 2 Counterexample -/


section ParentIndep

/-- Parent-independent normalized mutation generator $Q_{ij} = p_j - \delta_{ij}$ (Section 3,
line 322). -/
noncomputable def parentIndepMutationGenerator {d : ℕ} (p : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ p j - if i = j then 1 else 0

/-- Definitional expansion of `parentIndepMutationGenerator`. -/
theorem parentIndepMutationGenerator_def {d : ℕ} (p : Fin d → ℝ) :
    parentIndepMutationGenerator p = Matrix.of fun i j ↦ p j - if i = j then 1 else 0 := by rfl

@[simp, grind =] theorem parentIndepMutationGenerator_apply {d : ℕ} (p : Fin d → ℝ)
    (i j : Fin d) :
    parentIndepMutationGenerator p i j = p j - if i = j then 1 else 0 := by rfl

/-- When `p` is a probability vector (`0 ≤ p j` and `∑ j, p j = 1`),
`parentIndepMutationGenerator p` is a normalized mutation generator. -/
theorem isNormalizedMutationGenerator_parentIndepMutationGenerator {d : ℕ} {p : Fin d → ℝ}
    (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1) :
    IsNormalizedMutationGenerator (parentIndepMutationGenerator p) := by
  rw [isNormalizedMutationGenerator_iff, Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · simp [parentIndepMutationGenerator_apply, hij, hp_nonneg j]
  · simp [parentIndepMutationGenerator_apply, Finset.sum_sub_distrib, hp_sum]
  · simp only [parentIndepMutationGenerator_apply, ↓reduceIte]; linarith [hp_nonneg i]

/-- When `p` is a probability vector (`0 ≤ p j` and `∑ j, p j = 1`), `p` is a stationary left
distribution of `parentIndepMutationGenerator p`. -/
theorem isLeftStationaryDist_parentIndepMutationGenerator {d : ℕ} {p : Fin d → ℝ}
    (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1) :
    IsLeftStationaryDist (parentIndepMutationGenerator p) p := by
  rw [isLeftStationaryDist_iff]
  refine ⟨hp_nonneg, hp_sum, ?_⟩
  ext j
  simp only [Matrix.vecMul, dotProduct, parentIndepMutationGenerator_apply, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul, Pi.zero_apply]
  have hdelta : (∑ i : Fin d, p i * (if i = j then (1 : ℝ) else 0)) = p j := by
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
    simp
  rw [hdelta, sub_self]

/-- Idempotence up to sign: `(parentIndepMutationGenerator p) ^ 2 = -parentIndepMutationGenerator p`
whenever `∑ j, p j = 1` (Section 3, line 324). -/
theorem sq_parentIndepMutationGenerator {d : ℕ} {p : Fin d → ℝ} (hp_sum : ∑ j, p j = 1) :
    parentIndepMutationGenerator p ^ 2 = -parentIndepMutationGenerator p := by
  ext i k
  rw [sq, Matrix.mul_apply, Matrix.neg_apply, parentIndepMutationGenerator_apply]
  have hprod : (∑ j : Fin d,
      parentIndepMutationGenerator p i j * parentIndepMutationGenerator p j k) =
      (∑ j : Fin d, p j * p k) - (∑ j : Fin d, if j = k then p j else 0) -
        (∑ j : Fin d, if i = j then p k else 0) +
        (∑ j : Fin d, if i = j then (if j = k then (1 : ℝ) else 0) else 0) := by
    simp_rw [parentIndepMutationGenerator_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j <;> by_cases hjk : j = k <;> by_cases hik : i = k <;> simp_all <;> ring
  have hs1 : (∑ j : Fin d, p j * p k) = p k := by rw [← Finset.sum_mul, hp_sum, one_mul]
  have hs2 : (∑ j : Fin d, if j = k then p j else 0) = p k := by simp
  have hs3 : (∑ j : Fin d, if i = j then p k else 0) = p k := by simp
  have hs4 : (∑ j : Fin d, if i = j then (if j = k then (1 : ℝ) else 0) else 0) =
      if i = k then 1 else 0 := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji]) (by simp)]
    simp
  rw [hprod, hs1, hs2, hs3, hs4]; ring

/-- Closed-form matrix exponential of `parentIndepMutationGenerator p`: for `∑ j, p j = 1` and
every `c : ℝ`, `exp (c • Q) = 1 + (1 - exp (-c)) • Q` (Section 3, line 326). -/
theorem exp_smul_parentIndepMutationGenerator {d : ℕ} {p : Fin d → ℝ} (hp_sum : ∑ j, p j = 1)
    (c : ℝ) :
    NormedSpace.exp (c • parentIndepMutationGenerator p) =
      1 + (1 - Real.exp (-c)) • parentIndepMutationGenerator p := by
  set Q : Matrix (Fin d) (Fin d) ℝ := parentIndepMutationGenerator p
  have hQ2 : Q * Q = -Q := by rw [← sq]; exact sq_parentIndepMutationGenerator hp_sum
  have hzero : ∀ u : ℝ, (-Q) * (1 + (1 - Real.exp (-u)) • Q) + Real.exp (-u) • Q = 0 := fun u ↦ by
    rw [mul_add, mul_one, mul_smul_comm, neg_mul, hQ2, neg_neg]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply]
    ring
  have hconst_mat : NormedSpace.exp (c • (-Q)) * (1 + (1 - Real.exp (-c)) • Q) = 1 := by
    ext i j
    let f : ℝ → ℝ := fun u ↦ (NormedSpace.exp (u • (-Q)) * (1 + (1 - Real.exp (-u)) • Q)) i j
    have hderiv : ∀ u : ℝ, HasDerivAt f 0 u := fun u ↦ by
      have hsc : HasDerivAt (fun v : ℝ ↦ 1 - Real.exp (-v)) (Real.exp (-u)) u := by
        have hd : HasDerivAt (fun v : ℝ ↦ 1 - Real.exp (-v)) (-(Real.exp (-u) * -1)) u :=
          ((hasDerivAt_id' u).neg.exp).const_sub 1
        exact hd.congr_deriv (by ring)
      have hsum : HasDerivAt (fun v : ℝ ↦
          ∑ k : Fin d, NormedSpace.exp (v • (-Q)) i k * (1 + (1 - Real.exp (-v)) • Q) k j)
          (∑ k : Fin d, ((NormedSpace.exp (u • (-Q)) * (-Q)) i k *
            (1 + (1 - Real.exp (-u)) • Q) k j +
            NormedSpace.exp (u • (-Q)) i k * (Real.exp (-u) * Q k j))) u := by
        refine HasDerivAt.fun_sum fun k _ ↦ ?_
        have hd1 : HasDerivAt (fun v : ℝ ↦ NormedSpace.exp (v • (-Q)) i k)
            ((NormedSpace.exp (u • (-Q)) * (-Q)) i k) u :=
          HasFDerivAtFilter.of_isLittleOTVS
            (((Matrix.hasDerivAt_exp_smul (-Q) u).isLittleOTVS.proj i).proj k)
        have hd2 : HasDerivAt (fun v : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) k j +
            (1 - Real.exp (-v)) * Q k j) (Real.exp (-u) * Q k j) u := by
          simpa using (hsc.mul_const (Q k j)).const_add ((1 : Matrix (Fin d) (Fin d) ℝ) k j)
        exact hd1.mul hd2
      have hfeq : f = fun v ↦
          ∑ k : Fin d, NormedSpace.exp (v • (-Q)) i k * (1 + (1 - Real.exp (-v)) • Q) k j :=
        funext fun v ↦ by simp [f, Matrix.mul_apply]
      rw [hfeq]
      refine hsum.congr_deriv ?_
      have hmat_eq : (NormedSpace.exp (u • (-Q)) * (-Q) * (1 + (1 - Real.exp (-u)) • Q) +
          NormedSpace.exp (u • (-Q)) * (Real.exp (-u) • Q)) i j = 0 := by
        rw [Matrix.mul_assoc, ← mul_add, hzero u, mul_zero, Matrix.zero_apply]
      rw [← hmat_eq]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib]
    have hc := is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ (hderiv u).deriv) c 0
    simpa [f] using hc
  rw [smul_neg] at hconst_mat
  calc NormedSpace.exp (c • Q)
    _ = NormedSpace.exp (c • Q) * 1 := (Matrix.mul_one _).symm
    _ = NormedSpace.exp (c • Q) *
          (NormedSpace.exp (-(c • Q)) * (1 + (1 - Real.exp (-c)) • Q)) := by rw [hconst_mat]
    _ = 1 + (1 - Real.exp (-c)) • Q := Matrix.exp_mul_exp_neg_mul _ _

/-- Symmetric normalized two-allele mutation generator
`Q i j = -1 / 2` on the diagonal and `1 / 2` off the diagonal. -/
noncomputable def symmTwoAlleleGenerator : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then -(1 / 2 : ℝ) else (1 / 2 : ℝ)

/-- Definitional expansion of `symmTwoAlleleGenerator`. -/
theorem symmTwoAlleleGenerator_def :
    symmTwoAlleleGenerator =
      Matrix.of fun i j ↦ if i = j then -(1 / 2 : ℝ) else (1 / 2 : ℝ) := by rfl

@[simp, grind =] theorem symmTwoAlleleGenerator_apply (i j : Fin 2) :
    symmTwoAlleleGenerator i j = if i = j then -(1 / 2 : ℝ) else (1 / 2 : ℝ) := by rfl

/-- `symmTwoAlleleGenerator` coincides with `parentIndepMutationGenerator (fun _ ↦ 1 / 2)`.
-/
theorem symmTwoAlleleGenerator_eq_parentIndep :
    symmTwoAlleleGenerator = parentIndepMutationGenerator (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [symmTwoAlleleGenerator_apply]

/-- `symmTwoAlleleGenerator` is a normalized mutation generator. -/
theorem isNormalizedMutationGenerator_symmTwoAlleleGenerator :
    IsNormalizedMutationGenerator symmTwoAlleleGenerator := by
  rw [symmTwoAlleleGenerator_eq_parentIndep]
  exact isNormalizedMutationGenerator_parentIndepMutationGenerator (fun _ ↦ by norm_num)
    (by norm_num [Fin.sum_univ_two])

end ParentIndep


section ParentIndepExample

/-- Parameterization of any parent-independent rate matrix (`γ i j = g j` for `i ≠ j` and zero row
sums) as `mutationRateMatrix (2 * ∑ j, g j) (parentIndepMutationGenerator p)` where
`p i = g i / ∑ j, g j` (Section 3, lines 319–323). -/
theorem mutationRateMatrix_parentIndepMutationGenerator {d : ℕ} {γ : Matrix (Fin d) (Fin d) ℝ}
    {g : Fin d → ℝ} (hoff : ∀ i j, i ≠ j → γ i j = g j) (hrow : ∀ i, ∑ j, γ i j = 0)
    (hsum : ∑ j, g j ≠ 0) :
    γ = mutationRateMatrix (2 * ∑ j, g j)
      (parentIndepMutationGenerator fun i ↦ g i / ∑ j, g j) := by
  set S : ℝ := ∑ j, g j
  ext i j
  rw [mutationRateMatrix_apply, parentIndepMutationGenerator_apply]
  by_cases hij : i = j
  · subst hij
    have hsplit : γ i i + ∑ k ∈ Finset.univ.erase i, γ i k = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]; exact hrow i
    have herase : (∑ k ∈ Finset.univ.erase i, γ i k) = S - g i := by
      have hg : g i + ∑ k ∈ Finset.univ.erase i, g k = S :=
        Finset.add_sum_erase _ g (Finset.mem_univ i)
      have heq : (∑ k ∈ Finset.univ.erase i, γ i k) = ∑ k ∈ Finset.univ.erase i, g k :=
        Finset.sum_congr rfl fun k hk ↦ hoff i k (Finset.ne_of_mem_erase hk).symm
      linarith
    simp only [↓reduceIte]
    have hdiag : γ i i = g i - S := by linarith
    rw [hdiag]; field_simp
  · simp only [hij, ↓reduceIte, sub_zero, hoff i j hij]; field_simp

/-- Closed-form matrix exponential of `t • mutationRateMatrix θ (parentIndepMutationGenerator p)`
(Section 3, line 326): equals `1 + (1 - exp (-(1 / 2) * θ * t)) • parentIndepMutationGenerator p`.
-/
theorem exp_smul_mutationRateMatrix_parentIndep {d : ℕ} {p : Fin d → ℝ}
    (hp_sum : ∑ j, p j = 1) (θ t : ℝ) :
    NormedSpace.exp (t • mutationRateMatrix θ (parentIndepMutationGenerator p)) =
      1 + (1 - Real.exp (-(1 / 2) * θ * t)) • parentIndepMutationGenerator p := by
  rw [mutationRateMatrix_def, smul_smul,
    exp_smul_parentIndepMutationGenerator hp_sum (t * (θ / 2)),
    show -(t * (θ / 2)) = -(1 / 2) * θ * t by ring]

/-- Determinant identity in the second phase for the parent-independent rate matrix (Section 3,
line 330): for `∑ j, p j = 1`,
`det (exp (-((t - tc) • mutationRateMatrix θ (parentIndepMutationGenerator p)))) =
exp ((1 / 2) * (d - 1) * θ * (t - tc))`. -/
theorem det_exp_neg_parentIndep {d : ℕ} {p : Fin d → ℝ} (hp_sum : ∑ j, p j = 1)
    (θ t tc : ℝ) :
    Matrix.det (NormedSpace.exp
        (-((t - tc) • mutationRateMatrix θ (parentIndepMutationGenerator p)))) =
      Real.exp ((1 / 2) * ((d : ℝ) - 1) * θ * (t - tc)) := by
  rw [(det_exp_neg_sub_smul _ t tc).1]
  have htr : (mutationRateMatrix θ (parentIndepMutationGenerator p)).trace =
      -(θ / 2) * ((d : ℝ) - 1) := by
    simp only [Matrix.trace, Matrix.diag_apply, mutationRateMatrix_apply,
      parentIndepMutationGenerator_apply, ↓reduceIte, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    ring
  rw [htr]; congr 1; ring

/-- Exact vector-exponential action in the second phase for the parent-independent rate matrix
(repaired Section 3, line 334): for `∑ j, p j = 1`,
`(z ᵥ* exp (-((t - tc) • mutationRateMatrix θ (parentIndepMutationGenerator p)))) i =
(∑ l, z l) * p i + (z i - (∑ l, z l) * p i) * exp ((1 / 2) * θ * (t - tc))`. -/
theorem vecMul_exp_neg_parentIndep {d : ℕ} {p : Fin d → ℝ} (hp_sum : ∑ j, p j = 1)
    (θ t tc : ℝ) (z : Fin d → ℝ) (i : Fin d) :
    (Matrix.vecMul z (NormedSpace.exp
        (-((t - tc) • mutationRateMatrix θ (parentIndepMutationGenerator p))))) i =
      (∑ l, z l) * p i + (z i - (∑ l, z l) * p i) * Real.exp ((1 / 2) * θ * (t - tc)) := by
  have hneg : -((t - tc) • mutationRateMatrix θ (parentIndepMutationGenerator p)) =
      (-(t - tc)) • mutationRateMatrix θ (parentIndepMutationGenerator p) :=
    (neg_smul (t - tc) _).symm
  rw [hneg, exp_smul_mutationRateMatrix_parentIndep hp_sum θ (-(t - tc)),
    Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have hvecQ : (Matrix.vecMul z (parentIndepMutationGenerator p)) i =
      (∑ l, z l) * p i - z i := by
    simp only [Matrix.vecMul, dotProduct, parentIndepMutationGenerator_apply, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hdelta : (∑ l : Fin d, z l * (if l = i then (1 : ℝ) else 0)) = z i := by
      rw [Finset.sum_eq_single i (fun l _ hli ↦ by simp [hli]) (by simp)]
      simp
    rw [hdelta]
  rw [hvecQ, show -(1 / 2) * θ * -(t - tc) = (1 / 2) * θ * (t - tc) by ring]; ring

/-- Necessary and sufficient condition for the vector-exponential action on Section 3 line 334 to
coincide with the printed trace-exponent expression: they agree if and only if `d = 2`, `θ = 0`,
`t = tc`, or `z i = (∑ l, z l) * p i`. -/
theorem vecMul_exp_neg_parentIndep_eq_paper_iff {d : ℕ} {p : Fin d → ℝ} (hp_sum : ∑ j, p j = 1)
    (θ t tc : ℝ) (z : Fin d → ℝ) (i : Fin d) :
    (Matrix.vecMul z (NormedSpace.exp
        (-((t - tc) • mutationRateMatrix θ (parentIndepMutationGenerator p))))) i =
      (∑ l, z l) * p i +
        (z i - (∑ l, z l) * p i) * Real.exp ((1 / 2) * ((d : ℝ) - 1) * θ * (t - tc)) ↔
      d = 2 ∨ θ = 0 ∨ t = tc ∨ z i = (∑ l, z l) * p i := by
  rw [vecMul_exp_neg_parentIndep hp_sum θ t tc z i]
  constructor
  · intro h
    have hmul : (z i - (∑ l, z l) * p i) *
        (Real.exp ((1 / 2) * θ * (t - tc)) -
          Real.exp ((1 / 2) * ((d : ℝ) - 1) * θ * (t - tc))) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hz | hexp
    · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp hz)))
    · have heq := Real.exp_injective (sub_eq_zero.mp hexp)
      have hprod : ((d : ℝ) - 2) * θ * (t - tc) = 0 := by linarith
      rcases mul_eq_zero.mp hprod with hdθ | httc
      · rcases mul_eq_zero.mp hdθ with hd2 | hθ0
        · exact Or.inl (by exact_mod_cast (show (d : ℝ) = 2 by linarith))
        · exact Or.inr (Or.inl hθ0)
      · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp httc)))
  · rintro (rfl | rfl | rfl | hz)
    · norm_num
    · simp
    · simp
    · rw [hz, sub_self, zero_mul, zero_mul]

/-- Explicit `d = 3` counterexample to the printed exponent `(1 / 2) * (d - 1) * θ * (t - tc)` on
Section 3 line 334 (`p = (1/3, 1/3, 1/3)`, `θ = 1`, `tc = criticalTime 1 1 = 0`, `t = 2`,
`z = (1, 0, 0)`). -/
theorem parentIndep_vecMul_exp_ne_paper_formula :
    let p : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let tc : ℝ := criticalTime 1 1
    let t : ℝ := 2
    let z : Fin 3 → ℝ := ![1, 0, 0]
    (Matrix.vecMul z (NormedSpace.exp
        (-((t - tc) • mutationRateMatrix 1 (parentIndepMutationGenerator p))))) 0 ≠
      (∑ l, z l) * p 0 +
        (z 0 - (∑ l, z l) * p 0) * Real.exp ((1 / 2) * ((3 : ℝ) - 1) * 1 * (t - tc)) := by
  intro p tc t z
  have hp_sum : ∑ j : Fin 3, p j = 1 := by norm_num [p, Fin.sum_univ_three]
  rw [Ne, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    vecMul_exp_neg_parentIndep_eq_paper_iff hp_sum 1 t tc z 0]
  push Not
  refine ⟨by decide, one_ne_zero, ?_, ?_⟩
  · simp [t, tc]
  · norm_num [z, p, Fin.sum_univ_three]

end ParentIndepExample

/-! ## Section 3: Sharp Asymptotic Comparison of Exact Flow vs Leading Order and Erratum 1 -/

section AsymptoticComparison

/-- Pre-critical fixed-time $\mathcal{O}(\theta)$ Laplace-transform approximation
(Proposition 1, Eq. (12), first branch): for any `α : ℝ`, Markov
generator `Q`, fixed `0 < t`, and nonnegative `φ, x₀`, the difference between the exact Laplace
transform `exactBranchingLT α (mutationRateMatrix θ Q) t φ x₀` and the Laplace transform of
`leadingOrderPreMeasure α t x₀` is `=O[𝓝[>] 0] id`. -/
theorem isBigO_exactBranchingLT_sub_leadingOrderPreMeasure {d : ℕ} (α : ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 < t)
    {φ x₀ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, 0 ≤ φ i) (hx₀ : ∀ i, 0 ≤ x₀ i) :
    (fun θ ↦ exactBranchingLT α (mutationRateMatrix θ Q) t φ x₀ -
      ∫ z, Real.exp (-∑ i, φ i * z i) ∂(leadingOrderPreMeasure α t x₀)) =O[𝓝[>] 0] id := by
  let C : ℝ := ∑ i : Fin d, x₀ i * ((t / 2) * (∑ j : Fin d, |Q i j|) * maxCoord φ)
  refine IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  have hγ : (mutationRateMatrix θ Q).IsMarkovGenerator :=
    isMarkovGenerator_mutationRateMatrix hθ.le hQ
  rw [integral_exp_neg_leadingOrderPreMeasure α ht hx₀ hφ, ← exactBranchingLT_zero_gamma α ht hφ x₀,
    exactBranchingLT_def, exactBranchingLT_def, Real.norm_eq_abs, id_eq,
    Real.norm_of_nonneg hθ.le]
  refine (abs_exp_neg_sum_sub_le hx₀ (backwardCharInit_nonneg α hγ ht.le hφ)
    (backwardCharInit_nonneg α Matrix.isMarkovGenerator_zero ht.le hφ)).trans ?_
  dsimp only [C]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hb := backwardCharCurve_integratingFactor_bound α hθ.le hQ ht.le hφ hφ ⟨le_rfl, ht.le⟩ i
  simp only [sub_self, abs_zero, zero_add, sub_zero, ← backwardCharInit_def] at hb
  calc x₀ i * |backwardCharInit α (mutationRateMatrix θ Q) t φ i - backwardCharInit α 0 t φ i|
    _ ≤ x₀ i * (θ / 2 * t * (∑ j, |Q i j|) * maxCoord φ) :=
        mul_le_mul_of_nonneg_left hb (hx₀ i)
    _ = x₀ i * (t / 2 * (∑ j, |Q i j|) * maxCoord φ) * θ := by ring

/-- Post-critical $\mathcal{O}(\theta |\log\theta|)$ Laplace-transform approximation (repaired
Proposition 1, Eq. (12), second branch): for any `0 < α`, Markov
generator `Q`, nonnegative `φ, x₀`, and any time schedule `t : ℝ → ℝ` satisfying
`criticalTime α θ ≤ t θ` on `θ ∈ (0, 1 / 2)` (including both `t θ = criticalTime α θ + s` and
mutation-timescale `t θ = criticalTime α θ + u / θ`), the Laplace-transform error between
`exactBranchingLT` and `leadingOrderPostMeasure` is `=O[𝓝[>] 0] (fun θ ↦ θ * |log θ|)`. -/
theorem isBigO_exactBranchingLT_sub_leadingOrderPostMeasure {d : ℕ} {α : ℝ} (hα : 0 < α)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ → ℝ}
    (ht : ∀ θ ∈ Set.Ioo 0 (1 / 2), criticalTime α θ ≤ t θ)
    {φ x₀ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, 0 ≤ φ i) (hx₀ : ∀ i, 0 ≤ x₀ i) :
    (fun θ ↦ exactBranchingLT α (mutationRateMatrix θ Q) (t θ) φ x₀ -
      ∫ z, Real.exp (-∑ i, φ i * z i) ∂(leadingOrderPostMeasure α (mutationRateMatrix θ Q)
        (t θ) (criticalTime α θ) x₀)) =O[𝓝[>] 0] (fun θ ↦ θ * |Real.log θ|) := by
  let C_i : Fin d → ℝ := fun i ↦
    (maxCoord φ) ^ 2 / α + ((∑ j : Fin d, |Q i j|) * maxCoord φ) / (2 * α)
  refine IsBigO.of_bound (∑ i : Fin d, x₀ i * C_i i) ?_
  have hδ : 0 < min (1 / 2 : ℝ) (Real.exp (-1)) := lt_min (by norm_num) (Real.exp_pos _)
  filter_upwards [Ioo_mem_nhdsGT hδ] with θ hθ
  have hθ_half : θ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩
  have hθ_e1 : θ ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) := ⟨hθ.1, hθ.2.trans_le (min_le_right _ _)⟩
  have hθ_Ioo1 : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ.1, hθ_half.2.trans (by norm_num)⟩
  set γ : Matrix (Fin d) (Fin d) ℝ := mutationRateMatrix θ Q
  have hγ : γ.IsMarkovGenerator := isMarkovGenerator_mutationRateMatrix hθ.1.le hQ
  set tc : ℝ := criticalTime α θ
  have htc_le : tc ≤ t θ := ht θ hθ_half
  have ht_nn : 0 ≤ t θ := (criticalTime_pos hα hθ_Ioo1).le.trans htc_le
  set c_approx : Fin d → ℝ := NormedSpace.exp ((t θ - tc) • γ) *ᵥ φ
  have hstoch : IsStochasticMatrix (NormedSpace.exp ((t θ - tc) • γ)) :=
    Matrix.isStochasticMatrix_exp_smul hγ (sub_nonneg.mpr htc_le)
  have hc_approx_nn : ∀ i : Fin d, 0 ≤ c_approx i := fun i ↦ by
    simp only [c_approx, Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hstoch.nonneg i j) (hφ j)
  have hpost_int : ∫ z, Real.exp (-∑ i, φ i * z i) ∂(leadingOrderPostMeasure α γ (t θ) tc x₀) =
      Real.exp (-∑ i : Fin d, x₀ i * (c_approx i / (1 + c_approx i / (2 * α)))) := by
    rw [integral_exp_neg_leadingOrderPostMeasure hα hγ htc_le hx₀ hφ, ← Finset.sum_neg_distrib,
      Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [zetaOneAlleleLimit_def]; congr 1; ring
  have hb_nn : ∀ i : Fin d, 0 ≤ c_approx i / (1 + c_approx i / (2 * α)) := fun i ↦
    div_nonneg (hc_approx_nn i)
      (by linarith [div_nonneg (hc_approx_nn i) (by positivity : 0 ≤ 2 * α)])
  rw [hpost_int, exactBranchingLT_def, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hθ.1.le (abs_nonneg _))]
  refine (abs_exp_neg_sum_sub_le hx₀ (backwardCharInit_nonneg α hγ ht_nn hφ) hb_nn).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (backwardCharInit_postCritical_approx_bound hα hQ hθ_e1 htc_le hφ i) (hx₀ i)

/-- Pre-critical $\mathcal{O}(\theta)$ Laplace-transform approximation directly for any
measure-valued solution `ν θ` to the forward Kolmogorov equation starting at `Measure.dirac x₀`:
combines `integral_exp_neg_eq_exactBranchingLT_of_forward` with
`isBigO_exactBranchingLT_sub_leadingOrderPreMeasure`. -/
theorem isBigO_forwardMeasure_LT_sub_leadingOrderPreMeasure {d : ℕ} (α : ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 < t)
    {φ x₀ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, 0 ≤ φ i) (hx₀ : ∀ i, 0 ≤ x₀ i)
    (ν : ℝ → ℝ → Measure (Fin d → ℝ))
    (hν_ev : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      ν θ 0 = Measure.dirac (fun i ↦ x₀ i) ∧
      ContinuousOn
        (fun s ↦ ∫ z, Real.exp (-dotProduct (fun i ↦
          backwardCharCurve α (mutationRateMatrix θ Q) t φ s i) z) ∂(ν θ s))
        (Set.Icc 0 t) ∧
      (∀ s ∈ Set.Ioo 0 t,
        ∃ D : ℝ × (Fin d → ℝ) →L[ℝ] ℝ,
          HasFDerivAt
            (Function.uncurry fun r (psi : Fin d → ℝ) ↦
              ∫ z, Real.exp (-dotProduct psi z) ∂(ν θ r))
            D (s, fun i ↦ backwardCharCurve α (mutationRateMatrix θ Q) t φ s i)) ∧
      (∀ s ∈ Set.Ioo 0 t,
        let ψs : Fin d → ℝ := fun i ↦ backwardCharCurve α (mutationRateMatrix θ Q) t φ s i
        HasDerivAt (fun r ↦ ∫ z, Real.exp (-dotProduct ψs z) ∂(ν θ r))
          (∫ z, scaledBranchingGen α s (mutationRateMatrix θ Q)
            (fun w ↦ Real.exp (-dotProduct ψs w)) z ∂(ν θ s)) s) ∧
      (∀ s ∈ Set.Ioo 0 t, ∀ j : Fin d,
        let ψs : Fin d → ℝ := fun i ↦ backwardCharCurve α (mutationRateMatrix θ Q) t φ s i
        coordPartial j (fun psi ↦ ∫ z, Real.exp (-dotProduct psi z) ∂(ν θ s)) ψs =
          ∫ z, (-z j) * Real.exp (-dotProduct ψs z) ∂(ν θ s)) ∧
      (∀ s ∈ Set.Ioo 0 t, ∀ j : Fin d,
        let ψs : Fin d → ℝ := fun i ↦ backwardCharCurve α (mutationRateMatrix θ Q) t φ s i
        Integrable (fun z ↦ (-z j) * Real.exp (-dotProduct ψs z)) (ν θ s))) :
    (fun θ ↦
      (∫ z, Real.exp (-∑ i, φ i * z i) ∂(ν θ t)) -
        ∫ z, Real.exp (-∑ i, φ i * z i) ∂(leadingOrderPreMeasure α t x₀)) =O[𝓝[>] 0] id := by
  have hbase := isBigO_exactBranchingLT_sub_leadingOrderPreMeasure α hQ ht hφ hx₀
  refine hbase.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [self_mem_nhdsWithin, hν_ev] with θ (hθ : 0 < θ) hν
  obtain ⟨h0, hcont, hfderiv, hfwd, hd1, hint⟩ := hν
  have hγ : (mutationRateMatrix θ Q).IsMarkovGenerator :=
    isMarkovGenerator_mutationRateMatrix hθ.le hQ
  have hlt := integral_exp_neg_eq_exactBranchingLT_of_forward α hγ ht.le hφ (ν θ) h0 hcont
    hfderiv hfwd hd1 hint
  have hdot : (fun z : Fin d → ℝ ↦ Real.exp (-∑ i, φ i * z i)) =
      fun z ↦ Real.exp (-dotProduct (fun i ↦ φ i) z) := by
    ext z; rfl
  rw [hdot, hlt]

/-- Post-critical $\mathcal{O}(\theta |\log\theta|)$ Laplace-transform approximation directly for
any measure-valued solution `ν θ` to the forward Kolmogorov equation starting at
`Measure.dirac x₀`: combines `integral_exp_neg_eq_exactBranchingLT_of_forward` with
`isBigO_exactBranchingLT_sub_leadingOrderPostMeasure`. -/
theorem isBigO_forwardMeasure_LT_sub_leadingOrderPostMeasure {d : ℕ} {α : ℝ} (hα : 0 < α)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ → ℝ}
    (ht : ∀ θ ∈ Set.Ioo 0 (1 / 2), criticalTime α θ ≤ t θ)
    {φ x₀ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, 0 ≤ φ i) (hx₀ : ∀ i, 0 ≤ x₀ i)
    (ν : ℝ → ℝ → Measure (Fin d → ℝ))
    (hν_ev : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      ν θ 0 = Measure.dirac (fun i ↦ x₀ i) ∧
      ContinuousOn
        (fun s ↦ ∫ z, Real.exp (-dotProduct (fun i ↦
          backwardCharCurve α (mutationRateMatrix θ Q) (t θ) φ s i) z) ∂(ν θ s))
        (Set.Icc 0 (t θ)) ∧
      (∀ s ∈ Set.Ioo 0 (t θ),
        ∃ D : ℝ × (Fin d → ℝ) →L[ℝ] ℝ,
          HasFDerivAt
            (Function.uncurry fun r (psi : Fin d → ℝ) ↦
              ∫ z, Real.exp (-dotProduct psi z) ∂(ν θ r))
            D (s, fun i ↦ backwardCharCurve α (mutationRateMatrix θ Q) (t θ) φ s i)) ∧
      (∀ s ∈ Set.Ioo 0 (t θ),
        let ψs : Fin d → ℝ := fun i ↦ backwardCharCurve α (mutationRateMatrix θ Q) (t θ) φ s i
        HasDerivAt (fun r ↦ ∫ z, Real.exp (-dotProduct ψs z) ∂(ν θ r))
          (∫ z, scaledBranchingGen α s (mutationRateMatrix θ Q)
            (fun w ↦ Real.exp (-dotProduct ψs w)) z ∂(ν θ s)) s) ∧
      (∀ s ∈ Set.Ioo 0 (t θ), ∀ j : Fin d,
        let ψs : Fin d → ℝ := fun i ↦ backwardCharCurve α (mutationRateMatrix θ Q) (t θ) φ s i
        coordPartial j (fun psi ↦ ∫ z, Real.exp (-dotProduct psi z) ∂(ν θ s)) ψs =
          ∫ z, (-z j) * Real.exp (-dotProduct ψs z) ∂(ν θ s)) ∧
      (∀ s ∈ Set.Ioo 0 (t θ), ∀ j : Fin d,
        let ψs : Fin d → ℝ := fun i ↦ backwardCharCurve α (mutationRateMatrix θ Q) (t θ) φ s i
        Integrable (fun z ↦ (-z j) * Real.exp (-dotProduct ψs z)) (ν θ s))) :
    (fun θ ↦
      (∫ z, Real.exp (-∑ i, φ i * z i) ∂(ν θ (t θ))) -
        ∫ z, Real.exp (-∑ i, φ i * z i) ∂(leadingOrderPostMeasure α (mutationRateMatrix θ Q)
          (t θ) (criticalTime α θ) x₀)) =O[𝓝[>] 0] (fun θ ↦ θ * |Real.log θ|) := by
  have hbase := isBigO_exactBranchingLT_sub_leadingOrderPostMeasure hα hQ ht hφ hx₀
  refine hbase.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), hν_ev] with θ hθ hν
  obtain ⟨h0, hcont, hfderiv, hfwd, hd1, hint⟩ := hν
  have hγ : (mutationRateMatrix θ Q).IsMarkovGenerator :=
    isMarkovGenerator_mutationRateMatrix hθ.1.le hQ
  have htc_pos : 0 < criticalTime α θ :=
    criticalTime_pos hα ⟨hθ.1, hθ.2.trans (by norm_num)⟩
  have ht_nn : 0 ≤ t θ := htc_pos.le.trans (ht θ hθ)
  have hlt := integral_exp_neg_eq_exactBranchingLT_of_forward α hγ ht_nn hφ (ν θ) h0 hcont
    hfderiv hfwd hd1 hint
  have hdot : (fun z : Fin d → ℝ ↦ Real.exp (-∑ i, φ i * z i)) =
      fun z ↦ Real.exp (-dotProduct (fun i ↦ φ i) z) := by
    ext z; rfl
  rw [hdot, hlt]

private lemma symmTwoAllele_lt_diff_lower {θ : ℝ} (hθ_pos : 0 < θ) (hθ_10000 : θ < 1 / 10000)
    (hθ_e2 : θ < Real.exp (-2)) :
    let Q := symmTwoAlleleGenerator
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let φ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let tc := criticalTime 1 θ
    Real.exp (-2) * (((Real.exp (-2) / 24) * (tc - 1) - 19 / 4) * θ) ≤
      |exactBranchingLT 1 (mutationRateMatrix θ Q) (tc + 1) φ x₀ -
        ∫ z, Real.exp (-∑ i, φ i * z i) ∂(leadingOrderPostMeasure 1 (mutationRateMatrix θ Q)
          (tc + 1) tc x₀)| := by
  intro Q x₀ φ tc
  have hQ : Q.IsMarkovGenerator :=
    (isNormalizedMutationGenerator_iff.mp isNormalizedMutationGenerator_symmTwoAlleleGenerator).1
  have hφ : ∀ i : Fin 2, 0 ≤ φ i := fun i ↦ by fin_cases i <;> norm_num [φ]
  have hx₀ : ∀ i : Fin 2, 0 ≤ x₀ i := fun i ↦ by fin_cases i <;> norm_num [x₀]
  have hmaxφ : maxCoord φ = 2 := le_antisymm
    (maxCoord_le_of_forall_le (by norm_num) fun i ↦ by fin_cases i <;> norm_num [φ])
    (by simpa [φ] using coord_le_maxCoord φ 0)
  have hθ_Ioo1 : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ_pos, hθ_10000.trans (by norm_num)⟩
  have htc_eq : tc = -Real.log θ := by simp [tc, criticalTime_def]
  have htc_gt_2 : 2 < tc := by
    have hlog := Real.log_lt_log hθ_pos hθ_e2
    rw [Real.log_exp] at hlog; linarith [htc_eq]
  have htc_pos : 0 < tc := by linarith
  have htc_le_t : tc ≤ tc + 1 := by linarith
  set γ : Matrix (Fin 2) (Fin 2) ℝ := mutationRateMatrix θ Q
  have hγ : γ.IsMarkovGenerator := isMarkovGenerator_mutationRateMatrix hθ_pos.le hQ
  set c_exact : EuclideanSpace ℝ (Fin 2) := backwardCharCurve 1 γ (tc + 1) φ tc
  set c_approx : Fin 2 → ℝ := NormedSpace.exp (((tc + 1) - tc) • γ) *ᵥ φ
  have hca_eq : c_approx = fun j ↦
      if j = 0 then 2 - (1 / 2 : ℝ) * (1 - Real.exp (-(1 / 2) * θ))
      else 1 + (1 / 2 : ℝ) * (1 - Real.exp (-(1 / 2) * θ)) := by
    ext j
    have hp_sum : ∑ k : Fin 2, (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) k = 1 := by
      norm_num [Fin.sum_univ_two]
    have hexp := exp_smul_mutationRateMatrix_parentIndep hp_sum θ 1
    rw [← symmTwoAlleleGenerator_eq_parentIndep] at hexp
    change (NormedSpace.exp (((tc + 1) - tc) • mutationRateMatrix θ symmTwoAlleleGenerator)
      *ᵥ φ) j = _
    rw [add_sub_cancel_left, hexp]
    fin_cases j <;>
      (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        symmTwoAlleleGenerator_apply, φ]; ring)
  have hexp_half_bounds : 0 ≤ 1 - Real.exp (-(1 / 2) * θ) ∧
      1 - Real.exp (-(1 / 2) * θ) ≤ θ / 2 :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)),
      by linarith [Real.add_one_le_exp (-(1 / 2) * θ)]⟩
  have hca0_diff : |c_approx 0 - 2| ≤ θ / 4 := by
    rw [hca_eq]; simp only [↓reduceIte]
    rw [show 2 - (1 / 2 : ℝ) * (1 - Real.exp (-(1 / 2) * θ)) - 2 =
      -((1 / 2 : ℝ) * (1 - Real.exp (-(1 / 2) * θ))) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (by norm_num) hexp_half_bounds.1)]
    linarith [hexp_half_bounds.2]
  have hca1_diff : |c_approx 1 - 1| ≤ θ / 4 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [hca_eq]; simp only [h10, ↓reduceIte]
    rw [show 1 + (1 / 2 : ℝ) * (1 - Real.exp (-(1 / 2) * θ)) - 1 =
      (1 / 2 : ℝ) * (1 - Real.exp (-(1 / 2) * θ)) by ring,
      abs_of_nonneg (mul_nonneg (by norm_num) hexp_half_bounds.1)]
    linarith [hexp_half_bounds.2]
  have hce_diff : ∀ j : Fin 2, |c_exact j - φ j| ≤ 3 * θ := fun j ↦ by
    have hb := backwardCharCurve_postCritical_bound zero_lt_one hγ htc_pos.le htc_le_t hφ j
    rw [exp_neg_mul_criticalTime zero_lt_one hθ_pos, hmaxφ] at hb
    have hpost_b : |c_exact j - c_approx j| ≤ 2 * θ := by
      rw [abs_sub_comm, abs_of_nonneg hb.1]; linarith [hb.2]
    have htri := abs_sub_le (c_exact j) (c_approx j) (φ j)
    fin_cases j
    · simp only [Fin.zero_eta] at hpost_b htri ⊢
      have hφ0 : φ 0 = 2 := rfl; rw [hφ0] at htri ⊢; linarith [hca0_diff]
    · simp only [Fin.mk_one] at hpost_b htri ⊢
      have hφ1 : φ 1 = 1 := rfl; rw [hφ1] at htri ⊢; linarith [hca1_diff]
  have hc_exact_box : c_exact ∈ nonnegBox 2 2 :=
    hmaxφ ▸ backwardCharCurve_mem_box 1 hγ (by linarith) hφ ⟨htc_pos.le, htc_le_t⟩
  have hmax_ce : maxCoord c_exact ≤ 2 :=
    maxCoord_le_of_forall_le (by norm_num) fun k ↦ (mem_nonnegBox.mp hc_exact_box k).2
  set u : ℝ := backwardCharInit 1 γ (tc + 1) φ 0
  set v : ℝ := c_approx 0 / (1 + c_approx 0 / 2)
  have hu_le_2 : u ≤ 2 := hmaxφ ▸ backwardCharInit_le_maxCoord 1 hγ (by linarith) hφ 0
  have hca0_nn : 0 ≤ c_approx 0 := by
    rw [hca_eq]; simp only [↓reduceIte]; linarith [hexp_half_bounds.2]
  have hv_le_2 : v ≤ 2 := (div_le_self hca0_nn (by linarith)).trans <| by
    rw [hca_eq]; simp only [↓reduceIte]; linarith [hexp_half_bounds.1]
  have hexact_eq : exactBranchingLT 1 γ (tc + 1) φ x₀ = Real.exp (-u) := by
    rw [exactBranchingLT_def, Fin.sum_univ_two]
    have hx00 : x₀ 0 = 1 := rfl; have hx01 : x₀ 1 = 0 := rfl
    rw [hx00, hx01]; congr 1; dsimp only [u]; ring
  have hpost_eq : ∫ z, Real.exp (-∑ i, φ i * z i) ∂(leadingOrderPostMeasure 1 γ (tc + 1) tc x₀) =
      Real.exp (-v) := by
    rw [integral_exp_neg_leadingOrderPostMeasure zero_lt_one hγ htc_le_t hx₀ hφ,
      Fin.prod_univ_two, zetaOneAlleleLimit_def, zetaOneAlleleLimit_def]
    have hx00 : x₀ 0 = 1 := rfl; have hx01 : x₀ 1 = 0 := rfl
    rw [hx00, hx01]; simp only [neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
    congr 1; dsimp only [v, c_approx]; ring
  set u₀ : ℝ := backwardCharInit 1 0 tc φ 0
  have hu₀_diff : |u₀ - 1| ≤ θ := by
    have hu₀_eq : u₀ = 2 / (2 - θ) := by
      dsimp only [u₀]
      rw [(backwardCharCurve_zero_gamma 1 htc_pos hφ).2 0,
        fellerMu_criticalTime zero_lt_one hθ_Ioo1]
      have hφ0 : φ 0 = 2 := rfl; rw [hφ0]
      congr 1; simp only [div_div_eq_mul_div]; field_simp; ring
    rw [hu₀_eq, show 2 / (2 - θ) - 1 = θ / (2 - θ) by
      have : 2 - θ ≠ 0 := by linarith [hθ_Ioo1.2]
      field_simp; ring, abs_of_pos (div_pos hθ_pos (by linarith [hθ_Ioo1.2]))]
    exact div_le_self hθ_pos.le (by linarith [hθ_Ioo1.2])
  have hv_diff : |v - 1| ≤ θ / 4 := by
    have hveq : v - 1 = (c_approx 0 - 2) / (2 + c_approx 0) := by
      dsimp only [v]; have : 2 + c_approx 0 ≠ 0 := by linarith
      field_simp; ring
    rw [hveq, abs_div, abs_of_pos (by linarith : 0 < 2 + c_approx 0)]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hca0_diff
  have hθtc_small : θ * tc ≤ 1 / 50 := by
    have hsqrt_pos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ_pos
    have hsqrt_lt : Real.sqrt θ < 1 / 100 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 100)]
      exact Real.sqrt_lt_sqrt hθ_pos.le (by linarith)
    have hlog_inv : tc ≤ 2 / Real.sqrt θ := by
      have hsq : ((Real.sqrt θ)⁻¹) ^ 2 = θ⁻¹ := by rw [inv_pow, Real.sq_sqrt hθ_pos.le]
      have h1 : tc = 2 * Real.log ((Real.sqrt θ)⁻¹) := by
        rw [htc_eq, ← Real.log_inv, ← hsq, Real.log_pow]; ring
      rw [h1, div_eq_mul_inv]
      linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)]
    calc θ * tc ≤ θ * (2 / Real.sqrt θ) := mul_le_mul_of_nonneg_left hlog_inv hθ_pos.le
      _ = 2 * Real.sqrt θ := by
          have hs0 : Real.sqrt θ ≠ 0 := hsqrt_pos.ne'
          nth_rw 1 [← Real.sq_sqrt hθ_pos.le]; field_simp
      _ ≤ 1 / 50 := by linarith
  set ψ₁ := backwardCharCurve 1 γ tc c_exact
  set ψ₀ := backwardCharCurve 1 0 tc φ
  have hψ_diff : ∀ r ∈ Set.Icc 1 tc, ∀ j : Fin 2, |ψ₁ r j - ψ₀ r j| ≤ 1 / 12 := fun r hr j ↦ by
    have hb := backwardCharCurve_integratingFactor_bound 1 hθ_pos.le hQ htc_pos.le
      (fun k ↦ (mem_nonnegBox.mp hc_exact_box k).1) hφ ⟨by linarith [hr.1], hr.2⟩ j
    have hQj : ∑ k : Fin 2, |Q j k| = 1 := by
      fin_cases j <;> norm_num [Q, symmTwoAlleleGenerator_apply, Fin.sum_univ_two]
    rw [hQj, mul_one] at hb
    have hmid : (θ / 2) * (tc - r) * maxCoord c_exact ≤ θ * tc := by
      have h2 : (θ / 2) * (tc - r) ≤ (θ / 2) * tc :=
        mul_le_mul_of_nonneg_left (by linarith [hr.1]) (by positivity)
      exact (mul_le_mul h2 hmax_ce (maxCoord_nonneg _) (by positivity)).trans_eq (by ring)
    linarith [hb, hce_diff j, hmid, hθ_10000, hθtc_small]
  obtain ⟨W, hW_cont, hW0, hW_ratio, hW_lower, hrep⟩ :=
    backwardCharCurve_integratingFactor_rep 1 hθ_pos.le hQ htc_pos.le
      (fun k ↦ (mem_nonnegBox.mp hc_exact_box k).1) hφ 0
  have hu_eq_ψ₁ : u = ψ₁ 0 0 := by
    dsimp only [u, ψ₁]
    rw [backwardCharInit_def]
    exact congr_arg (fun vec : EuclideanSpace ℝ (Fin 2) ↦ vec 0)
      (backwardCharCurve_cocycle 1 hγ htc_pos.le htc_le_t hφ ⟨le_rfl, htc_pos.le⟩)
  have hrep0 := hrep 0 ⟨le_rfl, htc_pos.le⟩
  rw [hW0, div_one, ← hu_eq_ψ₁,
    show (backwardCharCurve 1 0 tc φ 0).ofLp 0 = u₀ from
      congr_arg (fun vec : EuclideanSpace ℝ (Fin 2) ↦ vec 0)
        (backwardCharInit_def 1 0 tc φ).symm] at hrep0
  change u - u₀ = W tc * (c_exact 0 - φ 0) +
    (θ / 2) * ∫ s in (0 : ℝ)..tc, (W s / 1) * ∑ j : Fin 2, Q 0 j * ψ₁ s j at hrep0
  have hQψ : ∀ s : ℝ, (W s / 1) * ∑ j : Fin 2, Q 0 j * ψ₁ s j =
      W s * (-(1 / 2 : ℝ) * (ψ₁ s 0 - ψ₁ s 1)) :=
    fun s ↦ by simp [Fin.sum_univ_two, Q, symmTwoAlleleGenerator_apply]; ring
  simp_rw [hQψ] at hrep0
  have hspec₁ := isBackwardCharCurve_iff.mp
    (backwardCharCurve_spec 1 hγ htc_pos.le (fun k ↦ (mem_nonnegBox.mp hc_exact_box k).1))
  have hint_cont : ContinuousOn (fun s ↦ W s * (-(1 / 2 : ℝ) * (ψ₁ s 0 - ψ₁ s 1)))
      (Set.Icc 0 tc) :=
    hW_cont.continuousOn.mul (continuousOn_const.mul
      (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn hspec₁.1).sub
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hspec₁.1)))
  have h1_le_tc : (1 : ℝ) ≤ tc := by linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hint_cont.mono (Set.Icc_subset_Icc_right h1_le_tc)).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one)
    ((hint_cont.mono (Set.Icc_subset_Icc_left zero_le_one)).intervalIntegrable_of_Icc
      (μ := volume) h1_le_tc)
  have hint01_abs : |∫ s in (0 : ℝ)..1, W s * (-(1 / 2 : ℝ) * (ψ₁ s 0 - ψ₁ s 1))| ≤ 1 := by
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖W s * (-(1 / 2 : ℝ) * (ψ₁ s 0 - ψ₁ s 1))‖ ≤ 1 := fun s hs ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs_Icc : s ∈ Set.Icc 0 tc := ⟨hs.1.le, hs.2.trans (by linarith)⟩
      have hWs := hW_ratio 0 s le_rfl hs.1.le hs_Icc.2
      rw [hW0, div_one] at hWs
      have hb := mem_nonnegBox.mp (hspec₁.2.2.1 s hs_Icc)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hWs.1]
      refine (mul_le_of_le_one_left (abs_nonneg _) hWs.2).trans ?_
      rw [abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)]
      have hdiff_le : |ψ₁ s 0 - ψ₁ s 1| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [(hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2, hmax_ce]
      linarith
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hint1tc : (Real.exp (-2) / 12) * (tc - 1) ≤
      ∫ s in (1 : ℝ)..tc, W s * ((1 / 2 : ℝ) * (ψ₁ s 0 - ψ₁ s 1)) := by
    have hmax_both : max (maxCoord c_exact) (maxCoord φ) ≤ 2 := max_le hmax_ce (le_of_eq hmaxφ)
    have hlow_pt : ∀ s ∈ Set.Icc (1 : ℝ) tc,
        Real.exp (-2) / 12 ≤ W s * ((1 / 2 : ℝ) * (ψ₁ s 0 - ψ₁ s 1)) := fun s hs ↦ by
      have hWs_ge : Real.exp (-2) ≤ W s := (Real.exp_le_exp.mpr (by linarith [hmax_both])).trans
        (hW_lower zero_lt_one s ⟨by linarith [hs.1], hs.2⟩)
      have hgap := symmTwoAllele_zero_gamma_gap ⟨hθ_pos, hθ_e2⟩ s hs
      have hd0 := abs_le.mp (hψ_diff s hs 0); have hd1 := abs_le.mp (hψ_diff s hs 1)
      calc Real.exp (-2) / 12 = Real.exp (-2) * (1 / 12 : ℝ) := by ring
        _ ≤ W s * ((1 / 2 : ℝ) * (ψ₁ s 0 - ψ₁ s 1)) :=
            mul_le_mul hWs_ge (by linarith) (by norm_num) (le_trans (Real.exp_pos _).le hWs_ge)
    have hint_pos : ContinuousOn (fun s ↦ W s * ((1 / 2 : ℝ) * (ψ₁ s 0 - ψ₁ s 1)))
        (Set.Icc 1 tc) :=
      (hint_cont.mono (Set.Icc_subset_Icc_left zero_le_one)).neg.congr
        fun s _ ↦ by dsimp only [Pi.neg_apply]; ring
    have hmono := intervalIntegral.integral_mono_on h1_le_tc
      (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) h1_le_tc)
      (hint_pos.intervalIntegrable_of_Icc (μ := volume) h1_le_tc) hlow_pt
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
  have hint1tc_neg : ∫ s in (1 : ℝ)..tc, W s * (-(1 / 2 : ℝ) * (ψ₁ s 0 - ψ₁ s 1)) =
      -∫ s in (1 : ℝ)..tc, W s * ((1 / 2 : ℝ) * (ψ₁ s 0 - ψ₁ s 1)) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext s; ring
  have hWtc_bounds : 0 < W tc ∧ W tc ≤ 1 := by
    simpa [hW0] using hW_ratio 0 tc le_rfl htc_pos.le le_rfl
  have hWtc_term : |W tc * (c_exact 0 - φ 0)| ≤ 3 * θ := by
    rw [abs_mul, abs_of_pos hWtc_bounds.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hWtc_bounds.2).trans (hce_diff 0)
  have hu_u₀_lower : ((Real.exp (-2) / 24) * (tc - 1) - 7 / 2) * θ ≤ |u - u₀| := by
    have hneg_u : u - u₀ ≤ -(((Real.exp (-2) / 24) * (tc - 1) - 7 / 2) * θ) := by
      rw [hrep0, ← hsplit, hint1tc_neg]
      have h1 := (le_abs_self _).trans hWtc_term
      have h2 := (le_abs_self _).trans hint01_abs
      have hmul1 : (θ / 2) * ((∫ s in (0 : ℝ)..1, W s * (-(1 / 2 : ℝ) * (ψ₁ s 0 - ψ₁ s 1))) +
          -∫ s in (1 : ℝ)..tc, W s * ((1 / 2 : ℝ) * (ψ₁ s 0 - ψ₁ s 1))) ≤
          (θ / 2) * (1 - (Real.exp (-2) / 12) * (tc - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    exact (le_neg_of_le_neg hneg_u).trans (neg_le_abs _)
  have huv_lower : ((Real.exp (-2) / 24) * (tc - 1) - 19 / 4) * θ ≤ |u - v| := by
    have htri1 := abs_sub_le u v u₀
    have htri2 := abs_sub_le v 1 u₀
    rw [abs_sub_comm 1 u₀] at htri2
    linarith [hu_u₀_lower, htri1, htri2, hv_diff, hu₀_diff]
  rw [hexact_eq, hpost_eq]
  exact (mul_le_mul_of_nonneg_left huv_lower (Real.exp_pos _).le).trans
    (abs_exp_neg_sub_exp_neg_ge hu_le_2 hv_le_2)

/-- Counterexample to an $\mathcal{O}(\theta)$ post-critical remainder in
Proposition 1 (Eq. (12), second branch): for `d = 2`, `α = 1`,
`Q = symmTwoAlleleGenerator` (`IsNormalizedMutationGenerator Q`), `x₀ = (1, 0)`,
`φ = (2, 1)`, and `t θ = criticalTime 1 θ + 1 > criticalTime 1 θ`, the Laplace-transform
difference between the exact branching process and `leadingOrderPostMeasure` is **not**
`=O[𝓝[>] 0] id`. -/
theorem not_isBigO_theta_leadingOrderPost_counterexample :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := symmTwoAlleleGenerator
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let φ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let t : ℝ → ℝ := fun θ ↦ criticalTime 1 θ + 1
    ¬ ((fun θ ↦ exactBranchingLT 1 (mutationRateMatrix θ Q) (t θ) φ x₀ -
      ∫ z, Real.exp (-∑ i, φ i * z i) ∂(leadingOrderPostMeasure 1 (mutationRateMatrix θ Q)
        (t θ) (criticalTime 1 θ) x₀)) =O[𝓝[>] 0] id) := by
  intro Q x₀ φ t hBigO
  rw [Asymptotics.isBigO_iff] at hBigO
  obtain ⟨K, hK_ev⟩ := hBigO
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hK_ev
  set θ₁ : ℝ := min (min (δ / 2) (1 / 10000 : ℝ)) (Real.exp (-2))
  have hθ₁_pos : 0 < θ₁ := lt_min (lt_min (half_pos hδ_pos) (by norm_num)) (Real.exp_pos _)
  set B_req : ℝ := max 2 (1 + 24 * Real.exp 2 * (max K 0 * Real.exp 2 + 5))
  set θ : ℝ := min (θ₁ / 2) (Real.exp (-B_req))
  have hθ_pos : 0 < θ := lt_min (half_pos hθ₁_pos) (Real.exp_pos _)
  have hθ_lt_θ₁ : θ < θ₁ := (min_le_left _ _).trans_lt (half_lt_self hθ₁_pos)
  have hθ_lt_δ : θ < δ :=
    hθ_lt_θ₁.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (by linarith)))
  have hθ_lt_10000 : θ < 1 / 10000 :=
    hθ_lt_θ₁.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hθ_lt_e2 : θ < Real.exp (-2) := hθ_lt_θ₁.trans_le (min_le_right _ _)
  have hK_θ := hδ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ_pos]; exact hθ_lt_δ, hθ_pos⟩
  dsimp only [Set.mem_ofPred_eq, id_eq] at hK_θ
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hθ_pos.le] at hK_θ
  have hlow := symmTwoAllele_lt_diff_lower hθ_pos hθ_lt_10000 hθ_lt_e2
  have hK_nn := (hlow.trans hK_θ).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) hθ_pos.le)
  have hmul := mul_le_mul_of_nonneg_left hK_nn (Real.exp_pos 2).le
  have hexp : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
  have hcontra_θ : (Real.exp (-2) / 24) * (criticalTime 1 θ - 1) - 19 / 4 ≤
      max K 0 * Real.exp 2 := by
    have h1 : (((Real.exp (-2) / 24) * (criticalTime 1 θ - 1) - 19 / 4) * θ) ≤
        (max K 0 * Real.exp 2) * θ := by
      calc (((Real.exp (-2) / 24) * (criticalTime 1 θ - 1) - 19 / 4) * θ)
        _ = (Real.exp 2 * Real.exp (-2)) *
              (((Real.exp (-2) / 24) * (criticalTime 1 θ - 1) - 19 / 4) * θ) := by
            rw [hexp, one_mul]
        _ = Real.exp 2 * (Real.exp (-2) *
              (((Real.exp (-2) / 24) * (criticalTime 1 θ - 1) - 19 / 4) * θ)) := by ring
        _ ≤ Real.exp 2 * (max K 0 * θ) := hmul
        _ = (max K 0 * Real.exp 2) * θ := by ring
    exact le_of_mul_le_mul_right h1 hθ_pos
  have htc_ge_B : B_req ≤ criticalTime 1 θ := by
    have hlog := Real.log_le_log hθ_pos (min_le_right _ _)
    rw [Real.log_exp] at hlog; simp only [criticalTime_def, inv_one, neg_one_mul]; linarith
  have hB_ge : 1 + 24 * Real.exp 2 * (max K 0 * Real.exp 2 + 5) ≤ criticalTime 1 θ :=
    (le_max_right _ _).trans htc_ge_B
  have hprod_ge : max K 0 * Real.exp 2 + 5 ≤ (Real.exp (-2) / 24) * (criticalTime 1 θ - 1) := by
    have hm := mul_le_mul_of_nonneg_left
      (show 24 * Real.exp 2 * (max K 0 * Real.exp 2 + 5) ≤ criticalTime 1 θ - 1 by linarith)
      (by positivity : 0 ≤ Real.exp (-2) / 24)
    have hcancel : (Real.exp (-2) / 24) * (24 * Real.exp 2 * (max K 0 * Real.exp 2 + 5)) =
        max K 0 * Real.exp 2 + 5 := by
      calc (Real.exp (-2) / 24) * (24 * Real.exp 2 * (max K 0 * Real.exp 2 + 5))
        _ = (Real.exp 2 * Real.exp (-2)) * (max K 0 * Real.exp 2 + 5) := by ring
        _ = max K 0 * Real.exp 2 + 5 := by rw [hexp, one_mul]
    rwa [hcancel] at hm
  linarith
end AsymptoticComparison
end Papers.arxiv_2610_05804


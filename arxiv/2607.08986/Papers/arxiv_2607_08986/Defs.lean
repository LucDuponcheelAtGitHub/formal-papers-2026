module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph K. Miller, "A Formalization of the
   Mean-Field Derivation of the Vlasov Equation", arXiv:2607.08986 (v2),
   https://arxiv.org/abs/2607.08986. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Core Kinetic-Theory Definitions and Regularity Classes

This module defines the core phase-space types, finite first-moment predicate, interaction
potential regularity classes (`AssW`, `AssW2`), spatial marginals, force convolution, Vlasov vector
field, weak and Lagrangian Vlasov solution predicates, $N$-particle Newton dynamics, empirical
measures, and unfolding interfaces from Joseph K. Miller, *A Formalization of the Mean-Field
Derivation of the Vlasov Equation* (`arXiv:2607.08986v2`).

## Main declarations

* `Papers.arxiv_2607_08986.PhysSpace` and `Papers.arxiv_2607_08986.PhaseSpace`: physical space
  $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) and phase space $\mathbb{R}^d \times \mathbb{R}^d$.
* `Papers.arxiv_2607_08986.HasFiniteFirstMoment`: probability measures $\mu \in \mathcal{P}_1$
  on phase space with $\int (\|x\| + \|v\|)\,d\mu(x,v) < \infty$, bridged to
  `TauCeti.HasFiniteMoment 1`.
* `Papers.arxiv_2607_08986.AssW` and `Papers.arxiv_2607_08986.AssW2`: the $C^{1,1}$ and $C^2$
  even interaction potential regularity classes, with evenness consequences $\nabla W(-x) =
  -\nabla W(x)$ and $\nabla W(0) = 0$, instantiated on `quadPotential c`.
* `Papers.arxiv_2607_08986.spatialMarginal`, `Papers.arxiv_2607_08986.convolveFunctionMeasure`,
  and `Papers.arxiv_2607_08986.vlasovField`: spatial marginal $\rho = (\pi_x)_\#\mu$, convolution
  $(K * \rho)(x) = \int K(x - y)\,d\rho(y)$, and the Vlasov vector field.
* `Papers.arxiv_2607_08986.WeakEvolutionEq`, `Papers.arxiv_2607_08986.WeakEvolutionEqOn`,
  `Papers.arxiv_2607_08986.IsVlasovSolution`, `Papers.arxiv_2607_08986.IsVlasovSolutionOn`,
  `Papers.arxiv_2607_08986.IsCharacteristicFlow`,
  `Papers.arxiv_2607_08986.IsCharacteristicFlowOn`,
  `Papers.arxiv_2607_08986.IsLagrangianVlasovSolution`, and
  `Papers.arxiv_2607_08986.IsLagrangianVlasovSolutionOn`: weak (Eulerian) and Lagrangian solution
  concepts for the Vlasov equation.
* `Papers.arxiv_2607_08986.IsNewtonSolution`, `Papers.arxiv_2607_08986.newtonHamiltonian`,
  `Papers.arxiv_2607_08986.empiricalMeasure`, `Papers.arxiv_2607_08986.empiricalMeasureCurve`,
  and `Papers.arxiv_2607_08986.empiricalDiagonalRemainder`: the $N$-particle Newton dynamics,
  mean-field Hamiltonian, empirical measure, and diagonal self-interaction remainder.

## Source correspondence

* Section 1.3, Assumption 1 (`\label{ass:1}`) and Section 3.4 lines 965–968 -> `AssW`
* Section 1.3, Assumption 2 (`\label{ass:2}`) and Section 3.4 lines 969–970 -> `AssW2`
* Section 1.3, line 317 -> `PhysSpace`, `PhaseSpace`, `HasFiniteFirstMoment`
* Section 1.3, Definition 1.1 (`\label{def:weak-Vlasov}`), Section 3.1 lines 784–791, and
  Appendix A lines 1236–1242 -> `WeakEvolutionEq`, `IsVlasovSolution`, `IsVlasovSolutionOn`
* Section 1.3, Definition 1.2 (`\label{def:Lagrangian}`) and Appendix A lines 1248–1255 ->
  `IsCharacteristicFlow`, `IsLagrangianVlasovSolution`, `IsLagrangianVlasovSolutionOn`
* Section 3.1 (`\label{ssec:newton-to-weak}`), lines 754–778 -> `IsNewtonSolution`,
  `newtonHamiltonian`, `empiricalMeasure`, `empiricalMeasureCurve`, `empiricalDiagonalRemainder`
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_08986

/-! ### Phase Space and Finite First Moment -/

/-- Physical space $\mathbb{R}^d$, modeled as `EuclideanSpace ℝ (Fin d)`. -/
abbrev PhysSpace (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Phase space $\mathbb{R}^d \times \mathbb{R}^d$ of position-velocity pairs $(x, v)$. -/
abbrev PhaseSpace (d : ℕ) : Type := PhysSpace d × PhysSpace d

/-- A Borel measure $\mu$ on phase space $\mathbb{R}^d \times \mathbb{R}^d$ belongs to
$\mathcal{P}_1(\mathbb{R}^d \times \mathbb{R}^d)$ (`HasFiniteFirstMoment`) if it is a probability
measure and $\int (\|x\| + \|v\|)\,d\mu(x,v) < \infty$. -/
def HasFiniteFirstMoment {d : ℕ} (μ : Measure (PhaseSpace d)) : Prop :=
  IsProbabilityMeasure μ ∧ Integrable (fun z : PhaseSpace d ↦ ‖z.1‖ + ‖z.2‖) μ

/-- Unfolding lemma for `HasFiniteFirstMoment`. -/
theorem hasFiniteFirstMoment_def {d : ℕ} (μ : Measure (PhaseSpace d)) :
    HasFiniteFirstMoment μ ↔
      IsProbabilityMeasure μ ∧ Integrable (fun z : PhaseSpace d ↦ ‖z.1‖ + ‖z.2‖) μ := by
  rfl

/-- Characterization of `HasFiniteFirstMoment`. -/
@[simp, grind =]
theorem hasFiniteFirstMoment_iff {d : ℕ} {μ : Measure (PhaseSpace d)} :
    HasFiniteFirstMoment μ ↔
      IsProbabilityMeasure μ ∧ Integrable (fun z : PhaseSpace d ↦ ‖z.1‖ + ‖z.2‖) μ := by
  rfl

/-- A measure with `HasFiniteFirstMoment` is a probability measure. -/
theorem HasFiniteFirstMoment.isProbabilityMeasure {d : ℕ} {μ : Measure (PhaseSpace d)}
    (h : HasFiniteFirstMoment μ) : IsProbabilityMeasure μ :=
  h.1

/-- A measure with `HasFiniteFirstMoment` integrates $z \mapsto \|z_1\| + \|z_2\|$. -/
theorem HasFiniteFirstMoment.integrable_add_norm {d : ℕ} {μ : Measure (PhaseSpace d)}
    (h : HasFiniteFirstMoment μ) : Integrable (fun z : PhaseSpace d ↦ ‖z.1‖ + ‖z.2‖) μ :=
  h.2

/-- A measure with `HasFiniteFirstMoment` integrates the position norm $z \mapsto \|z_1\|$. -/
theorem HasFiniteFirstMoment.integrable_norm_fst {d : ℕ} {μ : Measure (PhaseSpace d)}
    (h : HasFiniteFirstMoment μ) : Integrable (fun z : PhaseSpace d ↦ ‖z.1‖) μ := by
  refine h.2.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  linarith [norm_nonneg z.2]

/-- A measure with `HasFiniteFirstMoment` integrates the velocity norm $z \mapsto \|z_2\|$. -/
theorem HasFiniteFirstMoment.integrable_norm_snd {d : ℕ} {μ : Measure (PhaseSpace d)}
    (h : HasFiniteFirstMoment μ) : Integrable (fun z : PhaseSpace d ↦ ‖z.2‖) μ := by
  refine h.2.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  linarith [norm_nonneg z.1]

/-- A measure with `HasFiniteFirstMoment` integrates the phase-space norm $z \mapsto \|z\|$. -/
theorem HasFiniteFirstMoment.integrable_norm {d : ℕ} {μ : Measure (PhaseSpace d)}
    (h : HasFiniteFirstMoment μ) : Integrable (fun z : PhaseSpace d ↦ ‖z‖) μ := by
  refine h.2.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), Prod.norm_def]
  exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])

/-- A measure with `HasFiniteFirstMoment` integrates the identity on phase space. -/
theorem HasFiniteFirstMoment.integrable_id {d : ℕ} {μ : Measure (PhaseSpace d)}
    (h : HasFiniteFirstMoment μ) : Integrable (id : PhaseSpace d → PhaseSpace d) μ :=
  (integrable_norm_iff aestronglyMeasurable_id).1 h.integrable_norm

/-- `HasFiniteFirstMoment` implies `TauCeti.HasFiniteMoment 1`. -/
theorem HasFiniteFirstMoment.hasFiniteMoment_one {d : ℕ} {μ : Measure (PhaseSpace d)}
    (h : HasFiniteFirstMoment μ) : TauCeti.HasFiniteMoment 1 μ := by
  refine TauCeti.hasFiniteMoment_def.2 ⟨0, ?_⟩
  rw [← memLp_dist_iff_memLp_edist, memLp_one_iff_integrable]
  simpa [dist_zero_right] using h.integrable_norm

/-- Equivalence between `HasFiniteFirstMoment` and
`IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 1 μ`. -/
theorem hasFiniteFirstMoment_iff_hasFiniteMoment_one {d : ℕ} {μ : Measure (PhaseSpace d)} :
    HasFiniteFirstMoment μ ↔ IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 1 μ := by
  refine ⟨fun h ↦ ⟨h.isProbabilityMeasure, h.hasFiniteMoment_one⟩, ?_⟩
  rintro ⟨hprob, hmom⟩
  have : IsProbabilityMeasure μ := hprob
  have hid : Integrable (id : PhaseSpace d → PhaseSpace d) μ :=
    memLp_one_iff_integrable.1 hmom.memLp_id
  have hnorm : Integrable (fun z : PhaseSpace d ↦ ‖z‖) μ := hid.norm
  refine ⟨hprob, (hnorm.add hnorm).mono' (by fun_prop) (.of_forall fun z ↦ ?_)⟩
  simp only [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    Prod.norm_def]
  exact add_le_add (le_max_left ‖z.1‖ ‖z.2‖) (le_max_right ‖z.1‖ ‖z.2‖)

/-- Every Dirac measure on phase space has finite first moment. -/
theorem hasFiniteFirstMoment_dirac {d : ℕ} (z : PhaseSpace d) :
    HasFiniteFirstMoment (Measure.dirac z) :=
  ⟨Measure.dirac.isProbabilityMeasure, integrable_dirac (by simp)⟩

/-- Under a coupling of two measures with finite first moment, the ground distance is integrable. -/
theorem HasFiniteFirstMoment.integrable_dist_of_isCoupling {d : ℕ}
    {μ₁ μ₂ : Measure (PhaseSpace d)} {π : Measure (PhaseSpace d × PhaseSpace d)}
    (hμ₁ : HasFiniteFirstMoment μ₁) (hμ₂ : HasFiniteFirstMoment μ₂)
    (hπ : TauCeti.IsCoupling π μ₁ μ₂) :
    Integrable (fun q : PhaseSpace d × PhaseSpace d ↦ dist q.1 q.2) π := by
  have : IsProbabilityMeasure μ₁ := hμ₁.isProbabilityMeasure
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hsub : MemLp (fun q : PhaseSpace d × PhaseSpace d ↦ q.2 - q.1) 1 π :=
    TauCeti.memLp_sub_of_hasFiniteMoment
      (hπ.fst_eq.symm ▸ hμ₁.hasFiniteMoment_one)
      (hπ.snd_eq.symm ▸ hμ₂.hasFiniteMoment_one)
  have hint : Integrable (fun q : PhaseSpace d × PhaseSpace d ↦ ‖q.2 - q.1‖) π :=
    (memLp_one_iff_integrable.1 hsub).norm
  refine hint.congr (.of_forall fun q ↦ ?_)
  simp [dist_eq_norm_sub']

/-! ### Interaction Potential Assumptions (`AssW` and `AssW2`) -/

/-- Standing regularity class for the pair interaction potential $W : \mathbb{R}^d \to \mathbb{R}$:
$W$ is differentiable, even ($W(-x) = W(x)$), and has a globally Lipschitz Fréchet derivative. -/
class AssW {d : ℕ} (W : PhysSpace d → ℝ) : Prop where
  /-- $W$ is differentiable everywhere on $\mathbb{R}^d$. -/
  differentiable : Differentiable ℝ W
  /-- $W$ is an even function: $W(-x) = W(x)$. -/
  even : ∀ x, W (-x) = W x
  /-- The Fréchet derivative of $W$ is globally Lipschitz. -/
  lipschitzGrad : ∃ L : NNReal, LipschitzWith L (fun x => fderiv ℝ W x)

/-- Strengthened $C^2$ regularity class for the pair interaction potential $W$: extends `AssW W`
with continuous differentiability of $x \mapsto D W(x)$. -/
class AssW2 {d : ℕ} (W : PhysSpace d → ℝ) : Prop extends AssW W where
  /-- The Fréchet derivative of $W$ is $C^1$. -/
  gradContDiff : ContDiff ℝ 1 (fun x => fderiv ℝ W x)

/-- The Fréchet derivative of an even differentiable potential $W$ is odd:
$DW(-x) = -DW(x)$. -/
theorem AssW.fderiv_neg {d : ℕ} (W : PhysSpace d → ℝ) [AssW W] (x : PhysSpace d) :
    fderiv ℝ W (-x) = -fderiv ℝ W x := by
  have hcomp : HasFDerivAt (fun y : PhysSpace d ↦ W (-y))
      ((fderiv ℝ W (-x)).comp (-ContinuousLinearMap.id ℝ (PhysSpace d))) x :=
    ((AssW.differentiable (-x)).hasFDerivAt).comp x (hasFDerivAt_id x).neg
  have heq : (fun y : PhysSpace d ↦ W (-y)) = W := funext AssW.even
  rw [heq, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at hcomp
  exact neg_eq_iff_eq_neg.1 (hcomp.unique (AssW.differentiable x).hasFDerivAt)

/-- The Fréchet derivative of an even differentiable potential vanishes at the origin:
$DW(0) = 0$. -/
@[scoped simp]
theorem AssW.fderiv_zero {d : ℕ} (W : PhysSpace d → ℝ) [AssW W] :
    fderiv ℝ W (0 : PhysSpace d) = 0 := by
  have h := AssW.fderiv_neg W 0
  rw [neg_zero] at h
  ext v
  have hv := congrArg (fun L : PhysSpace d →L[ℝ] ℝ ↦ L v) h
  simp only [neg_apply] at hv
  simp only [zero_apply]
  linarith

/-- The gradient of an even differentiable potential $W$ is odd:
$\nabla W(-x) = -\nabla W(x)$. -/
theorem AssW.gradient_neg {d : ℕ} (W : PhysSpace d → ℝ) [AssW W] (x : PhysSpace d) :
    gradient W (-x) = -gradient W x := by
  simp only [gradient, AssW.fderiv_neg W x, map_neg]

/-- The gradient of an even differentiable potential vanishes at the origin:
$\nabla W(0) = 0$. -/
@[scoped simp]
theorem AssW.gradient_zero {d : ℕ} (W : PhysSpace d → ℝ) [AssW W] :
    gradient W (0 : PhysSpace d) = 0 := by
  simp only [gradient, AssW.fderiv_zero W, map_zero]

/-- Under `AssW W`, the gradient $\nabla W$ is globally Lipschitz with the same constant as
`fderiv ℝ W`. -/
theorem AssW.exists_lipschitzWith_gradient {d : ℕ} (W : PhysSpace d → ℝ) [AssW W] :
    ∃ L : NNReal, LipschitzWith L (gradient W) := by
  obtain ⟨L, hL⟩ := AssW.lipschitzGrad (W := W)
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simpa only [gradient, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map] using
    hL.dist_le_mul x y

/-- Under `AssW2 W`, the gradient $\nabla W$ is $C^1$. -/
theorem AssW2.contDiff_gradient {d : ℕ} (W : PhysSpace d → ℝ) [AssW2 W] :
    ContDiff ℝ 1 (gradient W) :=
  (InnerProductSpace.toDual ℝ (PhysSpace d)).symm.toContinuousLinearEquiv.contDiff.comp
    (AssW2.gradContDiff (W := W))

/-- The quadratic interaction potential $W_c(x) = \frac{c}{2} \|x\|^2$ on $\mathbb{R}^d$, whose
gradient $\nabla W_c(x) = c x$ has Lipschitz constant $|c|$ (giving $L = 0$ at $c = 0$ and $L = 2$
at $c = 2$). -/
def quadPotential {d : ℕ} (c : ℝ) (x : PhysSpace d) : ℝ :=
  (c / 2) * ‖x‖ ^ 2

/-- Unfolding lemma for `quadPotential`. -/
theorem quadPotential_def {d : ℕ} (c : ℝ) (x : PhysSpace d) :
    quadPotential c x = (c / 2) * ‖x‖ ^ 2 := by
  rfl

/-- `quadPotential` has Fréchet derivative $\langle c x, \cdot \rangle$ at every $x$. -/
theorem hasFDerivAt_quadPotential {d : ℕ} (c : ℝ) (x : PhysSpace d) :
    HasFDerivAt (quadPotential c) (InnerProductSpace.toDual ℝ (PhysSpace d) (c • x)) x := by
  have hsq : HasFDerivAt (fun y : PhysSpace d ↦ ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ (PhysSpace d) ((2 : ℝ) • x)) x := by
    have h1 : (fun y : PhysSpace d ↦ ‖y‖ ^ 2) = fun y ↦ inner ℝ y y := by
      ext y
      exact (real_inner_self_eq_norm_sq y).symm
    rw [h1]
    have hinner := (hasFDerivAt_id x).inner (𝕜 := ℝ) (hasFDerivAt_id x)
    have hderiv_eq : (fderivInnerCLM ℝ (id x, id x)).comp
        ((ContinuousLinearMap.id ℝ (PhysSpace d)).prod
          (ContinuousLinearMap.id ℝ (PhysSpace d))) =
        InnerProductSpace.toDual ℝ (PhysSpace d) ((2 : ℝ) • x) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq,
        InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real,
        real_inner_comm v x]
      ring
    rwa [hderiv_eq] at hinner
  have hmul := hsq.const_mul (c / 2)
  have hmul_eq : (c / 2) • InnerProductSpace.toDual ℝ (PhysSpace d) ((2 : ℝ) • x) =
      InnerProductSpace.toDual ℝ (PhysSpace d) (c • x) := by
    ext v
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
      inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    ring
  rwa [hmul_eq] at hmul

/-- The Fréchet derivative of `quadPotential c` at $x$ is `toDual (c • x)`. -/
@[simp]
theorem fderiv_quadPotential {d : ℕ} (c : ℝ) (x : PhysSpace d) :
    fderiv ℝ (quadPotential c) x = InnerProductSpace.toDual ℝ (PhysSpace d) (c • x) :=
  (hasFDerivAt_quadPotential c x).fderiv

/-- The gradient of `quadPotential c` at $x$ is $c \cdot x$. -/
@[simp]
theorem gradient_quadPotential {d : ℕ} (c : ℝ) (x : PhysSpace d) :
    gradient (quadPotential c) x = c • x := by
  simp [gradient]

/-- The gradient of `quadPotential c` is globally Lipschitz with constant `|c|`. -/
theorem lipschitzWith_gradient_quadPotential {d : ℕ} (c : ℝ) :
    LipschitzWith (Real.toNNReal |c|) (gradient (quadPotential (d := d) c)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [gradient_quadPotential, Real.coe_toNNReal _ (abs_nonneg c), dist_eq_norm,
    ← smul_sub, norm_smul, Real.norm_eq_abs]
  exact le_rfl

/-- `quadPotential c` satisfies `AssW` for every $c \in \mathbb{R}$. -/
instance instAssWQuadPotential {d : ℕ} (c : ℝ) : AssW (quadPotential (d := d) c) where
  differentiable x := (hasFDerivAt_quadPotential c x).differentiableAt
  even x := by simp [quadPotential]
  lipschitzGrad := by
    refine ⟨Real.toNNReal |c|, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simp only [fderiv_quadPotential, Real.coe_toNNReal _ (abs_nonneg c), dist_eq_norm,
      ← map_sub, LinearIsometryEquiv.norm_map, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact le_rfl

/-- `quadPotential c` satisfies `AssW2` for every $c \in \mathbb{R}$. -/
instance instAssW2QuadPotential {d : ℕ} (c : ℝ) : AssW2 (quadPotential (d := d) c) where
  gradContDiff := by
    have hlin : (fun x : PhysSpace d ↦ fderiv ℝ (quadPotential c) x) =
        (InnerProductSpace.toDual ℝ (PhysSpace d)).toContinuousLinearEquiv.toContinuousLinearMap ∘
          (c • ContinuousLinearMap.id ℝ (PhysSpace d)) := by
      ext x v
      simp
    rw [hlin]
    exact ContinuousLinearMap.contDiff _ |>.comp (ContinuousLinearMap.contDiff _)

/-! ### Spatial Marginal, Force Convolution, and Vlasov Vector Field -/

/-- The spatial marginal $\rho = (\pi_x)_\#\mu$ of a phase-space measure $\mu$. -/
def spatialMarginal {d : ℕ} (μ : Measure (PhaseSpace d)) : Measure (PhysSpace d) :=
  Measure.map Prod.fst μ

/-- Unfolding lemma for `spatialMarginal`. -/
theorem spatialMarginal_def {d : ℕ} (μ : Measure (PhaseSpace d)) :
    spatialMarginal μ = Measure.map Prod.fst μ := by
  rfl

/-- The spatial marginal of a measure with `HasFiniteFirstMoment` is a probability measure. -/
theorem HasFiniteFirstMoment.isProbabilityMeasure_spatialMarginal {d : ℕ}
    {μ : Measure (PhaseSpace d)} (h : HasFiniteFirstMoment μ) :
    IsProbabilityMeasure (spatialMarginal μ) := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  refine ⟨by rw [spatialMarginal, Measure.map_apply measurable_fst MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- The spatial marginal of a measure with `HasFiniteFirstMoment` integrates $x \mapsto \|x\|$. -/
theorem HasFiniteFirstMoment.integrable_norm_spatialMarginal {d : ℕ}
    {μ : Measure (PhaseSpace d)} (h : HasFiniteFirstMoment μ) :
    Integrable (fun x : PhysSpace d ↦ ‖x‖) (spatialMarginal μ) := by
  rw [spatialMarginal, integrable_map_measure (by fun_prop) measurable_fst.aemeasurable]
  exact h.integrable_norm_fst

/-- The spatial marginal of a measure with `HasFiniteFirstMoment` has finite first moment in
`TauCeti.HasFiniteMoment 1`. -/
theorem HasFiniteFirstMoment.hasFiniteMoment_one_spatialMarginal {d : ℕ}
    {μ : Measure (PhaseSpace d)} (h : HasFiniteFirstMoment μ) :
    TauCeti.HasFiniteMoment 1 (spatialMarginal μ) := by
  refine TauCeti.hasFiniteMoment_def.2 ⟨0, ?_⟩
  rw [← memLp_dist_iff_memLp_edist, memLp_one_iff_integrable]
  simpa [dist_zero_right] using h.integrable_norm_spatialMarginal

/-- Convolution of a vector-valued kernel $K : \mathbb{R}^d \to \mathbb{R}^d$ against a spatial
measure $\rho$: $(K * \rho)(x) = \int_{\mathbb{R}^d} K(x - y)\,d\rho(y)$. -/
def convolveFunctionMeasure {d : ℕ} (K : PhysSpace d → PhysSpace d)
    (ρ : Measure (PhysSpace d)) (x : PhysSpace d) : PhysSpace d :=
  ∫ y, K (x - y) ∂ρ

/-- Unfolding lemma for `convolveFunctionMeasure`. -/
theorem convolveFunctionMeasure_def {d : ℕ} (K : PhysSpace d → PhysSpace d)
    (ρ : Measure (PhysSpace d)) (x : PhysSpace d) :
    convolveFunctionMeasure K ρ x = ∫ y, K (x - y) ∂ρ := by
  rfl

/-- The time-dependent Vlasov phase-space vector field
$(x, v) \mapsto (v, -(\nabla W * \rho_t)(x))$. -/
def vlasovField {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (ρ : ℝ → Measure (PhysSpace d)) (t : ℝ) (z : PhaseSpace d) : PhaseSpace d :=
  (z.2, -convolveFunctionMeasure gradW (ρ t) z.1)

/-- Unfolding lemma for `vlasovField`. -/
theorem vlasovField_def {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (ρ : ℝ → Measure (PhysSpace d)) (t : ℝ) (z : PhaseSpace d) :
    vlasovField gradW ρ t z = (z.2, -convolveFunctionMeasure gradW (ρ t) z.1) := by
  rfl

/-! ### Weak and Lagrangian Vlasov Solution Definitions -/

/-- Weak evolution equation for a time-indexed curve of phase-space measures $t \mapsto f_t$ tested
against $\varphi : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ with spatial and velocity
gradients `gradXφ`, `gradVφ` and remainder $R(t)$:
$$\frac{d}{dt} \int \varphi\,df_t =
  \int \bigl(\langle v, \nabla_x\varphi\rangle -
    \langle (\nabla W * \rho_t)(x), \nabla_v\varphi\rangle\bigr)\,df_t + R(t).$$ -/
def WeakEvolutionEq {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (φ : PhaseSpace d → ℝ)
    (gradXφ gradVφ : PhaseSpace d → PhysSpace d) (R : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt (fun s ↦ ∫ z, φ z ∂(f s))
    ((∫ z, (inner ℝ z.2 (gradXφ z) -
      inner ℝ (convolveFunctionMeasure gradW (spatialMarginal (f t)) z.1) (gradVφ z)) ∂(f t)) +
      R t) t

/-- Unfolding characterization for `WeakEvolutionEq`. -/
theorem weakEvolutionEq_def {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (φ : PhaseSpace d → ℝ)
    (gradXφ gradVφ : PhaseSpace d → PhysSpace d) (R : ℝ → ℝ) :
    WeakEvolutionEq gradW f φ gradXφ gradVφ R ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ ∫ z, φ z ∂(f s))
        ((∫ z, (inner ℝ z.2 (gradXφ z) -
          inner ℝ (convolveFunctionMeasure gradW (spatialMarginal (f t)) z.1) (gradVφ z)) ∂(f t)) +
          R t) t := by
  rfl

/-- Windowed weak evolution equation on $[0, T]$ with `HasDerivWithinAt` on `Set.Icc 0 T`. -/
def WeakEvolutionEqOn {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (φ : PhaseSpace d → ℝ)
    (gradXφ gradVφ : PhaseSpace d → PhysSpace d) (R : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt (fun s ↦ ∫ z, φ z ∂(f s))
    ((∫ z, (inner ℝ z.2 (gradXφ z) -
      inner ℝ (convolveFunctionMeasure gradW (spatialMarginal (f t)) z.1) (gradVφ z)) ∂(f t)) +
      R t) (Set.Icc 0 T) t

/-- Unfolding characterization for `WeakEvolutionEqOn`. -/
theorem weakEvolutionEqOn_def {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (φ : PhaseSpace d → ℝ)
    (gradXφ gradVφ : PhaseSpace d → PhysSpace d) (R : ℝ → ℝ) :
    WeakEvolutionEqOn gradW f T φ gradXφ gradVφ R ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt (fun s ↦ ∫ z, φ z ∂(f s))
        ((∫ z, (inner ℝ z.2 (gradXφ z) -
          inner ℝ (convolveFunctionMeasure gradW (spatialMarginal (f t)) z.1) (gradVφ z)) ∂(f t)) +
          R t) (Set.Icc 0 T) t := by
  rfl

/-- Global `WeakEvolutionEq` restricts to `WeakEvolutionEqOn` on any window $[0, T]$. -/
theorem WeakEvolutionEq.weakEvolutionEqOn {d : ℕ} {gradW : PhysSpace d → PhysSpace d}
    {f : ℝ → Measure (PhaseSpace d)} {φ : PhaseSpace d → ℝ}
    {gradXφ gradVφ : PhaseSpace d → PhysSpace d} {R : ℝ → ℝ}
    (h : WeakEvolutionEq gradW f φ gradXφ gradVφ R) (T : ℝ) :
    WeakEvolutionEqOn gradW f T φ gradXφ gradVφ R :=
  fun t _ ↦ (h t).hasDerivWithinAt

/-- Weak (Eulerian) solution of the Vlasov equation over $\mathbb{R}$: for every compactly
supported smooth test function $\varphi \in C^\infty_c(\mathbb{R}^d \times \mathbb{R}^d)$,
`WeakEvolutionEq` holds with zero remainder. -/
def IsVlasovSolution {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) : Prop :=
  ∀ φ : PhaseSpace d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∀ gradXφ gradVφ : PhaseSpace d → PhysSpace d,
      (∀ z, gradXφ z = gradient (fun x => φ (x, z.2)) z.1) →
      (∀ z, gradVφ z = gradient (fun v => φ (z.1, v)) z.2) →
      WeakEvolutionEq gradW f φ gradXφ gradVφ (fun _ => 0)

/-- Unfolding characterization for `IsVlasovSolution`. -/
theorem isVlasovSolution_def {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) :
    IsVlasovSolution gradW f ↔
      ∀ φ : PhaseSpace d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        ∀ gradXφ gradVφ : PhaseSpace d → PhysSpace d,
          (∀ z, gradXφ z = gradient (fun x => φ (x, z.2)) z.1) →
          (∀ z, gradVφ z = gradient (fun v => φ (z.1, v)) z.2) →
          WeakEvolutionEq gradW f φ gradXφ gradVφ (fun _ => 0) := by
  rfl

/-- Windowed weak (Eulerian) solution of the Vlasov equation on $[0, T]$. -/
def IsVlasovSolutionOn {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) : Prop :=
  ∀ φ : PhaseSpace d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∀ gradXφ gradVφ : PhaseSpace d → PhysSpace d,
      (∀ z, gradXφ z = gradient (fun x => φ (x, z.2)) z.1) →
      (∀ z, gradVφ z = gradient (fun v => φ (z.1, v)) z.2) →
      WeakEvolutionEqOn gradW f T φ gradXφ gradVφ (fun _ => 0)

/-- Unfolding characterization for `IsVlasovSolutionOn`. -/
theorem isVlasovSolutionOn_def {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) :
    IsVlasovSolutionOn gradW f T ↔
      ∀ φ : PhaseSpace d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        ∀ gradXφ gradVφ : PhaseSpace d → PhysSpace d,
          (∀ z, gradXφ z = gradient (fun x => φ (x, z.2)) z.1) →
          (∀ z, gradVφ z = gradient (fun v => φ (z.1, v)) z.2) →
          WeakEvolutionEqOn gradW f T φ gradXφ gradVφ (fun _ => 0) := by
  rfl

/-- A global weak Vlasov solution restricts to a windowed weak Vlasov solution on any $[0, T]$. -/
theorem IsVlasovSolution.isVlasovSolutionOn {d : ℕ} {gradW : PhysSpace d → PhysSpace d}
    {f : ℝ → Measure (PhaseSpace d)} (h : IsVlasovSolution gradW f) (T : ℝ) :
    IsVlasovSolutionOn gradW f T :=
  fun φ hφ hsupp gradXφ gradVφ hX hV ↦
    (h φ hφ hsupp gradXφ gradVφ hX hV).weakEvolutionEqOn T

/-- Global characteristic flow $(X, V) : \mathbb{R} \times (\mathbb{R}^d \times \mathbb{R}^d) \to
\mathbb{R}^d \times \mathbb{R}^d$ driven by the spatial marginal curve $t \mapsto \rho_t$:
$$\dot{X}(t, z) = V(t, z), \qquad \dot{V}(t, z) = -(\nabla W * \rho_t)(X(t, z)), \qquad
  (X, V)(0, z) = z.$$ -/
def IsCharacteristicFlow {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (ρ : ℝ → Measure (PhysSpace d))
    (charX charV : ℝ → PhaseSpace d → PhysSpace d) : Prop :=
  (∀ z, charX 0 z = z.1 ∧ charV 0 z = z.2) ∧
  (∀ t z, HasDerivAt (fun s ↦ charX s z) (charV t z) t) ∧
  (∀ t z, HasDerivAt (fun s ↦ charV s z)
    (-convolveFunctionMeasure gradW (ρ t) (charX t z)) t)

/-- Unfolding characterization for `IsCharacteristicFlow`. -/
theorem isCharacteristicFlow_def {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (ρ : ℝ → Measure (PhysSpace d)) (charX charV : ℝ → PhaseSpace d → PhysSpace d) :
    IsCharacteristicFlow gradW ρ charX charV ↔
      (∀ z, charX 0 z = z.1 ∧ charV 0 z = z.2) ∧
      (∀ t z, HasDerivAt (fun s ↦ charX s z) (charV t z) t) ∧
      (∀ t z, HasDerivAt (fun s ↦ charV s z)
        (-convolveFunctionMeasure gradW (ρ t) (charX t z)) t) := by
  rfl

/-- Windowed characteristic flow on $[0, T]$ driven by $t \mapsto \rho_t$. -/
def IsCharacteristicFlowOn {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (ρ : ℝ → Measure (PhysSpace d))
    (charX charV : ℝ → PhaseSpace d → PhysSpace d) (T : ℝ) : Prop :=
  (∀ z, charX 0 z = z.1 ∧ charV 0 z = z.2) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z,
    HasDerivWithinAt (fun s ↦ charX s z) (charV t z) (Set.Icc 0 T) t) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z,
    HasDerivWithinAt (fun s ↦ charV s z)
      (-convolveFunctionMeasure gradW (ρ t) (charX t z)) (Set.Icc 0 T) t)

/-- Unfolding characterization for `IsCharacteristicFlowOn`. -/
theorem isCharacteristicFlowOn_def {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (ρ : ℝ → Measure (PhysSpace d)) (charX charV : ℝ → PhaseSpace d → PhysSpace d) (T : ℝ) :
    IsCharacteristicFlowOn gradW ρ charX charV T ↔
      (∀ z, charX 0 z = z.1 ∧ charV 0 z = z.2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z,
        HasDerivWithinAt (fun s ↦ charX s z) (charV t z) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z,
        HasDerivWithinAt (fun s ↦ charV s z)
          (-convolveFunctionMeasure gradW (ρ t) (charX t z)) (Set.Icc 0 T) t) := by
  rfl

/-- A global characteristic flow restricts to a windowed characteristic flow on any $[0, T]$. -/
theorem IsCharacteristicFlow.isCharacteristicFlowOn {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {ρ : ℝ → Measure (PhysSpace d)}
    {charX charV : ℝ → PhaseSpace d → PhysSpace d}
    (h : IsCharacteristicFlow gradW ρ charX charV) (T : ℝ) :
    IsCharacteristicFlowOn gradW ρ charX charV T :=
  ⟨h.1, fun t _ z ↦ (h.2.1 t z).hasDerivWithinAt, fun t _ z ↦ (h.2.2 t z).hasDerivWithinAt⟩

/-- Initial condition `(charX 0 z, charV 0 z) = z` of any characteristic flow on $[0, T]$. -/
theorem IsCharacteristicFlowOn.init_eq {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {ρ : ℝ → Measure (PhysSpace d)}
    {charX charV : ℝ → PhaseSpace d → PhysSpace d} {T : ℝ}
    (hflow : IsCharacteristicFlowOn gradW ρ charX charV T) (z : PhaseSpace d) :
    (charX 0 z, charV 0 z) = z :=
  Prod.ext (hflow.1 z).1 (hflow.1 z).2

/-- Combined phase-space derivative of any characteristic flow on $[0, T]$. -/
theorem IsCharacteristicFlowOn.hasDerivWithinAt {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {ρ : ℝ → Measure (PhysSpace d)}
    {charX charV : ℝ → PhaseSpace d → PhysSpace d} {T : ℝ}
    (hflow : IsCharacteristicFlowOn gradW ρ charX charV T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (z : PhaseSpace d) :
    HasDerivWithinAt (fun s ↦ (charX s z, charV s z))
      (vlasovField gradW ρ t (charX t z, charV t z)) (Set.Icc 0 T) t :=
  (hflow.2.1 t ht z).prodMk (hflow.2.2 t ht z)

/-- Lagrangian solution of the Vlasov equation over $\mathbb{R}$: a weak Vlasov solution $f$ for
which there exists a characteristic flow `(charX, charV)` driven by the self-consistent spatial
marginal $t \mapsto \rho_t = (\pi_x)_\# f_t$ transporting the initial datum $f_0$. -/
def IsLagrangianVlasovSolution {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) : Prop :=
  IsVlasovSolution gradW f ∧
  ∃ charX charV : ℝ → PhaseSpace d → PhysSpace d,
    IsCharacteristicFlow gradW (fun t => spatialMarginal (f t)) charX charV ∧
    (∀ t, f t = Measure.map (fun z => (charX t z, charV t z)) (f 0)) ∧
    (∀ s, AEMeasurable (fun z => (charX s z, charV s z)) (f 0))

/-- Unfolding characterization for `IsLagrangianVlasovSolution`. -/
theorem isLagrangianVlasovSolution_def {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) :
    IsLagrangianVlasovSolution gradW f ↔
      IsVlasovSolution gradW f ∧
      ∃ charX charV : ℝ → PhaseSpace d → PhysSpace d,
        IsCharacteristicFlow gradW (fun t => spatialMarginal (f t)) charX charV ∧
        (∀ t, f t = Measure.map (fun z => (charX t z, charV t z)) (f 0)) ∧
        (∀ s, AEMeasurable (fun z => (charX s z, charV s z)) (f 0)) := by
  rfl

/-- Windowed Lagrangian solution of the Vlasov equation on $[0, T]$. -/
def IsLagrangianVlasovSolutionOn {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) : Prop :=
  IsVlasovSolutionOn gradW f T ∧
  ∃ charX charV : ℝ → PhaseSpace d → PhysSpace d,
    IsCharacteristicFlowOn gradW (fun t => spatialMarginal (f t)) charX charV T ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, f t = Measure.map (fun z => (charX t z, charV t z)) (f 0)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) T, AEMeasurable (fun z => (charX s z, charV s z)) (f 0))

/-- Unfolding characterization for `IsLagrangianVlasovSolutionOn`. -/
theorem isLagrangianVlasovSolutionOn_def {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) :
    IsLagrangianVlasovSolutionOn gradW f T ↔
      IsVlasovSolutionOn gradW f T ∧
      ∃ charX charV : ℝ → PhaseSpace d → PhysSpace d,
        IsCharacteristicFlowOn gradW (fun t => spatialMarginal (f t)) charX charV T ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, f t = Measure.map (fun z => (charX t z, charV t z)) (f 0)) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) T, AEMeasurable (fun z => (charX s z, charV s z)) (f 0)) := by
  rfl

/-- A global Lagrangian Vlasov solution restricts to a windowed Lagrangian Vlasov solution on any
$[0, T]$. -/
theorem IsLagrangianVlasovSolution.isLagrangianVlasovSolutionOn {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {f : ℝ → Measure (PhaseSpace d)}
    (h : IsLagrangianVlasovSolution gradW f) (T : ℝ) :
    IsLagrangianVlasovSolutionOn gradW f T := by
  rcases h with ⟨hweak, charX, charV, hflow, hmap, hmeas⟩
  exact ⟨hweak.isVlasovSolutionOn T, charX, charV, hflow.isCharacteristicFlowOn T,
    fun t _ ↦ hmap t, fun s _ ↦ hmeas s⟩

/-! ### Newton $N$-Particle System and Empirical Measure Definitions -/

/-- Solution of the mean-field $N$-particle Newton equations:
$$\dot{X}_i(t) = V_i(t), \qquad
  \dot{V}_i(t) = -\frac{1}{N} \sum_{j \neq i} \nabla W(X_i(t) - X_j(t)).$$ -/
def IsNewtonSolution {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (X V : ℝ → Fin N → PhysSpace d) : Prop :=
  (∀ t (i : Fin N), HasDerivAt (fun s ↦ X s i) (V t i) t) ∧
  (∀ t (i : Fin N), HasDerivAt (fun s ↦ V s i)
    (-(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, gradW (X t i - X t j)) t)

/-- Unfolding characterization for `IsNewtonSolution`. -/
theorem isNewtonSolution_def {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (X V : ℝ → Fin N → PhysSpace d) :
    IsNewtonSolution N gradW X V ↔
      (∀ t (i : Fin N), HasDerivAt (fun s ↦ X s i) (V t i) t) ∧
      (∀ t (i : Fin N), HasDerivAt (fun s ↦ V s i)
        (-(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, gradW (X t i - X t j)) t) := by
  rfl

/-- The mean-field $N$-particle Hamiltonian
$$H_N(x, v) = \frac{1}{2N} \sum_{i=1}^N \|v_i\|^2 +
  \frac{1}{2N^2} \sum_{i=1}^N \sum_{j \neq i} W(x_i - x_j).$$ -/
def newtonHamiltonian {d : ℕ} (N : ℕ) (W : PhysSpace d → ℝ)
    (x v : Fin N → PhysSpace d) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, ‖v i‖ ^ 2 +
  (2 * (N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, W (x i - x j)

/-- Unfolding lemma for `newtonHamiltonian`. -/
theorem newtonHamiltonian_def {d : ℕ} (N : ℕ) (W : PhysSpace d → ℝ)
    (x v : Fin N → PhysSpace d) :
    newtonHamiltonian N W x v =
      (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, ‖v i‖ ^ 2 +
      (2 * (N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, W (x i - x j) := by
  rfl

/-- The empirical measure $\mu^N = \frac{1}{N} \sum_{i=1}^N \delta_{(x_i, v_i)}$ of $N$ particles
in phase space $\mathbb{R}^d \times \mathbb{R}^d$. -/
def empiricalMeasure {d : ℕ} (N : ℕ) (x v : Fin N → PhysSpace d) :
    Measure (PhaseSpace d) :=
  (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (x i, v i)

/-- Unfolding lemma for `empiricalMeasure`. -/
theorem empiricalMeasure_def {d : ℕ} (N : ℕ) (x v : Fin N → PhysSpace d) :
    empiricalMeasure N x v = (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (x i, v i) := by
  rfl

/-- The time-indexed empirical measure curve $t \mapsto \mu^N_t$ associated with $N$-particle
trajectories $(X(t), V(t))$. -/
def empiricalMeasureCurve {d : ℕ} (N : ℕ) (X V : ℝ → Fin N → PhysSpace d)
    (t : ℝ) : Measure (PhaseSpace d) :=
  empiricalMeasure N (X t) (V t)

/-- Unfolding lemma for `empiricalMeasureCurve`. -/
@[simp]
theorem empiricalMeasureCurve_apply {d : ℕ} (N : ℕ) (X V : ℝ → Fin N → PhysSpace d) (t : ℝ) :
    empiricalMeasureCurve N X V t = empiricalMeasure N (X t) (V t) := by
  rfl

/-- The explicit diagonal remainder arising when adding and subtracting the $i = j$ self-interaction
term in the weak time-derivative of the empirical measure:
$$R^N(t) = \frac{1}{N} \sum_{i=1}^N \frac{1}{N} \langle \nabla W(0),
  \nabla_v \varphi(X_i(t), V_i(t))\rangle.$$ -/
def empiricalDiagonalRemainder {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (X V : ℝ → Fin N → PhysSpace d) (gradVφ : PhaseSpace d → PhysSpace d) (t : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (N : ℝ)⁻¹ * inner ℝ (gradW 0) (gradVφ (X t i, V t i))

/-- Unfolding lemma for `empiricalDiagonalRemainder`. -/
theorem empiricalDiagonalRemainder_def {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (X V : ℝ → Fin N → PhysSpace d) (gradVφ : PhaseSpace d → PhysSpace d) (t : ℝ) :
    empiricalDiagonalRemainder N gradW X V gradVφ t =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (N : ℝ)⁻¹ * inner ℝ (gradW 0) (gradVφ (X t i, V t i)) := by
  rfl

end Papers.arxiv_2607_08986

end

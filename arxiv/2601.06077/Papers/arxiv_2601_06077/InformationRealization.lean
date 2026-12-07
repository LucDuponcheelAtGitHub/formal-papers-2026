module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, "One if by Land, Two if by Sea,
   Three if by Four Seas, and More to Come -- Values of Perception, Prediction, Communication,
   and Common Sense in Decision Making", arXiv:2601.06077 (v2),
   https://arxiv.org/abs/2601.06077. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2601_06077.Defs

/-!
# Negative Value of Perception Example and Information-Theoretic Realizations

This module formalizes Section 2.3 (the concrete $2 \times 2 \times 2$ lane-change decision
example where the value of perception without prediction is strictly negative, Figure 1) and
Section 3 (information-theoretic realizations and interpretations under logarithmic loss,
Figure 2) of Aolin Xu, *"One if by Land, Two if by Sea, Three if by Four Seas, and More to Come —
Values of Perception, Prediction, Communication, and Common Sense in Decision Making"*
(`arXiv:2601.06077v2`).

## Main definitions

- `drivingLoss`, `drivingJointDist`, `drivingOptAction`, `drivingPercepPolicy`,
  `drivingPredPolicy`: the $2 \times 2 \times 2$ autonomous lane-change decision problem
  modeling an ego vehicle observing an adjacent truck and an occluded vehicle.
- `measureJointDist`, `logLoss`: probability mass function induced by a joint probability
  measure on $X \times Y$ and negative log-likelihood loss $\ell(x, y, u) = -\log u(x, y)$.
- `itIndepAction` ($\bar u = P_X P_Y$), `itJointAction` ($u^* = P_{X,Y}$),
  `itPercepPolicy` ($\bar\psi(x) = \delta_x P_Y$),
  `itPredPolicy` ($\psi^*(x) = \delta_x P_{Y|X=x}$),
  `itCommPolicy` ($\psi^{**}(x, y) = \delta_x \delta_y$): optimal distributional actions and
  policies under logarithmic loss.

## Main results

- `valueOfPerceptionPolicy_driving` and `valueOfPerceptionPolicy_driving_neg`: in the driving
  example, the value of perception without prediction is $-0.02 < 0$, while the value of
  prediction is $+0.02 > 0$ and the combined value of perception and prediction is $0 \ge 0$.
- `jointExpectedLoss_logLoss_itIndepAction`, `jointExpectedLoss_logLoss_itJointAction`,
  `policyExpectedLoss_logLoss_itPercepPolicy`, `policyExpectedLoss_logLoss_itPredPolicy`,
  `commPolicyExpectedLoss_logLoss_itCommPolicy`: the five expected risks under logarithmic loss
  equal $H(X) + H(Y)$, $H(X, Y)$, $H(Y)$, $H(Y \mid X)$, and $0$ respectively.
- Gibbs-inequality optimality of `itJointAction`, `itIndepAction`, `itPercepPolicy`,
  `itPredPolicy`, and `itCommPolicy` over candidate distributions satisfying `IsProbDist`.
- `valueOfCommonSenseAction_logLoss`, `valueOfPerceptionPolicy_logLoss`,
  `valueOfPredictionPolicy_logLoss`, `valueOfPerceptionAndPredictionPolicy_logLoss`,
  `valueOfCommunicationPolicy_logLoss`,
  `valueOfCommonSenseAction_logLoss_eq_valueOfPredictionPolicy_logLoss`, and
  `exists_logLoss_all_values_pos`: information-theoretic realizations of the five operational
  values as $I(X; Y)$, $H(X \mid Y)$, $I(X; Y)$, $H(X)$, and $H(Y \mid X)$, together with a
  strictly positive finite witness.

## Source correspondence

- `arxiv.tex` (`arXiv:2601.06077v2`):
  - Section 2.3 (`\label{fig:voperception_ex}`, Fig. 1): `drivingLoss`, `drivingJointDist`,
    `drivingOptAction`, `drivingPercepPolicy`, `drivingPredPolicy`,
    `valueOfPerceptionPolicy_driving_neg`, `exists_valueOfPerceptionPolicy_neg`,
    `valueOfPredictionPolicy_driving_pos`, `valueOfPerceptionAndPredictionPolicy_driving`.
  - Section 3 (`\label{fig:vop_diag}`, Fig. 2, Eqs. `(14)`–`(15)`): `measureJointDist`,
    `logLoss`, `itIndepAction`, `itJointAction`, `itPercepPolicy`, `itPredPolicy`, `itCommPolicy`,
    `jointExpectedLoss_logLoss_itJointAction_le`, `indepExpectedLoss_logLoss_itIndepAction_le`,
    `indepPolicyExpectedLoss_logLoss_itPercepPolicy_le`,
    `policyExpectedLoss_logLoss_itPredPolicy_le`, `commPolicyExpectedLoss_logLoss_itCommPolicy_le`,
    Eq. `(14)` risk identities, Eq. `(15)` (`condEntropyReal_add_toReal_mutualInfo`),
    `shannonEntropyReal_fst_add_snd_eq_sum_it_values`, and `exists_logLoss_all_values_pos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2601_06077

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory Set

/-! ### Part 1: Concrete 2×2×2 driving example with negative value of perception -/

/-- Loss function $\ell : \{0, 1\}^3 \to \mathbb{R}$ for the lane-change driving decision problem,
where $u = 0$ (lane keep) has loss $0$, and $u = 1$ (left lane change) has loss $-1$ when
$(x, y) = (0, 0)$ and loss $1$ otherwise. -/
def drivingLoss (x y u : Fin 2) : ℝ :=
  if u = 0 then 0 else if x = 0 ∧ y = 0 then -1 else 1

lemma drivingLoss_def (x y u : Fin 2) :
    drivingLoss x y u = if u = 0 then 0 else if x = 0 ∧ y = 0 then -1 else 1 := rfl

@[simp]
lemma drivingLoss_zero (x y : Fin 2) : drivingLoss x y 0 = 0 := rfl

@[simp]
lemma drivingLoss_zero_zero_one : drivingLoss 0 0 1 = -1 := rfl

@[simp]
lemma drivingLoss_zero_one_one : drivingLoss 0 1 1 = 1 := rfl

@[simp]
lemma drivingLoss_one_zero_one : drivingLoss 1 0 1 = 1 := rfl

@[simp]
lemma drivingLoss_one_one_one : drivingLoss 1 1 1 = 1 := rfl

/-- Joint probability distribution $P_{X,Y}$ on $\{0, 1\} \times \{0, 1\}$ with masses
$P_{X,Y}(0, 0) = 0.04$, $P_{X,Y}(0, 1) = 0.06$, $P_{X,Y}(1, 0) = 0.81$, and
$P_{X,Y}(1, 1) = 0.09$. -/
def drivingJointDist (z : Fin 2 × Fin 2) : ℝ :=
  if z.1 = 0 then
    if z.2 = 0 then 4 / 100 else 6 / 100
  else
    if z.2 = 0 then 81 / 100 else 9 / 100

lemma drivingJointDist_def (z : Fin 2 × Fin 2) :
    drivingJointDist z =
      if z.1 = 0 then
        if z.2 = 0 then 4 / 100 else 6 / 100
      else
        if z.2 = 0 then 81 / 100 else 9 / 100 := rfl

@[simp]
lemma drivingJointDist_zero_zero : drivingJointDist (0, 0) = 4 / 100 := rfl

@[simp]
lemma drivingJointDist_zero_one : drivingJointDist (0, 1) = 6 / 100 := rfl

@[simp]
lemma drivingJointDist_one_zero : drivingJointDist (1, 0) = 81 / 100 := rfl

@[simp]
lemma drivingJointDist_one_one : drivingJointDist (1, 1) = 9 / 100 := rfl

/-- The driving joint distribution $P_{X,Y}$ is a probability distribution on
$\{0, 1\} \times \{0, 1\}$. -/
theorem isProbDist_drivingJointDist :
    IsProbDist drivingJointDist := by
  refine isProbDist_iff.mpr ⟨fun ⟨x, y⟩ ↦ ?_, ?_⟩
  · fin_cases x <;> fin_cases y <;> norm_num [drivingJointDist]
  · rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num

@[simp]
lemma marginalX_drivingJointDist_zero : marginalX drivingJointDist 0 = 1 / 10 := by
  rw [marginalX_apply, Fin.sum_univ_two]
  norm_num

@[simp]
lemma marginalX_drivingJointDist_one : marginalX drivingJointDist 1 = 9 / 10 := by
  rw [marginalX_apply, Fin.sum_univ_two]
  norm_num

@[simp]
lemma marginalY_drivingJointDist_zero : marginalY drivingJointDist 0 = 85 / 100 := by
  rw [marginalY_apply, Fin.sum_univ_two]
  norm_num

@[simp]
lemma marginalY_drivingJointDist_one : marginalY drivingJointDist 1 = 15 / 100 := by
  rw [marginalY_apply, Fin.sum_univ_two]
  norm_num

@[simp]
lemma condKernel_drivingJointDist_zero_zero :
    condKernel drivingJointDist 0 0 = 4 / 10 := by
  rw [condKernel_def, marginalX_drivingJointDist_zero]
  norm_num

@[simp]
lemma condKernel_drivingJointDist_zero_one :
    condKernel drivingJointDist 0 1 = 6 / 10 := by
  rw [condKernel_def, marginalX_drivingJointDist_zero]
  norm_num

@[simp]
lemma condKernel_drivingJointDist_one_zero :
    condKernel drivingJointDist 1 0 = 9 / 10 := by
  rw [condKernel_def, marginalX_drivingJointDist_one]
  norm_num

@[simp]
lemma condKernel_drivingJointDist_one_one :
    condKernel drivingJointDist 1 1 = 1 / 10 := by
  rw [condKernel_def, marginalX_drivingJointDist_one]
  norm_num

/-- Optimal constant action $u^* = 0$ (lane keep) for the driving example. -/
def drivingOptAction : Fin 2 := 0

lemma drivingOptAction_def : drivingOptAction = 0 := rfl

@[simp]
lemma jointExpectedLoss_driving_zero :
    jointExpectedLoss drivingLoss drivingJointDist 0 = 0 := by
  rw [jointExpectedLoss_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  norm_num

@[simp]
lemma jointExpectedLoss_driving_one :
    jointExpectedLoss drivingLoss drivingJointDist 1 = 92 / 100 := by
  rw [jointExpectedLoss_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  norm_num

/-- The action $u^* = 0$ minimizes expected loss under $P_{X,Y}$ in the driving example. -/
theorem isOptimalJointAction_drivingOptAction :
    IsOptimalJointAction drivingLoss drivingJointDist drivingOptAction := by
  intro u
  rw [drivingOptAction_def]
  fin_cases u <;> norm_num

/-- The action $u^* = 0$ is the unique optimal constant action under $P_{X,Y}$ in the driving
example. -/
theorem isOptimalJointAction_driving_iff (u : Fin 2) :
    IsOptimalJointAction drivingLoss drivingJointDist u ↔ u = drivingOptAction := by
  refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ isOptimalJointAction_drivingOptAction⟩
  have h0 := hu 0
  fin_cases u
  · rfl
  · norm_num at h0

@[simp]
lemma indepExpectedLoss_driving_zero :
    indepExpectedLoss drivingLoss drivingJointDist 0 = 0 := by
  rw [indepExpectedLoss_def, jointExpectedLoss_def, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

@[simp]
lemma indepExpectedLoss_driving_one :
    indepExpectedLoss drivingLoss drivingJointDist 1 = 83 / 100 := by
  rw [indepExpectedLoss_def, jointExpectedLoss_def, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

/-- The action $\bar u = 0$ also minimizes expected loss under the independent product
distribution $P_X P_Y$ in the driving example. -/
theorem isOptimalIndepAction_drivingOptAction :
    IsOptimalIndepAction drivingLoss drivingJointDist drivingOptAction := by
  intro u
  rw [drivingOptAction_def]
  fin_cases u <;> norm_num

/-- Perception-only policy $\bar\psi : \{0, 1\} \to \{0, 1\}$ with $\bar\psi(0) = 1$ and
$\bar\psi(1) = 0$. -/
def drivingPercepPolicy : Fin 2 → Fin 2 := ![1, 0]

@[simp]
lemma drivingPercepPolicy_zero : drivingPercepPolicy 0 = 1 := rfl

@[simp]
lemma drivingPercepPolicy_one : drivingPercepPolicy 1 = 0 := rfl

@[simp]
lemma marginalYExpectedLoss_driving_zero_zero :
    marginalYExpectedLoss drivingLoss (marginalY drivingJointDist) 0 0 = 0 := by
  rw [marginalYExpectedLoss_def, Fin.sum_univ_two]
  norm_num

@[simp]
lemma marginalYExpectedLoss_driving_zero_one :
    marginalYExpectedLoss drivingLoss (marginalY drivingJointDist) 0 1 = -7 / 10 := by
  rw [marginalYExpectedLoss_def, Fin.sum_univ_two]
  norm_num

@[simp]
lemma marginalYExpectedLoss_driving_one_zero :
    marginalYExpectedLoss drivingLoss (marginalY drivingJointDist) 1 0 = 0 := by
  rw [marginalYExpectedLoss_def, Fin.sum_univ_two]
  norm_num

@[simp]
lemma marginalYExpectedLoss_driving_one_one :
    marginalYExpectedLoss drivingLoss (marginalY drivingJointDist) 1 1 = 1 := by
  rw [marginalYExpectedLoss_def, Fin.sum_univ_two]
  norm_num

/-- The policy $\bar\psi(0) = 1, \bar\psi(1) = 0$ minimizes $\mathbb{E}_{P_Y}[\ell(x, Y, u)]$
pointwise for each $x \in \{0, 1\}$. -/
theorem isPointwiseIndepPolicy_drivingPercepPolicy :
    IsPointwiseIndepPolicy drivingLoss (marginalY drivingJointDist) drivingPercepPolicy := by
  intro x u
  fin_cases x <;> fin_cases u <;> norm_num

/-- The policy $\bar\psi(0) = 1, \bar\psi(1) = 0$ is an optimal perception-only policy under
$P_X P_Y$. -/
theorem isOptimalIndepPolicy_drivingPercepPolicy :
    IsOptimalIndepPolicy drivingLoss drivingJointDist drivingPercepPolicy :=
  isPointwiseIndepPolicy_drivingPercepPolicy.isOptimalIndepPolicy
    (marginalX_nonneg isProbDist_drivingJointDist.nonneg)

@[simp]
lemma policyExpectedLoss_drivingPercepPolicy :
    policyExpectedLoss drivingLoss drivingJointDist drivingPercepPolicy = 2 / 100 := by
  rw [policyExpectedLoss_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  norm_num

/-- In the driving example, the value of perception without prediction is $-2/100 = -0.02$. -/
@[simp]
theorem valueOfPerceptionPolicy_driving :
    valueOfPerceptionPolicy drivingLoss drivingJointDist drivingOptAction
      drivingPercepPolicy = -2 / 100 := by
  rw [valueOfPerceptionPolicy_def, drivingOptAction_def, jointExpectedLoss_driving_zero,
    policyExpectedLoss_drivingPercepPolicy]
  norm_num

/-- In the driving example, the value of perception without prediction is strictly negative. -/
theorem valueOfPerceptionPolicy_driving_neg :
    valueOfPerceptionPolicy drivingLoss drivingJointDist drivingOptAction
      drivingPercepPolicy < 0 := by
  rw [valueOfPerceptionPolicy_driving]
  norm_num

/-- There exist a finite-state decision problem, a joint probability distribution
$P_{X,Y} \in \Delta(\mathsf{X} \times \mathsf{Y})$, an optimal constant action $u^*$, and a
pointwise-optimal perception-only policy $\bar\psi$ for which the value of perception is
strictly negative. -/
theorem exists_valueOfPerceptionPolicy_neg :
    ∃ (ℓ : Fin 2 → Fin 2 → Fin 2 → ℝ) (P : Fin 2 × Fin 2 → ℝ)
      (u_star : Fin 2) (psi_bar : Fin 2 → Fin 2),
      IsProbDist P ∧
      IsOptimalJointAction ℓ P u_star ∧
      IsPointwiseIndepPolicy ℓ (marginalY P) psi_bar ∧
      IsOptimalIndepPolicy ℓ P psi_bar ∧
      valueOfPerceptionPolicy ℓ P u_star psi_bar < 0 :=
  ⟨drivingLoss, drivingJointDist, drivingOptAction, drivingPercepPolicy,
    isProbDist_drivingJointDist, isOptimalJointAction_drivingOptAction,
    isPointwiseIndepPolicy_drivingPercepPolicy, isOptimalIndepPolicy_drivingPercepPolicy,
    valueOfPerceptionPolicy_driving_neg⟩

/-- Optimal prediction policy $\psi^* : \{0, 1\} \to \{0, 1\}$ with $\psi^*(0) = 0$ and
$\psi^*(1) = 0$. -/
def drivingPredPolicy : Fin 2 → Fin 2 := ![0, 0]

@[simp]
lemma drivingPredPolicy_zero : drivingPredPolicy 0 = 0 := rfl

@[simp]
lemma drivingPredPolicy_one : drivingPredPolicy 1 = 0 := rfl

@[simp]
lemma condExpectedLoss_driving_zero_zero :
    condExpectedLoss drivingLoss (condKernel drivingJointDist) 0 0 = 0 := by
  rw [condExpectedLoss_def, Fin.sum_univ_two]
  norm_num

@[simp]
lemma condExpectedLoss_driving_zero_one :
    condExpectedLoss drivingLoss (condKernel drivingJointDist) 0 1 = 2 / 10 := by
  rw [condExpectedLoss_def, Fin.sum_univ_two]
  norm_num

@[simp]
lemma condExpectedLoss_driving_one_zero :
    condExpectedLoss drivingLoss (condKernel drivingJointDist) 1 0 = 0 := by
  rw [condExpectedLoss_def, Fin.sum_univ_two]
  norm_num

@[simp]
lemma condExpectedLoss_driving_one_one :
    condExpectedLoss drivingLoss (condKernel drivingJointDist) 1 1 = 1 := by
  rw [condExpectedLoss_def, Fin.sum_univ_two]
  norm_num

/-- The policy $\psi^*(0) = 0, \psi^*(1) = 0$ minimizes conditional expected loss
$\mathbb{E}[\ell(x, Y, u) \mid X = x]$ pointwise for each $x \in \{0, 1\}$. -/
theorem isPointwiseCondPolicy_drivingPredPolicy :
    IsPointwiseCondPolicy drivingLoss (condKernel drivingJointDist) drivingPredPolicy := by
  intro x u
  fin_cases x <;> fin_cases u <;> norm_num

/-- The policy $\psi^*(0) = 0, \psi^*(1) = 0$ is an optimal prediction policy under $P_{X,Y}$. -/
theorem isOptimalPredPolicy_drivingPredPolicy :
    IsOptimalPredPolicy drivingLoss drivingJointDist drivingPredPolicy := by
  have h := isPointwiseCondPolicy_drivingPredPolicy.isOptimalPredPolicy
    (marginalX_nonneg isProbDist_drivingJointDist.nonneg)
  rwa [semidirectDist_marginalX_condKernel isProbDist_drivingJointDist.nonneg] at h

@[simp]
lemma policyExpectedLoss_drivingPredPolicy :
    policyExpectedLoss drivingLoss drivingJointDist drivingPredPolicy = 0 := by
  rw [policyExpectedLoss_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  norm_num

/-- In the driving example, the value of prediction is $2/100 = 0.02$. -/
@[simp]
theorem valueOfPredictionPolicy_driving :
    valueOfPredictionPolicy drivingLoss drivingJointDist drivingPercepPolicy
      drivingPredPolicy = 2 / 100 := by
  rw [valueOfPredictionPolicy_def, policyExpectedLoss_drivingPercepPolicy,
    policyExpectedLoss_drivingPredPolicy]
  norm_num

/-- In the driving example, the value of prediction is strictly positive. -/
theorem valueOfPredictionPolicy_driving_pos :
    0 < valueOfPredictionPolicy drivingLoss drivingJointDist drivingPercepPolicy
      drivingPredPolicy := by
  rw [valueOfPredictionPolicy_driving]
  norm_num

/-- In the driving example, the value of perception together with prediction is $0$. -/
@[simp]
theorem valueOfPerceptionAndPredictionPolicy_driving :
    valueOfPerceptionAndPredictionPolicy drivingLoss drivingJointDist drivingOptAction
      drivingPredPolicy = 0 := by
  rw [valueOfPerceptionAndPredictionPolicy_def, drivingOptAction_def,
    jointExpectedLoss_driving_zero, policyExpectedLoss_drivingPredPolicy, sub_self]

/-! ### Part 2: Information-theoretic realizations and interpretations under logarithmic loss -/

variable {X Y : Type*}

/-- Joint probability mass function $P_{X,Y}(x, y) = \rho(\{(x, y)\})$ on $X \times Y$ induced
by a measure $\rho$ on $X \times Y$. -/
def measureJointDist [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (z : X × Y) : ℝ :=
  ρ.real {z}

lemma measureJointDist_def [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) :
    measureJointDist ρ = fun z ↦ ρ.real {z} := rfl

@[simp]
lemma measureJointDist_apply [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (z : X × Y) :
    measureJointDist ρ z = ρ.real {z} := rfl

lemma measureJointDist_nonneg [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (z : X × Y) :
    0 ≤ measureJointDist ρ z :=
  measureReal_nonneg

/-- For any probability measure $\rho$ on a finite product space $X \times Y$, the induced
joint distribution `measureJointDist ρ` satisfies `IsProbDist`. -/
theorem isProbDist_measureJointDist [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    IsProbDist (measureJointDist ρ) :=
  InformationTheory.isProbDist_measureReal_singleton ρ

/-- The second marginal of `measureJointDist ρ` coincides with the singleton mass function of
$\rho_{\mathsf{Y}} = \rho.\mathrm{snd}$. -/
@[simp]
theorem marginalY_measureJointDist [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (y : Y) :
    marginalY (measureJointDist ρ) y = ρ.snd.real {y} := by
  have hpre : Prod.snd ⁻¹' ({y} : Set Y) =
      ((Finset.univ ×ˢ ({y} : Finset Y) : Finset (X × Y)) : Set (X × Y)) := by
    ext ⟨x', y'⟩
    simp [eq_comm]
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton y), hpre,
    ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]
  rfl

/-- The first marginal of `measureJointDist ρ` coincides with the singleton mass function of
$\rho_{\mathsf{X}} = \rho.\mathrm{fst}$. -/
@[simp]
theorem marginalX_measureJointDist [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (x : X) :
    marginalX (measureJointDist ρ) x = ρ.fst.real {x} := by
  have hpre : Prod.fst ⁻¹' ({x} : Set X) =
      ((({x} : Finset X) ×ˢ Finset.univ : Finset (X × Y)) : Set (X × Y)) := by
    ext ⟨x', y'⟩
    simp [eq_comm]
  rw [Measure.real, Measure.fst_apply (measurableSet_singleton x), hpre,
    ← sum_measure_singleton, Finset.sum_product, Finset.sum_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]
  rfl

/-- Negative log-likelihood loss $\ell(x, y, u) = -\log u(x, y)$ for a joint distribution action
$u : \mathsf{X} \times \mathsf{Y} \to \mathbb{R}$. -/
def logLoss (x : X) (y : Y) (u : X × Y → ℝ) : ℝ :=
  -Real.log (u (x, y))

lemma logLoss_def (x : X) (y : Y) (u : X × Y → ℝ) :
    logLoss x y u = -Real.log (u (x, y)) := rfl

@[simp]
lemma logLoss_apply (x : X) (y : Y) (u : X × Y → ℝ) :
    logLoss x y u = -Real.log (u (x, y)) := rfl

/-- Optimal action $\bar u = P_X P_Y$ under logarithmic loss when $X$ and $Y$ are treated as
independent. -/
def itIndepAction [Fintype X] [Fintype Y] (P : X × Y → ℝ) : X × Y → ℝ :=
  indepJointDist P

lemma itIndepAction_def [Fintype X] [Fintype Y] (P : X × Y → ℝ) :
    itIndepAction P = indepJointDist P := rfl

@[simp]
lemma itIndepAction_apply [Fintype X] [Fintype Y] (P : X × Y → ℝ) (z : X × Y) :
    itIndepAction P z = marginalX P z.1 * marginalY P z.2 := rfl

/-- The optimal independent-prior action $\bar u = P_X P_Y$ under logarithmic loss is a
probability distribution whenever $P$ is. -/
theorem isProbDist_itIndepAction [Fintype X] [Fintype Y] {P : X × Y → ℝ}
    (hP : IsProbDist P) :
    IsProbDist (itIndepAction P) :=
  isProbDist_indepJointDist hP

/-- Optimal action $u^* = P_{X,Y}$ under logarithmic loss knowing the joint distribution
$P_{X,Y}$. -/
def itJointAction (P : X × Y → ℝ) : X × Y → ℝ :=
  P

lemma itJointAction_def (P : X × Y → ℝ) :
    itJointAction P = P := rfl

@[simp]
lemma itJointAction_apply (P : X × Y → ℝ) (z : X × Y) :
    itJointAction P z = P z := rfl

/-- The optimal joint action $u^* = P_{X,Y}$ under logarithmic loss is a probability distribution
whenever $P$ is. -/
theorem isProbDist_itJointAction [Fintype X] [Fintype Y] {P : X × Y → ℝ}
    (hP : IsProbDist P) :
    IsProbDist (itJointAction P) :=
  hP

/-- Optimal perception-only policy $\bar\psi(x) = \delta_x P_Y$ under logarithmic loss. -/
def itPercepPolicy [Fintype X] [DecidableEq X] (P : X × Y → ℝ) (x : X) : X × Y → ℝ :=
  prodDist (Pi.single x (1 : ℝ)) (marginalY P)

lemma itPercepPolicy_def [Fintype X] [DecidableEq X] (P : X × Y → ℝ) (x : X) :
    itPercepPolicy P x = prodDist (Pi.single x (1 : ℝ)) (marginalY P) := rfl

@[simp]
lemma itPercepPolicy_apply [Fintype X] [DecidableEq X] (P : X × Y → ℝ) (x : X) (z : X × Y) :
    itPercepPolicy P x z = (Pi.single x (1 : ℝ) : X → ℝ) z.1 * marginalY P z.2 := rfl

/-- For every observation $x \in \mathsf{X}$, the perception-only policy output
$\bar\psi(x) = \delta_x P_Y$ is a probability distribution whenever $P$ is. -/
theorem isProbDist_itPercepPolicy [Fintype X] [Fintype Y] [DecidableEq X]
    {P : X × Y → ℝ} (hP : IsProbDist P) (x : X) :
    IsProbDist (itPercepPolicy P x) :=
  isProbDist_prodDist (isProbDist_pi_single x) (isProbDist_marginalY hP)

/-- Optimal prediction policy $\psi^*(x) = \delta_x P_{Y|X=x}$ under logarithmic loss. -/
def itPredPolicy [Fintype X] [Fintype Y] [DecidableEq X] (P : X × Y → ℝ) (x : X) :
    X × Y → ℝ :=
  prodDist (Pi.single x (1 : ℝ)) (condKernel P x)

lemma itPredPolicy_def [Fintype X] [Fintype Y] [DecidableEq X] (P : X × Y → ℝ) (x : X) :
    itPredPolicy P x = prodDist (Pi.single x (1 : ℝ)) (condKernel P x) := rfl

@[simp]
lemma itPredPolicy_apply [Fintype X] [Fintype Y] [DecidableEq X] (P : X × Y → ℝ) (x : X)
    (z : X × Y) :
    itPredPolicy P x z = (Pi.single x (1 : ℝ) : X → ℝ) z.1 * condKernel P x z.2 := rfl

/-- For every observation $x \in \mathsf{X}$, the prediction policy output
$\psi^*(x) = \delta_x P_{Y|X=x}$ is a probability distribution whenever $P$ is. -/
theorem isProbDist_itPredPolicy [Fintype X] [Fintype Y] [DecidableEq X]
    {P : X × Y → ℝ} (hP : IsProbDist P) (x : X) :
    IsProbDist (itPredPolicy P x) :=
  isProbDist_prodDist (isProbDist_pi_single x) (isDiscreteMarkovKernel_condKernel hP x)

/-- Optimal communication-enabled policy $\psi^{**}(x, y) = \delta_x \delta_y$ under
logarithmic loss. -/
def itCommPolicy [DecidableEq X] [DecidableEq Y] (z : X × Y) : X × Y → ℝ :=
  prodDist (Pi.single z.1 (1 : ℝ)) (Pi.single z.2 (1 : ℝ))

lemma itCommPolicy_def [DecidableEq X] [DecidableEq Y] (z : X × Y) :
    itCommPolicy z = prodDist (Pi.single z.1 (1 : ℝ)) (Pi.single z.2 (1 : ℝ)) := rfl

@[simp]
lemma itCommPolicy_apply [DecidableEq X] [DecidableEq Y] (z w : X × Y) :
    itCommPolicy z w =
      (Pi.single z.1 (1 : ℝ) : X → ℝ) w.1 * (Pi.single z.2 (1 : ℝ) : Y → ℝ) w.2 := rfl

/-- For every $(x, y) \in \mathsf{X} \times \mathsf{Y}$, the communication-enabled policy output
$\psi^{**}(x, y) = \delta_x \delta_y$ is a probability distribution. -/
theorem isProbDist_itCommPolicy [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (z : X × Y) :
    IsProbDist (itCommPolicy z) :=
  isProbDist_prodDist (isProbDist_pi_single z.1) (isProbDist_pi_single z.2)

/-! ### Gibbs' inequality and optimality of the five distributional actions and policies -/

/-- Under logarithmic loss, the excess expected risk of a candidate distribution $u$ over
$u^* = P_{X,Y}$ equals the discrete Kullback–Leibler divergence $D(P_{X,Y} \Vert u)$ whenever
$\mathrm{supp}(P_{X,Y}) \subseteq \mathrm{supp}(u)$. -/
theorem jointExpectedLoss_logLoss_sub_itJointAction [Fintype X] [Fintype Y]
    (P u : X × Y → ℝ) (hsupp : ∀ z, u z = 0 → P z = 0) :
    jointExpectedLoss logLoss P u - jointExpectedLoss logLoss P (itJointAction P) =
      InformationTheory.discreteKLDiv P u := by
  rw [jointExpectedLoss_def, jointExpectedLoss_def, InformationTheory.discreteKLDiv_eq_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun z _ ↦ ?_
  by_cases hPz : P z = 0
  · simp [hPz]
  · have huz : u z ≠ 0 := mt (hsupp z) hPz
    simp only [logLoss_apply, itJointAction_apply]
    rw [Real.log_div hPz huz]
    ring

/-- Gibbs' inequality optimality of $u^* = P_{X,Y}$: for any probability distributions
$P, u$ on $\mathsf{X} \times \mathsf{Y}$ with $\mathrm{supp}(P) \subseteq \mathrm{supp}(u)$,
$u^* = P$ minimizes $\mathbb{E}_{P}[\ell(X, Y, u)]$. -/
theorem jointExpectedLoss_logLoss_itJointAction_le [Fintype X] [Fintype Y]
    {P u : X × Y → ℝ} (hP : IsProbDist P) (hu : IsProbDist u)
    (hsupp : ∀ z, u z = 0 → P z = 0) :
    jointExpectedLoss logLoss P (itJointAction P) ≤ jointExpectedLoss logLoss P u := by
  have hkl := InformationTheory.discreteKLDiv_nonneg
    hP.nonneg hu.nonneg hP.sum_eq_one hu.sum_eq_one hsupp
  linarith [jointExpectedLoss_logLoss_sub_itJointAction P u hsupp]

/-- Under logarithmic loss, the excess independent expected risk of a candidate distribution $u$
over $\bar u = P_X P_Y$ equals $D(P_X P_Y \Vert u)$ whenever
$\mathrm{supp}(P_X P_Y) \subseteq \mathrm{supp}(u)$. -/
theorem indepExpectedLoss_logLoss_sub_itIndepAction [Fintype X] [Fintype Y]
    (P u : X × Y → ℝ) (hsupp : ∀ z, u z = 0 → indepJointDist P z = 0) :
    indepExpectedLoss logLoss P u - indepExpectedLoss logLoss P (itIndepAction P) =
      InformationTheory.discreteKLDiv (indepJointDist P) u :=
  jointExpectedLoss_logLoss_sub_itJointAction (indepJointDist P) u hsupp

/-- Gibbs' inequality optimality of $\bar u = P_X P_Y$: for any probability distributions
$P, u$ on $\mathsf{X} \times \mathsf{Y}$ with
$\mathrm{supp}(P_X P_Y) \subseteq \mathrm{supp}(u)$, $\bar u = P_X P_Y$ minimizes
$\mathbb{E}[\ell(X, \bar Y, u)]$. -/
theorem indepExpectedLoss_logLoss_itIndepAction_le [Fintype X] [Fintype Y]
    {P u : X × Y → ℝ} (hP : IsProbDist P) (hu : IsProbDist u)
    (hsupp : ∀ z, u z = 0 → indepJointDist P z = 0) :
    indepExpectedLoss logLoss P (itIndepAction P) ≤ indepExpectedLoss logLoss P u :=
  jointExpectedLoss_logLoss_itJointAction_le (isProbDist_indepJointDist hP) hu hsupp

/-- Under logarithmic loss, for each $x \in \mathsf{X}$, the excess marginal expected loss of
$u$ over $\bar\psi(x) = \delta_x P_Y$ equals $D(P_Y \Vert u(x, \cdot))$ whenever
$\mathrm{supp}(P_Y) \subseteq \mathrm{supp}(u(x, \cdot))$. -/
theorem marginalYExpectedLoss_logLoss_sub_itPercepPolicy [Fintype X] [Fintype Y]
    [DecidableEq X] (P u : X × Y → ℝ) (x : X)
    (hsupp : ∀ y, u (x, y) = 0 → marginalY P y = 0) :
    marginalYExpectedLoss logLoss (marginalY P) x u -
        marginalYExpectedLoss logLoss (marginalY P) x (itPercepPolicy P x) =
      InformationTheory.discreteKLDiv (marginalY P) (fun y ↦ u (x, y)) := by
  rw [marginalYExpectedLoss_def, marginalYExpectedLoss_def,
    InformationTheory.discreteKLDiv_eq_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  by_cases hPy : marginalY P y = 0
  · simp [hPy]
  · have huy : u (x, y) ≠ 0 := mt (hsupp y) hPy
    simp only [logLoss_apply, itPercepPolicy_apply, Pi.single_eq_same, one_mul]
    rw [Real.log_div hPy huy]
    ring

/-- Pointwise Gibbs' inequality optimality of $\bar\psi(x) = \delta_x P_Y$: for any probability
distributions $P, u$ on $\mathsf{X} \times \mathsf{Y}$ with
$\mathrm{supp}(P_Y) \subseteq \mathrm{supp}(u(x, \cdot))$, $\bar\psi(x)$ minimizes
$\mathbb{E}_{P_Y}[\ell(x, Y, u)]$. -/
theorem marginalYExpectedLoss_logLoss_itPercepPolicy_le [Fintype X] [Fintype Y]
    [DecidableEq X] {P u : X × Y → ℝ} (hP : IsProbDist P) (hu : IsProbDist u) (x : X)
    (hsupp : ∀ y, u (x, y) = 0 → marginalY P y = 0) :
    marginalYExpectedLoss logLoss (marginalY P) x (itPercepPolicy P x) ≤
      marginalYExpectedLoss logLoss (marginalY P) x u := by
  have hPY := isProbDist_marginalY hP
  have hsum_le : ∑ y : Y, u (x, y) ≤ ∑ y : Y, marginalY P y := by
    rw [hPY.sum_eq_one, ← hu.sum_eq_one, ← sum_marginalX]
    exact single_le_sum (fun x' _ ↦ marginalX_nonneg hu.nonneg x') (mem_univ x)
  have hkl := InformationTheory.discreteKLDiv_nonneg_of_sum_le hPY.nonneg
    (fun y ↦ hu.nonneg (x, y)) hsum_le hsupp
  linarith [marginalYExpectedLoss_logLoss_sub_itPercepPolicy P u x hsupp]

/-- Policy-level Gibbs' inequality optimality of $\bar\psi$: for any policy
$\psi$ taking values in probability distributions on $\mathsf{X} \times \mathsf{Y}$ and covering
the support of $P_Y$, $\bar\psi$ minimizes $\mathbb{E}[\ell(X, \bar Y, \psi(X))]$. -/
theorem indepPolicyExpectedLoss_logLoss_itPercepPolicy_le [Fintype X] [Fintype Y]
    [DecidableEq X] {P : X × Y → ℝ} {ψ : X → X × Y → ℝ}
    (hP : IsProbDist P) (hψ : ∀ x, IsProbDist (ψ x))
    (hsupp : ∀ x y, ψ x (x, y) = 0 → marginalY P y = 0) :
    indepPolicyExpectedLoss logLoss P (itPercepPolicy P) ≤
      indepPolicyExpectedLoss logLoss P ψ := by
  rw [indepPolicyExpectedLoss_eq_sum, indepPolicyExpectedLoss_eq_sum]
  exact sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
    (marginalYExpectedLoss_logLoss_itPercepPolicy_le hP (hψ x) x (hsupp x))
    (marginalX_nonneg hP.nonneg x)

/-- Under logarithmic loss, for each $x \in \mathsf{X}$, the excess conditional expected loss of
$u$ over $\psi^*(x) = \delta_x P_{Y|X=x}$ equals $D(P_{Y|X=x} \Vert u(x, \cdot))$ whenever
$\mathrm{supp}(P_{Y|X=x}) \subseteq \mathrm{supp}(u(x, \cdot))$. -/
theorem condExpectedLoss_logLoss_sub_itPredPolicy [Fintype X] [Fintype Y]
    [DecidableEq X] (P u : X × Y → ℝ) (x : X)
    (hsupp : ∀ y, u (x, y) = 0 → condKernel P x y = 0) :
    condExpectedLoss logLoss (condKernel P) x u -
        condExpectedLoss logLoss (condKernel P) x (itPredPolicy P x) =
      InformationTheory.discreteKLDiv (condKernel P x) (fun y ↦ u (x, y)) := by
  rw [condExpectedLoss_def, condExpectedLoss_def, InformationTheory.discreteKLDiv_eq_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  by_cases hKy : condKernel P x y = 0
  · simp [hKy]
  · have huy : u (x, y) ≠ 0 := mt (hsupp y) hKy
    simp only [logLoss_apply, itPredPolicy_apply, Pi.single_eq_same, one_mul]
    rw [Real.log_div hKy huy]
    ring

/-- Pointwise Gibbs' inequality optimality of $\psi^*(x) = \delta_x P_{Y|X=x}$: for any
probability distributions $P, u$ on $\mathsf{X} \times \mathsf{Y}$ with
$\mathrm{supp}(P_{Y|X=x}) \subseteq \mathrm{supp}(u(x, \cdot))$, $\psi^*(x)$ minimizes
$\mathbb{E}[\ell(x, Y, u) \mid X = x]$. -/
theorem condExpectedLoss_logLoss_itPredPolicy_le [Fintype X] [Fintype Y]
    [DecidableEq X] {P u : X × Y → ℝ} (hP : IsProbDist P) (hu : IsProbDist u) (x : X)
    (hsupp : ∀ y, u (x, y) = 0 → condKernel P x y = 0) :
    condExpectedLoss logLoss (condKernel P) x (itPredPolicy P x) ≤
      condExpectedLoss logLoss (condKernel P) x u := by
  have hK := isDiscreteMarkovKernel_condKernel hP x
  have hsum_le : ∑ y : Y, u (x, y) ≤ ∑ y : Y, condKernel P x y := by
    rw [hK.sum_eq_one, ← hu.sum_eq_one, ← sum_marginalX]
    exact single_le_sum (fun x' _ ↦ marginalX_nonneg hu.nonneg x') (mem_univ x)
  have hkl := InformationTheory.discreteKLDiv_nonneg_of_sum_le hK.nonneg
    (fun y ↦ hu.nonneg (x, y)) hsum_le hsupp
  linarith [condExpectedLoss_logLoss_sub_itPredPolicy P u x hsupp]

/-- Policy-level Gibbs' inequality optimality of $\psi^*$: for any policy
$\psi$ taking values in probability distributions on $\mathsf{X} \times \mathsf{Y}$ and covering
the support of $P_{X,Y}$, $\psi^*$ minimizes $\mathbb{E}_{P_{X,Y}}[\ell(X, Y, \psi(X))]$. -/
theorem policyExpectedLoss_logLoss_itPredPolicy_le [Fintype X] [Fintype Y]
    [DecidableEq X] {P : X × Y → ℝ} {ψ : X → X × Y → ℝ}
    (hP : IsProbDist P) (hψ : ∀ x, IsProbDist (ψ x))
    (hsupp : ∀ x y, ψ x (x, y) = 0 → P (x, y) = 0) :
    policyExpectedLoss logLoss P (itPredPolicy P) ≤ policyExpectedLoss logLoss P ψ := by
  have h1 :=
    policyExpectedLoss_semidirectDist logLoss (marginalX P) (condKernel P) (itPredPolicy P)
  have h2 := policyExpectedLoss_semidirectDist logLoss (marginalX P) (condKernel P) ψ
  rw [semidirectDist_marginalX_condKernel hP.nonneg] at h1 h2
  rw [h1, h2]
  refine sum_le_sum fun x _ ↦ ?_
  by_cases hx : marginalX P x = 0
  · simp [hx]
  · have hsupp_x : ∀ y, ψ x (x, y) = 0 → condKernel P x y = 0 := by
      intro y hy
      simp [condKernel_def, hx, hsupp x y hy]
    exact mul_le_mul_of_nonneg_left
      (condExpectedLoss_logLoss_itPredPolicy_le hP (hψ x) x hsupp_x)
      (marginalX_nonneg hP.nonneg x)

/-- Pointwise optimality of the communication-enabled policy $\psi^{**}(x, y) = \delta_x \delta_y$:
for any probability distribution $u$ on $\mathsf{X} \times \mathsf{Y}$ with $u(x, y) > 0$,
$\ell(x, y, \psi^{**}(x, y)) = 0 \le \ell(x, y, u)$. -/
theorem logLoss_itCommPolicy_le [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {u : X × Y → ℝ} (hu : IsProbDist u) (x : X) (y : Y) (hpos : 0 < u (x, y)) :
    logLoss x y (itCommPolicy (x, y)) ≤ logLoss x y u := by
  have hle : u (x, y) ≤ 1 := hu.le_one (x, y)
  simp only [logLoss_apply, itCommPolicy_apply, Pi.single_eq_same, mul_one, Real.log_one,
    neg_zero, neg_nonneg]
  exact Real.log_nonpos hpos.le hle

/-- Policy-level optimality of the communication-enabled policy
$\psi^{**}(x, y) = \delta_x \delta_y$ under logarithmic loss: for any nonnegative weight $P$ and
any policy $\psi$ taking values in probability distributions with $P(x, y) = 0$ whenever
$\psi(x, y)(x, y) = 0$, $\psi^{**}$ minimizes $\mathbb{E}_P[\ell(X, Y, \psi(X, Y))]$. -/
theorem commPolicyExpectedLoss_logLoss_itCommPolicy_le
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {P : X × Y → ℝ} (hP : ∀ z, 0 ≤ P z) {ψ : X × Y → X × Y → ℝ}
    (hψ : ∀ z, IsProbDist (ψ z)) (hsupp : ∀ z, ψ z z = 0 → P z = 0) :
    commPolicyExpectedLoss logLoss P itCommPolicy ≤ commPolicyExpectedLoss logLoss P ψ := by
  have hzero : commPolicyExpectedLoss logLoss P itCommPolicy = 0 := by
    rw [commPolicyExpectedLoss_def]
    exact sum_eq_zero fun z _ ↦ by simp
  rw [hzero, commPolicyExpectedLoss_def]
  refine sum_nonneg fun z _ ↦ ?_
  by_cases hPz : P z = 0
  · simp [hPz]
  · refine mul_nonneg (hP z) ?_
    have hpos : 0 < ψ z z :=
      lt_of_le_of_ne ((hψ z).nonneg z) (Ne.symm (mt (hsupp z) hPz))
    have hle := logLoss_itCommPolicy_le (hψ z) z.1 z.2 hpos
    simp only [logLoss_apply, itCommPolicy_apply, Pi.single_eq_same, mul_one, Real.log_one,
      neg_zero] at hle
    exact hle

/-! ### Expected losses of the five distributional actions and policies (Equation 14) -/

private lemma single_le_marginalX [Fintype Y] {P : X × Y → ℝ} (hP : ∀ z, 0 ≤ P z)
    (x : X) (y : Y) :
    P (x, y) ≤ marginalX P x :=
  single_le_sum (fun y' _ ↦ hP (x, y')) (mem_univ y)

private lemma single_le_marginalY [Fintype X] {P : X × Y → ℝ} (hP : ∀ z, 0 ≤ P z)
    (x : X) (y : Y) :
    P (x, y) ≤ marginalY P y :=
  single_le_sum (fun x' _ ↦ hP (x', y)) (mem_univ x)

/-- Under logarithmic loss, the expected risk of $u^* = P_{X,Y}$ equals the joint Shannon
entropy $H(X, Y)$. -/
theorem jointExpectedLoss_logLoss_itJointAction [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure (X × Y)) :
    jointExpectedLoss logLoss (measureJointDist ρ) (itJointAction (measureJointDist ρ)) =
      InformationTheory.shannonEntropyReal ρ := by
  rw [jointExpectedLoss_def, InformationTheory.shannonEntropyReal_def]
  refine sum_congr rfl fun z _ ↦ ?_
  simp only [measureJointDist_apply, logLoss_apply, itJointAction_apply, Real.negMulLog]
  ring

/-- Under logarithmic loss, the expected risk of the communication-enabled policy
$\psi^{**}(x, y) = \delta_x \delta_y$ vanishes for any weight function $P$. -/
@[simp]
theorem commPolicyExpectedLoss_logLoss_itCommPolicy_of_dist
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (P : X × Y → ℝ) :
    commPolicyExpectedLoss logLoss P itCommPolicy = 0 := by
  rw [commPolicyExpectedLoss_def]
  refine sum_eq_zero fun z _ ↦ ?_
  simp

/-- Under logarithmic loss, the expected risk of $\psi^{**}(x, y) = \delta_x \delta_y$ under
any measure $\rho$ on $X \times Y$ is $0$. -/
theorem commPolicyExpectedLoss_logLoss_itCommPolicy
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) :
    commPolicyExpectedLoss logLoss (measureJointDist ρ) itCommPolicy = 0 :=
  commPolicyExpectedLoss_logLoss_itCommPolicy_of_dist (measureJointDist ρ)

section MeasureRealizations

variable [Fintype X] [Fintype Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Under logarithmic loss, the expected risk of $\bar u = P_X P_Y$ equals the sum of marginal
Shannon entropies $H(X) + H(Y)$. -/
theorem jointExpectedLoss_logLoss_itIndepAction (ρ : Measure (X × Y))
    [IsProbabilityMeasure ρ] :
    jointExpectedLoss logLoss (measureJointDist ρ) (itIndepAction (measureJointDist ρ)) =
      InformationTheory.shannonEntropyReal ρ.fst +
        InformationTheory.shannonEntropyReal ρ.snd := by
  rw [jointExpectedLoss_def, Fintype.sum_prod_type]
  have hterm : ∀ (x : X) (y : Y),
      measureJointDist ρ (x, y) * logLoss x y (itIndepAction (measureJointDist ρ)) =
        measureJointDist ρ (x, y) * (-Real.log (ρ.fst.real {x})) +
          measureJointDist ρ (x, y) * (-Real.log (ρ.snd.real {y})) := by
    intro x y
    by_cases hxy : ρ.real {(x, y)} = 0
    · simp [hxy]
    · have hxy_pos : 0 < measureJointDist ρ (x, y) :=
        lt_of_le_of_ne (measureJointDist_nonneg ρ (x, y)) (Ne.symm hxy)
      have hx_pos : 0 < marginalX (measureJointDist ρ) x :=
        lt_of_lt_of_le hxy_pos (single_le_marginalX (measureJointDist_nonneg ρ) x y)
      have hy_pos : 0 < marginalY (measureJointDist ρ) y :=
        lt_of_lt_of_le hxy_pos (single_le_marginalY (measureJointDist_nonneg ρ) x y)
      have hx_ne : ρ.fst.real {x} ≠ 0 := by
        rw [← marginalX_measureJointDist]
        exact hx_pos.ne'
      have hy_ne : ρ.snd.real {y} ≠ 0 := by
        rw [← marginalY_measureJointDist]
        exact hy_pos.ne'
      simp only [logLoss_apply, itIndepAction_apply, marginalX_measureJointDist,
        marginalY_measureJointDist]
      rw [Real.log_mul hx_ne hy_ne]
      ring
  simp_rw [hterm, sum_add_distrib]
  congr 1
  · rw [InformationTheory.shannonEntropyReal_def]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_mul, ← marginalX_apply, marginalX_measureJointDist, Real.negMulLog]
    ring
  · rw [Finset.sum_comm, InformationTheory.shannonEntropyReal_def]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [← sum_mul, ← marginalY_apply, marginalY_measureJointDist, Real.negMulLog]
    ring

/-- Under logarithmic loss, the expected risk of $\bar\psi(x) = \delta_x P_Y$ equals the
marginal Shannon entropy $H(Y)$. -/
theorem policyExpectedLoss_logLoss_itPercepPolicy [DecidableEq X] (ρ : Measure (X × Y))
    [IsFiniteMeasure ρ] :
    policyExpectedLoss logLoss (measureJointDist ρ) (itPercepPolicy (measureJointDist ρ)) =
      InformationTheory.shannonEntropyReal ρ.snd := by
  rw [policyExpectedLoss_def, Fintype.sum_prod_type_right,
    InformationTheory.shannonEntropyReal_def]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [logLoss_apply, itPercepPolicy_apply, Pi.single_eq_same, one_mul,
    marginalY_measureJointDist, ← sum_mul, ← marginalY_apply, Real.negMulLog]
  ring

/-- Under logarithmic loss, the expected risk of $\psi^*(x) = \delta_x P_{Y|X=x}$ equals the
conditional Shannon entropy $H(Y \mid X)$. -/
theorem policyExpectedLoss_logLoss_itPredPolicy [DecidableEq X] (ρ : Measure (X × Y))
    [IsFiniteMeasure ρ] :
    policyExpectedLoss logLoss (measureJointDist ρ) (itPredPolicy (measureJointDist ρ)) =
      InformationTheory.condEntropyReal (ρ.map Prod.swap) := by
  have hchain := InformationTheory.shannonEntropyReal_eq_fst_add_condEntropyReal_swap ρ
  have hdiff :
      policyExpectedLoss logLoss (measureJointDist ρ) (itPredPolicy (measureJointDist ρ)) =
        InformationTheory.shannonEntropyReal ρ -
          InformationTheory.shannonEntropyReal ρ.fst := by
    rw [policyExpectedLoss_def, Fintype.sum_prod_type,
      InformationTheory.shannonEntropyReal_def, Fintype.sum_prod_type,
      InformationTheory.shannonEntropyReal_def, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : marginalX (measureJointDist ρ) x = 0
    · have hzero : ∀ y : Y, ρ.real {(x, y)} = 0 := fun y ↦
        le_antisymm ((single_le_marginalX (measureJointDist_nonneg ρ) x y).trans_eq hx)
          (measureJointDist_nonneg ρ (x, y))
      have hx' : ρ.fst.real {x} = 0 := by
        rw [← marginalX_measureJointDist]
        exact hx
      simp [hzero, hx']
    · have hfst : Real.negMulLog (ρ.fst.real {x}) =
          ∑ y : Y, measureJointDist ρ (x, y) * (-Real.log (ρ.fst.real {x})) := by
        rw [← sum_mul, ← marginalX_apply, marginalX_measureJointDist, Real.negMulLog]
        ring
      rw [hfst, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : ρ.real {(x, y)} = 0
      · simp [hxy]
      · rw [marginalX_measureJointDist] at hx
        simp only [logLoss_apply, itPredPolicy_apply, Pi.single_eq_same, one_mul, condKernel_def,
          marginalX_measureJointDist, measureJointDist_apply, hx, ↓reduceIte]
        rw [Real.log_div hxy hx, Real.negMulLog]
        ring
  linarith

/-! ### Information-theoretic realizations of the five operational values -/

/-- Under logarithmic loss, the value of common sense equals $H(X) + H(Y) - H(X, Y)$. -/
theorem valueOfCommonSenseAction_logLoss_eq_sub (ρ : Measure (X × Y))
    [IsProbabilityMeasure ρ] :
    valueOfCommonSenseAction logLoss (measureJointDist ρ)
        (itIndepAction (measureJointDist ρ)) (itJointAction (measureJointDist ρ)) =
      InformationTheory.shannonEntropyReal ρ.fst +
        InformationTheory.shannonEntropyReal ρ.snd -
        InformationTheory.shannonEntropyReal ρ := by
  rw [valueOfCommonSenseAction_def, jointExpectedLoss_logLoss_itIndepAction,
    jointExpectedLoss_logLoss_itJointAction]

/-- Under logarithmic loss, the value of common sense equals the mutual information
$I(X; Y)$. -/
theorem valueOfCommonSenseAction_logLoss (ρ : Measure (X × Y))
    [IsProbabilityMeasure ρ] :
    valueOfCommonSenseAction logLoss (measureJointDist ρ)
        (itIndepAction (measureJointDist ρ)) (itJointAction (measureJointDist ρ)) =
      (InformationTheory.mutualInfo ρ).toReal := by
  rw [valueOfCommonSenseAction_logLoss_eq_sub, ← InformationTheory.toReal_mutualInfo_eq]

/-- Under logarithmic loss, the value of perception equals $H(X, Y) - H(Y)$. -/
theorem valueOfPerceptionPolicy_logLoss_eq_sub [DecidableEq X] (ρ : Measure (X × Y))
    [IsFiniteMeasure ρ] :
    valueOfPerceptionPolicy logLoss (measureJointDist ρ)
        (itJointAction (measureJointDist ρ)) (itPercepPolicy (measureJointDist ρ)) =
      InformationTheory.shannonEntropyReal ρ -
        InformationTheory.shannonEntropyReal ρ.snd := by
  rw [valueOfPerceptionPolicy_def, jointExpectedLoss_logLoss_itJointAction,
    policyExpectedLoss_logLoss_itPercepPolicy]

/-- Under logarithmic loss, the value of perception equals the conditional Shannon entropy
$H(X \mid Y)$. -/
theorem valueOfPerceptionPolicy_logLoss [DecidableEq X] (ρ : Measure (X × Y))
    [IsFiniteMeasure ρ] :
    valueOfPerceptionPolicy logLoss (measureJointDist ρ)
        (itJointAction (measureJointDist ρ)) (itPercepPolicy (measureJointDist ρ)) =
      InformationTheory.condEntropyReal ρ := by
  rw [valueOfPerceptionPolicy_logLoss_eq_sub,
    InformationTheory.shannonEntropyReal_eq_snd_add_condEntropyReal]
  ring

/-- In the information-theoretic setting under logarithmic loss, the value of perception
$H(X \mid Y)$ is always nonnegative. -/
theorem valueOfPerceptionPolicy_logLoss_nonneg [DecidableEq X] (ρ : Measure (X × Y))
    [IsProbabilityMeasure ρ] :
    0 ≤ valueOfPerceptionPolicy logLoss (measureJointDist ρ)
        (itJointAction (measureJointDist ρ)) (itPercepPolicy (measureJointDist ρ)) := by
  rw [valueOfPerceptionPolicy_logLoss]
  exact InformationTheory.condEntropyReal_nonneg ρ

/-- Under logarithmic loss, the value of prediction equals $H(Y) - H(Y \mid X)$. -/
theorem valueOfPredictionPolicy_logLoss_eq_sub [DecidableEq X] (ρ : Measure (X × Y))
    [IsFiniteMeasure ρ] :
    valueOfPredictionPolicy logLoss (measureJointDist ρ)
        (itPercepPolicy (measureJointDist ρ)) (itPredPolicy (measureJointDist ρ)) =
      InformationTheory.shannonEntropyReal ρ.snd -
        InformationTheory.condEntropyReal (ρ.map Prod.swap) := by
  rw [valueOfPredictionPolicy_def, policyExpectedLoss_logLoss_itPercepPolicy,
    policyExpectedLoss_logLoss_itPredPolicy]

/-- Under logarithmic loss, the value of prediction equals the mutual information $I(X; Y)$. -/
theorem valueOfPredictionPolicy_logLoss [DecidableEq X] (ρ : Measure (X × Y))
    [IsProbabilityMeasure ρ] :
    valueOfPredictionPolicy logLoss (measureJointDist ρ)
        (itPercepPolicy (measureJointDist ρ)) (itPredPolicy (measureJointDist ρ)) =
      (InformationTheory.mutualInfo ρ).toReal := by
  rw [valueOfPredictionPolicy_logLoss_eq_sub, InformationTheory.toReal_mutualInfo_eq,
    InformationTheory.shannonEntropyReal_eq_fst_add_condEntropyReal_swap]
  ring

/-- Under logarithmic loss, the value of perception together with prediction equals
$H(X, Y) - H(Y \mid X)$. -/
theorem valueOfPerceptionAndPredictionPolicy_logLoss_eq_sub [DecidableEq X]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] :
    valueOfPerceptionAndPredictionPolicy logLoss (measureJointDist ρ)
        (itJointAction (measureJointDist ρ)) (itPredPolicy (measureJointDist ρ)) =
      InformationTheory.shannonEntropyReal ρ -
        InformationTheory.condEntropyReal (ρ.map Prod.swap) := by
  rw [valueOfPerceptionAndPredictionPolicy_def, jointExpectedLoss_logLoss_itJointAction,
    policyExpectedLoss_logLoss_itPredPolicy]

/-- Under logarithmic loss, the value of perception together with prediction decomposes as
$H(X \mid Y) + I(X; Y)$. -/
theorem valueOfPerceptionAndPredictionPolicy_logLoss_eq_condEntropy_add_mutualInfo
    [DecidableEq X] (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    valueOfPerceptionAndPredictionPolicy logLoss (measureJointDist ρ)
        (itJointAction (measureJointDist ρ)) (itPredPolicy (measureJointDist ρ)) =
      InformationTheory.condEntropyReal ρ + (InformationTheory.mutualInfo ρ).toReal := by
  rw [valueOfPerceptionAndPredictionPolicy_eq_add _ _ _ (itPercepPolicy (measureJointDist ρ)),
    valueOfPerceptionPolicy_logLoss, valueOfPredictionPolicy_logLoss]

/-- Under logarithmic loss, the value of perception together with prediction equals the
marginal Shannon entropy $H(X)$, showing that the uncertainty of $X$ is completely removed
by observing $X$ and predicting $Y$ based on $X$. -/
theorem valueOfPerceptionAndPredictionPolicy_logLoss [DecidableEq X]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] :
    valueOfPerceptionAndPredictionPolicy logLoss (measureJointDist ρ)
        (itJointAction (measureJointDist ρ)) (itPredPolicy (measureJointDist ρ)) =
      InformationTheory.shannonEntropyReal ρ.fst := by
  rw [valueOfPerceptionAndPredictionPolicy_logLoss_eq_sub,
    InformationTheory.shannonEntropyReal_eq_fst_add_condEntropyReal_swap]
  ring

/-- Entropy decomposition $H(X, Y) - H(Y \mid X) = H(X \mid Y) + I(X; Y) = H(X)$. -/
theorem condEntropyReal_add_toReal_mutualInfo (ρ : Measure (X × Y))
    [IsProbabilityMeasure ρ] :
    InformationTheory.condEntropyReal ρ + (InformationTheory.mutualInfo ρ).toReal =
      InformationTheory.shannonEntropyReal ρ.fst := by
  rw [InformationTheory.toReal_mutualInfo_eq,
    InformationTheory.shannonEntropyReal_eq_snd_add_condEntropyReal]
  ring

/-- Under logarithmic loss, the value of communication equals the conditional Shannon entropy
$H(Y \mid X)$. -/
theorem valueOfCommunicationPolicy_logLoss [DecidableEq X] [DecidableEq Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] :
    valueOfCommunicationPolicy logLoss (measureJointDist ρ)
        (itPredPolicy (measureJointDist ρ)) itCommPolicy =
      InformationTheory.condEntropyReal (ρ.map Prod.swap) := by
  rw [valueOfCommunicationPolicy_def, policyExpectedLoss_logLoss_itPredPolicy,
    commPolicyExpectedLoss_logLoss_itCommPolicy, sub_zero]

/-- In the information-theoretic setting under logarithmic loss, the value of common sense
and the value of prediction are equal, as both coincide with the mutual information
$I(X; Y)$. -/
theorem valueOfCommonSenseAction_logLoss_eq_valueOfPredictionPolicy_logLoss
    [DecidableEq X] (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    valueOfCommonSenseAction logLoss (measureJointDist ρ)
        (itIndepAction (measureJointDist ρ)) (itJointAction (measureJointDist ρ)) =
      valueOfPredictionPolicy logLoss (measureJointDist ρ)
        (itPercepPolicy (measureJointDist ρ)) (itPredPolicy (measureJointDist ρ)) := by
  rw [valueOfCommonSenseAction_logLoss, valueOfPredictionPolicy_logLoss]

/-- Information-theoretic Venn-diagram decomposition: the independent risk $H(X) + H(Y)$
decomposes into the sum of the values of common sense $I(X; Y)$, perception $H(X \mid Y)$,
prediction $I(X; Y)$, and communication $H(Y \mid X)$. -/
theorem shannonEntropyReal_fst_add_snd_eq_sum_it_values (ρ : Measure (X × Y))
    [IsProbabilityMeasure ρ] :
    InformationTheory.shannonEntropyReal ρ.fst +
        InformationTheory.shannonEntropyReal ρ.snd =
      (InformationTheory.mutualInfo ρ).toReal +
        InformationTheory.condEntropyReal ρ +
        (InformationTheory.mutualInfo ρ).toReal +
        InformationTheory.condEntropyReal (ρ.map Prod.swap) := by
  linarith [InformationTheory.toReal_mutualInfo_eq ρ,
    InformationTheory.shannonEntropyReal_eq_snd_add_condEntropyReal ρ,
    InformationTheory.shannonEntropyReal_eq_fst_add_condEntropyReal_swap ρ]

end MeasureRealizations

/-- Concrete non-vacuity witness on $\mathrm{Fin}\ 2 \times \mathrm{Fin}\ 2$ under logarithmic
loss: the driving joint distribution induces a probability measure on which all five operational
values (common sense, perception, prediction, perception together with prediction, and
communication) are simultaneously strictly positive. -/
theorem exists_logLoss_all_values_pos :
    ∃ ρ : Measure (Fin 2 × Fin 2), IsProbabilityMeasure ρ ∧
      0 < valueOfCommonSenseAction logLoss (measureJointDist ρ)
        (itIndepAction (measureJointDist ρ)) (itJointAction (measureJointDist ρ)) ∧
      0 < valueOfPerceptionPolicy logLoss (measureJointDist ρ)
        (itJointAction (measureJointDist ρ)) (itPercepPolicy (measureJointDist ρ)) ∧
      0 < valueOfPredictionPolicy logLoss (measureJointDist ρ)
        (itPercepPolicy (measureJointDist ρ)) (itPredPolicy (measureJointDist ρ)) ∧
      0 < valueOfPerceptionAndPredictionPolicy logLoss (measureJointDist ρ)
        (itJointAction (measureJointDist ρ)) (itPredPolicy (measureJointDist ρ)) ∧
      0 < valueOfCommunicationPolicy logLoss (measureJointDist ρ)
        (itPredPolicy (measureJointDist ρ)) itCommPolicy := by
  let ρ : Measure (Fin 2 × Fin 2) := isProbDist_drivingJointDist.toPMF.toMeasure
  have hρ_prob : IsProbabilityMeasure ρ := inferInstance
  have hdist : measureJointDist ρ = drivingJointDist := by
    ext z
    rw [measureJointDist_apply, Measure.real,
      isProbDist_drivingJointDist.toPMF.toMeasure_apply_singleton z (measurableSet_singleton z),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (isProbDist_drivingJointDist.nonneg z)]
  have h00 : ρ.real {(0, 0)} = 4 / 100 := by
    rw [← measureJointDist_apply, hdist, drivingJointDist_zero_zero]
  have h10 : ρ.real {(1, 0)} = 81 / 100 := by
    rw [← measureJointDist_apply, hdist, drivingJointDist_one_zero]
  have h01 : ρ.real {(0, 1)} = 6 / 100 := by
    rw [← measureJointDist_apply, hdist, drivingJointDist_zero_one]
  have hfst0 : ρ.fst.real {0} = 1 / 10 := by
    rw [← marginalX_measureJointDist, hdist, marginalX_drivingJointDist_zero]
  have hsnd0 : ρ.snd.real {0} = 85 / 100 := by
    rw [← marginalY_measureJointDist, hdist, marginalY_drivingJointDist_zero]
  have hsnd0_ne : ρ.snd {0} ≠ 0 := by
    intro h0
    have : ρ.snd.real {0} = 0 := by simp [Measure.real, h0]
    linarith [hsnd0]
  have hcond_pos : 0 < InformationTheory.condEntropyReal ρ := by
    refine lt_of_le_of_ne (InformationTheory.condEntropyReal_nonneg ρ) (Ne.symm fun h0 ↦ ?_)
    obtain ⟨x, hx⟩ := (InformationTheory.condEntropyReal_eq_zero_iff ρ).mp h0 0 hsnd0_ne
    have hx_real : ρ.real {(x, 0)} = ρ.snd.real {0} := by simp [Measure.real, hx]
    rcases eq_or_ne x 0 with rfl | hx1
    · linarith [h00, hsnd0, hx_real]
    · have hx_one : x = 1 := by omega
      subst hx_one
      linarith [h10, hsnd0, hx_real]
  have hswap_prob : IsProbabilityMeasure (ρ.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr hρ_prob
  have hswap_snd0_ne : (ρ.map Prod.swap).snd {0} ≠ 0 := by
    rw [Measure.snd_map_swap]
    intro h0
    have : ρ.fst.real {0} = 0 := by simp [Measure.real, h0]
    linarith [hfst0]
  have hcond_swap_pos : 0 < InformationTheory.condEntropyReal (ρ.map Prod.swap) := by
    refine lt_of_le_of_ne (InformationTheory.condEntropyReal_nonneg _) (Ne.symm fun h0 ↦ ?_)
    obtain ⟨y, hy⟩ := (InformationTheory.condEntropyReal_eq_zero_iff _).mp h0 0 hswap_snd0_ne
    have hy_real : (ρ.map Prod.swap).real {(y, 0)} = ρ.fst.real {0} := by
      have := congrArg ENNReal.toReal hy
      simpa [Measure.real, Measure.snd_map_swap] using this
    have hmap_real : (ρ.map Prod.swap).real {(y, 0)} = ρ.real {(0, y)} := by
      rw [Measure.real, Measure.map_apply measurable_swap (measurableSet_singleton (y, 0)),
        show Prod.swap ⁻¹' ({(y, 0)} : Set (Fin 2 × Fin 2)) = {(0, y)} by
          ext ⟨a, b⟩; simp [and_comm],
        Measure.real]
    rw [hmap_real] at hy_real
    rcases eq_or_ne y 0 with rfl | hy1
    · linarith [h00, hfst0, hy_real]
    · have hy_one : y = 1 := by omega
      subst hy_one
      linarith [h01, hfst0, hy_real]
  have hmi_pos : 0 < (InformationTheory.mutualInfo ρ).toReal := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm fun h0 ↦ ?_)
    have hmi_zero : InformationTheory.mutualInfo ρ = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right
        (InformationTheory.mutualInfo_ne_top_of_fintype ρ)
    have hprod : ρ = ρ.fst.prod ρ.snd := (InformationTheory.mutualInfo_eq_zero_iff).mp hmi_zero
    have hprod00 : ρ.real {(0, 0)} = ρ.fst.real {0} * ρ.snd.real {0} := by
      conv_lhs => rw [hprod]
      rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
        Measure.real, Measure.real]
    rw [h00, hfst0, hsnd0] at hprod00
    norm_num at hprod00
  refine ⟨ρ, hρ_prob, ?_, ?_, ?_, ?_, ?_⟩
  · rw [valueOfCommonSenseAction_logLoss]
    exact hmi_pos
  · rw [valueOfPerceptionPolicy_logLoss]
    exact hcond_pos
  · rw [valueOfPredictionPolicy_logLoss]
    exact hmi_pos
  · rw [valueOfPerceptionAndPredictionPolicy_logLoss, ← condEntropyReal_add_toReal_mutualInfo]
    exact add_pos hcond_pos hmi_pos
  · rw [valueOfCommunicationPolicy_logLoss]
    exact hcond_swap_pos

end Papers.arxiv_2601_06077

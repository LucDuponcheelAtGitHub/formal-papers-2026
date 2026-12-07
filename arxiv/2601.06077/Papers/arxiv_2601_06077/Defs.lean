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

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.Optimization.FirstOrder.SimplexMixture.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Convex.Function

/-!
# Definitions of Values of Perception, Prediction, Communication, and Common Sense

This module formalizes Section 2 of Aolin Xu,
*"One if by Land, Two if by Sea, Three if by Four Seas, and More to Come — Values of Perception,
Prediction, Communication, and Common Sense in Decision Making"* (`arXiv:2601.06077v2`).

## Main declarations

- `marginalX`, `marginalY`, `prodDist`, `indepJointDist`, `semidirectDist`, `pushforwardKernel`,
  `condKernel`: marginals, product distributions, semidirect joint distributions, and conditional
  probability kernels over `ProbabilityTheory.IsProbDist` and
  `InformationTheory.IsDiscreteMarkovKernel`.
- `jointExpectedLoss`, `indepExpectedLoss`, `marginalYExpectedLoss`, `condExpectedLoss`,
  `policyExpectedLoss`, `indepPolicyExpectedLoss`, `commPolicyExpectedLoss`: expected losses of
  constant actions, observation-based policies $\psi : \mathsf{X} \to \mathsf{U}$, and
  communication-enabled policies $\psi : \mathsf{X} \times \mathsf{Y} \to \mathsf{U}$.
- `IsOptimalIndepAction`, `IsOptimalJointAction`, `IsOptimalIndepPolicy`, `IsPointwiseIndepPolicy`,
  `IsOptimalPredPolicy`, `IsPointwiseCondPolicy`, `IsOptimalCommPolicy`, `IsPointwiseCommPolicy`:
  optimality predicates for $\bar u$, $u^*$, $\bar\psi$, $\psi^*$, and $\psi^{**}$.
- `jointRisk`, `condPointwiseRisk`, `predRiskKernel`, `pointwiseMinLoss`, `commRisk`:
  minimum achievable expected losses (Bayes risks) under each level of information.
- `valueOfCommonSenseAction`, `valueOfPerceptionPolicy`, `valueOfPredictionPolicy`,
  `valueOfPerceptionAndPredictionPolicy`, `valueOfCommunicationPolicy`,
  `valueOfPerceptionAndPredictionKernel`, `valueOfCommunicationKernel`: values of common sense,
  perception, prediction, perception together with prediction, and communication.
- `valueOfCommonSenseAction_nonneg`, `valueOfPredictionPolicy_nonneg`,
  `valueOfPerceptionAndPredictionPolicy_eq_add`, `valueOfPerceptionAndPredictionPolicy_nonneg`,
  `valueOfPerceptionPolicy_eq_zero_of_uncontextual`, `valueOfCommunicationPolicy_nonneg`,
  `indepRisk_eq_sum_values`, `jointRisk_eq_sum_values`: nonnegativity, additive decompositions,
  Venn-diagram risk decompositions, and DeGroot reduction for uncontextual losses.

## Source correspondence

- `arxiv.tex` (`arXiv:2601.06077v2`, Section 2):
  - Eq. `(1)`: `valueOfCommonSenseAction`.
  - Eqs. `(2)`–`(3)`: `IsOptimalIndepAction`,
    `IsOptimalJointAction`, `valueOfCommonSenseAction_nonneg`.
  - Eqs. `(4)`–`(6)`:
    `valueOfPerceptionPolicy`, `IsOptimalIndepPolicy`, `IsPointwiseIndepPolicy`,
    `IsPointwiseIndepPolicy.isOptimalIndepPolicy`.
  - Eqs. `(7)`–`(9)`:
    `valueOfPredictionPolicy`, `IsOptimalPredPolicy`, `IsPointwiseCondPolicy`,
    `IsPointwiseCondPolicy.isOptimalPredPolicy`, `valueOfPredictionPolicy_nonneg`.
  - Eq. `(10)`: `valueOfPerceptionAndPredictionPolicy`,
    `valueOfPerceptionAndPredictionPolicy_eq_add`, `valueOfPerceptionAndPredictionPolicy_nonneg`,
    and DeGroot reduction `valueOfPerceptionPolicy_eq_zero_of_uncontextual`.
  - Eqs. `(11)`–`(13)`:
    `valueOfCommunicationPolicy`, `IsOptimalCommPolicy`, `IsPointwiseCommPolicy`,
    `IsPointwiseCommPolicy.isOptimalCommPolicy`, `valueOfCommunicationPolicy_nonneg`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2601_06077

open scoped BigOperators
open Finset Set
open InformationTheory (IsDiscreteMarkovKernel isDiscreteMarkovKernel_iff)
open PaperLib.Optimization.SimplexMixture (convex_isProbDist)
open ProbabilityTheory (IsProbDist isProbDist_iff)

variable {X Y Z U : Type*}

/-! ### Marginals, product distributions, and transition kernels -/

/-- The first marginal distribution $P_X(x) = \sum_{y \in \mathsf{Y}} P_{X,Y}(x, y)$. -/
def marginalX [Fintype Y] (P : X × Y → ℝ) (x : X) : ℝ :=
  ∑ y : Y, P (x, y)

lemma marginalX_def [Fintype Y] (P : X × Y → ℝ) :
    marginalX P = fun x ↦ ∑ y : Y, P (x, y) := rfl

lemma marginalX_apply [Fintype Y] (P : X × Y → ℝ) (x : X) :
    marginalX P x = ∑ y : Y, P (x, y) := rfl

lemma marginalX_nonneg [Fintype Y] {P : X × Y → ℝ} (hP : ∀ z, 0 ≤ P z) (x : X) :
    0 ≤ marginalX P x :=
  sum_nonneg fun y _ ↦ hP (x, y)

lemma sum_marginalX [Fintype X] [Fintype Y] (P : X × Y → ℝ) :
    ∑ x : X, marginalX P x = ∑ z : X × Y, P z :=
  (Fintype.sum_prod_type fun z ↦ P z).symm

/-- The first marginal of any joint probability distribution is a probability distribution. -/
lemma isProbDist_marginalX [Fintype X] [Fintype Y] {P : X × Y → ℝ} (hP : IsProbDist P) :
    IsProbDist (marginalX P) :=
  isProbDist_iff.mpr ⟨marginalX_nonneg hP.nonneg, (sum_marginalX P).trans hP.sum_eq_one⟩

/-- The second marginal distribution $P_Y(y) = \sum_{x \in \mathsf{X}} P_{X,Y}(x, y)$. -/
def marginalY [Fintype X] (P : X × Y → ℝ) (y : Y) : ℝ :=
  ∑ x : X, P (x, y)

lemma marginalY_def [Fintype X] (P : X × Y → ℝ) :
    marginalY P = fun y ↦ ∑ x : X, P (x, y) := rfl

lemma marginalY_apply [Fintype X] (P : X × Y → ℝ) (y : Y) :
    marginalY P y = ∑ x : X, P (x, y) := rfl

lemma marginalY_nonneg [Fintype X] {P : X × Y → ℝ} (hP : ∀ z, 0 ≤ P z) (y : Y) :
    0 ≤ marginalY P y :=
  sum_nonneg fun x _ ↦ hP (x, y)

lemma sum_marginalY [Fintype X] [Fintype Y] (P : X × Y → ℝ) :
    ∑ y : Y, marginalY P y = ∑ z : X × Y, P z :=
  (Fintype.sum_prod_type_right fun z ↦ P z).symm

/-- The second marginal of any joint probability distribution is a probability distribution. -/
lemma isProbDist_marginalY [Fintype X] [Fintype Y] {P : X × Y → ℝ} (hP : IsProbDist P) :
    IsProbDist (marginalY P) :=
  isProbDist_iff.mpr ⟨marginalY_nonneg hP.nonneg, (sum_marginalY P).trans hP.sum_eq_one⟩

/-- Product distribution $(P_X P_Y)(x, y) = P_X(x) P_Y(y)$. -/
def prodDist (P_X : X → ℝ) (P_Y : Y → ℝ) (z : X × Y) : ℝ :=
  P_X z.1 * P_Y z.2

lemma prodDist_def (P_X : X → ℝ) (P_Y : Y → ℝ) :
    prodDist P_X P_Y = fun z ↦ P_X z.1 * P_Y z.2 := rfl

@[simp]
lemma prodDist_apply (P_X : X → ℝ) (P_Y : Y → ℝ) (z : X × Y) :
    prodDist P_X P_Y z = P_X z.1 * P_Y z.2 := rfl

lemma prodDist_nonneg {P_X : X → ℝ} {P_Y : Y → ℝ}
    (hX : ∀ x, 0 ≤ P_X x) (hY : ∀ y, 0 ≤ P_Y y) (z : X × Y) :
    0 ≤ prodDist P_X P_Y z :=
  mul_nonneg (hX z.1) (hY z.2)

lemma marginalX_prodDist [Fintype Y] (P_X : X → ℝ) {P_Y : Y → ℝ} (hY : ∑ y : Y, P_Y y = 1) :
    marginalX (prodDist P_X P_Y) = P_X := by
  ext x
  simp [marginalX, prodDist, ← mul_sum, hY]

lemma marginalY_prodDist [Fintype X] {P_X : X → ℝ} (hX : ∑ x : X, P_X x = 1) (P_Y : Y → ℝ) :
    marginalY (prodDist P_X P_Y) = P_Y := by
  ext y
  simp [marginalY, prodDist, ← sum_mul, hX]

/-- The product of two probability distributions is a probability distribution. -/
lemma isProbDist_prodDist [Fintype X] [Fintype Y] {P_X : X → ℝ} {P_Y : Y → ℝ}
    (hX : IsProbDist P_X) (hY : IsProbDist P_Y) :
    IsProbDist (prodDist P_X P_Y) := by
  refine isProbDist_iff.mpr ⟨prodDist_nonneg hX.nonneg hY.nonneg, ?_⟩
  rw [← sum_marginalX, marginalX_prodDist P_X hY.sum_eq_one, hX.sum_eq_one]

/-- The independent product distribution $P_{X,\bar Y} = P_X P_Y$ formed from the marginals of
$P_{X,Y}$. -/
def indepJointDist [Fintype X] [Fintype Y] (P : X × Y → ℝ) : X × Y → ℝ :=
  prodDist (marginalX P) (marginalY P)

lemma indepJointDist_def [Fintype X] [Fintype Y] (P : X × Y → ℝ) :
    indepJointDist P = prodDist (marginalX P) (marginalY P) := rfl

@[simp]
lemma indepJointDist_apply [Fintype X] [Fintype Y] (P : X × Y → ℝ) (z : X × Y) :
    indepJointDist P z = marginalX P z.1 * marginalY P z.2 := rfl

/-- The independent product distribution constructed from the marginals of a joint probability
distribution is a probability distribution. -/
lemma isProbDist_indepJointDist [Fintype X] [Fintype Y] {P : X × Y → ℝ} (hP : IsProbDist P) :
    IsProbDist (indepJointDist P) :=
  isProbDist_prodDist (isProbDist_marginalX hP) (isProbDist_marginalY hP)

/-- The set of discrete Markov kernels `X → Y → ℝ` is convex. -/
lemma convex_isDiscreteMarkovKernel [Fintype Y] :
    Convex ℝ {K : X → Y → ℝ | IsDiscreteMarkovKernel K} := by
  have h_eq : {K : X → Y → ℝ | IsDiscreteMarkovKernel K} =
      Set.pi Set.univ (fun _ : X ↦ {p : Y → ℝ | IsProbDist p}) := by
    ext K
    simp [isDiscreteMarkovKernel_iff]
  rw [h_eq]
  exact convex_pi fun _ _ ↦ convex_isProbDist

/-- Joint distribution $(P_X P_{Y|X})(x, y) = P_X(x) P_{Y|X}(y \mid x)$ induced by a marginal
$P_X$ and a transition kernel $P_{Y|X}$. -/
def semidirectDist (P_X : X → ℝ) (K : X → Y → ℝ) (z : X × Y) : ℝ :=
  P_X z.1 * K z.1 z.2

lemma semidirectDist_def (P_X : X → ℝ) (K : X → Y → ℝ) :
    semidirectDist P_X K = fun z ↦ P_X z.1 * K z.1 z.2 := rfl

@[simp]
lemma semidirectDist_apply (P_X : X → ℝ) (K : X → Y → ℝ) (z : X × Y) :
    semidirectDist P_X K z = P_X z.1 * K z.1 z.2 := rfl

lemma marginalX_semidirectDist [Fintype Y] (P_X : X → ℝ) {K : X → Y → ℝ}
    (hK : IsDiscreteMarkovKernel K) :
    marginalX (semidirectDist P_X K) = P_X := by
  ext x
  simp [marginalX, semidirectDist, ← mul_sum, hK.sum_eq_one x]

/-- The semidirect joint distribution induced by a probability distribution $P_X$ and a discrete
Markov kernel $K$ is a probability distribution. -/
lemma isProbDist_semidirectDist [Fintype X] [Fintype Y] {P_X : X → ℝ} {K : X → Y → ℝ}
    (hX : IsProbDist P_X) (hK : IsDiscreteMarkovKernel K) :
    IsProbDist (semidirectDist P_X K) := by
  refine isProbDist_iff.mpr ⟨fun z ↦ mul_nonneg (hX.nonneg z.1) (hK.nonneg z.1 z.2), ?_⟩
  rw [← sum_marginalX, marginalX_semidirectDist P_X hK, hX.sum_eq_one]

/-- Pushforward marginal
$(P_{Y|X} \circ P_X)(y) = \sum_{x \in \mathsf{X}} P_X(x) P_{Y|X}(y \mid x)$. -/
def pushforwardKernel [Fintype X] (P_X : X → ℝ) (K : X → Y → ℝ) (y : Y) : ℝ :=
  ∑ x : X, P_X x * K x y

lemma pushforwardKernel_def [Fintype X] (P_X : X → ℝ) (K : X → Y → ℝ) :
    pushforwardKernel P_X K = fun y ↦ ∑ x : X, P_X x * K x y := rfl

@[simp]
lemma pushforwardKernel_apply [Fintype X] (P_X : X → ℝ) (K : X → Y → ℝ) (y : Y) :
    pushforwardKernel P_X K y = ∑ x : X, P_X x * K x y := rfl

@[simp]
lemma marginalY_semidirectDist [Fintype X] (P_X : X → ℝ) (K : X → Y → ℝ) :
    marginalY (semidirectDist P_X K) = pushforwardKernel P_X K := rfl

/-- Conditional transition kernel $P_{Y|X}$ extracted from a joint distribution $P_{X,Y}$,
defaulting to the marginal $P_Y$ when $P_X(x) = 0$. -/
def condKernel [Fintype X] [Fintype Y] (P : X × Y → ℝ) (x : X) (y : Y) : ℝ :=
  if marginalX P x = 0 then marginalY P y else P (x, y) / marginalX P x

lemma condKernel_def [Fintype X] [Fintype Y] (P : X × Y → ℝ) (x : X) (y : Y) :
    condKernel P x y =
      if marginalX P x = 0 then marginalY P y else P (x, y) / marginalX P x := rfl

lemma isDiscreteMarkovKernel_condKernel [Fintype X] [Fintype Y] {P : X × Y → ℝ}
    (hP : IsProbDist P) :
    IsDiscreteMarkovKernel (condKernel P) := by
  intro x
  by_cases hx : marginalX P x = 0
  · have h_eq : condKernel P x = marginalY P := by
      ext y
      simp [condKernel, hx]
    rw [h_eq]
    exact isProbDist_marginalY hP
  · have hx_pos : 0 < marginalX P x :=
      lt_of_le_of_ne (marginalX_nonneg hP.nonneg x) (Ne.symm hx)
    refine isProbDist_iff.mpr ⟨fun y ↦ ?_, ?_⟩
    · simp only [condKernel, hx, ↓reduceIte]
      exact div_nonneg (hP.nonneg (x, y)) hx_pos.le
    · simp only [condKernel, hx, ↓reduceIte, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ hx

lemma semidirectDist_marginalX_condKernel [Fintype X] [Fintype Y] {P : X × Y → ℝ}
    (hP : ∀ z, 0 ≤ P z) :
    semidirectDist (marginalX P) (condKernel P) = P := by
  ext ⟨x, y⟩
  by_cases hx : marginalX P x = 0
  · have hxy : P (x, y) = 0 := by
      have h_all : ∀ y' ∈ (univ : Finset Y), P (x, y') = 0 :=
        (sum_eq_zero_iff_of_nonneg fun y' _ ↦ hP (x, y')).mp hx
      exact h_all y (mem_univ y)
    simp [semidirectDist, condKernel, hx, hxy]
  · simp [semidirectDist, condKernel, hx, mul_div_cancel₀ _ hx]

/-! ### Expected losses and optimality predicates -/

/-- Expected loss $\mathbb{E}_{P_{X,Y}}[\ell(X, Y, u)]$ of a fixed action $u \in \mathsf{U}$ under a
joint distribution $P_{X,Y}$. -/
def jointExpectedLoss [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ) (u : U) : ℝ :=
  ∑ z : X × Y, P z * ℓ z.1 z.2 u

lemma jointExpectedLoss_def [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ) (u : U) :
    jointExpectedLoss ℓ P u = ∑ z : X × Y, P z * ℓ z.1 z.2 u := rfl

/-- Expected loss $\mathbb{E}[\ell(X, \bar Y, u)]$ of an action $u \in \mathsf{U}$ when $X$ and $Y$
are treated as independent with distribution $P_X P_Y$. -/
def indepExpectedLoss [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ) (u : U) : ℝ :=
  jointExpectedLoss ℓ (indepJointDist P) u

lemma indepExpectedLoss_def [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ) (u : U) :
    indepExpectedLoss ℓ P u = jointExpectedLoss ℓ (indepJointDist P) u := rfl

/-- Marginal expected loss $\mathbb{E}_{P_Y}[\ell(x, Y, u)] = \sum_{y \in \mathsf{Y}} P_Y(y)
\ell(x, y, u)$ for a given observation $X = x$ when $Y$ is treated as independent of $X$. -/
def marginalYExpectedLoss [Fintype Y] (ℓ : X → Y → U → ℝ) (P_Y : Y → ℝ) (x : X) (u : U) : ℝ :=
  ∑ y : Y, P_Y y * ℓ x y u

lemma marginalYExpectedLoss_def [Fintype Y] (ℓ : X → Y → U → ℝ) (P_Y : Y → ℝ) (x : X) (u : U) :
    marginalYExpectedLoss ℓ P_Y x u = ∑ y : Y, P_Y y * ℓ x y u := rfl

/-- Conditional expected loss $\mathbb{E}[\ell(x, Y, u) \mid X = x] =
\sum_{y \in \mathsf{Y}} P_{Y|X}(y \mid x) \ell(x, y, u)$ for a given observation $X = x$. -/
def condExpectedLoss [Fintype Y] (ℓ : X → Y → U → ℝ) (K : X → Y → ℝ) (x : X) (u : U) : ℝ :=
  ∑ y : Y, K x y * ℓ x y u

lemma condExpectedLoss_def [Fintype Y] (ℓ : X → Y → U → ℝ) (K : X → Y → ℝ) (x : X) (u : U) :
    condExpectedLoss ℓ K x u = ∑ y : Y, K x y * ℓ x y u := rfl

/-- Expected loss $\mathbb{E}_{P_{X,Y}}[\ell(X, Y, \psi(X))]$ of an observation-based policy
$\psi : \mathsf{X} \to \mathsf{U}$. -/
def policyExpectedLoss [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (ψ : X → U) : ℝ :=
  ∑ z : X × Y, P z * ℓ z.1 z.2 (ψ z.1)

lemma policyExpectedLoss_def [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (ψ : X → U) :
    policyExpectedLoss ℓ P ψ = ∑ z : X × Y, P z * ℓ z.1 z.2 (ψ z.1) := rfl

@[simp]
lemma policyExpectedLoss_const [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (u : U) :
    policyExpectedLoss ℓ P (fun _ ↦ u) = jointExpectedLoss ℓ P u := rfl

lemma policyExpectedLoss_semidirectDist [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (P_X : X → ℝ) (K : X → Y → ℝ) (ψ : X → U) :
    policyExpectedLoss ℓ (semidirectDist P_X K) ψ =
      ∑ x : X, P_X x * condExpectedLoss ℓ K x (ψ x) := by
  rw [policyExpectedLoss_def, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  simp [semidirectDist, condExpectedLoss, mul_sum, mul_assoc]

/-- Expected loss $\mathbb{E}[\ell(X, \bar Y, \psi(X))]$ of a policy
$\psi : \mathsf{X} \to \mathsf{U}$ when $Y$ is treated as independent of $X$. -/
def indepPolicyExpectedLoss [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (ψ : X → U) : ℝ :=
  policyExpectedLoss ℓ (indepJointDist P) ψ

lemma indepPolicyExpectedLoss_def [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (ψ : X → U) :
    indepPolicyExpectedLoss ℓ P ψ = policyExpectedLoss ℓ (indepJointDist P) ψ := rfl

lemma indepPolicyExpectedLoss_eq_sum [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (ψ : X → U) :
    indepPolicyExpectedLoss ℓ P ψ =
      ∑ x : X, marginalX P x * marginalYExpectedLoss ℓ (marginalY P) x (ψ x) := by
  rw [indepPolicyExpectedLoss_def, policyExpectedLoss_def, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  simp [indepJointDist, marginalYExpectedLoss, mul_sum, mul_assoc]

/-- Expected loss $\mathbb{E}_{P_{X,Y}}[\ell(X, Y, \psi(X, Y))]$ of a communication-enabled policy
$\psi : \mathsf{X} \times \mathsf{Y} \to \mathsf{U}$. -/
def commPolicyExpectedLoss [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (ψ : X × Y → U) : ℝ :=
  ∑ z : X × Y, P z * ℓ z.1 z.2 (ψ z)

lemma commPolicyExpectedLoss_def [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (ψ : X × Y → U) :
    commPolicyExpectedLoss ℓ P ψ = ∑ z : X × Y, P z * ℓ z.1 z.2 (ψ z) := rfl

@[simp]
lemma commPolicyExpectedLoss_of_policy [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (ψ : X → U) :
    commPolicyExpectedLoss ℓ P (fun z ↦ ψ z.1) = policyExpectedLoss ℓ P ψ := rfl

/-- $\bar u \in \mathrm{argmin}_{u \in \mathsf{U}} \mathbb{E}[\ell(X, \bar Y, u)]$ is an
optimal action when $X$ and $Y$ are treated as independent. -/
def IsOptimalIndepAction [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (u_bar : U) : Prop :=
  ∀ u : U, indepExpectedLoss ℓ P u_bar ≤ indepExpectedLoss ℓ P u

/-- $u^* \in \mathrm{argmin}_{u \in \mathsf{U}} \mathbb{E}[\ell(X, Y, u)]$ is an optimal
action using the true joint distribution $P_{X,Y}$. -/
def IsOptimalJointAction [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (u_star : U) : Prop :=
  ∀ u : U, jointExpectedLoss ℓ P u_star ≤ jointExpectedLoss ℓ P u

/-- $\bar\psi \in \mathrm{argmin}_{\psi : \mathsf{X} \to \mathsf{U}}
\mathbb{E}[\ell(X, \bar Y, \psi(X))]$ is an optimal policy using $X$ while treating $Y$ as
independent of $X$. -/
def IsOptimalIndepPolicy [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (psi_bar : X → U) : Prop :=
  ∀ ψ : X → U, indepPolicyExpectedLoss ℓ P psi_bar ≤ indepPolicyExpectedLoss ℓ P ψ

/-- Pointwise realization $\bar\psi(x) \in \mathrm{argmin}_{u \in \mathsf{U}}
\mathbb{E}[\ell(x, Y, u)]$ of the perception-only policy. -/
def IsPointwiseIndepPolicy [Fintype Y] (ℓ : X → Y → U → ℝ) (P_Y : Y → ℝ)
    (psi_bar : X → U) : Prop :=
  ∀ (x : X) (u : U), marginalYExpectedLoss ℓ P_Y x (psi_bar x) ≤ marginalYExpectedLoss ℓ P_Y x u

/-- Every policy $\bar\psi$ minimizing $\mathbb{E}[\ell(x, Y, u)]$ pointwise over $x \in \mathsf{X}$
minimizes $\mathbb{E}[\ell(X, \bar Y, \psi(X))]$ over policies $\psi : \mathsf{X} \to \mathsf{U}$
whenever the marginal weights $P_X(x)$ are nonnegative. -/
theorem IsPointwiseIndepPolicy.isOptimalIndepPolicy [Fintype X] [Fintype Y] {ℓ : X → Y → U → ℝ}
    {P : X × Y → ℝ} {psi_bar : X → U} (hpsi : IsPointwiseIndepPolicy ℓ (marginalY P) psi_bar)
    (hX : ∀ x, 0 ≤ marginalX P x) :
    IsOptimalIndepPolicy ℓ P psi_bar := by
  intro ψ
  rw [indepPolicyExpectedLoss_eq_sum, indepPolicyExpectedLoss_eq_sum]
  exact sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpsi x (ψ x)) (hX x)

/-- $\psi^* \in \mathrm{argmin}_{\psi : \mathsf{X} \to \mathsf{U}}
\mathbb{E}[\ell(X, Y, \psi(X))]$ is an optimal policy using $X$ and predicting $Y$ via $P_{X,Y}$. -/
def IsOptimalPredPolicy [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (psi_star : X → U) : Prop :=
  ∀ ψ : X → U, policyExpectedLoss ℓ P psi_star ≤ policyExpectedLoss ℓ P ψ

/-- Pointwise posterior realization $\psi^*(x) \in \mathrm{argmin}_{u \in \mathsf{U}}
\mathbb{E}[\ell(x, Y, u) \mid X = x]$ of the optimal prediction policy. -/
def IsPointwiseCondPolicy [Fintype Y] (ℓ : X → Y → U → ℝ) (K : X → Y → ℝ)
    (psi_star : X → U) : Prop :=
  ∀ (x : X) (u : U), condExpectedLoss ℓ K x (psi_star x) ≤ condExpectedLoss ℓ K x u

/-- Every policy $\psi^*$ minimizing the conditional expected loss pointwise under $K$ minimizes
$\mathbb{E}[\ell(X, Y, \psi(X))]$ under $P_X K$ whenever $P_X(x) \ge 0$ for all $x$. -/
theorem IsPointwiseCondPolicy.isOptimalPredPolicy [Fintype X] [Fintype Y] {ℓ : X → Y → U → ℝ}
    {P_X : X → ℝ} {K : X → Y → ℝ} {psi_star : X → U}
    (hpsi : IsPointwiseCondPolicy ℓ K psi_star) (hX : ∀ x, 0 ≤ P_X x) :
    IsOptimalPredPolicy ℓ (semidirectDist P_X K) psi_star := by
  intro ψ
  rw [policyExpectedLoss_semidirectDist, policyExpectedLoss_semidirectDist]
  exact sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpsi x (ψ x)) (hX x)

/-- Every policy $\psi^*$ minimizing the conditional expected loss pointwise under `condKernel P`
minimizes $\mathbb{E}_{P}[\ell(X, Y, \psi(X))]$ for any nonnegative joint weight $P$. -/
theorem IsPointwiseCondPolicy.isOptimalPredPolicy_of_condKernel [Fintype X] [Fintype Y]
    {ℓ : X → Y → U → ℝ} {P : X × Y → ℝ} {psi_star : X → U}
    (hpsi : IsPointwiseCondPolicy ℓ (condKernel P) psi_star) (hP : ∀ z, 0 ≤ P z) :
    IsOptimalPredPolicy ℓ P psi_star := by
  have h := hpsi.isOptimalPredPolicy (marginalX_nonneg hP)
  rwa [semidirectDist_marginalX_condKernel hP] at h

/-- $\psi^{**} \in \mathrm{argmin}_{\psi : \mathsf{X} \times \mathsf{Y} \to \mathsf{U}}
\mathbb{E}[\ell(X, Y, \psi(X, Y))]$ is an optimal communication-enabled policy. -/
def IsOptimalCommPolicy [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (psi_comm : X × Y → U) : Prop :=
  ∀ ψ : X × Y → U, commPolicyExpectedLoss ℓ P psi_comm ≤ commPolicyExpectedLoss ℓ P ψ

/-- Pointwise realization
$\psi^{**}(x, y) \in \mathrm{argmin}_{u \in \mathsf{U}} \ell(x, y, u)$ of the optimal
communication-enabled policy, which does not depend on $P_{X,Y}$. -/
def IsPointwiseCommPolicy (ℓ : X → Y → U → ℝ) (psi_comm : X × Y → U) : Prop :=
  ∀ (x : X) (y : Y) (u : U), ℓ x y (psi_comm (x, y)) ≤ ℓ x y u

/-- Every policy $\psi^{**}$ minimizing $\ell(x, y, u)$ pointwise minimizes
$\mathbb{E}[\ell(X, Y, \psi(X, Y))]$ for any nonnegative joint weight $P_{X,Y}$. -/
theorem IsPointwiseCommPolicy.isOptimalCommPolicy [Fintype X] [Fintype Y] {ℓ : X → Y → U → ℝ}
    {P : X × Y → ℝ} {psi_comm : X × Y → U} (hpsi : IsPointwiseCommPolicy ℓ psi_comm)
    (hP : ∀ z, 0 ≤ P z) :
    IsOptimalCommPolicy ℓ P psi_comm := by
  intro ψ
  exact sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hpsi z.1 z.2 (ψ z)) (hP z)

/-! ### Existence of optimal actions and policies on finite action spaces -/

private lemma exists_min_of_finite [Finite U] [Nonempty U] (f : U → ℝ) :
    ∃ u₀ : U, ∀ u : U, f u₀ ≤ f u := by
  cases nonempty_fintype U
  obtain ⟨u₀, _, hu₀⟩ := exists_min_image univ f univ_nonempty
  exact ⟨u₀, fun u ↦ hu₀ u (mem_univ u)⟩

/-- On a finite nonempty action space, an optimal independent-prior action $\bar u$ exists. -/
theorem exists_isOptimalIndepAction [Fintype X] [Fintype Y] [Finite U] [Nonempty U]
    (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ) :
    ∃ u_bar : U, IsOptimalIndepAction ℓ P u_bar :=
  exists_min_of_finite (indepExpectedLoss ℓ P)

/-- On a finite nonempty action space, an optimal joint-distribution action $u^*$ exists. -/
theorem exists_isOptimalJointAction [Fintype X] [Fintype Y] [Finite U] [Nonempty U]
    (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ) :
    ∃ u_star : U, IsOptimalJointAction ℓ P u_star :=
  exists_min_of_finite (jointExpectedLoss ℓ P)

/-- On a finite nonempty action space, a pointwise optimal perception-only policy $\bar\psi$
exists. -/
theorem exists_isPointwiseIndepPolicy [Fintype Y] [Finite U] [Nonempty U]
    (ℓ : X → Y → U → ℝ) (P_Y : Y → ℝ) :
    ∃ psi_bar : X → U, IsPointwiseIndepPolicy ℓ P_Y psi_bar := by
  have h : ∀ x : X, ∃ u : U, ∀ u' : U,
      marginalYExpectedLoss ℓ P_Y x u ≤ marginalYExpectedLoss ℓ P_Y x u' :=
    fun x ↦ exists_min_of_finite (marginalYExpectedLoss ℓ P_Y x)
  exact ⟨fun x ↦ (h x).choose, fun x u ↦ (h x).choose_spec u⟩

/-- On a finite nonempty action space, a pointwise optimal conditional prediction policy $\psi^*$
exists. -/
theorem exists_isPointwiseCondPolicy [Fintype Y] [Finite U] [Nonempty U]
    (ℓ : X → Y → U → ℝ) (K : X → Y → ℝ) :
    ∃ psi_star : X → U, IsPointwiseCondPolicy ℓ K psi_star := by
  have h : ∀ x : X, ∃ u : U, ∀ u' : U,
      condExpectedLoss ℓ K x u ≤ condExpectedLoss ℓ K x u' :=
    fun x ↦ exists_min_of_finite (condExpectedLoss ℓ K x)
  exact ⟨fun x ↦ (h x).choose, fun x u ↦ (h x).choose_spec u⟩

/-- On a finite nonempty action space, a pointwise optimal communication policy $\psi^{**}$
exists. -/
theorem exists_isPointwiseCommPolicy [Finite U] [Nonempty U] (ℓ : X → Y → U → ℝ) :
    ∃ psi_comm : X × Y → U, IsPointwiseCommPolicy ℓ psi_comm := by
  have h : ∀ z : X × Y, ∃ u : U, ∀ u' : U, ℓ z.1 z.2 u ≤ ℓ z.1 z.2 u' :=
    fun z ↦ exists_min_of_finite (ℓ z.1 z.2)
  exact ⟨fun z ↦ (h z).choose, fun x y u ↦ (h (x, y)).choose_spec u⟩

/-! ### Values of the five operations and nonnegativity -/

/-- Value of common sense $\mathbb{E}[\ell(X, Y, \bar u)] - \mathbb{E}[\ell(X, Y, u^*)]$. -/
def valueOfCommonSenseAction [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (u_bar u_star : U) : ℝ :=
  jointExpectedLoss ℓ P u_bar - jointExpectedLoss ℓ P u_star

lemma valueOfCommonSenseAction_def [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (u_bar u_star : U) :
    valueOfCommonSenseAction ℓ P u_bar u_star =
      jointExpectedLoss ℓ P u_bar - jointExpectedLoss ℓ P u_star := rfl

/-- The value of common sense is nonnegative whenever $u^*$ minimizes joint expected loss. -/
theorem valueOfCommonSenseAction_nonneg [Fintype X] [Fintype Y] {ℓ : X → Y → U → ℝ}
    {P : X × Y → ℝ} (u_bar : U) {u_star : U} (hu_star : IsOptimalJointAction ℓ P u_star) :
    0 ≤ valueOfCommonSenseAction ℓ P u_bar u_star :=
  sub_nonneg.mpr (hu_star u_bar)

/-- Value of perception without prediction
$\mathbb{E}[\ell(X, Y, u^*)] - \mathbb{E}[\ell(X, Y, \bar\psi(X))]$. -/
def valueOfPerceptionPolicy [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (u_star : U) (psi_bar : X → U) : ℝ :=
  jointExpectedLoss ℓ P u_star - policyExpectedLoss ℓ P psi_bar

lemma valueOfPerceptionPolicy_def [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (u_star : U) (psi_bar : X → U) :
    valueOfPerceptionPolicy ℓ P u_star psi_bar =
      jointExpectedLoss ℓ P u_star - policyExpectedLoss ℓ P psi_bar := rfl

/-- Value of prediction
$\mathbb{E}[\ell(X, Y, \bar\psi(X))] - \mathbb{E}[\ell(X, Y, \psi^*(X))]$. -/
def valueOfPredictionPolicy [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (psi_bar psi_star : X → U) : ℝ :=
  policyExpectedLoss ℓ P psi_bar - policyExpectedLoss ℓ P psi_star

lemma valueOfPredictionPolicy_def [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (psi_bar psi_star : X → U) :
    valueOfPredictionPolicy ℓ P psi_bar psi_star =
      policyExpectedLoss ℓ P psi_bar - policyExpectedLoss ℓ P psi_star := rfl

/-- The value of prediction is nonnegative whenever $\psi^*$ minimizes policy expected loss. -/
theorem valueOfPredictionPolicy_nonneg [Fintype X] [Fintype Y] {ℓ : X → Y → U → ℝ}
    {P : X × Y → ℝ} (psi_bar : X → U) {psi_star : X → U}
    (hpsi_star : IsOptimalPredPolicy ℓ P psi_star) :
    0 ≤ valueOfPredictionPolicy ℓ P psi_bar psi_star :=
  sub_nonneg.mpr (hpsi_star psi_bar)

/-- Value of perception together with prediction
$\mathbb{E}[\ell(X, Y, u^*)] - \mathbb{E}[\ell(X, Y, \psi^*(X))]$. -/
def valueOfPerceptionAndPredictionPolicy [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (P : X × Y → ℝ) (u_star : U) (psi_star : X → U) : ℝ :=
  jointExpectedLoss ℓ P u_star - policyExpectedLoss ℓ P psi_star

lemma valueOfPerceptionAndPredictionPolicy_def [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (P : X × Y → ℝ) (u_star : U) (psi_star : X → U) :
    valueOfPerceptionAndPredictionPolicy ℓ P u_star psi_star =
      jointExpectedLoss ℓ P u_star - policyExpectedLoss ℓ P psi_star := rfl

/-- The value of perception together with prediction equals the sum of the value of perception and
the value of prediction. -/
theorem valueOfPerceptionAndPredictionPolicy_eq_add [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (P : X × Y → ℝ) (u_star : U) (psi_bar psi_star : X → U) :
    valueOfPerceptionAndPredictionPolicy ℓ P u_star psi_star =
      valueOfPerceptionPolicy ℓ P u_star psi_bar +
        valueOfPredictionPolicy ℓ P psi_bar psi_star := by
  simp [valueOfPerceptionAndPredictionPolicy, valueOfPerceptionPolicy, valueOfPredictionPolicy]

/-- The value of perception together with prediction is nonnegative whenever $\psi^*$ minimizes
policy expected loss. -/
theorem valueOfPerceptionAndPredictionPolicy_nonneg [Fintype X] [Fintype Y] {ℓ : X → Y → U → ℝ}
    {P : X × Y → ℝ} (u_star : U) {psi_star : X → U}
    (hpsi_star : IsOptimalPredPolicy ℓ P psi_star) :
    0 ≤ valueOfPerceptionAndPredictionPolicy ℓ P u_star psi_star := by
  rw [valueOfPerceptionAndPredictionPolicy, ← policyExpectedLoss_const ℓ P u_star]
  exact sub_nonneg.mpr (hpsi_star (fun _ ↦ u_star))

/-- Value of communication
$\mathbb{E}[\ell(X, Y, \psi^*(X))] - \mathbb{E}[\ell(X, Y, \psi^{**}(X, Y))]$. -/
def valueOfCommunicationPolicy [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (psi_star : X → U) (psi_comm : X × Y → U) : ℝ :=
  policyExpectedLoss ℓ P psi_star - commPolicyExpectedLoss ℓ P psi_comm

lemma valueOfCommunicationPolicy_def [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (psi_star : X → U) (psi_comm : X × Y → U) :
    valueOfCommunicationPolicy ℓ P psi_star psi_comm =
      policyExpectedLoss ℓ P psi_star - commPolicyExpectedLoss ℓ P psi_comm := rfl

/-- The value of communication is nonnegative whenever $\psi^{**}$ minimizes communication policy
expected loss, because $\psi(x, y) = \psi^*(x)$ achieves $\mathbb{E}[\ell(X, Y, \psi^*(X))]$. -/
theorem valueOfCommunicationPolicy_nonneg [Fintype X] [Fintype Y] {ℓ : X → Y → U → ℝ}
    {P : X × Y → ℝ} (psi_star : X → U) {psi_comm : X × Y → U}
    (hpsi_comm : IsOptimalCommPolicy ℓ P psi_comm) :
    0 ≤ valueOfCommunicationPolicy ℓ P psi_star psi_comm := by
  rw [valueOfCommunicationPolicy, ← commPolicyExpectedLoss_of_policy ℓ P psi_star]
  exact sub_nonneg.mpr (hpsi_comm (fun z ↦ psi_star z.1))

/-- Risk decomposition for the independent-prior risk: the risk achieved using $\bar u$ decomposes
into the sum of the values of common sense, perception, prediction, communication, and the
full-communication risk $\mathbb{E}[\ell(X, Y, \psi^{**}(X, Y))]$. -/
theorem indepRisk_eq_sum_values [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (u_bar u_star : U) (psi_bar psi_star : X → U) (psi_comm : X × Y → U) :
    jointExpectedLoss ℓ P u_bar =
      valueOfCommonSenseAction ℓ P u_bar u_star +
        valueOfPerceptionPolicy ℓ P u_star psi_bar +
        valueOfPredictionPolicy ℓ P psi_bar psi_star +
        valueOfCommunicationPolicy ℓ P psi_star psi_comm +
        commPolicyExpectedLoss ℓ P psi_comm := by
  simp [valueOfCommonSenseAction, valueOfPerceptionPolicy, valueOfPredictionPolicy,
    valueOfCommunicationPolicy]

/-- Risk decomposition for the joint-distribution risk: the risk achieved using $u^*$ decomposes
into the sum of the values of perception, prediction, communication, and the full-communication
risk. -/
theorem jointRisk_eq_sum_values [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (u_star : U) (psi_bar psi_star : X → U) (psi_comm : X × Y → U) :
    jointExpectedLoss ℓ P u_star =
      valueOfPerceptionPolicy ℓ P u_star psi_bar +
        valueOfPredictionPolicy ℓ P psi_bar psi_star +
        valueOfCommunicationPolicy ℓ P psi_star psi_comm +
        commPolicyExpectedLoss ℓ P psi_comm := by
  simp [valueOfPerceptionPolicy, valueOfPredictionPolicy, valueOfCommunicationPolicy]

/-- For an uncontextual loss $\ell(x, y, u) = \ell_0(y, u)$ depending only on $(Y, U)$, the
marginal expected loss under $P_Y$ coincides with the joint expected loss under $P_{X,Y}$. -/
lemma marginalYExpectedLoss_uncontextual [Fintype X] [Fintype Y]
    (ℓ₀ : Y → U → ℝ) (P : X × Y → ℝ) (x : X) (u : U) :
    marginalYExpectedLoss (fun _ y u ↦ ℓ₀ y u) (marginalY P) x u =
      jointExpectedLoss (fun _ y u ↦ ℓ₀ y u) P u := by
  simp only [marginalYExpectedLoss, marginalY, jointExpectedLoss, sum_mul,
    Fintype.sum_prod_type_right]

/-- When $\ell(x, y, u) = \ell_0(y, u)$ depends only on $(Y, U)$ and $u^*$ minimizes
$\mathbb{E}_{P_{X,Y}}[\ell_0(Y, u)]$, the constant policy $\bar\psi(x) = u^*$ satisfies the
pointwise independent optimality criterion. -/
theorem IsOptimalJointAction.isPointwiseIndepPolicy_uncontextual [Fintype X] [Fintype Y]
    {ℓ₀ : Y → U → ℝ} {P : X × Y → ℝ} {u_star : U}
    (hu : IsOptimalJointAction (fun _ y u ↦ ℓ₀ y u) P u_star) :
    IsPointwiseIndepPolicy (fun (_ : X) y u ↦ ℓ₀ y u) (marginalY P) (fun _ ↦ u_star) := by
  intro x u
  rw [marginalYExpectedLoss_uncontextual, marginalYExpectedLoss_uncontextual]
  exact hu u

/-- When $\ell(x, y, u) = \ell_0(y, u)$ depends only on $(Y, U)$, $P_X(x) \ge 0$ for all $x$, and
$u^*$ minimizes $\mathbb{E}_{P_{X,Y}}[\ell_0(Y, u)]$, the constant policy $\bar\psi(x) = u^*$ is
an optimal perception-only policy. -/
theorem IsOptimalJointAction.isOptimalIndepPolicy_uncontextual [Fintype X] [Fintype Y]
    {ℓ₀ : Y → U → ℝ} {P : X × Y → ℝ} {u_star : U}
    (hu : IsOptimalJointAction (fun _ y u ↦ ℓ₀ y u) P u_star)
    (hX : ∀ x, 0 ≤ marginalX P x) :
    IsOptimalIndepPolicy (fun _ y u ↦ ℓ₀ y u) P (fun _ ↦ u_star) :=
  hu.isPointwiseIndepPolicy_uncontextual.isOptimalIndepPolicy hX

/-- DeGroot reduction for uncontextual losses: when $\ell(x, y, u) = \ell_0(y, u)$ depends only on
$(Y, U)$, $P_X \ge 0$, and $u^*$ is an optimal joint action, the constant policy $\bar\psi(x) = u^*$
is both pointwise and globally optimal as a perception-only policy, the value of perception without
prediction vanishes, and the value of perception together with prediction coincides with the value
of prediction. -/
theorem valueOfPerceptionPolicy_eq_zero_of_uncontextual [Fintype X] [Fintype Y]
    (ℓ₀ : Y → U → ℝ) (P : X × Y → ℝ) (hX : ∀ x, 0 ≤ marginalX P x) {u_star : U}
    (hu_star : IsOptimalJointAction (fun _ y u ↦ ℓ₀ y u) P u_star) (psi_star : X → U) :
    IsPointwiseIndepPolicy (fun (_ : X) y u ↦ ℓ₀ y u) (marginalY P) (fun _ ↦ u_star) ∧
      IsOptimalIndepPolicy (fun _ y u ↦ ℓ₀ y u) P (fun _ ↦ u_star) ∧
      valueOfPerceptionPolicy (fun _ y u ↦ ℓ₀ y u) P u_star (fun _ ↦ u_star) = 0 ∧
      valueOfPerceptionAndPredictionPolicy (fun _ y u ↦ ℓ₀ y u) P u_star psi_star =
        valueOfPredictionPolicy (fun _ y u ↦ ℓ₀ y u) P (fun _ ↦ u_star) psi_star := by
  refine ⟨hu_star.isPointwiseIndepPolicy_uncontextual,
    hu_star.isOptimalIndepPolicy_uncontextual hX, ?_, rfl⟩
  simp [valueOfPerceptionPolicy]

/-! ### Minimum achievable expected loss (Bayes risk) functionals -/

/-- Minimum achievable expected loss $\inf_{u \in \mathsf{U}} \mathbb{E}_{P_{X,Y}}[\ell(X, Y, u)]$
knowing $P_{X,Y}$. -/
def jointRisk [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ) : ℝ :=
  ⨅ u : U, jointExpectedLoss ℓ P u

lemma jointRisk_def [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ) :
    jointRisk ℓ P = ⨅ u : U, jointExpectedLoss ℓ P u := rfl

/-- When $u^*$ is optimal under $P$, `jointRisk ℓ P` equals `jointExpectedLoss ℓ P u_star`. -/
theorem IsOptimalJointAction.jointRisk_eq [Fintype X] [Fintype Y] {ℓ : X → Y → U → ℝ}
    {P : X × Y → ℝ} {u_star : U} (hu : IsOptimalJointAction ℓ P u_star) :
    jointRisk ℓ P = jointExpectedLoss ℓ P u_star := by
  have : Nonempty U := ⟨u_star⟩
  have hbdd : BddBelow (Set.range (jointExpectedLoss ℓ P)) := by
    refine ⟨jointExpectedLoss ℓ P u_star, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact hu u
  exact le_antisymm (ciInf_le hbdd u_star) (le_ciInf hu)

/-- Pointwise minimum conditional expected loss
$\inf_{u \in \mathsf{U}} \mathbb{E}[\ell(x, Y, u) \mid X = x]$ given $X = x$. -/
def condPointwiseRisk [Fintype Y] (ℓ : X → Y → U → ℝ) (K : X → Y → ℝ) (x : X) : ℝ :=
  ⨅ u : U, condExpectedLoss ℓ K x u

lemma condPointwiseRisk_def [Fintype Y] (ℓ : X → Y → U → ℝ) (K : X → Y → ℝ) (x : X) :
    condPointwiseRisk ℓ K x = ⨅ u : U, condExpectedLoss ℓ K x u := rfl

/-- When $\psi^*$ is pointwise optimal under $K$, `condPointwiseRisk ℓ K x` equals
`condExpectedLoss ℓ K x (psi_star x)`. -/
theorem IsPointwiseCondPolicy.condPointwiseRisk_eq [Fintype Y] {ℓ : X → Y → U → ℝ}
    {K : X → Y → ℝ} {psi_star : X → U} (hpsi : IsPointwiseCondPolicy ℓ K psi_star) (x : X) :
    condPointwiseRisk ℓ K x = condExpectedLoss ℓ K x (psi_star x) := by
  have : Nonempty U := ⟨psi_star x⟩
  have hbdd : BddBelow (Set.range (condExpectedLoss ℓ K x)) := by
    refine ⟨condExpectedLoss ℓ K x (psi_star x), ?_⟩
    rintro _ ⟨u, rfl⟩
    exact hpsi x u
  exact le_antisymm (ciInf_le hbdd (psi_star x)) (le_ciInf (hpsi x))

/-- Minimum achievable expected loss $\sum_{x \in \mathsf{X}} P_X(x)
\inf_{u \in \mathsf{U}} \mathbb{E}[\ell(x, Y, u) \mid X = x]$ observing $X$ and predicting $Y$. -/
def predRiskKernel [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P_X : X → ℝ)
    (K : X → Y → ℝ) : ℝ :=
  ∑ x : X, P_X x * condPointwiseRisk ℓ K x

lemma predRiskKernel_def [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P_X : X → ℝ)
    (K : X → Y → ℝ) :
    predRiskKernel ℓ P_X K = ∑ x : X, P_X x * condPointwiseRisk ℓ K x := rfl

/-- When $\psi^*$ is pointwise optimal under $K$, `predRiskKernel ℓ P_X K` equals
`policyExpectedLoss ℓ (semidirectDist P_X K) psi_star`. -/
theorem IsPointwiseCondPolicy.predRiskKernel_eq [Fintype X] [Fintype Y] {ℓ : X → Y → U → ℝ}
    {P_X : X → ℝ} {K : X → Y → ℝ} {psi_star : X → U}
    (hpsi : IsPointwiseCondPolicy ℓ K psi_star) :
    predRiskKernel ℓ P_X K = policyExpectedLoss ℓ (semidirectDist P_X K) psi_star := by
  rw [predRiskKernel, policyExpectedLoss_semidirectDist]
  exact sum_congr rfl fun x _ ↦ by rw [hpsi.condPointwiseRisk_eq x]

/-- For finite nonempty action spaces and nonnegative weights $P_X$, `predRiskKernel ℓ P_X K`
coincides with the infimum of `policyExpectedLoss ℓ (semidirectDist P_X K)` over all policies
$\psi : \mathsf{X} \to \mathsf{U}$. -/
theorem predRiskKernel_eq_iInf [Fintype X] [Fintype Y] [Finite U] [Nonempty U]
    (ℓ : X → Y → U → ℝ) {P_X : X → ℝ} (hX : ∀ x, 0 ≤ P_X x) (K : X → Y → ℝ) :
    predRiskKernel ℓ P_X K = ⨅ ψ : X → U, policyExpectedLoss ℓ (semidirectDist P_X K) ψ := by
  obtain ⟨psi_star, hpsi⟩ := exists_isPointwiseCondPolicy ℓ K
  have hopt := hpsi.isOptimalPredPolicy hX
  have hbdd : BddBelow (Set.range (policyExpectedLoss ℓ (semidirectDist P_X K))) := by
    refine ⟨policyExpectedLoss ℓ (semidirectDist P_X K) psi_star, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    exact hopt ψ
  rw [hpsi.predRiskKernel_eq]
  exact le_antisymm (le_ciInf hopt) (ciInf_le hbdd psi_star)

/-- Pointwise minimum loss $\inf_{u \in \mathsf{U}} \ell(x, y, u)$ when both $X = x$ and $Y = y$
are known via communication. -/
def pointwiseMinLoss (ℓ : X → Y → U → ℝ) (x : X) (y : Y) : ℝ :=
  ⨅ u : U, ℓ x y u

lemma pointwiseMinLoss_def (ℓ : X → Y → U → ℝ) (x : X) (y : Y) :
    pointwiseMinLoss ℓ x y = ⨅ u : U, ℓ x y u := rfl

/-- When $\psi^{**}$ is pointwise optimal for $\ell$, `pointwiseMinLoss ℓ x y` equals
$\ell(x, y, \psi^{**}(x, y))$. -/
theorem IsPointwiseCommPolicy.pointwiseMinLoss_eq {ℓ : X → Y → U → ℝ} {psi_comm : X × Y → U}
    (hpsi : IsPointwiseCommPolicy ℓ psi_comm) (x : X) (y : Y) :
    pointwiseMinLoss ℓ x y = ℓ x y (psi_comm (x, y)) := by
  have : Nonempty U := ⟨psi_comm (x, y)⟩
  have hbdd : BddBelow (Set.range (ℓ x y)) := by
    refine ⟨ℓ x y (psi_comm (x, y)), ?_⟩
    rintro _ ⟨u, rfl⟩
    exact hpsi x y u
  exact le_antisymm (ciInf_le hbdd (psi_comm (x, y))) (le_ciInf (hpsi x y))

/-- Minimum achievable expected loss $\sum_{(x,y) \in \mathsf{X} \times \mathsf{Y}} P_{X,Y}(x, y)
\inf_{u \in \mathsf{U}} \ell(x, y, u)$ under full communication. -/
def commRisk [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ) : ℝ :=
  ∑ z : X × Y, P z * pointwiseMinLoss ℓ z.1 z.2

lemma commRisk_def [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ) :
    commRisk ℓ P = ∑ z : X × Y, P z * pointwiseMinLoss ℓ z.1 z.2 := rfl

/-- When $\psi^{**}$ is pointwise optimal for $\ell$, `commRisk ℓ P` equals
`commPolicyExpectedLoss ℓ P psi_comm`. -/
theorem IsPointwiseCommPolicy.commRisk_eq [Fintype X] [Fintype Y] {ℓ : X → Y → U → ℝ}
    (P : X × Y → ℝ) {psi_comm : X × Y → U} (hpsi : IsPointwiseCommPolicy ℓ psi_comm) :
    commRisk ℓ P = commPolicyExpectedLoss ℓ P psi_comm := by
  rw [commRisk, commPolicyExpectedLoss]
  exact sum_congr rfl fun z _ ↦ by rw [hpsi.pointwiseMinLoss_eq z.1 z.2]

/-- For finite nonempty action spaces and nonnegative joint weights $P$, `commRisk ℓ P` coincides
with the infimum of `commPolicyExpectedLoss ℓ P` over all policies
$\psi : \mathsf{X} \times \mathsf{Y} \to \mathsf{U}$. -/
theorem commRisk_eq_iInf [Fintype X] [Fintype Y] [Finite U] [Nonempty U]
    (ℓ : X → Y → U → ℝ) {P : X × Y → ℝ} (hP : ∀ z, 0 ≤ P z) :
    commRisk ℓ P = ⨅ ψ : X × Y → U, commPolicyExpectedLoss ℓ P ψ := by
  obtain ⟨psi_comm, hpsi⟩ := exists_isPointwiseCommPolicy ℓ
  have hopt := hpsi.isOptimalCommPolicy hP
  have hbdd : BddBelow (Set.range (commPolicyExpectedLoss ℓ P)) := by
    refine ⟨commPolicyExpectedLoss ℓ P psi_comm, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    exact hopt ψ
  rw [hpsi.commRisk_eq P]
  exact le_antisymm (le_ciInf hopt) (ciInf_le hbdd psi_comm)

/-- Risk-functional value of perception together with prediction as a function of
$(P_X, P_{Y|X})$. -/
def valueOfPerceptionAndPredictionKernel [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (P_X : X → ℝ) (K : X → Y → ℝ) : ℝ :=
  jointRisk ℓ (semidirectDist P_X K) - predRiskKernel ℓ P_X K

lemma valueOfPerceptionAndPredictionKernel_def [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (P_X : X → ℝ) (K : X → Y → ℝ) :
    valueOfPerceptionAndPredictionKernel ℓ P_X K =
      jointRisk ℓ (semidirectDist P_X K) - predRiskKernel ℓ P_X K := rfl

/-- For finite nonempty action spaces and nonnegative marginal weights $P_X$, the risk-functional
value of perception together with prediction is nonnegative. -/
theorem valueOfPerceptionAndPredictionKernel_nonneg [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : X → Y → U → ℝ) {P_X : X → ℝ} (hX : ∀ x, 0 ≤ P_X x)
    (K : X → Y → ℝ) :
    0 ≤ valueOfPerceptionAndPredictionKernel ℓ P_X K := by
  obtain ⟨u_star, hu_star⟩ := exists_isOptimalJointAction ℓ (semidirectDist P_X K)
  obtain ⟨psi_star, hpsi_star⟩ := exists_isPointwiseCondPolicy ℓ K
  rw [valueOfPerceptionAndPredictionKernel_def, hu_star.jointRisk_eq, hpsi_star.predRiskKernel_eq]
  exact valueOfPerceptionAndPredictionPolicy_nonneg u_star (hpsi_star.isOptimalPredPolicy hX)

/-- Risk-functional value of communication as a function of $(P_X, P_{Y|X})$. -/
def valueOfCommunicationKernel [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (P_X : X → ℝ) (K : X → Y → ℝ) : ℝ :=
  predRiskKernel ℓ P_X K - commRisk ℓ (semidirectDist P_X K)

lemma valueOfCommunicationKernel_def [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (P_X : X → ℝ) (K : X → Y → ℝ) :
    valueOfCommunicationKernel ℓ P_X K =
      predRiskKernel ℓ P_X K - commRisk ℓ (semidirectDist P_X K) := rfl

/-- For finite nonempty action spaces and nonnegative joint weights $P_X(x) K(x, y) \ge 0$, the
risk-functional value of communication is nonnegative. -/
theorem valueOfCommunicationKernel_nonneg [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : X → Y → U → ℝ) {P_X : X → ℝ} {K : X → Y → ℝ}
    (hPK : ∀ z, 0 ≤ semidirectDist P_X K z) :
    0 ≤ valueOfCommunicationKernel ℓ P_X K := by
  obtain ⟨psi_star, hpsi_star⟩ := exists_isPointwiseCondPolicy ℓ K
  obtain ⟨psi_comm, hpsi_comm⟩ := exists_isPointwiseCommPolicy ℓ
  rw [valueOfCommunicationKernel_def, hpsi_star.predRiskKernel_eq, hpsi_comm.commRisk_eq]
  exact valueOfCommunicationPolicy_nonneg psi_star (hpsi_comm.isOptimalCommPolicy hPK)

end Papers.arxiv_2601_06077

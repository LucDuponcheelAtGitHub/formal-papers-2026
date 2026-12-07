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

public import Papers.arxiv_2601_06077.Defs

/-!
# Functional Properties of Defined Values in Decision Making

This module formalizes Section 4 of Aolin Xu,
*"One if by Land, Two if by Sea, Three if by Four Seas, and More to Come — Values of Perception,
Prediction, Communication, and Common Sense in Decision Making"* (`arXiv:2601.06077v2`).

We establish the linearity, concavity, and convexity properties of the minimum achievable risks and
of the values of perception, prediction, communication, and common sense, both in terms of
`ConcaveOn ℝ`, `ConvexOn ℝ`, and `LinearMap` (`→ₗ[ℝ]`) on the probability distribution and
discrete Markov kernel sets (`{p | IsProbDist p}` and `{K | IsDiscreteMarkovKernel K}`), and in
terms of explicit $\mathrm{argmin}$ witnesses ($u^*, \bar u, \psi^*, \bar\psi, \psi^{**}$).

## Main definitions

- `jointExpectedLossLinearMap`, `condExpectedLossLinearMap`, `semidirectDistLeftLinearMap`,
  `semidirectDistRightLinearMap`, `predRiskKernelLinearMap`, `commPolicyExpectedLossLinearMap`,
  `commRiskLinearMap`, `valueOfCommunicationKernelLinearMap`, `pushforwardKernelLinearMap`.
- `stateExpectedLoss`, `IsOptimalStateAction`, `stateRisk`, `decisionDivergenceAction`,
  `decisionDivergence`: general decision-theoretic divergence $D_\ell(P, Q)$ (Lemma 4, Eq. `(22)`).
- `couplingKernels` ($\mathcal{M}(P_X, P_Y)$), `couplingDists` ($\Pi(P_X, P_Y)$),
  `valueOfCommonSense`, `valueOfCommonSenseKernel`, `valueOfPredictionKernel` (Proposition 3).

## Main results

- `concaveOn_jointRisk_of_bddBelow`, `concaveOn_jointRisk`: concavity of `jointRisk ℓ` in $P_{X,Y}$.
- `concaveOn_condPointwiseRisk`, `concaveOn_predRiskKernel`, `predRiskKernelLinearMap`:
  concavity of `predRiskKernel ℓ P_X` in $P_{Y|X}$ and $\mathbb{R}$-linearity in $P_X$.
- `commRiskLinearMap`, `concaveOn_commRisk`, `convexOn_commRisk`: $\mathbb{R}$-linearity of
  `commRisk ℓ` in $P_{X,Y}$.
- `IsOptimalStateAction.decisionDivergence_eq`, `decisionDivergenceAction_nonneg`,
  `decisionDivergence_nonneg`, `convexOn_decisionDivergence`: nonnegativity and convexity of
  $D_\ell(P, Q)$ in $P$.
- `concaveOn_valueOfPerceptionAndPredictionKernel`: concavity of perception together with
  prediction in $P_X$ for fixed $P_{Y|X}$.
- `concaveOn_valueOfCommunicationKernel_right`, `valueOfCommunicationKernelLinearMap`:
  concavity of communication value in $P_{Y|X}$ for fixed $P_X$ and $\mathbb{R}$-linearity in $P_X$.
- `convex_couplingKernels`, `convex_couplingDists`, `constKernel_mem_couplingKernels`,
  `prodDist_mem_couplingDists`, `exists_two_distinct_couplingKernels`,
  `convexOn_valueOfCommonSense_couplingDists`, `convexOn_valueOfCommonSense_couplingKernels`,
  `valueOfPredictionKernel_eq_sum_decisionDivergence`,
  `convexOn_valueOfPrediction_couplingKernels`: convexity of common sense and prediction on the
  nonempty coupling sets $\mathcal{M}(P_X, P_Y)$ and $\Pi(P_X, P_Y)$.

## Source correspondence

- `arxiv.tex` (`arXiv:2601.06077v2`, Section 4):
  - Lemma 1: `jointExpectedLoss_le_combo_of_isOptimalJointAction`,
    `concaveOn_jointRisk_of_bddBelow`, `concaveOn_jointRisk`.
  - Lemma 2 (`\label{lm:R(X,Y|X)}`, Eqs. `(17)`–`(18)`): `concaveOn_condPointwiseRisk`,
    `concaveOn_predRiskKernel`, `predRiskKernelLinearMap`, `concaveOn_predRiskKernel_left`,
    `convexOn_predRiskKernel_left`.
  - Lemma 3 (`\label{lm:R(X,Y|X,Y)}`, Eqs. `(20)`–`(21)`): `commRiskLinearMap`,
    `IsPointwiseCommPolicy.commRiskLinearMap_eq`, `concaveOn_commRisk`, `convexOn_commRisk`.
  - Lemma 4 (`\label{lm:D_ell}`, Eq. `(22)`): `stateExpectedLoss`, `IsOptimalStateAction`,
    `stateRisk`, `decisionDivergenceAction`, `decisionDivergence`,
    `IsOptimalStateAction.decisionDivergence_eq`, `decisionDivergenceAction_nonneg`,
    `decisionDivergence_nonneg`, `convexOn_decisionDivergence`.
  - Proposition 1:
    `concaveOn_valueOfPerceptionAndPredictionKernel`.
  - Proposition 2: `concaveOn_valueOfCommunicationKernel_right`,
    `valueOfCommunicationKernelLinearMap`.
  - Proposition 3 (`\label{prop:vo_coms_pred}`, Eqs. `(24)`–`(26)`): `couplingKernels`,
    `couplingDists`, `convex_couplingKernels`, `convex_couplingDists`,
    `constKernel_mem_couplingKernels`, `prodDist_mem_couplingDists`,
    `exists_two_distinct_couplingKernels`, `valueOfCommonSense_eq_decisionDivergence`,
    `convexOn_valueOfCommonSense_couplingDists`, `convexOn_valueOfCommonSense_couplingKernels`,
    `valueOfPredictionKernel_eq_sum_decisionDivergence`,
    `convexOn_valueOfPrediction_couplingKernels`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2601_06077

open scoped BigOperators
open Finset Set
open InformationTheory (IsDiscreteMarkovKernel)
open PaperLib.Optimization.SimplexMixture (convex_isProbDist)
open ProbabilityTheory (IsProbDist isProbDist_iff)

variable {X Y Z U : Type*}

/-! ### Linearity of expected losses -/

/-- The expected loss $P_{X,Y} \mapsto \mathbb{E}_{P_{X,Y}}[\ell(X, Y, u)]$ of a fixed action
$u \in \mathsf{U}$ as an $\mathbb{R}$-linear functional of the joint distribution $P_{X,Y}$. -/
def jointExpectedLossLinearMap [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (u : U) :
    (X × Y → ℝ) →ₗ[ℝ] ℝ where
  toFun P := jointExpectedLoss ℓ P u
  map_add' P Q := by simp only [jointExpectedLoss_def, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c P := by
    simp only [jointExpectedLoss_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum,
      RingHom.id_apply]

@[simp]
lemma jointExpectedLossLinearMap_apply [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (u : U)
    (P : X × Y → ℝ) :
    jointExpectedLossLinearMap ℓ u P = jointExpectedLoss ℓ P u := rfl

lemma jointExpectedLoss_add [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P Q : X × Y → ℝ)
    (u : U) :
    jointExpectedLoss ℓ (P + Q) u = jointExpectedLoss ℓ P u + jointExpectedLoss ℓ Q u :=
  (jointExpectedLossLinearMap ℓ u).map_add P Q

lemma jointExpectedLoss_smul [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (c : ℝ)
    (P : X × Y → ℝ) (u : U) :
    jointExpectedLoss ℓ (c • P) u = c * jointExpectedLoss ℓ P u :=
  (jointExpectedLossLinearMap ℓ u).map_smul c P

/-- The conditional expected loss $P_{Y|X} \mapsto \mathbb{E}[\ell(x, Y, u) \mid X = x]$ for fixed
$x \in \mathsf{X}$ and $u \in \mathsf{U}$ as an $\mathbb{R}$-linear functional of $P_{Y|X}$. -/
def condExpectedLossLinearMap [Fintype Y] (ℓ : X → Y → U → ℝ) (x : X) (u : U) :
    (X → Y → ℝ) →ₗ[ℝ] ℝ where
  toFun K := condExpectedLoss ℓ K x u
  map_add' K₁ K₂ := by simp only [condExpectedLoss_def, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c K := by
    simp only [condExpectedLoss_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum,
      RingHom.id_apply]

@[simp]
lemma condExpectedLossLinearMap_apply [Fintype Y] (ℓ : X → Y → U → ℝ) (x : X) (u : U)
    (K : X → Y → ℝ) :
    condExpectedLossLinearMap ℓ x u K = condExpectedLoss ℓ K x u := rfl

lemma condExpectedLoss_add [Fintype Y] (ℓ : X → Y → U → ℝ) (K₁ K₂ : X → Y → ℝ) (x : X) (u : U) :
    condExpectedLoss ℓ (K₁ + K₂) x u =
      condExpectedLoss ℓ K₁ x u + condExpectedLoss ℓ K₂ x u :=
  (condExpectedLossLinearMap ℓ x u).map_add K₁ K₂

lemma condExpectedLoss_smul [Fintype Y] (ℓ : X → Y → U → ℝ) (c : ℝ) (K : X → Y → ℝ)
    (x : X) (u : U) :
    condExpectedLoss ℓ (c • K) x u = c * condExpectedLoss ℓ K x u :=
  (condExpectedLossLinearMap ℓ x u).map_smul c K

/-- For a fixed transition kernel $P_{Y|X}$, $P_X \mapsto P_X P_{Y|X}$ is $\mathbb{R}$-linear. -/
def semidirectDistLeftLinearMap (K : X → Y → ℝ) : (X → ℝ) →ₗ[ℝ] (X × Y → ℝ) where
  toFun P_X := semidirectDist P_X K
  map_add' P₁ P₂ := by ext z; simp [semidirectDist_apply, add_mul]
  map_smul' c P_X := by ext z; simp [semidirectDist_apply, mul_assoc]

@[simp]
lemma semidirectDistLeftLinearMap_apply (K : X → Y → ℝ) (P_X : X → ℝ) :
    semidirectDistLeftLinearMap K P_X = semidirectDist P_X K := rfl

lemma semidirectDist_add_left (P₁ P₂ : X → ℝ) (K : X → Y → ℝ) :
    semidirectDist (P₁ + P₂) K = semidirectDist P₁ K + semidirectDist P₂ K :=
  (semidirectDistLeftLinearMap K).map_add P₁ P₂

lemma semidirectDist_smul_left (c : ℝ) (P_X : X → ℝ) (K : X → Y → ℝ) :
    semidirectDist (c • P_X) K = c • semidirectDist P_X K :=
  (semidirectDistLeftLinearMap K).map_smul c P_X

/-- For a fixed marginal $P_X$, $P_{Y|X} \mapsto P_X P_{Y|X}$ is $\mathbb{R}$-linear. -/
def semidirectDistRightLinearMap (P_X : X → ℝ) : (X → Y → ℝ) →ₗ[ℝ] (X × Y → ℝ) where
  toFun K := semidirectDist P_X K
  map_add' K₁ K₂ := by ext z; simp [semidirectDist_apply, mul_add]
  map_smul' c K := by ext z; simp [semidirectDist_apply, mul_left_comm]

@[simp]
lemma semidirectDistRightLinearMap_apply (P_X : X → ℝ) (K : X → Y → ℝ) :
    semidirectDistRightLinearMap P_X K = semidirectDist P_X K := rfl

lemma semidirectDist_add_right (P_X : X → ℝ) (K₁ K₂ : X → Y → ℝ) :
    semidirectDist P_X (K₁ + K₂) = semidirectDist P_X K₁ + semidirectDist P_X K₂ :=
  (semidirectDistRightLinearMap P_X).map_add K₁ K₂

lemma semidirectDist_smul_right (P_X : X → ℝ) (c : ℝ) (K : X → Y → ℝ) :
    semidirectDist P_X (c • K) = c • semidirectDist P_X K :=
  (semidirectDistRightLinearMap P_X).map_smul c K

/-! ### Concavity of the blind joint risk $\mathbb{E}[\ell(X, Y, u^*)]$ in $P_{X,Y}$ -/

/-- $\mathrm{argmin}$-witness concavity inequality: for optimal actions $u_0^*$ at $P_0$ and
$u_1^*$ at $P_1$, any action $u_{ab} \in \mathsf{U}$, and $a, b \ge 0$,
$a\,\mathbb{E}_{P_0}[\ell(X, Y, u_0^*)] + b\,\mathbb{E}_{P_1}[\ell(X, Y, u_1^*)]
\le \mathbb{E}_{a P_0 + b P_1}[\ell(X, Y, u_{ab})]$. -/
theorem jointExpectedLoss_le_combo_of_isOptimalJointAction [Fintype X] [Fintype Y]
    {ℓ : X → Y → U → ℝ} {P₀ P₁ : X × Y → ℝ} {u₀ u₁ : U} (u_ab : U)
    (hu₀ : IsOptimalJointAction ℓ P₀ u₀) (hu₁ : IsOptimalJointAction ℓ P₁ u₁)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * jointExpectedLoss ℓ P₀ u₀ + b * jointExpectedLoss ℓ P₁ u₁ ≤
      jointExpectedLoss ℓ (a • P₀ + b • P₁) u_ab := by
  rw [jointExpectedLoss_add, jointExpectedLoss_smul, jointExpectedLoss_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hu₀ u_ab) ha)
    (mul_le_mul_of_nonneg_left (hu₁ u_ab) hb)

/-- Bounded-below concavity of `jointRisk ℓ`: `jointRisk ℓ` is concave on any convex set $s$ on
which $\{P \mapsto \mathbb{E}_P[\ell(X, Y, u)]\}_{u \in \mathsf{U}}$ is pointwise bounded below. -/
theorem concaveOn_jointRisk_of_bddBelow [Fintype X] [Fintype Y] [Nonempty U]
    (ℓ : X → Y → U → ℝ) {s : Set (X × Y → ℝ)} (hs : Convex ℝ s)
    (hbdd : ∀ P ∈ s, BddBelow (Set.range (jointExpectedLoss ℓ P))) :
    ConcaveOn ℝ s (jointRisk ℓ) := by
  refine ⟨hs, fun P₀ hP₀ P₁ hP₁ a b ha hb _ ↦ ?_⟩
  rw [jointRisk_def]
  refine le_ciInf fun u ↦ ?_
  rw [jointExpectedLoss_add, jointExpectedLoss_smul, jointExpectedLoss_smul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (ciInf_le (hbdd P₀ hP₀) u) ha)
    (mul_le_mul_of_nonneg_left (ciInf_le (hbdd P₁ hP₁) u) hb)

lemma bddBelow_range_jointExpectedLoss [Fintype X] [Fintype Y] [Finite U]
    (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ) :
    BddBelow (Set.range (jointExpectedLoss ℓ P)) :=
  (Set.finite_range (jointExpectedLoss ℓ P)).bddBelow

/-- On a finite nonempty action space, `jointRisk ℓ` is concave on the whole vector space of
joint weight functions $P : \mathsf{X} \times \mathsf{Y} \to \mathbb{R}$. -/
theorem concaveOn_jointRisk_univ [Fintype X] [Fintype Y] [Finite U] [Nonempty U]
    (ℓ : X → Y → U → ℝ) :
    ConcaveOn ℝ Set.univ (jointRisk ℓ) :=
  concaveOn_jointRisk_of_bddBelow ℓ convex_univ fun P _ ↦ bddBelow_range_jointExpectedLoss ℓ P

/-- $\mathbb{E}[\ell(X, Y, u^*)]$ is concave in the joint distribution $P_{X,Y}$ on
`{P | IsProbDist P}`. -/
theorem concaveOn_jointRisk [Fintype X] [Fintype Y] [Finite U] [Nonempty U]
    (ℓ : X → Y → U → ℝ) :
    ConcaveOn ℝ {P : X × Y → ℝ | IsProbDist P} (jointRisk ℓ) :=
  concaveOn_jointRisk_of_bddBelow ℓ convex_isProbDist
    fun P _ ↦ bddBelow_range_jointExpectedLoss ℓ P

/-! ### Concavity in $P_{Y|X}$ and linearity in $P_X$ of $\mathbb{E}[\ell(X, Y, \psi^*(X))]$ -/

/-- Pointwise $\mathrm{argmin}$-witness concavity inequality for conditional expected loss. -/
theorem condExpectedLoss_le_combo_of_isPointwiseCondPolicy [Fintype Y]
    {ℓ : X → Y → U → ℝ} {K₀ K₁ : X → Y → ℝ} {psi₀ psi₁ : X → U} (psi_ab : X → U)
    (hpsi₀ : IsPointwiseCondPolicy ℓ K₀ psi₀) (hpsi₁ : IsPointwiseCondPolicy ℓ K₁ psi₁)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : X) :
    a * condExpectedLoss ℓ K₀ x (psi₀ x) + b * condExpectedLoss ℓ K₁ x (psi₁ x) ≤
      condExpectedLoss ℓ (a • K₀ + b • K₁) x (psi_ab x) := by
  rw [condExpectedLoss_add, condExpectedLoss_smul, condExpectedLoss_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hpsi₀ x (psi_ab x)) ha)
    (mul_le_mul_of_nonneg_left (hpsi₁ x (psi_ab x)) hb)

/-- $\mathrm{argmin}$-witness concavity inequality in $P_{Y|X}$: for a fixed nonnegative marginal
$P_X$, optimal conditional policies $\psi_0^*, \psi_1^*$ for $K_0, K_1$, any policy
$\psi_{ab} : \mathsf{X} \to \mathsf{U}$, and $a, b \ge 0$,
$a\,\mathbb{E}_{P_X K_0}[\ell(X, Y, \psi_0^*(X))] +
b\,\mathbb{E}_{P_X K_1}[\ell(X, Y, \psi_1^*(X))]
\le \mathbb{E}_{P_X (a K_0 + b K_1)}[\ell(X, Y, \psi_{ab}(X))]$. -/
theorem policyExpectedLoss_semidirectDist_le_combo_of_isPointwiseCondPolicy
    [Fintype X] [Fintype Y] {ℓ : X → Y → U → ℝ} {P_X : X → ℝ} (hX : ∀ x, 0 ≤ P_X x)
    {K₀ K₁ : X → Y → ℝ} {psi₀ psi₁ : X → U} (psi_ab : X → U)
    (hpsi₀ : IsPointwiseCondPolicy ℓ K₀ psi₀) (hpsi₁ : IsPointwiseCondPolicy ℓ K₁ psi₁)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * policyExpectedLoss ℓ (semidirectDist P_X K₀) psi₀ +
        b * policyExpectedLoss ℓ (semidirectDist P_X K₁) psi₁ ≤
      policyExpectedLoss ℓ (semidirectDist P_X (a • K₀ + b • K₁)) psi_ab := by
  rw [policyExpectedLoss_semidirectDist, policyExpectedLoss_semidirectDist,
    policyExpectedLoss_semidirectDist, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  have h_pt := condExpectedLoss_le_combo_of_isPointwiseCondPolicy psi_ab hpsi₀ hpsi₁ ha hb x
  have h_mul := mul_le_mul_of_nonneg_left h_pt (hX x)
  linarith

/-- Pointwise conditional Bayes risk $\inf_{u \in \mathsf{U}} \mathbb{E}[\ell(x, Y, u) \mid X = x]$
is concave in $P_{Y|X}$ on any convex set of kernels where conditional expected losses are bounded
below. -/
theorem concaveOn_condPointwiseRisk_of_bddBelow [Fintype Y] [Nonempty U]
    (ℓ : X → Y → U → ℝ) (x : X) {s : Set (X → Y → ℝ)} (hs : Convex ℝ s)
    (hbdd : ∀ K ∈ s, BddBelow (Set.range (condExpectedLoss ℓ K x))) :
    ConcaveOn ℝ s (fun K ↦ condPointwiseRisk ℓ K x) := by
  refine ⟨hs, fun K₀ hK₀ K₁ hK₁ a b ha hb _ ↦ ?_⟩
  dsimp only
  rw [condPointwiseRisk_def]
  refine le_ciInf fun u ↦ ?_
  rw [condExpectedLoss_add, condExpectedLoss_smul, condExpectedLoss_smul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (ciInf_le (hbdd K₀ hK₀) u) ha)
    (mul_le_mul_of_nonneg_left (ciInf_le (hbdd K₁ hK₁) u) hb)

lemma bddBelow_range_condExpectedLoss [Fintype Y] [Finite U]
    (ℓ : X → Y → U → ℝ) (K : X → Y → ℝ) (x : X) :
    BddBelow (Set.range (condExpectedLoss ℓ K x)) :=
  (Set.finite_range (condExpectedLoss ℓ K x)).bddBelow

/-- For each $x \in \mathsf{X}$, $\min_{u \in \mathsf{U}} \mathbb{E}[\ell(x, Y, u) \mid X = x]$ is
concave in $P_{Y|X}$ on `{K | IsDiscreteMarkovKernel K}`. -/
theorem concaveOn_condPointwiseRisk [Fintype Y] [Finite U] [Nonempty U]
    (ℓ : X → Y → U → ℝ) (x : X) :
    ConcaveOn ℝ {K : X → Y → ℝ | IsDiscreteMarkovKernel K}
      (fun K ↦ condPointwiseRisk ℓ K x) :=
  concaveOn_condPointwiseRisk_of_bddBelow ℓ x convex_isDiscreteMarkovKernel
    fun K _ ↦ bddBelow_range_condExpectedLoss ℓ K x

/-- Helper: a nonnegative weighted sum of concave functions on a convex set $s$ is concave. -/
private lemma concaveOn_sum_mul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype X] {s : Set E} (hs : Convex ℝ s) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    {f : X → E → ℝ} (hf : ∀ x, ConcaveOn ℝ s (f x)) :
    ConcaveOn ℝ s (fun z ↦ ∑ x : X, w x * f x z) := by
  refine ⟨hs, fun z₀ hz₀ z₁ hz₁ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  have hx := (hf x).2 hz₀ hz₁ ha hb hab
  simp only [smul_eq_mul] at hx
  have h_mul := mul_le_mul_of_nonneg_left hx (hw x)
  linarith

/-- Helper: a nonnegative weighted sum of convex functions on a convex set $s$ is convex. -/
private lemma convexOn_sum_mul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype X] {s : Set E} (hs : Convex ℝ s) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    {f : X → E → ℝ} (hf : ∀ x, ConvexOn ℝ s (f x)) :
    ConvexOn ℝ s (fun z ↦ ∑ x : X, w x * f x z) := by
  refine ⟨hs, fun z₀ hz₀ z₁ hz₁ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  have hx := (hf x).2 hz₀ hz₁ ha hb hab
  simp only [smul_eq_mul] at hx
  have h_mul := mul_le_mul_of_nonneg_left hx (hw x)
  linarith

/-- For a fixed marginal $P_X$ with $P_X(x) \ge 0$, $\mathbb{E}[\ell(X, Y, \psi^*(X))]$ is
concave in $P_{Y|X}$ on `{K | IsDiscreteMarkovKernel K}`. -/
theorem concaveOn_predRiskKernel [Fintype X] [Fintype Y] [Finite U] [Nonempty U]
    (ℓ : X → Y → U → ℝ) {P_X : X → ℝ} (hX : ∀ x, 0 ≤ P_X x) :
    ConcaveOn ℝ {K : X → Y → ℝ | IsDiscreteMarkovKernel K} (predRiskKernel ℓ P_X) :=
  concaveOn_sum_mul convex_isDiscreteMarkovKernel hX (concaveOn_condPointwiseRisk ℓ)

/-- For a fixed transition kernel $P_{Y|X}$, $P_X \mapsto \mathbb{E}[\ell(X, Y, \psi^*(X))]$ is
an $\mathbb{R}$-linear functional of $P_X$. -/
def predRiskKernelLinearMap [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (K : X → Y → ℝ) :
    (X → ℝ) →ₗ[ℝ] ℝ where
  toFun P_X := predRiskKernel ℓ P_X K
  map_add' P₁ P₂ := by simp only [predRiskKernel_def, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c P_X := by
    simp only [predRiskKernel_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum,
      RingHom.id_apply]

@[simp]
lemma predRiskKernelLinearMap_apply [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (K : X → Y → ℝ) (P_X : X → ℝ) :
    predRiskKernelLinearMap ℓ K P_X = predRiskKernel ℓ P_X K := rfl

lemma predRiskKernel_add_left [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (P₁ P₂ : X → ℝ) (K : X → Y → ℝ) :
    predRiskKernel ℓ (P₁ + P₂) K = predRiskKernel ℓ P₁ K + predRiskKernel ℓ P₂ K :=
  (predRiskKernelLinearMap ℓ K).map_add P₁ P₂

lemma predRiskKernel_smul_left [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (c : ℝ) (P_X : X → ℝ) (K : X → Y → ℝ) :
    predRiskKernel ℓ (c • P_X) K = c * predRiskKernel ℓ P_X K :=
  (predRiskKernelLinearMap ℓ K).map_smul c P_X

/-- $\mathrm{argmin}$-witness linearity identity: for any pointwise optimal conditional policy
$\psi^*$ for $K$, `predRiskKernelLinearMap ℓ K P_X` equals
`policyExpectedLoss ℓ (semidirectDist P_X K) psi_star`. -/
theorem IsPointwiseCondPolicy.predRiskKernelLinearMap_apply_eq [Fintype X] [Fintype Y]
    {ℓ : X → Y → U → ℝ} {K : X → Y → ℝ} {psi_star : X → U}
    (hpsi : IsPointwiseCondPolicy ℓ K psi_star) (P_X : X → ℝ) :
    predRiskKernelLinearMap ℓ K P_X = policyExpectedLoss ℓ (semidirectDist P_X K) psi_star :=
  hpsi.predRiskKernel_eq

/-- For a fixed transition kernel $P_{Y|X}$, $P_X \mapsto \mathbb{E}[\ell(X, Y, \psi^*(X))]$ is
concave on `{P_X | IsProbDist P_X}`. -/
theorem concaveOn_predRiskKernel_left [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (K : X → Y → ℝ) :
    ConcaveOn ℝ {P_X : X → ℝ | IsProbDist P_X} (fun P_X ↦ predRiskKernel ℓ P_X K) :=
  (predRiskKernelLinearMap ℓ K).concaveOn convex_isProbDist

/-- For a fixed transition kernel $P_{Y|X}$, $P_X \mapsto \mathbb{E}[\ell(X, Y, \psi^*(X))]$ is
convex on `{P_X | IsProbDist P_X}`. -/
theorem convexOn_predRiskKernel_left [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (K : X → Y → ℝ) :
    ConvexOn ℝ {P_X : X → ℝ | IsProbDist P_X} (fun P_X ↦ predRiskKernel ℓ P_X K) :=
  (predRiskKernelLinearMap ℓ K).convexOn convex_isProbDist

/-! ### Linearity of $\mathbb{E}[\ell(X, Y, \psi^{**}(X, Y))]$ in $P_{X,Y}$ -/

/-- The expected loss $P_{X,Y} \mapsto \mathbb{E}_{P_{X,Y}}[\ell(X, Y, \psi(X, Y))]$ of a fixed
communication policy $\psi : \mathsf{X} \times \mathsf{Y} \to \mathsf{U}$ as an $\mathbb{R}$-linear
functional of $P_{X,Y}$. -/
def commPolicyExpectedLossLinearMap [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (ψ : X × Y → U) : (X × Y → ℝ) →ₗ[ℝ] ℝ where
  toFun P := commPolicyExpectedLoss ℓ P ψ
  map_add' P Q := by
    simp only [commPolicyExpectedLoss_def, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c P := by
    simp only [commPolicyExpectedLoss_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum,
      RingHom.id_apply]

@[simp]
lemma commPolicyExpectedLossLinearMap_apply [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (ψ : X × Y → U) (P : X × Y → ℝ) :
    commPolicyExpectedLossLinearMap ℓ ψ P = commPolicyExpectedLoss ℓ P ψ := rfl

/-- The full-communication minimum expected loss
$P_{X,Y} \mapsto \sum_{(x,y)} P_{X,Y}(x, y) \inf_{u \in \mathsf{U}} \ell(x, y, u)$ as an
$\mathbb{R}$-linear functional of $P_{X,Y}$. -/
def commRiskLinearMap [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) :
    (X × Y → ℝ) →ₗ[ℝ] ℝ where
  toFun P := commRisk ℓ P
  map_add' P Q := by simp only [commRisk_def, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c P := by
    simp only [commRisk_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, RingHom.id_apply]

@[simp]
lemma commRiskLinearMap_apply [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ) :
    commRiskLinearMap ℓ P = commRisk ℓ P := rfl

lemma commRisk_add [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P Q : X × Y → ℝ) :
    commRisk ℓ (P + Q) = commRisk ℓ P + commRisk ℓ Q :=
  (commRiskLinearMap ℓ).map_add P Q

lemma commRisk_smul [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (c : ℝ) (P : X × Y → ℝ) :
    commRisk ℓ (c • P) = c * commRisk ℓ P :=
  (commRiskLinearMap ℓ).map_smul c P

/-- For any pointwise optimal communication policy $\psi^{**}$, `commRiskLinearMap ℓ` coincides
with `commPolicyExpectedLossLinearMap ℓ psi_comm`. -/
theorem IsPointwiseCommPolicy.commRiskLinearMap_eq [Fintype X] [Fintype Y]
    {ℓ : X → Y → U → ℝ} {psi_comm : X × Y → U} (hpsi : IsPointwiseCommPolicy ℓ psi_comm) :
    commRiskLinearMap ℓ = commPolicyExpectedLossLinearMap ℓ psi_comm := by
  ext P; exact hpsi.commRisk_eq P

/-- By $\mathbb{R}$-linearity, `commRisk ℓ` is concave on `{P | IsProbDist P}`. -/
theorem concaveOn_commRisk [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) :
    ConcaveOn ℝ {P : X × Y → ℝ | IsProbDist P} (commRisk ℓ) :=
  (commRiskLinearMap ℓ).concaveOn convex_isProbDist

/-- By $\mathbb{R}$-linearity, `commRisk ℓ` is convex on `{P | IsProbDist P}`. -/
theorem convexOn_commRisk [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) :
    ConvexOn ℝ {P : X × Y → ℝ | IsProbDist P} (commRisk ℓ) :=
  (commRiskLinearMap ℓ).convexOn convex_isProbDist

/-! ### Decision-theoretic divergence $D_\ell(P, Q)$ -/

/-- Expected loss $\mathbb{E}_P[\ell_Z(Z, u)] = \sum_{z \in \mathsf{Z}} P(z) \ell_Z(z, u)$ of an
action $u \in \mathsf{U}$ under a distribution $P$ on $\mathsf{Z}$. -/
def stateExpectedLoss [Fintype Z] (ℓ_Z : Z → U → ℝ) (P : Z → ℝ) (u : U) : ℝ :=
  ∑ z : Z, P z * ℓ_Z z u

lemma stateExpectedLoss_def [Fintype Z] (ℓ_Z : Z → U → ℝ) (P : Z → ℝ) (u : U) :
    stateExpectedLoss ℓ_Z P u = ∑ z : Z, P z * ℓ_Z z u := rfl

/-- The expected loss $P \mapsto \mathbb{E}_P[\ell_Z(Z, u)]$ as an $\mathbb{R}$-linear functional
of $P$. -/
def stateExpectedLossLinearMap [Fintype Z] (ℓ_Z : Z → U → ℝ) (u : U) :
    (Z → ℝ) →ₗ[ℝ] ℝ where
  toFun P := stateExpectedLoss ℓ_Z P u
  map_add' P Q := by simp only [stateExpectedLoss, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c P := by
    simp only [stateExpectedLoss, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum,
      RingHom.id_apply]

@[simp]
lemma stateExpectedLossLinearMap_apply [Fintype Z] (ℓ_Z : Z → U → ℝ) (u : U) (P : Z → ℝ) :
    stateExpectedLossLinearMap ℓ_Z u P = stateExpectedLoss ℓ_Z P u := rfl

lemma stateExpectedLoss_add [Fintype Z] (ℓ_Z : Z → U → ℝ) (P Q : Z → ℝ) (u : U) :
    stateExpectedLoss ℓ_Z (P + Q) u = stateExpectedLoss ℓ_Z P u + stateExpectedLoss ℓ_Z Q u :=
  (stateExpectedLossLinearMap ℓ_Z u).map_add P Q

lemma stateExpectedLoss_smul [Fintype Z] (ℓ_Z : Z → U → ℝ) (c : ℝ) (P : Z → ℝ) (u : U) :
    stateExpectedLoss ℓ_Z (c • P) u = c * stateExpectedLoss ℓ_Z P u :=
  (stateExpectedLossLinearMap ℓ_Z u).map_smul c P

/-- $u_P \in \mathrm{argmin}_{u \in \mathsf{U}} \mathbb{E}_P[\ell_Z(Z, u)]$ is an optimal action
under distribution $P$ on $\mathsf{Z}$. -/
def IsOptimalStateAction [Fintype Z] (ℓ_Z : Z → U → ℝ) (P : Z → ℝ) (u_P : U) : Prop :=
  ∀ u : U, stateExpectedLoss ℓ_Z P u_P ≤ stateExpectedLoss ℓ_Z P u

/-- Minimum achievable expected loss $\inf_{u \in \mathsf{U}} \mathbb{E}_P[\ell_Z(Z, u)]$ under
distribution $P$ on $\mathsf{Z}$. -/
def stateRisk [Fintype Z] (ℓ_Z : Z → U → ℝ) (P : Z → ℝ) : ℝ :=
  ⨅ u : U, stateExpectedLoss ℓ_Z P u

/-- When $u_P$ is optimal for $P$, `stateRisk ℓ_Z P` equals `stateExpectedLoss ℓ_Z P u_P`. -/
theorem IsOptimalStateAction.stateRisk_eq [Fintype Z] {ℓ_Z : Z → U → ℝ} {P : Z → ℝ} {u_P : U}
    (hu : IsOptimalStateAction ℓ_Z P u_P) :
    stateRisk ℓ_Z P = stateExpectedLoss ℓ_Z P u_P := by
  have : Nonempty U := ⟨u_P⟩
  have hbdd : BddBelow (Set.range (stateExpectedLoss ℓ_Z P)) := by
    refine ⟨stateExpectedLoss ℓ_Z P u_P, ?_⟩
    rintro _ ⟨u, rfl⟩; exact hu u
  exact le_antisymm (ciInf_le hbdd u_P) (le_ciInf hu)

/-- Bounded-below concavity of `stateRisk ℓ_Z`: `stateRisk ℓ_Z` is concave on any convex set $s$
where state expected losses are pointwise bounded below. -/
theorem concaveOn_stateRisk_of_bddBelow [Fintype Z] [Nonempty U]
    (ℓ_Z : Z → U → ℝ) {s : Set (Z → ℝ)} (hs : Convex ℝ s)
    (hbdd : ∀ P ∈ s, BddBelow (Set.range (stateExpectedLoss ℓ_Z P))) :
    ConcaveOn ℝ s (stateRisk ℓ_Z) := by
  refine ⟨hs, fun P₀ hP₀ P₁ hP₁ a b ha hb _ ↦ ?_⟩
  rw [stateRisk]
  refine le_ciInf fun u ↦ ?_
  rw [stateExpectedLoss_add, stateExpectedLoss_smul, stateExpectedLoss_smul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (ciInf_le (hbdd P₀ hP₀) u) ha)
    (mul_le_mul_of_nonneg_left (ciInf_le (hbdd P₁ hP₁) u) hb)

lemma bddBelow_range_stateExpectedLoss [Fintype Z] [Finite U] (ℓ_Z : Z → U → ℝ) (P : Z → ℝ) :
    BddBelow (Set.range (stateExpectedLoss ℓ_Z P)) :=
  (Set.finite_range (stateExpectedLoss ℓ_Z P)).bddBelow

/-- On a finite nonempty action space, `stateRisk ℓ_Z` is concave on `{P | IsProbDist P}`. -/
theorem concaveOn_stateRisk [Fintype Z] [Finite U] [Nonempty U] (ℓ_Z : Z → U → ℝ) :
    ConcaveOn ℝ {P : Z → ℝ | IsProbDist P} (stateRisk ℓ_Z) :=
  concaveOn_stateRisk_of_bddBelow ℓ_Z convex_isProbDist
    fun P _ ↦ bddBelow_range_stateExpectedLoss ℓ_Z P

/-- Decision-theoretic divergence $D_\ell(P, Q) = \mathbb{E}_P[\ell_Z(Z, u_Q)] -
\mathbb{E}_P[\ell_Z(Z, u_P)]$ with explicit optimal action witnesses $u_P, u_Q$. -/
def decisionDivergenceAction [Fintype Z] (ℓ_Z : Z → U → ℝ) (P : Z → ℝ) (u_P u_Q : U) : ℝ :=
  stateExpectedLoss ℓ_Z P u_Q - stateExpectedLoss ℓ_Z P u_P

/-- Decision-theoretic divergence $D_\ell(P, Q) = \mathbb{E}_P[\ell_Z(Z, u_Q)] -
\inf_{u \in \mathsf{U}} \mathbb{E}_P[\ell_Z(Z, u)]$ as a functional of $P$ for fixed $u_Q$. -/
def decisionDivergence [Fintype Z] (ℓ_Z : Z → U → ℝ) (P : Z → ℝ) (u_Q : U) : ℝ :=
  stateExpectedLoss ℓ_Z P u_Q - stateRisk ℓ_Z P

/-- When $u_P \in \mathrm{argmin}_{u \in \mathsf{U}} \mathbb{E}_P[\ell_Z(Z, u)]$,
`decisionDivergence ℓ_Z P u_Q` equals `decisionDivergenceAction ℓ_Z P u_P u_Q`. -/
theorem IsOptimalStateAction.decisionDivergence_eq [Fintype Z] {ℓ_Z : Z → U → ℝ} {P : Z → ℝ}
    {u_P : U} (hu_P : IsOptimalStateAction ℓ_Z P u_P) (u_Q : U) :
    decisionDivergence ℓ_Z P u_Q = decisionDivergenceAction ℓ_Z P u_P u_Q := by
  rw [decisionDivergence, decisionDivergenceAction, hu_P.stateRisk_eq]

/-- The decision-theoretic divergence $D_\ell(P, Q)$ with optimal witness $u_P$ is always
nonnegative. -/
theorem decisionDivergenceAction_nonneg [Fintype Z] {ℓ_Z : Z → U → ℝ} {P : Z → ℝ}
    {u_P : U} (hu_P : IsOptimalStateAction ℓ_Z P u_P) (u_Q : U) :
    0 ≤ decisionDivergenceAction ℓ_Z P u_P u_Q :=
  sub_nonneg.mpr (hu_P u_Q)

/-- For finite action spaces, the decision-theoretic divergence `decisionDivergence ℓ_Z P u_Q` is
always nonnegative. -/
theorem decisionDivergence_nonneg [Fintype Z] [Finite U]
    (ℓ_Z : Z → U → ℝ) (P : Z → ℝ) (u_Q : U) :
    0 ≤ decisionDivergence ℓ_Z P u_Q :=
  sub_nonneg.mpr (ciInf_le (bddBelow_range_stateExpectedLoss ℓ_Z P) u_Q)

/-- The action-witness decision-theoretic divergence vanishes on equal action arguments. -/
@[simp]
theorem decisionDivergenceAction_self [Fintype Z] (ℓ_Z : Z → U → ℝ) (P : Z → ℝ) (u_P : U) :
    decisionDivergenceAction ℓ_Z P u_P u_P = 0 :=
  sub_self _

/-- $\mathrm{argmin}$-witness convexity inequality for $D_\ell$: for fixed $u_Q \in \mathsf{U}$,
optimal actions $u_0$ at $P_0$ and $u_1$ at $P_1$, any action $u_{ab}$, and $a, b \ge 0$,
$D_\ell(a P_0 + b P_1; u_{ab}, u_Q) \le
a\,D_\ell(P_0; u_0, u_Q) + b\,D_\ell(P_1; u_1, u_Q)$. -/
theorem decisionDivergenceAction_combo_le_of_isOptimalStateAction [Fintype Z]
    {ℓ_Z : Z → U → ℝ} {P₀ P₁ : Z → ℝ} {u₀ u₁ : U} (u_ab u_Q : U)
    (hu₀ : IsOptimalStateAction ℓ_Z P₀ u₀) (hu₁ : IsOptimalStateAction ℓ_Z P₁ u₁)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    decisionDivergenceAction ℓ_Z (a • P₀ + b • P₁) u_ab u_Q ≤
      a * decisionDivergenceAction ℓ_Z P₀ u₀ u_Q +
        b * decisionDivergenceAction ℓ_Z P₁ u₁ u_Q := by
  simp only [decisionDivergenceAction, stateExpectedLoss_add, stateExpectedLoss_smul]
  have h₀ := mul_le_mul_of_nonneg_left (hu₀ u_ab) ha
  have h₁ := mul_le_mul_of_nonneg_left (hu₁ u_ab) hb
  linarith

/-- Bounded-below convexity of $D_\ell(\cdot, Q)$: $P \mapsto D_\ell(P, Q)$ is convex on any
convex set $s$ on which the state expected losses are bounded below. -/
theorem convexOn_decisionDivergence_of_bddBelow [Fintype Z] [Nonempty U]
    (ℓ_Z : Z → U → ℝ) (u_Q : U) {s : Set (Z → ℝ)} (hs : Convex ℝ s)
    (hbdd : ∀ P ∈ s, BddBelow (Set.range (stateExpectedLoss ℓ_Z P))) :
    ConvexOn ℝ s (fun P ↦ decisionDivergence ℓ_Z P u_Q) :=
  ((stateExpectedLossLinearMap ℓ_Z u_Q).convexOn hs).sub
    (concaveOn_stateRisk_of_bddBelow ℓ_Z hs hbdd)

/-- The decision-theoretic divergence $D_\ell(P, Q)$ is convex in $P$ on `{P | IsProbDist P}`
when $Q$ (and hence $u_Q$) is fixed. -/
theorem convexOn_decisionDivergence [Fintype Z] [Finite U] [Nonempty U]
    (ℓ_Z : Z → U → ℝ) (u_Q : U) :
    ConvexOn ℝ {P : Z → ℝ | IsProbDist P} (fun P ↦ decisionDivergence ℓ_Z P u_Q) :=
  convexOn_decisionDivergence_of_bddBelow ℓ_Z u_Q convex_isProbDist
    fun P _ ↦ bddBelow_range_stateExpectedLoss ℓ_Z P

/-! ### Concavity of the value of perception together with prediction in $P_X$ -/

/-- When $u^*$ is optimal for $P_X P_{Y|X}$ and $\psi^*$ is pointwise optimal for $P_{Y|X}$,
`valueOfPerceptionAndPredictionKernel ℓ P_X K` coincides with
`valueOfPerceptionAndPredictionPolicy ℓ (semidirectDist P_X K) u_star psi_star`. -/
theorem valueOfPerceptionAndPredictionKernel_eq_policy [Fintype X] [Fintype Y]
    {ℓ : X → Y → U → ℝ} {P_X : X → ℝ} {K : X → Y → ℝ} {u_star : U} {psi_star : X → U}
    (hu : IsOptimalJointAction ℓ (semidirectDist P_X K) u_star)
    (hpsi : IsPointwiseCondPolicy ℓ K psi_star) :
    valueOfPerceptionAndPredictionKernel ℓ P_X K =
      valueOfPerceptionAndPredictionPolicy ℓ (semidirectDist P_X K) u_star psi_star := by
  rw [valueOfPerceptionAndPredictionKernel_def, valueOfPerceptionAndPredictionPolicy_def,
    hu.jointRisk_eq, hpsi.predRiskKernel_eq]

/-- $\mathrm{argmin}$-witness concavity inequality in $P_X$: for fixed $P_{Y|X} = K$ and
$\psi^*$, optimal actions $u_0^*, u_1^*$ at $P_{X,0} K, P_{X,1} K$, any $u_{ab} \in \mathsf{U}$,
and $a, b \ge 0$, the value of perception together with prediction satisfies the concavity
inequality in $P_X$. -/
theorem valueOfPerceptionAndPredictionPolicy_le_combo [Fintype X] [Fintype Y]
    {ℓ : X → Y → U → ℝ} {P_X₀ P_X₁ : X → ℝ} {K : X → Y → ℝ} {u₀ u₁ : U} (u_ab : U)
    (psi_star : X → U)
    (hu₀ : IsOptimalJointAction ℓ (semidirectDist P_X₀ K) u₀)
    (hu₁ : IsOptimalJointAction ℓ (semidirectDist P_X₁ K) u₁)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * valueOfPerceptionAndPredictionPolicy ℓ (semidirectDist P_X₀ K) u₀ psi_star +
        b * valueOfPerceptionAndPredictionPolicy ℓ (semidirectDist P_X₁ K) u₁ psi_star ≤
      valueOfPerceptionAndPredictionPolicy ℓ
        (semidirectDist (a • P_X₀ + b • P_X₁) K) u_ab psi_star := by
  simp only [valueOfPerceptionAndPredictionPolicy_def, policyExpectedLoss_semidirectDist]
  have h_joint : a * jointExpectedLoss ℓ (semidirectDist P_X₀ K) u₀ +
      b * jointExpectedLoss ℓ (semidirectDist P_X₁ K) u₁ ≤
      jointExpectedLoss ℓ (semidirectDist (a • P_X₀ + b • P_X₁) K) u_ab := by
    rw [semidirectDist_add_left, semidirectDist_smul_left, semidirectDist_smul_left]
    exact jointExpectedLoss_le_combo_of_isOptimalJointAction u_ab hu₀ hu₁ ha hb
  have h_pred : ∑ x : X, (a • P_X₀ + b • P_X₁) x * condExpectedLoss ℓ K x (psi_star x) =
      a * ∑ x : X, P_X₀ x * condExpectedLoss ℓ K x (psi_star x) +
        b * ∑ x : X, P_X₁ x * condExpectedLoss ℓ K x (psi_star x) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
      mul_assoc, ← mul_sum]
  linarith

/-- For a fixed transition kernel $K$, $P_X \mapsto \inf_{u \in \mathsf{U}}
\mathbb{E}_{P_X K}[\ell(X, Y, u)]$ is concave on any convex set $s \subseteq (\mathsf{X} \to
\mathbb{R})$. -/
theorem concaveOn_jointRisk_semidirectDist_left [Fintype X] [Fintype Y] [Finite U] [Nonempty U]
    (ℓ : X → Y → U → ℝ) (K : X → Y → ℝ) {s : Set (X → ℝ)} (hs : Convex ℝ s) :
    ConcaveOn ℝ s (fun P_X ↦ jointRisk ℓ (semidirectDist P_X K)) :=
  ((concaveOn_jointRisk_univ ℓ).comp_linearMap (semidirectDistLeftLinearMap K)).subset
    (subset_univ s) hs

/-- The value of perception together with prediction is concave in $P_X$ on
`{P_X | IsProbDist P_X}` for a fixed transition kernel $P_{Y|X}$. -/
theorem concaveOn_valueOfPerceptionAndPredictionKernel [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : X → Y → U → ℝ) (K : X → Y → ℝ) :
    ConcaveOn ℝ {P_X : X → ℝ | IsProbDist P_X}
      (fun P_X ↦ valueOfPerceptionAndPredictionKernel ℓ P_X K) :=
  (concaveOn_jointRisk_semidirectDist_left ℓ K convex_isProbDist).sub
    (convexOn_predRiskKernel_left ℓ K)

/-! ### Concavity in $P_{Y|X}$ and linearity in $P_X$ of the value of communication -/

/-- When $\psi^*$ is pointwise optimal for $P_{Y|X}$ and $\psi^{**}$ is pointwise optimal for
$\ell$, `valueOfCommunicationKernel ℓ P_X K` coincides with
`valueOfCommunicationPolicy ℓ (semidirectDist P_X K) psi_star psi_comm`. -/
theorem valueOfCommunicationKernel_eq_policy [Fintype X] [Fintype Y]
    {ℓ : X → Y → U → ℝ} (P_X : X → ℝ) {K : X → Y → ℝ} {psi_star : X → U}
    {psi_comm : X × Y → U} (hpsi_star : IsPointwiseCondPolicy ℓ K psi_star)
    (hpsi_comm : IsPointwiseCommPolicy ℓ psi_comm) :
    valueOfCommunicationKernel ℓ P_X K =
      valueOfCommunicationPolicy ℓ (semidirectDist P_X K) psi_star psi_comm := by
  rw [valueOfCommunicationKernel_def, valueOfCommunicationPolicy_def, hpsi_star.predRiskKernel_eq,
    hpsi_comm.commRisk_eq]

/-- $\mathrm{argmin}$-witness concavity inequality in $P_{Y|X}$: for fixed nonnegative $P_X$,
pointwise optimal conditional policies $\psi_0^*, \psi_1^*$ for $K_0, K_1$, any
$\psi_{ab} : \mathsf{X} \to \mathsf{U}$, any $\psi^{**}$, and $a, b \ge 0$, the value of
communication satisfies the concavity inequality in $P_{Y|X}$. -/
theorem valueOfCommunicationPolicy_le_combo_right [Fintype X] [Fintype Y]
    {ℓ : X → Y → U → ℝ} {P_X : X → ℝ} (hX : ∀ x, 0 ≤ P_X x)
    {K₀ K₁ : X → Y → ℝ} {psi₀ psi₁ : X → U} (psi_ab : X → U) (psi_comm : X × Y → U)
    (hpsi₀ : IsPointwiseCondPolicy ℓ K₀ psi₀) (hpsi₁ : IsPointwiseCondPolicy ℓ K₁ psi₁)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * valueOfCommunicationPolicy ℓ (semidirectDist P_X K₀) psi₀ psi_comm +
        b * valueOfCommunicationPolicy ℓ (semidirectDist P_X K₁) psi₁ psi_comm ≤
      valueOfCommunicationPolicy ℓ (semidirectDist P_X (a • K₀ + b • K₁)) psi_ab psi_comm := by
  simp only [valueOfCommunicationPolicy_def]
  have h_pred :=
    policyExpectedLoss_semidirectDist_le_combo_of_isPointwiseCondPolicy hX psi_ab hpsi₀ hpsi₁ ha hb
  have h_comm : commPolicyExpectedLoss ℓ (semidirectDist P_X (a • K₀ + b • K₁)) psi_comm =
      a * commPolicyExpectedLoss ℓ (semidirectDist P_X K₀) psi_comm +
        b * commPolicyExpectedLoss ℓ (semidirectDist P_X K₁) psi_comm := by
    rw [semidirectDist_add_right, semidirectDist_smul_right, semidirectDist_smul_right,
      ← commPolicyExpectedLossLinearMap_apply, map_add, map_smul, map_smul,
      commPolicyExpectedLossLinearMap_apply, commPolicyExpectedLossLinearMap_apply,
      smul_eq_mul, smul_eq_mul]
  linarith

/-- For a fixed marginal $P_X$ with $P_X(x) \ge 0$, the value of communication is concave in
$P_{Y|X}$ on `{K | IsDiscreteMarkovKernel K}`. -/
theorem concaveOn_valueOfCommunicationKernel_right [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : X → Y → U → ℝ) {P_X : X → ℝ} (hX : ∀ x, 0 ≤ P_X x) :
    ConcaveOn ℝ {K : X → Y → ℝ | IsDiscreteMarkovKernel K}
      (valueOfCommunicationKernel ℓ P_X) := by
  have h_comm : ConvexOn ℝ {K : X → Y → ℝ | IsDiscreteMarkovKernel K}
      (fun K ↦ commRisk ℓ (semidirectDist P_X K)) :=
    ((commRiskLinearMap ℓ).comp (semidirectDistRightLinearMap P_X)).convexOn
      convex_isDiscreteMarkovKernel
  exact (concaveOn_predRiskKernel ℓ hX).sub h_comm

/-- For a fixed transition kernel $P_{Y|X}$, the value of communication as an
$\mathbb{R}$-linear functional of $P_X$. -/
def valueOfCommunicationKernelLinearMap [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (K : X → Y → ℝ) : (X → ℝ) →ₗ[ℝ] ℝ :=
  predRiskKernelLinearMap ℓ K - (commRiskLinearMap ℓ).comp (semidirectDistLeftLinearMap K)

@[simp]
lemma valueOfCommunicationKernelLinearMap_apply [Fintype X] [Fintype Y]
    (ℓ : X → Y → U → ℝ) (K : X → Y → ℝ) (P_X : X → ℝ) :
    valueOfCommunicationKernelLinearMap ℓ K P_X = valueOfCommunicationKernel ℓ P_X K := rfl

lemma valueOfCommunicationKernel_add_left [Fintype X] [Fintype Y]
    (ℓ : X → Y → U → ℝ) (P₁ P₂ : X → ℝ) (K : X → Y → ℝ) :
    valueOfCommunicationKernel ℓ (P₁ + P₂) K =
      valueOfCommunicationKernel ℓ P₁ K + valueOfCommunicationKernel ℓ P₂ K :=
  (valueOfCommunicationKernelLinearMap ℓ K).map_add P₁ P₂

lemma valueOfCommunicationKernel_smul_left [Fintype X] [Fintype Y]
    (ℓ : X → Y → U → ℝ) (c : ℝ) (P_X : X → ℝ) (K : X → Y → ℝ) :
    valueOfCommunicationKernel ℓ (c • P_X) K = c * valueOfCommunicationKernel ℓ P_X K :=
  (valueOfCommunicationKernelLinearMap ℓ K).map_smul c P_X

/-- By $\mathbb{R}$-linearity in $P_X$, `fun P_X ↦ valueOfCommunicationKernel ℓ P_X K` is
concave on `{P_X | IsProbDist P_X}` for any fixed transition kernel $K$. -/
theorem concaveOn_valueOfCommunicationKernel_left [Fintype X] [Fintype Y]
    (ℓ : X → Y → U → ℝ) (K : X → Y → ℝ) :
    ConcaveOn ℝ {P_X : X → ℝ | IsProbDist P_X}
      (fun P_X ↦ valueOfCommunicationKernel ℓ P_X K) :=
  (valueOfCommunicationKernelLinearMap ℓ K).concaveOn convex_isProbDist

/-- By $\mathbb{R}$-linearity in $P_X$, `fun P_X ↦ valueOfCommunicationKernel ℓ P_X K` is
convex on `{P_X | IsProbDist P_X}` for any fixed transition kernel $K$. -/
theorem convexOn_valueOfCommunicationKernel_left [Fintype X] [Fintype Y]
    (ℓ : X → Y → U → ℝ) (K : X → Y → ℝ) :
    ConvexOn ℝ {P_X : X → ℝ | IsProbDist P_X}
      (fun P_X ↦ valueOfCommunicationKernel ℓ P_X K) :=
  (valueOfCommunicationKernelLinearMap ℓ K).convexOn convex_isProbDist

/-! ### Convexity of common sense and prediction over coupling distributions -/

/-- The pushforward marginal $P_{Y|X} \mapsto P_{Y|X} \circ P_X$ as an $\mathbb{R}$-linear map for
a fixed marginal $P_X$. -/
def pushforwardKernelLinearMap [Fintype X] (P_X : X → ℝ) :
    (X → Y → ℝ) →ₗ[ℝ] (Y → ℝ) where
  toFun K := pushforwardKernel P_X K
  map_add' K₁ K₂ := by
    ext y; simp only [pushforwardKernel_apply, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c K := by
    ext y
    simp only [pushforwardKernel_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← mul_sum,
      RingHom.id_apply]

@[simp]
lemma pushforwardKernelLinearMap_apply [Fintype X] (P_X : X → ℝ) (K : X → Y → ℝ) :
    pushforwardKernelLinearMap P_X K = pushforwardKernel P_X K := rfl

/-- The set of coupling discrete Markov kernels
$\mathcal{M}(P_X, P_Y) = \{P_{Y|X} \mid \mathrm{IsDiscreteMarkovKernel}\ P_{Y|X} \land
P_{Y|X} \circ P_X = P_Y\}$. -/
def couplingKernels [Fintype X] [Fintype Y] (P_X : X → ℝ) (P_Y : Y → ℝ) : Set (X → Y → ℝ) :=
  {K : X → Y → ℝ | IsDiscreteMarkovKernel K ∧ pushforwardKernel P_X K = P_Y}

@[simp]
lemma mem_couplingKernels_iff [Fintype X] [Fintype Y] {P_X : X → ℝ} {P_Y : Y → ℝ}
    {K : X → Y → ℝ} :
    K ∈ couplingKernels P_X P_Y ↔
      IsDiscreteMarkovKernel K ∧ pushforwardKernel P_X K = P_Y := Iff.rfl

/-- The set of joint distributions $\Pi(P_X, P_Y) = \{P_X P_{Y|X} \mid P_{Y|X} \in \mathcal{M}\}$
induced by $P_X$ and $\mathcal{M}(P_X, P_Y)$. -/
def couplingDists [Fintype X] [Fintype Y] (P_X : X → ℝ) (P_Y : Y → ℝ) : Set (X × Y → ℝ) :=
  (semidirectDist P_X) '' couplingKernels P_X P_Y

@[simp]
lemma mem_couplingDists_iff [Fintype X] [Fintype Y] {P_X : X → ℝ} {P_Y : Y → ℝ}
    {P : X × Y → ℝ} :
    P ∈ couplingDists P_X P_Y ↔
      ∃ K ∈ couplingKernels P_X P_Y, semidirectDist P_X K = P := Iff.rfl

/-- The constant transition kernel $K(x, y) = P_Y(y)$ belongs to $\mathcal{M}(P_X, P_Y)$
whenever $P_X$ sums to $1$ and $P_Y$ is a probability distribution. -/
theorem constKernel_mem_couplingKernels [Fintype X] [Fintype Y] {P_X : X → ℝ}
    (hX : ∑ x : X, P_X x = 1) {P_Y : Y → ℝ} (hY : IsProbDist P_Y) :
    (fun _ : X ↦ P_Y) ∈ couplingKernels P_X P_Y := by
  refine ⟨fun _ ↦ hY, ?_⟩
  ext y
  simp [pushforwardKernel_apply, ← sum_mul, hX]

/-- The independent product distribution $P_X P_Y$ belongs to $\Pi(P_X, P_Y)$ whenever $P_X$
sums to $1$ and $P_Y$ is a probability distribution. -/
theorem prodDist_mem_couplingDists [Fintype X] [Fintype Y] {P_X : X → ℝ}
    (hX : ∑ x : X, P_X x = 1) {P_Y : Y → ℝ} (hY : IsProbDist P_Y) :
    prodDist P_X P_Y ∈ couplingDists P_X P_Y :=
  ⟨fun _ : X ↦ P_Y, constKernel_mem_couplingKernels hX hY, rfl⟩

/-- Non-vacuity of the coupling kernel and coupling distribution sets on $\mathrm{Fin}\ 2$: for the
uniform binary marginals $P_X = P_Y = (1/2, 1/2)$, both $\mathcal{M}(P_X, P_Y)$ and
$\Pi(P_X, P_Y)$ contain at least two distinct elements. -/
theorem exists_two_distinct_couplingKernels :
    ∃ (P_X P_Y : Fin 2 → ℝ) (K₀ K₁ : Fin 2 → Fin 2 → ℝ),
      IsProbDist P_X ∧ IsProbDist P_Y ∧
      K₀ ∈ couplingKernels P_X P_Y ∧ K₁ ∈ couplingKernels P_X P_Y ∧ K₀ ≠ K₁ ∧
      semidirectDist P_X K₀ ∈ couplingDists P_X P_Y ∧
      semidirectDist P_X K₁ ∈ couplingDists P_X P_Y ∧
      semidirectDist P_X K₀ ≠ semidirectDist P_X K₁ := by
  let P₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hP₀ : IsProbDist P₀ :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  let K₀ : Fin 2 → Fin 2 → ℝ := fun _ ↦ P₀
  let K₁ : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = y then 1 else 0
  have hK₀ : K₀ ∈ couplingKernels P₀ P₀ := constKernel_mem_couplingKernels hP₀.sum_eq_one hP₀
  have hK₁ : K₁ ∈ couplingKernels P₀ P₀ := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · refine isProbDist_iff.mpr ⟨fun y ↦ ?_, ?_⟩
      · dsimp only [K₁]
        split_ifs <;> norm_num
      · fin_cases x <;> rw [Fin.sum_univ_two] <;> norm_num [K₁]
    · ext y
      fin_cases y <;> rw [pushforwardKernel_apply, Fin.sum_univ_two] <;> norm_num [P₀, K₁]
  have hne_K : K₀ ≠ K₁ := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    norm_num [K₀, K₁, P₀] at h00
  have hne_P : semidirectDist P₀ K₀ ≠ semidirectDist P₀ K₁ := by
    intro heq
    have h00 := congrFun heq (0, 0)
    norm_num [semidirectDist_apply, K₀, K₁, P₀] at h00
  exact ⟨P₀, P₀, K₀, K₁, hP₀, hP₀, hK₀, hK₁, hne_K, ⟨K₀, hK₀, rfl⟩, ⟨K₁, hK₁, rfl⟩, hne_P⟩

/-- The coupling kernel set $\mathcal{M}(P_X, P_Y)$ is convex. -/
theorem convex_couplingKernels [Fintype X] [Fintype Y] (P_X : X → ℝ) (P_Y : Y → ℝ) :
    Convex ℝ (couplingKernels P_X P_Y) := by
  intro K₁ hK₁ K₂ hK₂ a b ha hb hab
  refine ⟨convex_isDiscreteMarkovKernel hK₁.1 hK₂.1 ha hb hab, ?_⟩
  rw [← pushforwardKernelLinearMap_apply, map_add, map_smul, map_smul,
    pushforwardKernelLinearMap_apply, pushforwardKernelLinearMap_apply, hK₁.2, hK₂.2,
    ← add_smul, hab, one_smul]

/-- The coupling joint-distribution set $\Pi(P_X, P_Y)$ is convex. -/
theorem convex_couplingDists [Fintype X] [Fintype Y] (P_X : X → ℝ) (P_Y : Y → ℝ) :
    Convex ℝ (couplingDists P_X P_Y) :=
  (convex_couplingKernels P_X P_Y).linear_image (semidirectDistRightLinearMap P_X)

/-- Every $P_{X,Y} \in \Pi(P_X, P_Y)$ has first marginal $P_X$. -/
theorem marginalX_of_mem_couplingDists [Fintype X] [Fintype Y] {P_X : X → ℝ} {P_Y : Y → ℝ}
    {P : X × Y → ℝ} (hP : P ∈ couplingDists P_X P_Y) :
    marginalX P = P_X := by
  rcases hP with ⟨K, hK, rfl⟩
  exact marginalX_semidirectDist P_X hK.1

/-- Every $P_{X,Y} \in \Pi(P_X, P_Y)$ has second marginal $P_Y$. -/
theorem marginalY_of_mem_couplingDists [Fintype X] [Fintype Y] {P_X : X → ℝ} {P_Y : Y → ℝ}
    {P : X × Y → ℝ} (hP : P ∈ couplingDists P_X P_Y) :
    marginalY P = P_Y := by
  rcases hP with ⟨K, hK, rfl⟩
  exact (marginalY_semidirectDist P_X K).trans hK.2

/-- Every $P_{X,Y} \in \Pi(P_X, P_Y)$ has independent product distribution $P_X P_Y$. -/
theorem indepJointDist_of_mem_couplingDists [Fintype X] [Fintype Y] {P_X : X → ℝ} {P_Y : Y → ℝ}
    {P : X × Y → ℝ} (hP : P ∈ couplingDists P_X P_Y) :
    indepJointDist P = prodDist P_X P_Y := by
  rw [indepJointDist_def, marginalX_of_mem_couplingDists hP, marginalY_of_mem_couplingDists hP]

/-- When $P_X$ is a probability distribution, every element of $\Pi(P_X, P_Y)$ is a joint
probability distribution. -/
theorem couplingDists_subset_isProbDist [Fintype X] [Fintype Y] {P_X : X → ℝ}
    (hX : IsProbDist P_X) (P_Y : Y → ℝ) :
    couplingDists P_X P_Y ⊆ {P : X × Y → ℝ | IsProbDist P} := by
  rintro _ ⟨K, hK, rfl⟩
  exact isProbDist_semidirectDist hX hK.1

/-- An action $\bar u$ minimizing $\mathbb{E}_{P_X P_Y}[\ell(X, Y, u)]$ satisfies
`IsOptimalIndepAction ℓ P u_bar` for every $P \in \Pi(P_X, P_Y)$. -/
theorem isOptimalIndepAction_of_mem_couplingDists [Fintype X] [Fintype Y]
    {ℓ : X → Y → U → ℝ} {P_X : X → ℝ} {P_Y : Y → ℝ} {P : X × Y → ℝ}
    (hP : P ∈ couplingDists P_X P_Y) {u_bar : U}
    (hu_bar : IsOptimalJointAction ℓ (prodDist P_X P_Y) u_bar) :
    IsOptimalIndepAction ℓ P u_bar := by
  intro u
  rw [indepExpectedLoss_def, indepExpectedLoss_def, indepJointDist_of_mem_couplingDists hP]
  exact hu_bar u

/-- Value of common sense $\mathbb{E}_{P_{X,Y}}[\ell(X, Y, \bar u)] -
\inf_{u \in \mathsf{U}} \mathbb{E}_{P_{X,Y}}[\ell(X, Y, u)]$ as a functional of $P_{X,Y}$ for a
fixed action $\bar u$. -/
def valueOfCommonSense [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ)
    (u_bar : U) : ℝ :=
  jointExpectedLoss ℓ P u_bar - jointRisk ℓ P

/-- Value of common sense as a functional of the transition kernel $P_{Y|X}$ for fixed $P_X$ and
$\bar u$. -/
def valueOfCommonSenseKernel [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (P_X : X → ℝ) (K : X → Y → ℝ) (u_bar : U) : ℝ :=
  valueOfCommonSense ℓ (semidirectDist P_X K) u_bar

/-- When $u^*$ is optimal for $P_{X,Y}$, `valueOfCommonSense ℓ P u_bar` coincides with
`valueOfCommonSenseAction ℓ P u_bar u_star`. -/
theorem IsOptimalJointAction.valueOfCommonSense_eq [Fintype X] [Fintype Y]
    {ℓ : X → Y → U → ℝ} {P : X × Y → ℝ} (u_bar : U) {u_star : U}
    (hu_star : IsOptimalJointAction ℓ P u_star) :
    valueOfCommonSense ℓ P u_bar = valueOfCommonSenseAction ℓ P u_bar u_star := by
  rw [valueOfCommonSense, valueOfCommonSenseAction_def, hu_star.jointRisk_eq]

/-- $\mathrm{argmin}$-witness identity: the value of common sense equals
$D_\ell(P_{X,Y}, P_X P_Y)$ on $\mathsf{Z} = \mathsf{X} \times \mathsf{Y}$. -/
theorem valueOfCommonSenseAction_eq_decisionDivergenceAction [Fintype X] [Fintype Y]
    (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ) (u_bar u_star : U) :
    valueOfCommonSenseAction ℓ P u_bar u_star =
      decisionDivergenceAction (fun z : X × Y ↦ ℓ z.1 z.2) P u_star u_bar := rfl

/-- Risk-functional identity: the value of common sense equals $D_\ell(P_{X,Y}, P_X P_Y)$. -/
theorem valueOfCommonSense_eq_decisionDivergence [Fintype X] [Fintype Y]
    (ℓ : X → Y → U → ℝ) (P : X × Y → ℝ) (u_bar : U) :
    valueOfCommonSense ℓ P u_bar =
      decisionDivergence (fun z : X × Y ↦ ℓ z.1 z.2) P u_bar := rfl

/-- With $P_X$ and $P_Y$ fixed, the value of common sense is convex in $P_{X,Y}$ on
$\Pi(P_X, P_Y)$. -/
theorem convexOn_valueOfCommonSense_couplingDists [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : X → Y → U → ℝ) (P_X : X → ℝ) (P_Y : Y → ℝ) (u_bar : U) :
    ConvexOn ℝ (couplingDists P_X P_Y) (fun P ↦ valueOfCommonSense ℓ P u_bar) :=
  convexOn_decisionDivergence_of_bddBelow (fun z : X × Y ↦ ℓ z.1 z.2) u_bar
    (convex_couplingDists P_X P_Y)
    fun P _ ↦ bddBelow_range_stateExpectedLoss (fun z : X × Y ↦ ℓ z.1 z.2) P

/-- $\mathrm{argmin}$-witness convexity inequality for common sense: for fixed $P_X$ and $\bar u$,
optimal actions $u_0^*, u_1^*$ at $P_X K_0, P_X K_1$, any $u_{ab} \in \mathsf{U}$, and
$a, b \ge 0$, the value of common sense satisfies the convexity inequality in $P_{Y|X}$. -/
theorem valueOfCommonSenseAction_combo_le [Fintype X] [Fintype Y]
    {ℓ : X → Y → U → ℝ} (P_X : X → ℝ) {K₀ K₁ : X → Y → ℝ} {u₀ u₁ : U} (u_ab u_bar : U)
    (hu₀ : IsOptimalJointAction ℓ (semidirectDist P_X K₀) u₀)
    (hu₁ : IsOptimalJointAction ℓ (semidirectDist P_X K₁) u₁)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    valueOfCommonSenseAction ℓ (semidirectDist P_X (a • K₀ + b • K₁)) u_bar u_ab ≤
      a * valueOfCommonSenseAction ℓ (semidirectDist P_X K₀) u_bar u₀ +
        b * valueOfCommonSenseAction ℓ (semidirectDist P_X K₁) u_bar u₁ := by
  rw [semidirectDist_add_right, semidirectDist_smul_right, semidirectDist_smul_right]
  exact decisionDivergenceAction_combo_le_of_isOptimalStateAction u_ab u_bar hu₀ hu₁ ha hb

/-- For a fixed pair of $P_X$ and $P_Y$, the value of common sense is convex in $P_{Y|X}$ on
$\mathcal{M}(P_X, P_Y)$. -/
theorem convexOn_valueOfCommonSense_couplingKernels [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : X → Y → U → ℝ) (P_X : X → ℝ) (P_Y : Y → ℝ) (u_bar : U) :
    ConvexOn ℝ (couplingKernels P_X P_Y) (fun K ↦ valueOfCommonSenseKernel ℓ P_X K u_bar) := by
  have h_univ : ConvexOn ℝ Set.univ (fun P ↦ valueOfCommonSense ℓ P u_bar) :=
    convexOn_decisionDivergence_of_bddBelow (fun z : X × Y ↦ ℓ z.1 z.2) u_bar convex_univ
      fun P _ ↦ bddBelow_range_stateExpectedLoss (fun z : X × Y ↦ ℓ z.1 z.2) P
  exact (h_univ.comp_linearMap (semidirectDistRightLinearMap P_X)).subset
    (subset_univ _) (convex_couplingKernels P_X P_Y)

/-- Any policy $\bar\psi$ satisfying `IsPointwiseIndepPolicy ℓ P_Y psi_bar` satisfies
`IsOptimalIndepPolicy ℓ (semidirectDist P_X K) psi_bar` for every coupling kernel
$K \in \mathcal{M}(P_X, P_Y)$ when $P_X(x) \ge 0$. -/
theorem isOptimalIndepPolicy_of_mem_couplingKernels [Fintype X] [Fintype Y]
    {ℓ : X → Y → U → ℝ} {P_X : X → ℝ} (hX : ∀ x, 0 ≤ P_X x) {P_Y : Y → ℝ}
    {K : X → Y → ℝ} (hK : K ∈ couplingKernels P_X P_Y) {psi_bar : X → U}
    (hpsi_bar : IsPointwiseIndepPolicy ℓ P_Y psi_bar) :
    IsOptimalIndepPolicy ℓ (semidirectDist P_X K) psi_bar := by
  have h_mem : semidirectDist P_X K ∈ couplingDists P_X P_Y := ⟨K, hK, rfl⟩
  have h_Y : IsPointwiseIndepPolicy ℓ (marginalY (semidirectDist P_X K)) psi_bar := by
    rwa [marginalY_of_mem_couplingDists h_mem]
  have h_X : ∀ x, 0 ≤ marginalX (semidirectDist P_X K) x := by
    rw [marginalX_of_mem_couplingDists h_mem]; exact hX
  exact h_Y.isOptimalIndepPolicy h_X

/-- Value of prediction as a functional of $P_{Y|X}$ for fixed $P_X$ and perception-only policy
$\bar\psi$. -/
def valueOfPredictionKernel [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ)
    (P_X : X → ℝ) (K : X → Y → ℝ) (psi_bar : X → U) : ℝ :=
  policyExpectedLoss ℓ (semidirectDist P_X K) psi_bar - predRiskKernel ℓ P_X K

/-- When $\psi^*$ is pointwise optimal for $P_{Y|X}$, `valueOfPredictionKernel ℓ P_X K psi_bar`
coincides with `valueOfPredictionPolicy ℓ (semidirectDist P_X K) psi_bar psi_star`. -/
theorem IsPointwiseCondPolicy.valueOfPredictionKernel_eq [Fintype X] [Fintype Y]
    {ℓ : X → Y → U → ℝ} (P_X : X → ℝ) {K : X → Y → ℝ} (psi_bar : X → U) {psi_star : X → U}
    (hpsi_star : IsPointwiseCondPolicy ℓ K psi_star) :
    valueOfPredictionKernel ℓ P_X K psi_bar =
      valueOfPredictionPolicy ℓ (semidirectDist P_X K) psi_bar psi_star := by
  rw [valueOfPredictionKernel, valueOfPredictionPolicy_def, hpsi_star.predRiskKernel_eq]

/-- $\mathrm{argmin}$-witness decomposition: the value of prediction decomposes as
$\sum_{x \in \mathsf{X}} P_X(x) D_{\ell,x}(P_{Y|X=x}, P_Y)$. -/
theorem valueOfPredictionPolicy_semidirectDist_eq_sum_decisionDivergenceAction
    [Fintype X] [Fintype Y] (ℓ : X → Y → U → ℝ) (P_X : X → ℝ) (K : X → Y → ℝ)
    (psi_bar psi_star : X → U) :
    valueOfPredictionPolicy ℓ (semidirectDist P_X K) psi_bar psi_star =
      ∑ x : X, P_X x * decisionDivergenceAction (ℓ x) (K x) (psi_star x) (psi_bar x) := by
  rw [valueOfPredictionPolicy_def, policyExpectedLoss_semidirectDist,
    policyExpectedLoss_semidirectDist, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [decisionDivergenceAction, stateExpectedLoss, condExpectedLoss_def, mul_sub]

/-- Risk-functional decomposition: the value of prediction equals
$\sum_{x \in \mathsf{X}} P_X(x) D_{\ell,x}(P_{Y|X=x}, P_Y)$. -/
theorem valueOfPredictionKernel_eq_sum_decisionDivergence [Fintype X] [Fintype Y]
    (ℓ : X → Y → U → ℝ) (P_X : X → ℝ) (K : X → Y → ℝ) (psi_bar : X → U) :
    valueOfPredictionKernel ℓ P_X K psi_bar =
      ∑ x : X, P_X x * decisionDivergence (ℓ x) (K x) (psi_bar x) := by
  rw [valueOfPredictionKernel, policyExpectedLoss_semidirectDist, predRiskKernel_def,
    ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [decisionDivergence, stateExpectedLoss, stateRisk, condExpectedLoss_def,
    condPointwiseRisk_def, mul_sub]

/-- $\mathrm{argmin}$-witness convexity inequality for prediction: for fixed nonnegative $P_X$,
fixed $\bar\psi$, pointwise optimal conditional policies $\psi_0^*, \psi_1^*$ for $K_0, K_1$, any
$\psi_{ab} : \mathsf{X} \to \mathsf{U}$, and $a, b \ge 0$, the value of prediction satisfies the
convexity inequality in $P_{Y|X}$. -/
theorem valueOfPredictionPolicy_combo_le [Fintype X] [Fintype Y]
    {ℓ : X → Y → U → ℝ} {P_X : X → ℝ} (hX : ∀ x, 0 ≤ P_X x)
    {K₀ K₁ : X → Y → ℝ} {psi₀ psi₁ : X → U} (psi_ab psi_bar : X → U)
    (hpsi₀ : IsPointwiseCondPolicy ℓ K₀ psi₀) (hpsi₁ : IsPointwiseCondPolicy ℓ K₁ psi₁)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    valueOfPredictionPolicy ℓ (semidirectDist P_X (a • K₀ + b • K₁)) psi_bar psi_ab ≤
      a * valueOfPredictionPolicy ℓ (semidirectDist P_X K₀) psi_bar psi₀ +
        b * valueOfPredictionPolicy ℓ (semidirectDist P_X K₁) psi_bar psi₁ := by
  simp only [valueOfPredictionPolicy_semidirectDist_eq_sum_decisionDivergenceAction,
    mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  have h_pt := decisionDivergenceAction_combo_le_of_isOptimalStateAction
    (psi_ab x) (psi_bar x) (hpsi₀ x) (hpsi₁ x) ha hb
  have h_mul := mul_le_mul_of_nonneg_left h_pt (hX x)
  change P_X x * decisionDivergenceAction (ℓ x) (a • K₀ x + b • K₁ x) (psi_ab x) (psi_bar x) ≤ _
  linarith

/-- For each $x \in \mathsf{X}$ and fixed $u \in \mathsf{U}$, $K \mapsto D_{\ell,x}(K(x), P_Y)$ is
convex on any convex set $s \subseteq (\mathsf{X} \to \mathsf{Y} \to \mathbb{R})$. -/
theorem convexOn_decisionDivergence_eval [Fintype Y] [Finite U] [Nonempty U]
    (ℓ : X → Y → U → ℝ) (x : X) (u : U) {s : Set (X → Y → ℝ)} (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun K ↦ decisionDivergence (ℓ x) (K x) u) := by
  have h_univ : ConvexOn ℝ Set.univ (fun Q : Y → ℝ ↦ decisionDivergence (ℓ x) Q u) :=
    convexOn_decisionDivergence_of_bddBelow (ℓ x) u convex_univ
      fun Q _ ↦ bddBelow_range_stateExpectedLoss (ℓ x) Q
  exact (h_univ.comp_linearMap (LinearMap.proj x)).subset (subset_univ s) hs

/-- With $P_X$ ($P_X(x) \ge 0$) and $\bar\psi$ fixed, the value of prediction is convex in
$P_{Y|X}$ on `{K | IsDiscreteMarkovKernel K}`. -/
theorem convexOn_valueOfPrediction_isDiscreteMarkovKernel [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : X → Y → U → ℝ) {P_X : X → ℝ} (hX : ∀ x, 0 ≤ P_X x)
    (psi_bar : X → U) :
    ConvexOn ℝ {K : X → Y → ℝ | IsDiscreteMarkovKernel K}
      (fun K ↦ valueOfPredictionKernel ℓ P_X K psi_bar) := by
  have h_eq : (fun K ↦ valueOfPredictionKernel ℓ P_X K psi_bar) =
      fun K ↦ ∑ x : X, P_X x * decisionDivergence (ℓ x) (K x) (psi_bar x) := by
    ext K; exact valueOfPredictionKernel_eq_sum_decisionDivergence ℓ P_X K psi_bar
  rw [h_eq]
  exact convexOn_sum_mul convex_isDiscreteMarkovKernel hX
    fun x ↦ convexOn_decisionDivergence_eval ℓ x (psi_bar x) convex_isDiscreteMarkovKernel

/-- For a fixed pair of $P_X$ ($P_X(x) \ge 0$) and $P_Y$, the value of prediction is convex in
$P_{Y|X}$ on $\mathcal{M}(P_X, P_Y)$. -/
theorem convexOn_valueOfPrediction_couplingKernels [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : X → Y → U → ℝ) {P_X : X → ℝ} (hX : ∀ x, 0 ≤ P_X x)
    (P_Y : Y → ℝ) (psi_bar : X → U) :
    ConvexOn ℝ (couplingKernels P_X P_Y) (fun K ↦ valueOfPredictionKernel ℓ P_X K psi_bar) :=
  (convexOn_valueOfPrediction_isDiscreteMarkovKernel ℓ hX psi_bar).subset
    (fun _ hK ↦ hK.1) (convex_couplingKernels P_X P_Y)

end Papers.arxiv_2601_06077

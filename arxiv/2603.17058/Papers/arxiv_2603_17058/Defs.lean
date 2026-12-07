module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdis Rabbani, Navid Mojahed, Shima
   Nazari, "Asymmetric Nash Seeking via Best Response Maps: Global Linear Convergence and
   Robustness to Inexact Reaction Models", arXiv:2603.17058 (v1),
   https://arxiv.org/abs/2603.17058v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Kakutani
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Topology.Semicontinuity.Defs

import PaperLib.Optimization.GameTheory.ConcaveGame
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import TauCeti.Analysis.Calculus.Gradient

/-!
# Problem Formulation, Regularity Assumptions, and Projected Gradient--Best Response Operators

This module formalizes the game-theoretic formulation, standing regularity assumptions,
projected gradient--best response operators, and first-order convex calculus primitives for
`arXiv:2603.17058v1`:

- Decoupled two-player constrained games under asymmetric information, Player 1's best-response
  correspondence (`player1BestResponse`), simultaneous-move Nash equilibria (`IsNashEquilibrium`),
  the joint best-response correspondence (`jointBestResponse`), and single-valued reaction
  representations (`singletonCorrespondence`).
- The eight numbered regularity conditions on the feasible sets, Player 1's objective, and
  Player 2's best-response correspondence or single-valued reaction map (`IsCompactConvexFeasible`,
  `IsContConvexCostOn`, `IsRegularBestResponseOn`, `IsStronglyConvexDiffCostOn`,
  `IsCrossGradLipschitzOn`, `IsSingleValuedBestResponseOn`, `IsLipschitzBestResponseCorrOn`,
  `IsLipschitzBestResponseMapOn`, `IsOwnGradLipschitzOn`), together with the uniform inexact
  reaction error condition (`IsUniformApproxBestResponseOn`).
- Projected gradient--best response step and iterate operators (`partialGrad₁`, `effectiveGradOp`,
  `pgBrStep`, `pgBrIter₁`, `pgBrIter₂`) and convergence rate quantities (`monotonicityMargin`,
  `effectiveLipschitzConst`, `maxStepsize`, `contractionSq`, `contractionFactor`).
- Constrained first-order optimality (`mem_player1BestResponse_iff_inner_nonneg`) and gradient
  strong monotonicity (`inner_partialGrad₁_sub_ge`) for differentiable strongly convex sections.

## Main declarations

- `Papers.arxiv_2603_17058.player1BestResponse`,
  `Papers.arxiv_2603_17058.IsNashEquilibrium`,
  `Papers.arxiv_2603_17058.jointBestResponse`: asymmetric-information game equilibrium concepts.
- `Papers.arxiv_2603_17058.IsCompactConvexFeasible`,
  `Papers.arxiv_2603_17058.IsContConvexCostOn`,
  `Papers.arxiv_2603_17058.IsRegularBestResponseOn`,
  `Papers.arxiv_2603_17058.IsStronglyConvexDiffCostOn`,
  `Papers.arxiv_2603_17058.IsCrossGradLipschitzOn`,
  `Papers.arxiv_2603_17058.IsSingleValuedBestResponseOn`,
  `Papers.arxiv_2603_17058.IsLipschitzBestResponseCorrOn`,
  `Papers.arxiv_2603_17058.IsLipschitzBestResponseMapOn`,
  `Papers.arxiv_2603_17058.IsOwnGradLipschitzOn`,
  `Papers.arxiv_2603_17058.IsUniformApproxBestResponseOn`: regularity and approximation
  predicates.
- `Papers.arxiv_2603_17058.partialGrad₁`, `Papers.arxiv_2603_17058.effectiveGradOp`,
  `Papers.arxiv_2603_17058.pgBrStep`, `Papers.arxiv_2603_17058.pgBrIter₁`,
  `Papers.arxiv_2603_17058.pgBrIter₂`: projected gradient--best response dynamics.
- `Papers.arxiv_2603_17058.monotonicityMargin`,
  `Papers.arxiv_2603_17058.effectiveLipschitzConst`,
  `Papers.arxiv_2603_17058.maxStepsize`, `Papers.arxiv_2603_17058.contractionSq`,
  `Papers.arxiv_2603_17058.contractionFactor`: contraction margin, Lipschitz modulus, stepsize
  threshold, and contraction factor.

## Source correspondence

Anchored to `root.tex` (`arXiv:2603.17058v1`):

- Problem 1 (`root.tex:308`), Eq. (3) (`root.tex:359`):
  `player1BestResponse`, `player1BestResponse_def`, `singletonCorrespondence`,
  `singletonCorrespondence_def`.
- Definition 1 (`root.tex:317`), Section III product correspondence (`root.tex:369`):
  `IsNashEquilibrium`, `isNashEquilibrium_def`, `jointBestResponse`, `jointBestResponse_def`,
  `isNashEquilibrium_iff_mem_jointBestResponse`.
- Assumption A.1 (`root.tex:335`): `IsCompactConvexFeasible`, `isCompactConvexFeasible_def`.
- Assumption A.2 (`root.tex:340`): `IsContConvexCostOn`, `isContConvexCostOn_def`.
- Assumption A.3 (`root.tex:346`): `IsRegularBestResponseOn`, `isRegularBestResponseOn_def`.
- Assumption B.1 (`root.tex:385`): `IsStronglyConvexDiffCostOn`,
  `isStronglyConvexDiffCostOn_def`.
- Assumption B.2 (`root.tex:390`): `IsCrossGradLipschitzOn`,
  `isCrossGradLipschitzOn_def`.
- Assumption B.3 (`root.tex:399`): `IsSingleValuedBestResponseOn`,
  `isSingleValuedBestResponseOn_def`.
- Assumption B.4 (`root.tex:405`): `IsLipschitzBestResponseCorrOn`,
  `isLipschitzBestResponseCorrOn_def`, `IsLipschitzBestResponseMapOn`,
  `isLipschitzBestResponseMapOn_def`.
- Assumption C.1 (`root.tex:618`): `IsOwnGradLipschitzOn`, `isOwnGradLipschitzOn_def`.
- Eq. (8) (`root.tex:628`), Eq. (16) (`root.tex:896`): `partialGrad₁`, `partialGrad₁_def`,
  `effectiveGradOp`, `effectiveGradOp_def`, `pgBrStep`, `pgBrStep_def`, `pgBrIter₁`,
  `pgBrIter₂`, `pgBrIter₂_def`, `IsUniformApproxBestResponseOn`,
  `isUniformApproxBestResponseOn_def`, `monotonicityMargin`, `monotonicityMargin_def`,
  `effectiveLipschitzConst`, `effectiveLipschitzConst_def`, `maxStepsize`, `maxStepsize_def`,
  `contractionSq`, `contractionSq_def`, `contractionFactor`, `contractionFactor_def`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for boundary notes on the contraction
factor range in `LinearConvergence` and `Robustness`.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2603_17058

/-! ### Problem formulation and Nash equilibrium -/

section ProblemFormulation

variable {E₁ E₂ : Type*}

/-- Player 1's best-response correspondence $\mathrm{BR}_1(x_2) = \arg\min_{x_1 \in X_1}
J_1(x_1, x_2)$ assigning to each opponent action $x_2$ the set of points in $X_1$ minimizing
$x_1 \mapsto J_1(x_1, x_2)$ over $X_1$. -/
def player1BestResponse (X₁ : Set E₁) (J₁ : E₁ → E₂ → ℝ) (x₂ : E₂) : Set E₁ :=
  {x₁ ∈ X₁ | ∀ y₁ ∈ X₁, J₁ x₁ x₂ ≤ J₁ y₁ x₂}

/-- Definitional unfolding of `player1BestResponse`. -/
lemma player1BestResponse_def (X₁ : Set E₁) (J₁ : E₁ → E₂ → ℝ) (x₂ : E₂) :
    player1BestResponse X₁ J₁ x₂ = {x₁ ∈ X₁ | ∀ y₁ ∈ X₁, J₁ x₁ x₂ ≤ J₁ y₁ x₂} := by
  rfl

@[simp, grind =]
lemma mem_player1BestResponse_iff {X₁ : Set E₁} {J₁ : E₁ → E₂ → ℝ} {x₂ : E₂} {x₁ : E₁} :
    x₁ ∈ player1BestResponse X₁ J₁ x₂ ↔ x₁ ∈ X₁ ∧ ∀ y₁ ∈ X₁, J₁ x₁ x₂ ≤ J₁ y₁ x₂ := by
  rfl

/-- Every Player 1 best response belongs to the feasible set $X_1$. -/
lemma player1BestResponse_subset {X₁ : Set E₁} {J₁ : E₁ → E₂ → ℝ} {x₂ : E₂} :
    player1BestResponse X₁ J₁ x₂ ⊆ X₁ := by
  intro _ hx
  exact hx.1

/-- Player 1's best-response correspondence equals `GameTheory.argmaxOn` applied to the negated
cost $(x_2, x_1) \mapsto -J_1(x_1, x_2)$. -/
lemma player1BestResponse_eq_argmaxOn_neg (X₁ : Set E₁) (J₁ : E₁ → E₂ → ℝ) :
    player1BestResponse X₁ J₁ = GameTheory.argmaxOn X₁ (fun x₂ x₁ ↦ -J₁ x₁ x₂) := by
  ext x₂ x₁
  simp [neg_le_neg_iff]

/-- Singleton correspondence $x_1 \mapsto \{\mathrm{br}_2(x_1)\}$ associated with a single-valued
reaction map $\mathrm{br}_2 : E_1 \to E_2$. -/
def singletonCorrespondence (br₂ : E₁ → E₂) (x₁ : E₁) : Set E₂ :=
  {br₂ x₁}

/-- Definitional unfolding of `singletonCorrespondence`. -/
lemma singletonCorrespondence_def (br₂ : E₁ → E₂) (x₁ : E₁) :
    singletonCorrespondence br₂ x₁ = {br₂ x₁} := by
  rfl

@[simp, grind =]
lemma singletonCorrespondence_apply (br₂ : E₁ → E₂) (x₁ : E₁) :
    singletonCorrespondence br₂ x₁ = {br₂ x₁} := by
  rfl

/-- Membership in `singletonCorrespondence br₂ x₁` holds if and only if `x₂ = br₂ x₁`. -/
lemma mem_singletonCorrespondence_iff {br₂ : E₁ → E₂} {x₁ : E₁} {x₂ : E₂} :
    x₂ ∈ singletonCorrespondence br₂ x₁ ↔ x₂ = br₂ x₁ := by
  exact Set.mem_singleton_iff

/-- Simultaneous-move Nash equilibrium of the asymmetric-information two-player game on
$X_1 \times X_2$: a pair $p = (x_1^\star, x_2^\star) \in X_1 \times X_2$ such that $x_1^\star$
minimizes $J_1(\cdot, x_2^\star)$ over $X_1$ and $x_2^\star \in \mathrm{BR}_2(x_1^\star)$. -/
def IsNashEquilibrium (X₁ : Set E₁) (X₂ : Set E₂) (J₁ : E₁ → E₂ → ℝ) (BR₂ : E₁ → Set E₂)
    (p : E₁ × E₂) : Prop :=
  p.1 ∈ X₁ ∧ p.2 ∈ X₂ ∧ (∀ x₁ ∈ X₁, J₁ p.1 p.2 ≤ J₁ x₁ p.2) ∧ p.2 ∈ BR₂ p.1

/-- Definitional unfolding of `IsNashEquilibrium`. -/
lemma isNashEquilibrium_def (X₁ : Set E₁) (X₂ : Set E₂) (J₁ : E₁ → E₂ → ℝ)
    (BR₂ : E₁ → Set E₂) (p : E₁ × E₂) :
    IsNashEquilibrium X₁ X₂ J₁ BR₂ p =
      (p.1 ∈ X₁ ∧ p.2 ∈ X₂ ∧ (∀ x₁ ∈ X₁, J₁ p.1 p.2 ≤ J₁ x₁ p.2) ∧ p.2 ∈ BR₂ p.1) := by
  rfl

@[simp, grind =]
lemma isNashEquilibrium_iff {X₁ : Set E₁} {X₂ : Set E₂} {J₁ : E₁ → E₂ → ℝ}
    {BR₂ : E₁ → Set E₂} {p : E₁ × E₂} :
    IsNashEquilibrium X₁ X₂ J₁ BR₂ p ↔
      p.1 ∈ X₁ ∧ p.2 ∈ X₂ ∧ (∀ x₁ ∈ X₁, J₁ p.1 p.2 ≤ J₁ x₁ p.2) ∧ p.2 ∈ BR₂ p.1 := by
  rfl

/-- Characterization of `IsNashEquilibrium` in terms of `player1BestResponse`. -/
lemma isNashEquilibrium_iff_player1BestResponse {X₁ : Set E₁} {X₂ : Set E₂}
    {J₁ : E₁ → E₂ → ℝ} {BR₂ : E₁ → Set E₂} {p : E₁ × E₂} :
    IsNashEquilibrium X₁ X₂ J₁ BR₂ p ↔
      p.2 ∈ X₂ ∧ p.1 ∈ player1BestResponse X₁ J₁ p.2 ∧ p.2 ∈ BR₂ p.1 := by
  simp only [isNashEquilibrium_iff, mem_player1BestResponse_iff]
  tauto

/-- Joint best-response product correspondence $F(x_1, x_2) = \mathrm{BR}_1(x_2) \times
\mathrm{BR}_2(x_1)$ on $E_1 \times E_2$. -/
def jointBestResponse (X₁ : Set E₁) (J₁ : E₁ → E₂ → ℝ) (BR₂ : E₁ → Set E₂)
    (p : E₁ × E₂) : Set (E₁ × E₂) :=
  player1BestResponse X₁ J₁ p.2 ×ˢ BR₂ p.1

/-- Definitional unfolding of `jointBestResponse`. -/
lemma jointBestResponse_def (X₁ : Set E₁) (J₁ : E₁ → E₂ → ℝ) (BR₂ : E₁ → Set E₂)
    (p : E₁ × E₂) :
    jointBestResponse X₁ J₁ BR₂ p = player1BestResponse X₁ J₁ p.2 ×ˢ BR₂ p.1 := by
  rfl

@[simp, grind =]
lemma mem_jointBestResponse_iff {X₁ : Set E₁} {J₁ : E₁ → E₂ → ℝ} {BR₂ : E₁ → Set E₂}
    {p q : E₁ × E₂} :
    q ∈ jointBestResponse X₁ J₁ BR₂ p ↔
      q.1 ∈ player1BestResponse X₁ J₁ p.2 ∧ q.2 ∈ BR₂ p.1 := by
  exact Set.mem_prod

/-- When $\mathrm{BR}_2$ maps $X_1$ into subsets of $X_2$, Nash equilibria coincide with fixed
points $(x_1^\star, x_2^\star) \in X_1 \times X_2$ of `jointBestResponse`. -/
lemma isNashEquilibrium_iff_mem_jointBestResponse {X₁ : Set E₁} {X₂ : Set E₂}
    {J₁ : E₁ → E₂ → ℝ} {BR₂ : E₁ → Set E₂} (hBR₂_sub : ∀ x₁ ∈ X₁, BR₂ x₁ ⊆ X₂)
    {p : E₁ × E₂} :
    IsNashEquilibrium X₁ X₂ J₁ BR₂ p ↔
      p ∈ X₁ ×ˢ X₂ ∧ p ∈ jointBestResponse X₁ J₁ BR₂ p := by
  rw [isNashEquilibrium_iff_player1BestResponse, mem_jointBestResponse_iff, Set.mem_prod,
    mem_player1BestResponse_iff]
  refine ⟨fun ⟨hx₂, ⟨hx₁, hmin⟩, hbr₂⟩ ↦ ⟨⟨hx₁, hx₂⟩, ⟨hx₁, hmin⟩, hbr₂⟩,
    fun ⟨⟨hx₁, hx₂⟩, ⟨_, hmin⟩, hbr₂⟩ ↦ ⟨hBR₂_sub p.1 hx₁ hbr₂, ⟨hx₁, hmin⟩, hbr₂⟩⟩

/-- Specialization of `IsNashEquilibrium` to a single-valued reaction map $\mathrm{br}_2$ taking
values in $X_2$ on $X_1$. -/
lemma isNashEquilibrium_singletonCorrespondence_iff {X₁ : Set E₁} {X₂ : Set E₂}
    {J₁ : E₁ → E₂ → ℝ} {br₂ : E₁ → E₂} (hmaps : Set.MapsTo br₂ X₁ X₂) {p : E₁ × E₂} :
    IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) p ↔
      p.1 ∈ X₁ ∧ p.2 = br₂ p.1 ∧ ∀ x₁ ∈ X₁, J₁ p.1 (br₂ p.1) ≤ J₁ x₁ (br₂ p.1) := by
  rw [isNashEquilibrium_iff, singletonCorrespondence_apply, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx₁, _, hmin, hp₂⟩ ↦ ⟨hx₁, hp₂, fun x₁ hx₁' ↦ hp₂ ▸ hmin x₁ hx₁'⟩,
    fun ⟨hx₁, hp₂, hmin⟩ ↦ ⟨hx₁, hp₂ ▸ hmaps hx₁, fun x₁ hx₁' ↦ hp₂.symm ▸ hmin x₁ hx₁', hp₂⟩⟩

end ProblemFormulation

/-! ### Regularity assumptions and partial gradient operators -/

section AssumptionsAndOperators

/-- Feasible-set regularity condition: a subset $X \subseteq E$ is nonempty, convex over
$\mathbb{R}$, and compact. -/
def IsCompactConvexFeasible {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [SMul ℝ E]
    (X : Set E) : Prop :=
  X.Nonempty ∧ Convex ℝ X ∧ IsCompact X

/-- Definitional unfolding of `IsCompactConvexFeasible`. -/
lemma isCompactConvexFeasible_def {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [SMul ℝ E]
    (X : Set E) :
    IsCompactConvexFeasible X = (X.Nonempty ∧ Convex ℝ X ∧ IsCompact X) := by
  rfl

@[simp, grind =]
lemma isCompactConvexFeasible_iff {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [SMul ℝ E]
    {X : Set E} :
    IsCompactConvexFeasible X ↔ X.Nonempty ∧ Convex ℝ X ∧ IsCompact X := by
  rfl

/-- Continuity and slicewise convexity condition on Player 1's cost $J_1$: $J_1$ is jointly
continuous on $X_1 \times X_2$ and $x_1 \mapsto J_1(x_1, x_2)$ is convex on $X_1$ for every
$x_2 \in X_2$. -/
def IsContConvexCostOn {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    [AddCommMonoid E₁] [SMul ℝ E₁] (X₁ : Set E₁) (X₂ : Set E₂) (J₁ : E₁ → E₂ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry J₁) (X₁ ×ˢ X₂) ∧
    ∀ x₂ ∈ X₂, ConvexOn ℝ X₁ (fun x₁ ↦ J₁ x₁ x₂)

/-- Definitional unfolding of `IsContConvexCostOn`. -/
lemma isContConvexCostOn_def {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    [AddCommMonoid E₁] [SMul ℝ E₁] (X₁ : Set E₁) (X₂ : Set E₂) (J₁ : E₁ → E₂ → ℝ) :
    IsContConvexCostOn X₁ X₂ J₁ =
      (ContinuousOn (Function.uncurry J₁) (X₁ ×ˢ X₂) ∧
        ∀ x₂ ∈ X₂, ConvexOn ℝ X₁ (fun x₁ ↦ J₁ x₁ x₂)) := by
  rfl

@[simp, grind =]
lemma isContConvexCostOn_iff {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    [AddCommMonoid E₁] [SMul ℝ E₁] {X₁ : Set E₁} {X₂ : Set E₂} {J₁ : E₁ → E₂ → ℝ} :
    IsContConvexCostOn X₁ X₂ J₁ ↔
      ContinuousOn (Function.uncurry J₁) (X₁ ×ˢ X₂) ∧
        ∀ x₂ ∈ X₂, ConvexOn ℝ X₁ (fun x₁ ↦ J₁ x₁ x₂) := by
  rfl

/-- Set-valued regularity condition on Player 2's best-response correspondence: for every
$x_1 \in X_1$, $\mathrm{BR}_2(x_1)$ is a nonempty, convex, compact subset of $X_2$, and
$\mathrm{BR}_2$ is upper hemicontinuous on $X_1$. -/
def IsRegularBestResponseOn {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    [AddCommMonoid E₂] [SMul ℝ E₂] (X₁ : Set E₁) (X₂ : Set E₂) (BR₂ : E₁ → Set E₂) : Prop :=
  (∀ x₁ ∈ X₁, BR₂ x₁ ⊆ X₂ ∧ (BR₂ x₁).Nonempty ∧ Convex ℝ (BR₂ x₁) ∧ IsCompact (BR₂ x₁)) ∧
    UpperHemicontinuousOn BR₂ X₁

/-- Definitional unfolding of `IsRegularBestResponseOn`. -/
lemma isRegularBestResponseOn_def {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    [AddCommMonoid E₂] [SMul ℝ E₂] (X₁ : Set E₁) (X₂ : Set E₂) (BR₂ : E₁ → Set E₂) :
    IsRegularBestResponseOn X₁ X₂ BR₂ =
      ((∀ x₁ ∈ X₁, BR₂ x₁ ⊆ X₂ ∧ (BR₂ x₁).Nonempty ∧ Convex ℝ (BR₂ x₁) ∧ IsCompact (BR₂ x₁)) ∧
        UpperHemicontinuousOn BR₂ X₁) := by
  rfl

@[simp, grind =]
lemma isRegularBestResponseOn_iff {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    [AddCommMonoid E₂] [SMul ℝ E₂] {X₁ : Set E₁} {X₂ : Set E₂} {BR₂ : E₁ → Set E₂} :
    IsRegularBestResponseOn X₁ X₂ BR₂ ↔
      (∀ x₁ ∈ X₁, BR₂ x₁ ⊆ X₂ ∧ (BR₂ x₁).Nonempty ∧ Convex ℝ (BR₂ x₁) ∧ IsCompact (BR₂ x₁)) ∧
        UpperHemicontinuousOn BR₂ X₁ := by
  rfl

/-- Partial gradient $\nabla_{x_1} J_1(x_1, x_2)$ of Player 1's cost with respect to its own
decision variable $x_1$, holding $x_2$ fixed. -/
noncomputable def partialGrad₁ {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] (J₁ : E₁ → E₂ → ℝ) (x₁ : E₁) (x₂ : E₂) : E₁ :=
  gradient (fun y₁ ↦ J₁ y₁ x₂) x₁

/-- Definitional unfolding of `partialGrad₁`. -/
lemma partialGrad₁_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] (J₁ : E₁ → E₂ → ℝ) (x₁ : E₁) (x₂ : E₂) :
    partialGrad₁ J₁ x₁ x₂ = gradient (fun y₁ ↦ J₁ y₁ x₂) x₁ := by
  rfl

@[simp]
lemma partialGrad₁_eq_gradient {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] (J₁ : E₁ → E₂ → ℝ) (x₁ : E₁) (x₂ : E₂) :
    partialGrad₁ J₁ x₁ x₂ = gradient (fun y₁ ↦ J₁ y₁ x₂) x₁ := by
  rfl

/-- Differentiability and $\mu$-strong convexity condition on Player 1's cost $J_1$: $J_1$ is
jointly continuous on $X_1 \times X_2$, $\mu > 0$, and for every $x_2 \in X_2$ the slice
$x_1 \mapsto J_1(x_1, x_2)$ is Fréchet differentiable at every point of $X_1$ and $\mu$-strongly
convex on $X_1$. -/
def IsStronglyConvexDiffCostOn {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace E₂] (X₁ : Set E₁) (X₂ : Set E₂) (μ : ℝ) (J₁ : E₁ → E₂ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry J₁) (X₁ ×ˢ X₂) ∧
    0 < μ ∧
    (∀ x₂ ∈ X₂, ∀ x₁ ∈ X₁, DifferentiableAt ℝ (fun y₁ ↦ J₁ y₁ x₂) x₁) ∧
    ∀ x₂ ∈ X₂, StrongConvexOn X₁ μ (fun x₁ ↦ J₁ x₁ x₂)

/-- Definitional unfolding of `IsStronglyConvexDiffCostOn`. -/
lemma isStronglyConvexDiffCostOn_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace E₂] (X₁ : Set E₁) (X₂ : Set E₂) (μ : ℝ) (J₁ : E₁ → E₂ → ℝ) :
    IsStronglyConvexDiffCostOn X₁ X₂ μ J₁ =
      (ContinuousOn (Function.uncurry J₁) (X₁ ×ˢ X₂) ∧
        0 < μ ∧
        (∀ x₂ ∈ X₂, ∀ x₁ ∈ X₁, DifferentiableAt ℝ (fun y₁ ↦ J₁ y₁ x₂) x₁) ∧
        ∀ x₂ ∈ X₂, StrongConvexOn X₁ μ (fun x₁ ↦ J₁ x₁ x₂)) := by
  rfl

@[simp, grind =]
lemma isStronglyConvexDiffCostOn_iff {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace E₂] {X₁ : Set E₁} {X₂ : Set E₂} {μ : ℝ} {J₁ : E₁ → E₂ → ℝ} :
    IsStronglyConvexDiffCostOn X₁ X₂ μ J₁ ↔
      ContinuousOn (Function.uncurry J₁) (X₁ ×ˢ X₂) ∧
        0 < μ ∧
        (∀ x₂ ∈ X₂, ∀ x₁ ∈ X₁, DifferentiableAt ℝ (fun y₁ ↦ J₁ y₁ x₂) x₁) ∧
        ∀ x₂ ∈ X₂, StrongConvexOn X₁ μ (fun x₁ ↦ J₁ x₁ x₂) := by
  rfl

/-- Cross-dependence Lipschitz condition on $\nabla_{x_1} J_1$: $L_{12} \ge 0$ and for every
$x_1 \in X_1$ and $x_2, y_2 \in X_2$,
$\|\nabla_{x_1} J_1(x_1, x_2) - \nabla_{x_1} J_1(x_1, y_2)\| \le L_{12} \|x_2 - y_2\|$. -/
def IsCrossGradLipschitzOn {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [SeminormedAddCommGroup E₂] (X₁ : Set E₁) (X₂ : Set E₂) (L₁₂ : ℝ)
    (J₁ : E₁ → E₂ → ℝ) : Prop :=
  0 ≤ L₁₂ ∧
    ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, ∀ y₂ ∈ X₂,
      ‖partialGrad₁ J₁ x₁ x₂ - partialGrad₁ J₁ x₁ y₂‖ ≤ L₁₂ * ‖x₂ - y₂‖

/-- Definitional unfolding of `IsCrossGradLipschitzOn`. -/
lemma isCrossGradLipschitzOn_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [SeminormedAddCommGroup E₂] (X₁ : Set E₁) (X₂ : Set E₂) (L₁₂ : ℝ)
    (J₁ : E₁ → E₂ → ℝ) :
    IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁ =
      (0 ≤ L₁₂ ∧
        ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, ∀ y₂ ∈ X₂,
          ‖partialGrad₁ J₁ x₁ x₂ - partialGrad₁ J₁ x₁ y₂‖ ≤ L₁₂ * ‖x₂ - y₂‖) := by
  rfl

@[simp, grind =]
lemma isCrossGradLipschitzOn_iff {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [SeminormedAddCommGroup E₂] {X₁ : Set E₁} {X₂ : Set E₂} {L₁₂ : ℝ}
    {J₁ : E₁ → E₂ → ℝ} :
    IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁ ↔
      0 ≤ L₁₂ ∧
        ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, ∀ y₂ ∈ X₂,
          ‖partialGrad₁ J₁ x₁ x₂ - partialGrad₁ J₁ x₁ y₂‖ ≤ L₁₂ * ‖x₂ - y₂‖ := by
  rfl

/-- Single-valuedness condition on Player 2's best-response correspondence: for every $x_1 \in X_1$,
$\mathrm{BR}_2(x_1)$ is a singleton $\{x_2\}$ with $x_2 \in X_2$. -/
def IsSingleValuedBestResponseOn {E₁ E₂ : Type*} (X₁ : Set E₁) (X₂ : Set E₂)
    (BR₂ : E₁ → Set E₂) : Prop :=
  ∀ x₁ ∈ X₁, ∃ x₂ ∈ X₂, BR₂ x₁ = {x₂}

/-- Definitional unfolding of `IsSingleValuedBestResponseOn`. -/
lemma isSingleValuedBestResponseOn_def {E₁ E₂ : Type*} (X₁ : Set E₁) (X₂ : Set E₂)
    (BR₂ : E₁ → Set E₂) :
    IsSingleValuedBestResponseOn X₁ X₂ BR₂ = ∀ x₁ ∈ X₁, ∃ x₂ ∈ X₂, BR₂ x₁ = {x₂} := by
  rfl

@[simp, grind =]
lemma isSingleValuedBestResponseOn_iff {E₁ E₂ : Type*} {X₁ : Set E₁} {X₂ : Set E₂}
    {BR₂ : E₁ → Set E₂} :
    IsSingleValuedBestResponseOn X₁ X₂ BR₂ ↔ ∀ x₁ ∈ X₁, ∃ x₂ ∈ X₂, BR₂ x₁ = {x₂} := by
  rfl

/-- Lipschitz continuity condition on a correspondence $\mathrm{BR}_2$ over $X_1$ with constant
$L_2 \ge 0$: for all $x_1, y_1 \in X_1$, $x_2 \in \mathrm{BR}_2(x_1)$, and
$y_2 \in \mathrm{BR}_2(y_1)$, $\|x_2 - y_2\| \le L_2 \|x_1 - y_1\|$. -/
def IsLipschitzBestResponseCorrOn {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] (X₁ : Set E₁) (L₂ : ℝ) (BR₂ : E₁ → Set E₂) : Prop :=
  0 ≤ L₂ ∧
    ∀ x₁ ∈ X₁, ∀ y₁ ∈ X₁, ∀ x₂ ∈ BR₂ x₁, ∀ y₂ ∈ BR₂ y₁, ‖x₂ - y₂‖ ≤ L₂ * ‖x₁ - y₁‖

/-- Definitional unfolding of `IsLipschitzBestResponseCorrOn`. -/
lemma isLipschitzBestResponseCorrOn_def {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] (X₁ : Set E₁) (L₂ : ℝ) (BR₂ : E₁ → Set E₂) :
    IsLipschitzBestResponseCorrOn X₁ L₂ BR₂ =
      (0 ≤ L₂ ∧
        ∀ x₁ ∈ X₁, ∀ y₁ ∈ X₁, ∀ x₂ ∈ BR₂ x₁, ∀ y₂ ∈ BR₂ y₁, ‖x₂ - y₂‖ ≤ L₂ * ‖x₁ - y₁‖) := by
  rfl

@[simp, grind =]
lemma isLipschitzBestResponseCorrOn_iff {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {X₁ : Set E₁} {L₂ : ℝ} {BR₂ : E₁ → Set E₂} :
    IsLipschitzBestResponseCorrOn X₁ L₂ BR₂ ↔
      0 ≤ L₂ ∧
        ∀ x₁ ∈ X₁, ∀ y₁ ∈ X₁, ∀ x₂ ∈ BR₂ x₁, ∀ y₂ ∈ BR₂ y₁, ‖x₂ - y₂‖ ≤ L₂ * ‖x₁ - y₁‖ := by
  rfl

/-- Single-valued Lipschitz best-response map condition: $\mathrm{br}_2$ maps $X_1$ into $X_2$ and
is Lipschitz on $X_1$ with constant $L_2 \ge 0$. -/
def IsLipschitzBestResponseMapOn {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] (X₁ : Set E₁) (X₂ : Set E₂) (L₂ : ℝ) (br₂ : E₁ → E₂) : Prop :=
  Set.MapsTo br₂ X₁ X₂ ∧ 0 ≤ L₂ ∧
    ∀ x₁ ∈ X₁, ∀ y₁ ∈ X₁, ‖br₂ x₁ - br₂ y₁‖ ≤ L₂ * ‖x₁ - y₁‖

/-- Definitional unfolding of `IsLipschitzBestResponseMapOn`. -/
lemma isLipschitzBestResponseMapOn_def {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] (X₁ : Set E₁) (X₂ : Set E₂) (L₂ : ℝ) (br₂ : E₁ → E₂) :
    IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂ =
      (Set.MapsTo br₂ X₁ X₂ ∧ 0 ≤ L₂ ∧
        ∀ x₁ ∈ X₁, ∀ y₁ ∈ X₁, ‖br₂ x₁ - br₂ y₁‖ ≤ L₂ * ‖x₁ - y₁‖) := by
  rfl

@[simp, grind =]
lemma isLipschitzBestResponseMapOn_iff {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {X₁ : Set E₁} {X₂ : Set E₂} {L₂ : ℝ} {br₂ : E₁ → E₂} :
    IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂ ↔
      Set.MapsTo br₂ X₁ X₂ ∧ 0 ≤ L₂ ∧
        ∀ x₁ ∈ X₁, ∀ y₁ ∈ X₁, ‖br₂ x₁ - br₂ y₁‖ ≤ L₂ * ‖x₁ - y₁‖ := by
  rfl

/-- Equivalence between `IsLipschitzBestResponseMapOn` on $\mathrm{br}_2$ and the combination of
`IsSingleValuedBestResponseOn` and `IsLipschitzBestResponseCorrOn` on `singletonCorrespondence br₂`
over $X_1$. -/
lemma isLipschitzBestResponseMapOn_iff_singletonCorrespondence {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] {X₁ : Set E₁} {X₂ : Set E₂}
    {L₂ : ℝ} {br₂ : E₁ → E₂} :
    IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂ ↔
      IsSingleValuedBestResponseOn X₁ X₂ (singletonCorrespondence br₂) ∧
        IsLipschitzBestResponseCorrOn X₁ L₂ (singletonCorrespondence br₂) := by
  simp only [isLipschitzBestResponseMapOn_iff, isSingleValuedBestResponseOn_iff,
    isLipschitzBestResponseCorrOn_iff, singletonCorrespondence_apply, Set.MapsTo,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hmaps, hL₂, hlip⟩ ↦ ⟨fun x₁ hx₁ ↦ ⟨br₂ x₁, hmaps hx₁, rfl⟩, hL₂, ?_⟩,
    fun ⟨hsv, hL₂, hlip⟩ ↦ ⟨fun x₁ hx₁ ↦ ?_, hL₂, fun x₁ hx₁ y₁ hy₁ ↦
      hlip x₁ hx₁ y₁ hy₁ (br₂ x₁) rfl (br₂ y₁) rfl⟩⟩
  · rintro x₁ hx₁ y₁ hy₁ _ rfl _ rfl
    exact hlip x₁ hx₁ y₁ hy₁
  · obtain ⟨x₂, hx₂, heq⟩ := hsv x₁ hx₁
    have hmem : br₂ x₁ ∈ ({x₂} : Set E₂) := heq ▸ Set.mem_singleton (br₂ x₁)
    rwa [Set.mem_singleton_iff.mp hmem]

/-- Own-variable $L_1$-smoothness condition on Player 1's cost: for every $x_2 \in X_2$ and
$x_1, y_1 \in X_1$, $\|\nabla_{x_1} J_1(x_1, x_2) - \nabla_{x_1} J_1(y_1, x_2)\| \le L_1
\|x_1 - y_1\|$. -/
def IsOwnGradLipschitzOn {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] (X₁ : Set E₁) (X₂ : Set E₂) (L₁ : ℝ) (J₁ : E₁ → E₂ → ℝ) : Prop :=
  ∀ x₂ ∈ X₂, ∀ x₁ ∈ X₁, ∀ y₁ ∈ X₁,
    ‖partialGrad₁ J₁ x₁ x₂ - partialGrad₁ J₁ y₁ x₂‖ ≤ L₁ * ‖x₁ - y₁‖

/-- Definitional unfolding of `IsOwnGradLipschitzOn`. -/
lemma isOwnGradLipschitzOn_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] (X₁ : Set E₁) (X₂ : Set E₂) (L₁ : ℝ) (J₁ : E₁ → E₂ → ℝ) :
    IsOwnGradLipschitzOn X₁ X₂ L₁ J₁ =
      ∀ x₂ ∈ X₂, ∀ x₁ ∈ X₁, ∀ y₁ ∈ X₁,
        ‖partialGrad₁ J₁ x₁ x₂ - partialGrad₁ J₁ y₁ x₂‖ ≤ L₁ * ‖x₁ - y₁‖ := by
  rfl

@[simp, grind =]
lemma isOwnGradLipschitzOn_iff {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] {X₁ : Set E₁} {X₂ : Set E₂} {L₁ : ℝ} {J₁ : E₁ → E₂ → ℝ} :
    IsOwnGradLipschitzOn X₁ X₂ L₁ J₁ ↔
      ∀ x₂ ∈ X₂, ∀ x₁ ∈ X₁, ∀ y₁ ∈ X₁,
        ‖partialGrad₁ J₁ x₁ x₂ - partialGrad₁ J₁ y₁ x₂‖ ≤ L₁ * ‖x₁ - y₁‖ := by
  rfl

/-- Uniform $\varepsilon$-approximation condition for an inexact best-response map
$\widehat{\mathrm{br}}_2 : X_1 \to X_2$ relative to $\mathrm{br}_2$: $\widehat{\mathrm{br}}_2$ maps
$X_1$ into $X_2$ and satisfies $\|\widehat{\mathrm{br}}_2(x_1) - \mathrm{br}_2(x_1)\| \le
\varepsilon$ for every $x_1 \in X_1$. -/
def IsUniformApproxBestResponseOn {E₁ E₂ : Type*} [SeminormedAddCommGroup E₂]
    (X₁ : Set E₁) (X₂ : Set E₂) (ε : ℝ) (br₂ approxBR₂ : E₁ → E₂) : Prop :=
  Set.MapsTo approxBR₂ X₁ X₂ ∧ ∀ x₁ ∈ X₁, ‖approxBR₂ x₁ - br₂ x₁‖ ≤ ε

/-- Definitional unfolding of `IsUniformApproxBestResponseOn`. -/
lemma isUniformApproxBestResponseOn_def {E₁ E₂ : Type*} [SeminormedAddCommGroup E₂]
    (X₁ : Set E₁) (X₂ : Set E₂) (ε : ℝ) (br₂ approxBR₂ : E₁ → E₂) :
    IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂ =
      (Set.MapsTo approxBR₂ X₁ X₂ ∧ ∀ x₁ ∈ X₁, ‖approxBR₂ x₁ - br₂ x₁‖ ≤ ε) := by
  rfl

@[simp, grind =]
lemma isUniformApproxBestResponseOn_iff {E₁ E₂ : Type*} [SeminormedAddCommGroup E₂]
    {X₁ : Set E₁} {X₂ : Set E₂} {ε : ℝ} {br₂ approxBR₂ : E₁ → E₂} :
    IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂ ↔
      Set.MapsTo approxBR₂ X₁ X₂ ∧ ∀ x₁ ∈ X₁, ‖approxBR₂ x₁ - br₂ x₁‖ ≤ ε := by
  rfl

/-- Monotonicity margin $m = \mu - L_{12} L_2$ of the effective gradient operator. -/
def monotonicityMargin (μ L₁₂ L₂ : ℝ) : ℝ :=
  μ - L₁₂ * L₂

/-- Definitional unfolding of `monotonicityMargin`. -/
lemma monotonicityMargin_def (μ L₁₂ L₂ : ℝ) :
    monotonicityMargin μ L₁₂ L₂ = μ - L₁₂ * L₂ := by
  rfl

/-- Effective Lipschitz constant $L_G = L_1 + L_{12} L_2$ of the composite gradient operator. -/
def effectiveLipschitzConst (L₁ L₁₂ L₂ : ℝ) : ℝ :=
  L₁ + L₁₂ * L₂

/-- Definitional unfolding of `effectiveLipschitzConst`. -/
lemma effectiveLipschitzConst_def (L₁ L₁₂ L₂ : ℝ) :
    effectiveLipschitzConst L₁ L₁₂ L₂ = L₁ + L₁₂ * L₂ := by
  rfl

/-- Stepsize upper threshold $\alpha_{\max} = \frac{2(\mu - L_{12} L_2)}{(L_1 + L_{12} L_2)^2}$. -/
noncomputable def maxStepsize (μ L₁ L₁₂ L₂ : ℝ) : ℝ :=
  2 * monotonicityMargin μ L₁₂ L₂ / effectiveLipschitzConst L₁ L₁₂ L₂ ^ 2

/-- Definitional unfolding of `maxStepsize`. -/
lemma maxStepsize_def (μ L₁ L₁₂ L₂ : ℝ) :
    maxStepsize μ L₁ L₁₂ L₂ =
      2 * monotonicityMargin μ L₁₂ L₂ / effectiveLipschitzConst L₁ L₁₂ L₂ ^ 2 := by
  rfl

/-- Squared contraction factor $q(\alpha) = 1 - 2 \alpha m + \alpha^2 L_G^2$. -/
def contractionSq (μ L₁ L₁₂ L₂ α : ℝ) : ℝ :=
  1 - 2 * α * monotonicityMargin μ L₁₂ L₂ + α ^ 2 * effectiveLipschitzConst L₁ L₁₂ L₂ ^ 2

/-- Definitional unfolding of `contractionSq`. -/
lemma contractionSq_def (μ L₁ L₁₂ L₂ α : ℝ) :
    contractionSq μ L₁ L₁₂ L₂ α =
      1 - 2 * α * monotonicityMargin μ L₁₂ L₂ + α ^ 2 * effectiveLipschitzConst L₁ L₁₂ L₂ ^ 2 := by
  rfl

/-- Contraction factor $\rho(\alpha) = \sqrt{1 - 2 \alpha m + \alpha^2 L_G^2}$. -/
noncomputable def contractionFactor (μ L₁ L₁₂ L₂ α : ℝ) : ℝ :=
  Real.sqrt (contractionSq μ L₁ L₁₂ L₂ α)

/-- Definitional unfolding of `contractionFactor`. -/
lemma contractionFactor_def (μ L₁ L₁₂ L₂ α : ℝ) :
    contractionFactor μ L₁ L₁₂ L₂ α = Real.sqrt (contractionSq μ L₁ L₁₂ L₂ α) := by
  rfl

/-- Effective stop-gradient operator $G(x_1) = \nabla_{x_1} J_1(x_1, \mathrm{br}_2(x_1))$
evaluating Player 1's partial gradient at the reaction $\mathrm{br}_2(x_1)$. -/
noncomputable def effectiveGradOp {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] (J₁ : E₁ → E₂ → ℝ) (br₂ : E₁ → E₂)
    (x₁ : E₁) : E₁ :=
  partialGrad₁ J₁ x₁ (br₂ x₁)

/-- Definitional unfolding of `effectiveGradOp`. -/
lemma effectiveGradOp_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] (J₁ : E₁ → E₂ → ℝ) (br₂ : E₁ → E₂) (x₁ : E₁) :
    effectiveGradOp J₁ br₂ x₁ = partialGrad₁ J₁ x₁ (br₂ x₁) := by
  rfl

@[simp]
lemma effectiveGradOp_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] (J₁ : E₁ → E₂ → ℝ) (br₂ : E₁ → E₂) (x₁ : E₁) :
    effectiveGradOp J₁ br₂ x₁ = partialGrad₁ J₁ x₁ (br₂ x₁) := by
  rfl

/-- Projected gradient--best response step operator
$T(x_1) = \Pi_{X_1}(x_1 - \alpha \nabla_{x_1} J_1(x_1, \mathrm{br}_2(x_1)))$ onto a nonempty
complete convex set $X_1$. -/
noncomputable def pgBrStep {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] (X₁ : Set E₁) (hne : X₁.Nonempty) (hcomp : IsComplete X₁)
    (hconv : Convex ℝ X₁) (J₁ : E₁ → E₂ → ℝ) (br₂ : E₁ → E₂) (α : ℝ) (x₁ : E₁) : E₁ :=
  GameTheory.hilbertProjection X₁ hne hcomp hconv (x₁ - α • effectiveGradOp J₁ br₂ x₁)

/-- Definitional unfolding of `pgBrStep`. -/
lemma pgBrStep_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] (X₁ : Set E₁) (hne : X₁.Nonempty) (hcomp : IsComplete X₁)
    (hconv : Convex ℝ X₁) (J₁ : E₁ → E₂ → ℝ) (br₂ : E₁ → E₂) (α : ℝ) (x₁ : E₁) :
    pgBrStep X₁ hne hcomp hconv J₁ br₂ α x₁ =
      GameTheory.hilbertProjection X₁ hne hcomp hconv (x₁ - α • effectiveGradOp J₁ br₂ x₁) := by
  rfl

/-- Every output of `pgBrStep` lies in the feasible set $X_1$. -/
lemma pgBrStep_mem {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] {X₁ : Set E₁} (hne : X₁.Nonempty) (hcomp : IsComplete X₁)
    (hconv : Convex ℝ X₁) (J₁ : E₁ → E₂ → ℝ) (br₂ : E₁ → E₂) (α : ℝ) (x₁ : E₁) :
    pgBrStep X₁ hne hcomp hconv J₁ br₂ α x₁ ∈ X₁ := by
  exact GameTheory.hilbertProjection_mem X₁ hne hcomp hconv _

/-- Player 1 iterate sequence $x_1^k$ generated by iterating `pgBrStep` from $x_1^0$:
$x_1^0$ at $k = 0$ and $x_1^{k+1} = \Pi_{X_1}(x_1^k - \alpha \nabla_{x_1} J_1(x_1^k, x_2^k))$
with $x_2^k = \mathrm{br}_2(x_1^k)$. -/
noncomputable def pgBrIter₁ {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] (X₁ : Set E₁) (hne : X₁.Nonempty) (hcomp : IsComplete X₁)
    (hconv : Convex ℝ X₁) (J₁ : E₁ → E₂ → ℝ) (br₂ : E₁ → E₂) (α : ℝ) (x₁₀ : E₁) : ℕ → E₁
  | 0 => x₁₀
  | k + 1 => pgBrStep X₁ hne hcomp hconv J₁ br₂ α (pgBrIter₁ X₁ hne hcomp hconv J₁ br₂ α x₁₀ k)

@[simp]
lemma pgBrIter₁_zero {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] (X₁ : Set E₁) (hne : X₁.Nonempty) (hcomp : IsComplete X₁)
    (hconv : Convex ℝ X₁) (J₁ : E₁ → E₂ → ℝ) (br₂ : E₁ → E₂) (α : ℝ) (x₁₀ : E₁) :
    pgBrIter₁ X₁ hne hcomp hconv J₁ br₂ α x₁₀ 0 = x₁₀ := by
  rfl

@[simp]
lemma pgBrIter₁_succ {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] (X₁ : Set E₁) (hne : X₁.Nonempty) (hcomp : IsComplete X₁)
    (hconv : Convex ℝ X₁) (J₁ : E₁ → E₂ → ℝ) (br₂ : E₁ → E₂) (α : ℝ) (x₁₀ : E₁) (k : ℕ) :
    pgBrIter₁ X₁ hne hcomp hconv J₁ br₂ α x₁₀ (k + 1) =
      pgBrStep X₁ hne hcomp hconv J₁ br₂ α (pgBrIter₁ X₁ hne hcomp hconv J₁ br₂ α x₁₀ k) := by
  rfl

/-- If $x_1^0 \in X_1$, then every Player 1 iterate $x_1^k$ remains in $X_1$. -/
lemma pgBrIter₁_mem {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] {X₁ : Set E₁} (hne : X₁.Nonempty) (hcomp : IsComplete X₁)
    (hconv : Convex ℝ X₁) (J₁ : E₁ → E₂ → ℝ) (br₂ : E₁ → E₂) (α : ℝ) {x₁₀ : E₁}
    (hx₁₀ : x₁₀ ∈ X₁) (k : ℕ) :
    pgBrIter₁ X₁ hne hcomp hconv J₁ br₂ α x₁₀ k ∈ X₁ := by
  induction k with
  | zero => exact hx₁₀
  | succ k _ => exact pgBrStep_mem hne hcomp hconv J₁ br₂ α _

/-- Player 2 reaction sequence $x_2^k = \mathrm{br}_2(x_1^k)$ induced by a reaction map
$\mathrm{br}_2$ along Player 1's iterate sequence. -/
def pgBrIter₂ {E₁ E₂ : Type*} (br₂ : E₁ → E₂) (x₁Seq : ℕ → E₁) (k : ℕ) : E₂ :=
  br₂ (x₁Seq k)

/-- Definitional unfolding of `pgBrIter₂`. -/
lemma pgBrIter₂_def {E₁ E₂ : Type*} (br₂ : E₁ → E₂) (x₁Seq : ℕ → E₁) (k : ℕ) :
    pgBrIter₂ br₂ x₁Seq k = br₂ (x₁Seq k) := by
  rfl

@[simp]
lemma pgBrIter₂_apply {E₁ E₂ : Type*} (br₂ : E₁ → E₂) (x₁Seq : ℕ → E₁) (k : ℕ) :
    pgBrIter₂ br₂ x₁Seq k = br₂ (x₁Seq k) := by
  rfl

end AssumptionsAndOperators

/-! ### First-order optimality and strong-convexity gradient monotonicity -/

section ConvexCalculus

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]

/-- Constrained first-order optimality characterization for a convex differentiable function on a
convex set $X_1$: if $f : E_1 \to \mathbb{R}$ is convex on $X_1$, $x_1 \in X_1$, and $f$ is
Fréchet differentiable at $x_1$, then $x_1$ minimizes $f$ over $X_1$ if and only if
$\langle \nabla f(x_1), y_1 - x_1 \rangle \ge 0$ for every $y_1 \in X_1$. -/
theorem forall_le_iff_inner_gradient_nonneg {X₁ : Set E₁} {f : E₁ → ℝ} {x₁ : E₁}
    (hconv : ConvexOn ℝ X₁ f) (hx₁ : x₁ ∈ X₁) (hdiff : DifferentiableAt ℝ f x₁) :
    (∀ y₁ ∈ X₁, f x₁ ≤ f y₁) ↔ ∀ y₁ ∈ X₁, 0 ≤ inner ℝ (gradient f x₁) (y₁ - x₁) := by
  have hconc : ConcaveOn ℝ X₁ (-f) := hconv.neg
  have hdiff_neg : DifferentiableAt ℝ (-f) x₁ := hdiff.neg
  have heqv := GameTheory.forall_le_iff_inner_gradient_le_zero hconc hx₁ hdiff_neg
  simp only [Pi.neg_apply, neg_le_neg_iff, TauCeti.gradient_neg, inner_neg_left,
    neg_nonpos] at heqv
  exact heqv

/-- Constrained first-order optimality characterization for `player1BestResponse`: when
$x_1 \mapsto J_1(x_1, x_2)$ is convex on $X_1$ and differentiable at $a_1 \in X_1$, membership
$a_1 \in \mathrm{BR}_1(x_2)$ is equivalent to $\langle \nabla_{x_1} J_1(a_1, x_2), y_1 - a_1
\rangle \ge 0$ for all $y_1 \in X_1$. -/
theorem mem_player1BestResponse_iff_inner_nonneg {X₁ : Set E₁} {J₁ : E₁ → E₂ → ℝ}
    {a₁ : E₁} {x₂ : E₂} (hconv : ConvexOn ℝ X₁ (fun y₁ ↦ J₁ y₁ x₂)) (ha₁ : a₁ ∈ X₁)
    (hdiff : DifferentiableAt ℝ (fun y₁ ↦ J₁ y₁ x₂) a₁) :
    a₁ ∈ player1BestResponse X₁ J₁ x₂ ↔
      ∀ y₁ ∈ X₁, 0 ≤ inner ℝ (partialGrad₁ J₁ a₁ x₂) (y₁ - a₁) := by
  rw [mem_player1BestResponse_iff, and_iff_right ha₁]
  exact forall_le_iff_inner_gradient_nonneg hconv ha₁ hdiff

/-- Gradient monotonicity of a $\mu$-strongly convex differentiable function on $X_1$: if $f$ is
$\mu$-strongly convex on $X_1$ and differentiable at $x, y \in X_1$, then
$\langle \nabla f(x) - \nabla f(y), x - y \rangle \ge \mu \|x - y\|^2$. -/
theorem inner_gradient_sub_ge_of_strongConvexOn {X₁ : Set E₁} {μ : ℝ} {f : E₁ → ℝ}
    (hf : StrongConvexOn X₁ μ f) {x y : E₁} (hx : x ∈ X₁) (hy : y ∈ X₁)
    (hdx : DifferentiableAt ℝ f x) (hdy : DifferentiableAt ℝ f y) :
    μ * ‖x - y‖ ^ 2 ≤ inner ℝ (gradient f x - gradient f y) (x - y) := by
  let q : E₁ → ℝ := fun z ↦ μ / 2 * ‖z‖ ^ 2 + 0
  have hq_grad : ∀ z : E₁, HasGradientAt q (μ • z) z :=
    TauCeti.hasGradientAt_mul_norm_sq_add μ 0
  let g : E₁ → ℝ := f - q
  have hg_conv : ConvexOn ℝ X₁ g := by
    simpa [g, q, Pi.sub_def] using strongConvexOn_iff_convex.mp hf
  have hline_ineq : ∀ {u v : E₁}, u ∈ X₁ → v ∈ X₁ → DifferentiableAt ℝ f u →
      inner ℝ (gradient f u - μ • u) (v - u) ≤ g v - g u := by
    intro u v hu hv hdu
    have hdu_q : DifferentiableAt ℝ q u := (hq_grad u).differentiableAt
    have hdu_g : DifferentiableAt ℝ g u := hdu.sub hdu_q
    have hgrad_g : gradient g u = gradient f u - μ • u := by
      change gradient (f - q) u = gradient f u - μ • u
      rw [TauCeti.gradient_sub hdu hdu_q, (hq_grad u).gradient]
    have hg_deriv : HasDerivAt (fun t : ℝ ↦ g (u + t • (v - u)))
        (inner ℝ (gradient g u) (v - u)) 0 := by
      have hseg : HasDerivAt (fun t : ℝ ↦ u + t • (v - u)) (v - u) 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (v - u)).const_add u
      have hf0 : HasFDerivAt g (fderiv ℝ g u) (u + (0 : ℝ) • (v - u)) := by
        simpa only [zero_smul, add_zero] using hdu_g.hasFDerivAt
      simpa only [Function.comp_def, inner_gradient_left] using
        HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf0 hseg
    have htend :=
      (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hg_deriv.hasDerivWithinAt
    rw [← hgrad_g]
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv_step := hg_conv.2 hu hv (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hpt : (1 - t) • u + t • v = u + t • (v - u) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hpt] at hconv_step
    rw [slope_def_field, zero_smul, add_zero, sub_zero, div_le_iff₀ ht.1]
    dsimp only [smul_eq_mul] at hconv_step
    linarith
  have hxy := hline_ineq hx hy hdx
  have hyx := hline_ineq hy hx hdy
  have hsum : inner ℝ ((gradient f x - μ • x) - (gradient f y - μ • y)) (x - y) ≥ 0 := by
    have hneg : y - x = -(x - y) := by abel
    rw [hneg, inner_neg_right] at hxy
    rw [inner_sub_left]
    linarith
  have hrew : (gradient f x - μ • x) - (gradient f y - μ • y) =
      (gradient f x - gradient f y) - μ • (x - y) := by
    rw [smul_sub]
    abel
  rw [hrew, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hsum
  linarith

/-- Partial-gradient strong monotonicity for Player 1's cost under `IsStronglyConvexDiffCostOn`:
for any $b_1 \in X_2$ and $a_1, a_2 \in X_1$,
$\langle \nabla_{x_1} J_1(a_1, b_1) - \nabla_{x_1} J_1(a_2, b_1), a_1 - a_2 \rangle \ge
\mu \|a_1 - a_2\|^2$. -/
theorem inner_partialGrad₁_sub_ge [TopologicalSpace E₂] {X₁ : Set E₁} {X₂ : Set E₂} {μ : ℝ}
    {J₁ : E₁ → E₂ → ℝ} (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁) {a₁ a₂ : E₁} {b₁ : E₂}
    (ha₁ : a₁ ∈ X₁) (ha₂ : a₂ ∈ X₁) (hb₁ : b₁ ∈ X₂) :
    μ * ‖a₁ - a₂‖ ^ 2 ≤
      inner ℝ (partialGrad₁ J₁ a₁ b₁ - partialGrad₁ J₁ a₂ b₁) (a₁ - a₂) := by
  exact inner_gradient_sub_ge_of_strongConvexOn (hJ₁.2.2.2 b₁ hb₁) ha₁ ha₂
    (hJ₁.2.2.1 b₁ hb₁ a₁ ha₁) (hJ₁.2.2.1 b₁ hb₁ a₂ ha₂)

end ConvexCalculus

end Papers.arxiv_2603_17058

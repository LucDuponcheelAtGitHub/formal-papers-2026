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

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Separation.Regular
public import Papers.arxiv_2603_17058.Defs

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Existence and Uniqueness of Nash Equilibrium

This module formalizes the equilibrium existence and uniqueness results for two-player constrained
games under asymmetric information from `arXiv:2603.17058v1`, proved under standard Lean axioms:

- Equivalence bridges between subspace closed-graph regularity (`GameTheory.HasClosedGraphOn`) and
  upper hemicontinuity (`UpperHemicontinuousOn`) on compact and regular codomains.
- Weierstrass and Berge regularity of `player1BestResponse`, product regularity of
  `jointBestResponse`, and existence of a Nash equilibrium (`exists_isNashEquilibrium`) via
  Kakutani's fixed-point theorem.
- Reduction of strong-convexity and Lipschitz single-valued reaction hypotheses to set-valued
  existence assumptions, together with variational-inequality uniqueness
  (`eq_of_isNashEquilibrium`) and unique existence (`existsUnique_isNashEquilibrium`,
  `existsUnique_isNashEquilibrium_singletonCorrespondence`) when $L_{12} L_2 < \mu$.

## Main declarations

- `Papers.arxiv_2603_17058.upperHemicontinuousOn_of_hasClosedGraphOn`,
  `Papers.arxiv_2603_17058.hasClosedGraphOn_of_upperHemicontinuousOn`,
  `Papers.arxiv_2603_17058.upperHemicontinuousOn_player1BestResponse`.
- `Papers.arxiv_2603_17058.exists_isNashEquilibrium`,
  `Papers.arxiv_2603_17058.eq_of_isNashEquilibrium`,
  `Papers.arxiv_2603_17058.existsUnique_isNashEquilibrium`,
  `Papers.arxiv_2603_17058.existsUnique_isNashEquilibrium_singletonCorrespondence`.

## Source correspondence

Anchored to `root.tex` (`arXiv:2603.17058v1`, Section III):

- Eq. (3) (`root.tex:358–366`): `nonempty_player1BestResponse`,
  `isCompact_player1BestResponse`, `convex_player1BestResponse`,
  `hasClosedGraphOn_player1BestResponse`, `upperHemicontinuousOn_of_hasClosedGraphOn`,
  `upperHemicontinuousOn_player1BestResponse`, `isRegularBestResponseOn_player1BestResponse`.
- Theorem 1 (`root.tex:352–379`):
  `hasClosedGraphOn_of_upperHemicontinuousOn`, `jointBestResponse_subset_prod`,
  `nonempty_jointBestResponse`, `convex_jointBestResponse`, `isCompact_jointBestResponse`,
  `upperHemicontinuousOn_jointBestResponse`, `hasClosedGraphOn_jointBestResponse`,
  `exists_isNashEquilibrium`.
- Theorem 2 and Eq. (7) (`root.tex:415–472`): `IsStronglyConvexDiffCostOn.isContConvexCostOn`,
  `IsLipschitzBestResponseMapOn.isRegularBestResponseOn`,
  `isRegularBestResponseOn_of_singleValued_lipschitz`, `inner_partialGrad₁_nash_sub_nonpos`,
  `inner_partialGrad₁_cross_ge`, `monotonicityMargin_mul_norm_nash_sub_sq_nonpos`,
  `eq_of_isNashEquilibrium`, `eq_of_isNashEquilibrium_singletonCorrespondence`,
  `existsUnique_isNashEquilibrium`, `existsUnique_isNashEquilibrium_singletonCorrespondence`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2603_17058

/-! ### Closed-graph and upper hemicontinuity bridges -/

section ClosedGraphBridges

/-- Closed-graph-to-upper-hemicontinuity bridge on compact codomains: if $Y \subseteq E_2$ is
compact, $F(x) \subseteq Y$ for all $x \in X$, and $F$ has a closed graph on $X \times Y$, then
$F$ is upper hemicontinuous on $X$. -/
theorem upperHemicontinuousOn_of_hasClosedGraphOn {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [TopologicalSpace E₂] {X : Set E₁} {Y : Set E₂} {F : E₁ → Set E₂} (hY : IsCompact Y)
    (hFY : ∀ x ∈ X, F x ⊆ Y) (hclosed : GameTheory.HasClosedGraphOn X Y F) :
    UpperHemicontinuousOn F X := by
  have : CompactSpace ↥Y := isCompact_iff_compactSpace.mp hY
  rw [upperHemicontinuousOn_iff_forall_isOpen]
  intro x hx U hU hFU
  let bad : Set (↥X × ↥Y) :=
    {p : ↥X × ↥Y | (p.2 : E₂) ∈ F (p.1 : E₁)} ∩ {p : ↥X × ↥Y | (p.2 : E₂) ∉ U}
  have hproj_closed : IsClosed (Prod.fst '' bad) :=
    isClosedMap_fst_of_compactSpace bad <|
      (GameTheory.hasClosedGraphOn_iff.mp hclosed).inter
        (hU.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd))
  have hx_not_mem : (⟨x, hx⟩ : ↥X) ∉ Prod.fst '' bad := by
    rintro ⟨⟨_, y, _⟩, ⟨hyF, hyU⟩, hfst⟩
    cases Subtype.ext_iff.mp hfst
    exact hyU (hFU hyF)
  obtain ⟨V, hVo, hVeq⟩ := isOpen_induced_iff.mp hproj_closed.isOpen_compl
  have hxV : x ∈ V := by
    have hx_compl : (⟨x, hx⟩ : ↥X) ∈ (Prod.fst '' bad)ᶜ := hx_not_mem
    rwa [← hVeq] at hx_compl
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hxV), self_mem_nhdsWithin] with
    x' hx'V hx'X y hyF
  by_contra hyU
  have hx'_compl : (⟨x', hx'X⟩ : ↥X) ∈ (Prod.fst '' bad)ᶜ := by rwa [← hVeq]
  exact hx'_compl ⟨(⟨x', hx'X⟩, ⟨y, hFY x' hx'X hyF⟩), ⟨hyF, hyU⟩, rfl⟩

/-- Upper-hemicontinuity-to-closed-graph bridge into regular spaces: if $E_2$ is regular, $F$ is
upper hemicontinuous on $X_1$, and $F(x_1)$ is closed in $E_2$ for every $x_1 \in X_1$, then $F$
has a closed graph on $X_1 \times X_2$. -/
theorem hasClosedGraphOn_of_upperHemicontinuousOn {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [TopologicalSpace E₂] [RegularSpace E₂] {X₁ : Set E₁} {X₂ : Set E₂} {F : E₁ → Set E₂}
    (hF : UpperHemicontinuousOn F X₁) (hclosed : ∀ x₁ ∈ X₁, IsClosed (F x₁)) :
    GameTheory.HasClosedGraphOn X₁ X₂ F := by
  rw [GameTheory.hasClosedGraphOn_iff, ← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨⟨x₁, hx₁⟩, ⟨y₂, hy₂⟩⟩ hnot
  obtain ⟨U, ⟨hUo, hFU⟩, W, ⟨hy₂W, hWo⟩, hUW⟩ :=
    ((hasBasis_nhdsSet (F x₁)).disjoint_iff (nhds_basis_opens y₂)).mp
      (RegularSpace.regular (hclosed x₁ hx₁) hnot)
  obtain ⟨V, hVo, hx₁V, hVsub⟩ :=
    mem_nhdsWithin.mp ((upperHemicontinuousOn_iff_forall_isOpen.mp hF) x₁ hx₁ U hUo hFU)
  refine ⟨(((↑) : ↥X₁ → E₁) ⁻¹' V) ×ˢ (((↑) : ↥X₂ → E₂) ⁻¹' W), ?_,
    (hVo.preimage continuous_subtype_val).prod (hWo.preimage continuous_subtype_val),
    ⟨hx₁V, hy₂W⟩⟩
  rintro ⟨⟨x₁', hx₁'⟩, ⟨y₂', _⟩⟩ ⟨hx₁'V, hy₂'W⟩ hy₂'F
  exact Set.disjoint_left.mp hUW (hVsub ⟨hx₁'V, hx₁'⟩ hy₂'F) hy₂'W

end ClosedGraphBridges

/-! ### Player 1 best-response regularity -/

section Player1BestResponseRegularity

variable {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂] [AddCommMonoid E₁]
  [SMul ℝ E₁] {X₁ : Set E₁} {X₂ : Set E₂} {J₁ : E₁ → E₂ → ℝ}

private lemma continuousOn_neg_slice_player1 (hJ₁ : IsContConvexCostOn X₁ X₂ J₁) {x₂ : E₂}
    (hx₂ : x₂ ∈ X₂) : ContinuousOn (fun x₁ ↦ -J₁ x₁ x₂) X₁ :=
  ((isContConvexCostOn_iff.mp hJ₁).1.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hx₁ ↦ ⟨hx₁, hx₂⟩).neg

private lemma continuousOn_neg_uncurry_swap_player1 (hJ₁ : IsContConvexCostOn X₁ X₂ J₁) :
    ContinuousOn (Function.uncurry fun x₂ x₁ ↦ -J₁ x₁ x₂) (X₂ ×ˢ X₁) :=
  ((isContConvexCostOn_iff.mp hJ₁).1.comp continuous_swap.continuousOn
    (show Set.MapsTo Prod.swap (X₂ ×ˢ X₁) (X₁ ×ˢ X₂) from fun _ hp ↦ ⟨hp.2, hp.1⟩)).neg

/-- Weierstrass nonemptiness of Player 1's best-response set $\mathrm{BR}_1(x_2)$ for $x_2 \in
X_2$. -/
theorem nonempty_player1BestResponse (hX₁ : IsCompactConvexFeasible X₁)
    (hJ₁ : IsContConvexCostOn X₁ X₂ J₁) {x₂ : E₂} (hx₂ : x₂ ∈ X₂) :
    (player1BestResponse X₁ J₁ x₂).Nonempty := by
  obtain ⟨hX₁_ne, _, hX₁_comp⟩ := isCompactConvexFeasible_iff.mp hX₁
  rw [congrFun (player1BestResponse_eq_argmaxOn_neg X₁ J₁) x₂]
  exact GameTheory.nonempty_argmaxOn hX₁_ne hX₁_comp (continuousOn_neg_slice_player1 hJ₁ hx₂)

/-- Compactness of Player 1's best-response set $\mathrm{BR}_1(x_2)$ for $x_2 \in X_2$. -/
theorem isCompact_player1BestResponse (hX₁ : IsCompactConvexFeasible X₁)
    (hJ₁ : IsContConvexCostOn X₁ X₂ J₁) {x₂ : E₂} (hx₂ : x₂ ∈ X₂) :
    IsCompact (player1BestResponse X₁ J₁ x₂) := by
  obtain ⟨_, _, hX₁_comp⟩ := isCompactConvexFeasible_iff.mp hX₁
  rw [congrFun (player1BestResponse_eq_argmaxOn_neg X₁ J₁) x₂]
  exact GameTheory.isCompact_argmaxOn hX₁_comp (continuousOn_neg_slice_player1 hJ₁ hx₂)

/-- Convexity of Player 1's best-response set $\mathrm{BR}_1(x_2)$ for $x_2 \in X_2$. -/
theorem convex_player1BestResponse (hJ₁ : IsContConvexCostOn X₁ X₂ J₁) {x₂ : E₂}
    (hx₂ : x₂ ∈ X₂) : Convex ℝ (player1BestResponse X₁ J₁ x₂) := by
  obtain ⟨hX₁_conv, hJ₁_conv⟩ := (isContConvexCostOn_iff.mp hJ₁).2 x₂ hx₂
  intro u₁ hu₁ v₁ hv₁ a b ha hb hab
  rw [mem_player1BestResponse_iff] at hu₁ hv₁ ⊢
  refine ⟨hX₁_conv hu₁.1 hv₁.1 ha hb hab, fun y₁ hy₁ ↦ ?_⟩
  have hstep := hJ₁_conv hu₁.1 hv₁.1 ha hb hab
  dsimp only [smul_eq_mul] at hstep
  linarith [mul_le_mul_of_nonneg_left (hu₁.2 y₁ hy₁) ha,
    mul_le_mul_of_nonneg_left (hv₁.2 y₁ hy₁) hb,
    show a * J₁ y₁ x₂ + b * J₁ y₁ x₂ = J₁ y₁ x₂ by rw [← add_mul, hab, one_mul]]

/-- Berge closed-graph property for Player 1's best-response correspondence on
$X_2 \times X_1$. -/
theorem hasClosedGraphOn_player1BestResponse (hJ₁ : IsContConvexCostOn X₁ X₂ J₁) :
    GameTheory.HasClosedGraphOn X₂ X₁ (player1BestResponse X₁ J₁) := by
  rw [player1BestResponse_eq_argmaxOn_neg]
  exact GameTheory.hasClosedGraphOn_argmaxOn (continuousOn_neg_uncurry_swap_player1 hJ₁)

/-- Berge upper hemicontinuity for Player 1's best-response correspondence on $X_2$. -/
theorem upperHemicontinuousOn_player1BestResponse (hX₁ : IsCompactConvexFeasible X₁)
    (hJ₁ : IsContConvexCostOn X₁ X₂ J₁) :
    UpperHemicontinuousOn (player1BestResponse X₁ J₁) X₂ := by
  obtain ⟨_, _, hX₁_comp⟩ := isCompactConvexFeasible_iff.mp hX₁
  exact upperHemicontinuousOn_of_hasClosedGraphOn hX₁_comp (fun _ _ ↦ player1BestResponse_subset)
    (hasClosedGraphOn_player1BestResponse hJ₁)

/-- Full set-valued best-response regularity of `player1BestResponse` on $X_2$ into $X_1$. -/
theorem isRegularBestResponseOn_player1BestResponse (hX₁ : IsCompactConvexFeasible X₁)
    (hJ₁ : IsContConvexCostOn X₁ X₂ J₁) :
    IsRegularBestResponseOn X₂ X₁ (player1BestResponse X₁ J₁) := by
  rw [isRegularBestResponseOn_iff]
  exact ⟨fun _ hx₂ ↦ ⟨player1BestResponse_subset, nonempty_player1BestResponse hX₁ hJ₁ hx₂,
    convex_player1BestResponse hJ₁ hx₂, isCompact_player1BestResponse hX₁ hJ₁ hx₂⟩,
    upperHemicontinuousOn_player1BestResponse hX₁ hJ₁⟩

end Player1BestResponseRegularity

/-! ### Product correspondence regularity and existence of Nash equilibrium -/

section JointBestResponseAndExistence

/-- `jointBestResponse` maps every point of $X_1 \times X_2$ into a subset of $X_1 \times X_2$. -/
theorem jointBestResponse_subset_prod {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [TopologicalSpace E₂] [AddCommMonoid E₂] [SMul ℝ E₂] {X₁ : Set E₁} {X₂ : Set E₂}
    {J₁ : E₁ → E₂ → ℝ} {BR₂ : E₁ → Set E₂} (hBR₂ : IsRegularBestResponseOn X₁ X₂ BR₂)
    {p : E₁ × E₂} (hp : p ∈ X₁ ×ˢ X₂) :
    jointBestResponse X₁ J₁ BR₂ p ⊆ X₁ ×ˢ X₂ := by
  rw [jointBestResponse_def]
  exact Set.prod_mono player1BestResponse_subset
    ((isRegularBestResponseOn_iff.mp hBR₂).1 p.1 hp.1).1

section ProductRegularity

variable {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂] [AddCommMonoid E₁]
  [SMul ℝ E₁] [AddCommMonoid E₂] [SMul ℝ E₂] {X₁ : Set E₁} {X₂ : Set E₂}
  {J₁ : E₁ → E₂ → ℝ} {BR₂ : E₁ → Set E₂}

/-- Pointwise nonemptiness of `jointBestResponse` on $X_1 \times X_2$. -/
theorem nonempty_jointBestResponse (hX₁ : IsCompactConvexFeasible X₁)
    (hJ₁ : IsContConvexCostOn X₁ X₂ J₁) (hBR₂ : IsRegularBestResponseOn X₁ X₂ BR₂)
    {p : E₁ × E₂} (hp : p ∈ X₁ ×ˢ X₂) :
    (jointBestResponse X₁ J₁ BR₂ p).Nonempty := by
  rw [jointBestResponse_def]
  exact (nonempty_player1BestResponse hX₁ hJ₁ hp.2).prod
    ((isRegularBestResponseOn_iff.mp hBR₂).1 p.1 hp.1).2.1

/-- Pointwise convexity of `jointBestResponse` on $X_1 \times X_2$. -/
theorem convex_jointBestResponse (hJ₁ : IsContConvexCostOn X₁ X₂ J₁)
    (hBR₂ : IsRegularBestResponseOn X₁ X₂ BR₂) {p : E₁ × E₂} (hp : p ∈ X₁ ×ˢ X₂) :
    Convex ℝ (jointBestResponse X₁ J₁ BR₂ p) := by
  rw [jointBestResponse_def]
  exact (convex_player1BestResponse hJ₁ hp.2).prod
    ((isRegularBestResponseOn_iff.mp hBR₂).1 p.1 hp.1).2.2.1

/-- Pointwise compactness of `jointBestResponse` on $X_1 \times X_2$. -/
theorem isCompact_jointBestResponse (hX₁ : IsCompactConvexFeasible X₁)
    (hJ₁ : IsContConvexCostOn X₁ X₂ J₁) (hBR₂ : IsRegularBestResponseOn X₁ X₂ BR₂)
    {p : E₁ × E₂} (hp : p ∈ X₁ ×ˢ X₂) :
    IsCompact (jointBestResponse X₁ J₁ BR₂ p) := by
  rw [jointBestResponse_def]
  exact (isCompact_player1BestResponse hX₁ hJ₁ hp.2).prod
    ((isRegularBestResponseOn_iff.mp hBR₂).1 p.1 hp.1).2.2.2

/-- Upper hemicontinuity of `jointBestResponse` on $X_1 \times X_2$ via the generalized tube
lemma. -/
theorem upperHemicontinuousOn_jointBestResponse (hX₁ : IsCompactConvexFeasible X₁)
    (hJ₁ : IsContConvexCostOn X₁ X₂ J₁) (hBR₂ : IsRegularBestResponseOn X₁ X₂ BR₂) :
    UpperHemicontinuousOn (jointBestResponse X₁ J₁ BR₂) (X₁ ×ˢ X₂) := by
  obtain ⟨hBR₂_pt, hBR₂_uhc⟩ := isRegularBestResponseOn_iff.mp hBR₂
  have hBR₁_uhc := upperHemicontinuousOn_player1BestResponse hX₁ hJ₁
  rw [upperHemicontinuousOn_iff_forall_isOpen]
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ U hUo hFU
  rw [jointBestResponse_def] at hFU
  obtain ⟨U₁, U₂, hU₁o, hU₂o, hBR₁_sub, hBR₂_sub, hprod_sub⟩ :=
    generalized_tube_lemma (isCompact_player1BestResponse hX₁ hJ₁ hx₂) (hBR₂_pt x₁ hx₁).2.2.2 hUo
      hFU
  have hev₁ := (upperHemicontinuousOn_iff_forall_isOpen.mp hBR₂_uhc) x₁ hx₁ U₂ hU₂o hBR₂_sub
  have hev₂ := (upperHemicontinuousOn_iff_forall_isOpen.mp hBR₁_uhc) x₂ hx₂ U₁ hU₁o hBR₁_sub
  rw [nhdsWithin_prod_eq]
  filter_upwards [Filter.prod_mem_prod hev₁ hev₂] with p' ⟨hp'₂, hp'₁⟩
  rw [jointBestResponse_def]
  exact (Set.prod_mono hp'₁ hp'₂).trans hprod_sub

/-- Closed-graph regularity of `jointBestResponse` on $(X_1 \times X_2) \times (X_1 \times X_2)$
when $E_2$ is Hausdorff and regular. -/
theorem hasClosedGraphOn_jointBestResponse [T2Space E₂] [RegularSpace E₂]
    (hJ₁ : IsContConvexCostOn X₁ X₂ J₁) (hBR₂ : IsRegularBestResponseOn X₁ X₂ BR₂) :
    GameTheory.HasClosedGraphOn (X₁ ×ˢ X₂) (X₁ ×ˢ X₂) (jointBestResponse X₁ J₁ BR₂) := by
  obtain ⟨hBR₂_pt, hBR₂_uhc⟩ := isRegularBestResponseOn_iff.mp hBR₂
  have hBR₁_cg : GameTheory.HasClosedGraphOn (X₁ ×ˢ X₂) X₁
      (fun p : E₁ × E₂ ↦ player1BestResponse X₁ J₁ p.2) :=
    (hasClosedGraphOn_player1BestResponse hJ₁).comp_continuousOn continuous_snd.continuousOn
      fun _ hp ↦ hp.2
  have hBR₂_cg : GameTheory.HasClosedGraphOn (X₁ ×ˢ X₂) X₂ (fun p : E₁ × E₂ ↦ BR₂ p.1) :=
    (hasClosedGraphOn_of_upperHemicontinuousOn (X₂ := X₂) hBR₂_uhc
      fun x₁ hx₁ ↦ (hBR₂_pt x₁ hx₁).2.2.2.isClosed).comp_continuousOn continuous_fst.continuousOn
      fun _ hp ↦ hp.1
  have hprod := hBR₁_cg.prod hBR₂_cg
  have heq : (fun p : E₁ × E₂ ↦ player1BestResponse X₁ J₁ p.2 ×ˢ BR₂ p.1) =
      jointBestResponse X₁ J₁ BR₂ := funext fun p ↦ (jointBestResponse_def X₁ J₁ BR₂ p).symm
  rwa [heq] at hprod

end ProductRegularity

/-- **Existence of Nash equilibrium**: in finite-dimensional real normed spaces $E_1, E_2$, if
$X_1, X_2$ are nonempty, convex, and compact, $J_1$ is jointly continuous on $X_1 \times X_2$ and
slicewise convex in $x_1$, and $\mathrm{BR}_2$ is upper hemicontinuous on $X_1$ with nonempty
convex compact subsets of $X_2$ as values, then the game admits at least one Nash equilibrium. -/
theorem exists_isNashEquilibrium {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {X₁ : Set E₁} {X₂ : Set E₂} {J₁ : E₁ → E₂ → ℝ} {BR₂ : E₁ → Set E₂}
    (hX₁ : IsCompactConvexFeasible X₁) (hX₂ : IsCompactConvexFeasible X₂)
    (hJ₁ : IsContConvexCostOn X₁ X₂ J₁) (hBR₂ : IsRegularBestResponseOn X₁ X₂ BR₂) :
    ∃ p, IsNashEquilibrium X₁ X₂ J₁ BR₂ p := by
  obtain ⟨hX₁_ne, hX₁_conv, hX₁_comp⟩ := isCompactConvexFeasible_iff.mp hX₁
  obtain ⟨hX₂_ne, hX₂_conv, hX₂_comp⟩ := isCompactConvexFeasible_iff.mp hX₂
  obtain ⟨p, hp_mem, hp_fix⟩ :=
    GameTheory.kakutani_fixed_point (hX₁_ne.prod hX₂_ne) (hX₁_comp.prod hX₂_comp)
      (hX₁_conv.prod hX₂_conv) (fun _ hp ↦ jointBestResponse_subset_prod hBR₂ hp)
      (fun _ hp ↦ nonempty_jointBestResponse hX₁ hJ₁ hBR₂ hp)
      (fun _ hp ↦ convex_jointBestResponse hJ₁ hBR₂ hp)
      (hasClosedGraphOn_jointBestResponse hJ₁ hBR₂)
  exact ⟨p, (isNashEquilibrium_iff_mem_jointBestResponse
    fun x₁ hx₁ ↦ ((isRegularBestResponseOn_iff.mp hBR₂).1 x₁ hx₁).1).mpr ⟨hp_mem, hp_fix⟩⟩

end JointBestResponseAndExistence

/-! ### Implications from strong-convexity and Lipschitz reaction assumptions -/

section StrongAssumptionsBridge

/-- Joint continuity and $\mu$-strong convexity of $J_1(\cdot, x_2)$ on $X_1$ with $\mu > 0$ imply
`IsContConvexCostOn`. -/
theorem IsStronglyConvexDiffCostOn.isContConvexCostOn {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace E₂]
    {X₁ : Set E₁} {X₂ : Set E₂} {μ : ℝ} {J₁ : E₁ → E₂ → ℝ}
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁) :
    IsContConvexCostOn X₁ X₂ J₁ := by
  obtain ⟨hcont, hμ, _, hstrong⟩ := isStronglyConvexDiffCostOn_iff.mp hJ₁
  rw [isContConvexCostOn_iff]
  exact ⟨hcont, fun x₂ hx₂ ↦ strongConvexOn_zero.mp ((hstrong x₂ hx₂).mono hμ.le)⟩

/-- Any Lipschitz reaction map $\mathrm{br}_2$ on $X_1$ is continuous on $X_1$. -/
theorem IsLipschitzBestResponseMapOn.continuousOn {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {X₁ : Set E₁} {X₂ : Set E₂} {L₂ : ℝ} {br₂ : E₁ → E₂}
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂) :
    ContinuousOn br₂ X₁ := by
  obtain ⟨_, hL₂, hlip⟩ := isLipschitzBestResponseMapOn_iff.mp hbr₂
  rw [Metric.continuousOn_iff]
  intro x₁ hx₁ ε hε
  have hden : 0 < L₂ + 1 := by linarith
  refine ⟨ε / (L₂ + 1), div_pos hε hden, fun y₁ hy₁ hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  calc
    ‖br₂ y₁ - br₂ x₁‖ ≤ L₂ * ‖y₁ - x₁‖ := hlip y₁ hy₁ x₁ hx₁
    _ ≤ (L₂ + 1) * ‖y₁ - x₁‖ := by nlinarith [norm_nonneg (y₁ - x₁)]
    _ < (L₂ + 1) * (ε / (L₂ + 1)) := mul_lt_mul_of_pos_left hdist hden
    _ = ε := mul_div_cancel₀ ε hden.ne'

/-- If $\mathrm{br}_2 : E_1 \to E_2$ maps $X_1$ into $X_2$ and is Lipschitz on $X_1$, then
`singletonCorrespondence br₂` satisfies `IsRegularBestResponseOn`. -/
theorem IsLipschitzBestResponseMapOn.isRegularBestResponseOn {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {X₁ : Set E₁} {X₂ : Set E₂} {L₂ : ℝ} {br₂ : E₁ → E₂}
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂) :
    IsRegularBestResponseOn X₁ X₂ (singletonCorrespondence br₂) := by
  have hmaps := (isLipschitzBestResponseMapOn_iff.mp hbr₂).1
  rw [isRegularBestResponseOn_iff]
  refine ⟨fun x₁ hx₁ ↦ ?_, ?_⟩
  · rw [singletonCorrespondence_apply]
    exact ⟨Set.singleton_subset_iff.mpr (hmaps hx₁), Set.singleton_nonempty _,
      convex_singleton _, isCompact_singleton⟩
  · have heq : singletonCorrespondence br₂ = ({br₂ ·}) :=
      funext (singletonCorrespondence_apply br₂)
    rw [heq, upperHemicontinuousOn_singleton_iff]
    exact hbr₂.continuousOn

/-- Single-valuedness and correspondence Lipschitz continuity of $\mathrm{BR}_2$ over $X_1$ imply
`IsRegularBestResponseOn`. -/
theorem isRegularBestResponseOn_of_singleValued_lipschitz {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {X₁ : Set E₁} {X₂ : Set E₂} {L₂ : ℝ} {BR₂ : E₁ → Set E₂}
    (hsv : IsSingleValuedBestResponseOn X₁ X₂ BR₂)
    (hlip : IsLipschitzBestResponseCorrOn X₁ L₂ BR₂) :
    IsRegularBestResponseOn X₁ X₂ BR₂ := by
  classical
  have hsv' := isSingleValuedBestResponseOn_iff.mp hsv
  obtain ⟨hL₂, hlip'⟩ := isLipschitzBestResponseCorrOn_iff.mp hlip
  let br₂ : E₁ → E₂ := fun x₁ ↦ if hx₁ : x₁ ∈ X₁ then (hsv' x₁ hx₁).choose else 0
  have hbr₂_spec : ∀ x₁ (hx₁ : x₁ ∈ X₁), br₂ x₁ ∈ X₂ ∧ BR₂ x₁ = {br₂ x₁} := fun x₁ hx₁ ↦ by
    have heq : br₂ x₁ = (hsv' x₁ hx₁).choose := by simp only [br₂, hx₁, ↓reduceDIte]
    exact heq ▸ (hsv' x₁ hx₁).choose_spec
  have hmap_lip : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂ := by
    rw [isLipschitzBestResponseMapOn_iff]
    refine ⟨fun x₁ hx₁ ↦ (hbr₂_spec x₁ hx₁).1, hL₂, fun x₁ hx₁ y₁ hy₁ ↦ ?_⟩
    exact hlip' x₁ hx₁ y₁ hy₁ (br₂ x₁) ((hbr₂_spec x₁ hx₁).2.symm ▸ Set.mem_singleton _)
      (br₂ y₁) ((hbr₂_spec y₁ hy₁).2.symm ▸ Set.mem_singleton _)
  obtain ⟨hreg_pt, hreg_uhc⟩ := isRegularBestResponseOn_iff.mp hmap_lip.isRegularBestResponseOn
  rw [isRegularBestResponseOn_iff]
  refine ⟨fun x₁ hx₁ ↦ ?_, fun x₁ hx₁ ↦ ?_⟩
  · have hsing : singletonCorrespondence br₂ x₁ = BR₂ x₁ := by
      rw [singletonCorrespondence_apply, (hbr₂_spec x₁ hx₁).2]
    exact hsing ▸ hreg_pt x₁ hx₁
  · refine UpperHemicontinuousWithinAt.congr_of_eventuallyEq (hreg_uhc x₁ hx₁) hx₁ ?_
    filter_upwards [self_mem_nhdsWithin] with x₁' hx₁'
    rw [singletonCorrespondence_apply, (hbr₂_spec x₁' hx₁').2]

end StrongAssumptionsBridge

/-! ### Uniqueness of Nash equilibrium -/

section Uniqueness

section HilbertUniqueness

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [SeminormedAddCommGroup E₂] {X₁ : Set E₁} {X₂ : Set E₂} {J₁ : E₁ → E₂ → ℝ}

/-- Coupled constrained first-order optimality inequality for two Nash equilibria $p$ and $q$:
$\langle \nabla_{x_1} J_1(p_1, p_2) - \nabla_{x_1} J_1(q_1, q_2), p_1 - q_1 \rangle \le 0$. -/
theorem inner_partialGrad₁_nash_sub_nonpos {μ : ℝ} {BR₂ : E₁ → Set E₂}
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁) {p q : E₁ × E₂}
    (hp : IsNashEquilibrium X₁ X₂ J₁ BR₂ p) (hq : IsNashEquilibrium X₁ X₂ J₁ BR₂ q) :
    inner ℝ (partialGrad₁ J₁ p.1 p.2 - partialGrad₁ J₁ q.1 q.2) (p.1 - q.1) ≤ 0 := by
  obtain ⟨hp₂, hp₁_br, _⟩ := isNashEquilibrium_iff_player1BestResponse.mp hp
  obtain ⟨hq₂, hq₁_br, _⟩ := isNashEquilibrium_iff_player1BestResponse.mp hq
  have hp₁ : p.1 ∈ X₁ := player1BestResponse_subset hp₁_br
  have hq₁ : q.1 ∈ X₁ := player1BestResponse_subset hq₁_br
  have hconv := (isContConvexCostOn_iff.mp hJ₁.isContConvexCostOn).2
  have hdiff := (isStronglyConvexDiffCostOn_iff.mp hJ₁).2.2.1
  have hfoc_p := (mem_player1BestResponse_iff_inner_nonneg (hconv p.2 hp₂) hp₁
    (hdiff p.2 hp₂ p.1 hp₁)).mp hp₁_br q.1 hq₁
  have hfoc_q := (mem_player1BestResponse_iff_inner_nonneg (hconv q.2 hq₂) hq₁
    (hdiff q.2 hq₂ q.1 hq₁)).mp hq₁_br p.1 hp₁
  rw [show q.1 - p.1 = -(p.1 - q.1) by abel, inner_neg_right] at hfoc_p
  rw [inner_sub_left]
  linarith

/-- Cross-dependence Cauchy--Schwarz and Lipschitz lower bound: for $a_1, a_2 \in X_1$,
$b_1 \in \mathrm{BR}_2(a_1) \cap X_2$, and $b_2 \in \mathrm{BR}_2(a_2) \cap X_2$,
$\langle \nabla_{x_1} J_1(a_2, b_1) - \nabla_{x_1} J_1(a_2, b_2), a_1 - a_2 \rangle \ge
-L_{12} L_2 \|a_1 - a_2\|^2$. -/
theorem inner_partialGrad₁_cross_ge {L₁₂ L₂ : ℝ} {BR₂ : E₁ → Set E₂}
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hBR₂_lip : IsLipschitzBestResponseCorrOn X₁ L₂ BR₂)
    {a₁ a₂ : E₁} {b₁ b₂ : E₂} (ha₁ : a₁ ∈ X₁) (ha₂ : a₂ ∈ X₁)
    (hb₁_X : b₁ ∈ X₂) (hb₂_X : b₂ ∈ X₂) (hb₁ : b₁ ∈ BR₂ a₁) (hb₂ : b₂ ∈ BR₂ a₂) :
    -(L₁₂ * L₂) * ‖a₁ - a₂‖ ^ 2 ≤
      inner ℝ (partialGrad₁ J₁ a₂ b₁ - partialGrad₁ J₁ a₂ b₂) (a₁ - a₂) := by
  obtain ⟨hL₁₂, hcross⟩ := isCrossGradLipschitzOn_iff.mp hJ₁_cross
  obtain ⟨_, hlip⟩ := isLipschitzBestResponseCorrOn_iff.mp hBR₂_lip
  set Δg : E₁ := partialGrad₁ J₁ a₂ b₁ - partialGrad₁ J₁ a₂ b₂
  have hcs : -(‖Δg‖ * ‖a₁ - a₂‖) ≤ inner ℝ Δg (a₁ - a₂) := by
    have hle := real_inner_le_norm (-Δg) (a₁ - a₂)
    rw [inner_neg_left, norm_neg] at hle
    linarith
  have hstep₁ : -L₁₂ * ‖b₁ - b₂‖ * ‖a₁ - a₂‖ ≤ -(‖Δg‖ * ‖a₁ - a₂‖) := by
    have hmul := mul_le_mul_of_nonneg_right (hcross a₂ ha₂ b₁ hb₁_X b₂ hb₂_X)
      (norm_nonneg (a₁ - a₂))
    linarith
  have hstep₂ : -(L₁₂ * L₂) * ‖a₁ - a₂‖ ^ 2 ≤ -L₁₂ * ‖b₁ - b₂‖ * ‖a₁ - a₂‖ := by
    have hmul₁ := mul_le_mul_of_nonneg_left (hlip a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂) hL₁₂
    have hmul₂ := mul_le_mul_of_nonneg_right hmul₁ (norm_nonneg (a₁ - a₂))
    nlinarith [sq (‖a₁ - a₂‖)]
  exact (hstep₂.trans hstep₁).trans hcs

/-- Monotonicity-margin energy inequality between any two Nash equilibria $p$ and $q$:
$(\mu - L_{12} L_2) \|p_1 - q_1\|^2 \le 0$. -/
theorem monotonicityMargin_mul_norm_nash_sub_sq_nonpos {μ L₁₂ L₂ : ℝ} {BR₂ : E₁ → Set E₂}
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hBR₂_lip : IsLipschitzBestResponseCorrOn X₁ L₂ BR₂)
    {p q : E₁ × E₂} (hp : IsNashEquilibrium X₁ X₂ J₁ BR₂ p)
    (hq : IsNashEquilibrium X₁ X₂ J₁ BR₂ q) :
    monotonicityMargin μ L₁₂ L₂ * ‖p.1 - q.1‖ ^ 2 ≤ 0 := by
  obtain ⟨hp₁, hp₂, _, hp_br₂⟩ := isNashEquilibrium_iff.mp hp
  obtain ⟨hq₁, hq₂, _, hq_br₂⟩ := isNashEquilibrium_iff.mp hq
  have h_foc := inner_partialGrad₁_nash_sub_nonpos hJ₁ hp hq
  have h_mu := inner_partialGrad₁_sub_ge hJ₁ hp₁ hq₁ hp₂
  have h_cross := inner_partialGrad₁_cross_ge hJ₁_cross hBR₂_lip hp₁ hq₁ hp₂ hq₂ hp_br₂ hq_br₂
  have h_split :
      partialGrad₁ J₁ p.1 p.2 - partialGrad₁ J₁ q.1 q.2 =
        (partialGrad₁ J₁ p.1 p.2 - partialGrad₁ J₁ q.1 p.2) +
          (partialGrad₁ J₁ q.1 p.2 - partialGrad₁ J₁ q.1 q.2) := by abel
  rw [h_split, inner_add_left] at h_foc
  rw [monotonicityMargin_def]
  linarith

/-- Uniqueness of Nash equilibrium in general Hilbert--seminormed spaces: under $\mu$-strong
convexity of $J_1(\cdot, x_2)$, $L_{12}$-Lipschitz cross-dependence of $\nabla_{x_1} J_1$,
single-valuedness and $L_2$-Lipschitz continuity of $\mathrm{BR}_2$, and $L_{12} L_2 < \mu$, any
two Nash equilibria $p$ and $q$ are equal. -/
theorem eq_of_isNashEquilibrium {μ L₁₂ L₂ : ℝ} {BR₂ : E₁ → Set E₂}
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hBR₂_sv : IsSingleValuedBestResponseOn X₁ X₂ BR₂)
    (hBR₂_lip : IsLipschitzBestResponseCorrOn X₁ L₂ BR₂)
    (hdom : L₁₂ * L₂ < μ) {p q : E₁ × E₂}
    (hp : IsNashEquilibrium X₁ X₂ J₁ BR₂ p) (hq : IsNashEquilibrium X₁ X₂ J₁ BR₂ q) :
    p = q := by
  have hmargin_le :=
    monotonicityMargin_mul_norm_nash_sub_sq_nonpos hJ₁ hJ₁_cross hBR₂_lip hp hq
  rw [monotonicityMargin_def] at hmargin_le
  have hsq_zero : ‖p.1 - q.1‖ ^ 2 = 0 := by nlinarith [sub_pos.mpr hdom, sq_nonneg ‖p.1 - q.1‖]
  have hp₁_eq : p.1 = q.1 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))
  obtain ⟨hp₁, _, _, hp_br₂⟩ := isNashEquilibrium_iff.mp hp
  obtain ⟨_, _, _, hq_br₂⟩ := isNashEquilibrium_iff.mp hq
  obtain ⟨x₂, _, hBR₂_eq⟩ := (isSingleValuedBestResponseOn_iff.mp hBR₂_sv) p.1 hp₁
  have hp₂_eq : p.2 = x₂ := Set.mem_singleton_iff.mp (hBR₂_eq ▸ hp_br₂)
  have hq₂_eq : q.2 = x₂ := Set.mem_singleton_iff.mp (hBR₂_eq ▸ hp₁_eq.symm ▸ hq_br₂)
  exact Prod.ext hp₁_eq (hp₂_eq.trans hq₂_eq.symm)

/-- Specialization of `eq_of_isNashEquilibrium` to a single-valued Lipschitz reaction map
$\mathrm{br}_2$. -/
theorem eq_of_isNashEquilibrium_singletonCorrespondence {μ L₁₂ L₂ : ℝ} {br₂ : E₁ → E₂}
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂) (hdom : L₁₂ * L₂ < μ)
    {p q : E₁ × E₂} (hp : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) p)
    (hq : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) q) :
    p = q := by
  obtain ⟨hsv, hlip⟩ := isLipschitzBestResponseMapOn_iff_singletonCorrespondence.mp hbr₂
  exact eq_of_isNashEquilibrium hJ₁ hJ₁_cross hsv hlip hdom hp hq

end HilbertUniqueness

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {X₁ : Set E₁} {X₂ : Set E₂} {μ L₁₂ L₂ : ℝ} {J₁ : E₁ → E₂ → ℝ}

/-- **Existence and uniqueness of Nash equilibrium** (correspondence form): in finite-dimensional
spaces $E_1, E_2$, under nonempty compact convex feasible sets $X_1, X_2$, $\mu$-strong convexity
and differentiability of $J_1(\cdot, x_2)$, $L_{12}$-Lipschitz cross-sensitivity of
$\nabla_{x_1} J_1$, single-valuedness and $L_2$-Lipschitz continuity of $\mathrm{BR}_2$, and
$L_{12} L_2 < \mu$, the asymmetric-information game admits a unique Nash equilibrium. -/
theorem existsUnique_isNashEquilibrium {BR₂ : E₁ → Set E₂}
    (hX₁ : IsCompactConvexFeasible X₁) (hX₂ : IsCompactConvexFeasible X₂)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hBR₂_sv : IsSingleValuedBestResponseOn X₁ X₂ BR₂)
    (hBR₂_lip : IsLipschitzBestResponseCorrOn X₁ L₂ BR₂) (hdom : L₁₂ * L₂ < μ) :
    ∃! p, IsNashEquilibrium X₁ X₂ J₁ BR₂ p := by
  obtain ⟨p, hp⟩ :=
    exists_isNashEquilibrium hX₁ hX₂ hJ₁.isContConvexCostOn
      (isRegularBestResponseOn_of_singleValued_lipschitz hBR₂_sv hBR₂_lip)
  exact ⟨p, hp, fun q hq ↦ eq_of_isNashEquilibrium hJ₁ hJ₁_cross hBR₂_sv hBR₂_lip hdom hq hp⟩

/-- **Existence and uniqueness of Nash equilibrium** (single-valued reaction map form): under
`IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂` and $L_{12} L_2 < \mu$, the game with best-response
correspondence `singletonCorrespondence br₂` admits a unique Nash equilibrium. -/
theorem existsUnique_isNashEquilibrium_singletonCorrespondence {br₂ : E₁ → E₂}
    (hX₁ : IsCompactConvexFeasible X₁) (hX₂ : IsCompactConvexFeasible X₂)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂) (hdom : L₁₂ * L₂ < μ) :
    ∃! p, IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) p := by
  obtain ⟨hsv, hlip⟩ := isLipschitzBestResponseMapOn_iff_singletonCorrespondence.mp hbr₂
  exact existsUnique_isNashEquilibrium hX₁ hX₂ hJ₁ hJ₁_cross hsv hlip hdom

end Uniqueness

end Papers.arxiv_2603_17058

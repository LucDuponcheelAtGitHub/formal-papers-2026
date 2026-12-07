module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranav Agarwal, Gheorghe Craciun, Abhishek
   Deshpande, Jiaxin Jin, "Extinction in Reaction Network Models", arXiv:2601.08801,
   https://arxiv.org/abs/2601.08801. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ReactionNetwork.EuclideanGraph

/-!
# Reaction Networks, Graphic Properties, Deficiency, and Mass-Action Kinetics

Section 2 of Agarwal, Craciun, Deshpande, and Jin (`arXiv:2601.08801`, 2026), built directly on
`Dynamics.EuclideanReactionNetwork` from `PaperLib.Dynamics.ReactionNetwork.EuclideanGraph`:
Definitions 2.1–2.3, Example 2.4, Definitions
2.5–2.6, and Lemma 2.7.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_08801

open Dynamics Finset Function Relation Set
open scoped Matrix

/-- A finite Euclidean embedded reaction network `G = (V, E)` in `σ → ℝ` (Definition 2.1). -/
abbrev ReactionNetwork := Dynamics.EuclideanReactionNetwork

namespace ReactionNetwork

/-! ### 1. Reaction Networks and Graphic Properties (Definitions 2.1–2.2) -/

section GraphProperties
variable {σ : Type*} (G : ReactionNetwork σ)

/-- The reaction vector `y' - y ∈ ℝ^σ` of a directed edge `e = (y, y')`. -/
abbrev reactionVec (e : (σ → ℝ) × (σ → ℝ)) : σ → ℝ := EuclideanReactionNetwork.reactionVec e
theorem reactionVec_def (e : (σ → ℝ) × (σ → ℝ)) : reactionVec e = e.2 - e.1 := rfl
theorem reactionVec_apply (e : (σ → ℝ) × (σ → ℝ)) (i : σ) : reactionVec e i = e.2 i - e.1 i := rfl
/-- The underlying finite directed graph of `G` on `G.V`. -/
abbrev toDigraph : Digraph G.V := EuclideanReactionNetwork.toDigraph G
theorem toDigraph_adj_iff (u v : G.V) : G.toDigraph.Adj u v ↔ (u.1, v.1) ∈ G.E := Iff.rfl
theorem toDigraph_isLoopless : G.toDigraph.IsLoopless :=
  EuclideanReactionNetwork.toDigraph_isLoopless G
/-- A linkage class of `G` (weakly connected component, Definition 2.2(a)). -/
abbrev LinkageClass := G.toDigraph.WCC
/-- The linkage class containing vertex `u : G.V`. -/
abbrev toLinkageClass (u : G.V) : G.LinkageClass := EuclideanReactionNetwork.toLinkageClass G u
/-- The number `ℓ` of linkage classes of `G`. -/
noncomputable abbrev linkageClassCount : ℕ := EuclideanReactionNetwork.linkageClassCount G
theorem linkageClassCount_def : G.linkageClassCount = Nat.card G.LinkageClass := rfl
/-- A strongly connected component of `G` (Definition 2.2(b)). -/
abbrev SCC := G.toDigraph.SCC
/-- The strongly connected component containing vertex `u : G.V`. -/
abbrev toSCC (u : G.V) : G.SCC := EuclideanReactionNetwork.toSCC G u
/-- A strongly connected component `SC` is terminal if no reaction leaves it (Def. 2.2(c)). -/
abbrev IsTerminalSCC (SC : G.SCC) : Prop := EuclideanReactionNetwork.IsTerminalSCC G SC
theorem isTerminalSCC_def (SC : G.SCC) : G.IsTerminalSCC SC = SC.IsSink := rfl
theorem isTerminalSCC_iff (SC : G.SCC) : G.IsTerminalSCC SC ↔
    ∀ e ∈ G.E, ∀ hu : e.1 ∈ G.V, ∀ hv : e.2 ∈ G.V,
      ⟨e.1, hu⟩ ∈ SC.carrier → ⟨e.2, hv⟩ ∈ SC.carrier :=
  EuclideanReactionNetwork.isTerminalSCC_iff G SC
/-- `L` is strongly connected if every reaction in `L` has a return path (Def. 2.2(b)). -/
abbrev IsStronglyConnectedLinkageClass (L : G.LinkageClass) : Prop :=
  EuclideanReactionNetwork.IsStronglyConnectedLinkageClass G L
theorem isStronglyConnectedLinkageClass_def (L : G.LinkageClass) :
    G.IsStronglyConnectedLinkageClass L ↔ ∀ u ∈ L.carrier, ∀ v ∈ L.carrier,
      G.toDigraph.Adj u v → ReflTransGen G.toDigraph.Adj v u := Iff.rfl
/-- `G` is weakly reversible if every linkage class is strongly connected (Def. 2.2(b)). -/
abbrev IsWeaklyReversible : Prop := EuclideanReactionNetwork.IsWeaklyReversible G
theorem isWeaklyReversible_def :
    G.IsWeaklyReversible ↔ ∀ L : G.LinkageClass, G.IsStronglyConnectedLinkageClass L := Iff.rfl
theorem isWeaklyReversible_iff_forall_adj :
    G.IsWeaklyReversible ↔ ∀ u v : G.V, G.toDigraph.Adj u v → ReflTransGen G.toDigraph.Adj v u :=
  EuclideanReactionNetwork.isWeaklyReversible_iff_forall_adj G
theorem isWeaklyReversible_iff_forall_isTerminalSCC :
    G.IsWeaklyReversible ↔ ∀ SC : G.SCC, G.IsTerminalSCC SC :=
  EuclideanReactionNetwork.isWeaklyReversible_iff_forall_isTerminalSCC G
/-- `G` is consistent if `∑_{e ∈ E} λ_e (e.2 - e.1) = 0` for some `λ > 0` (Def. 2.2(d)). -/
abbrev IsConsistent : Prop := EuclideanReactionNetwork.IsConsistent G
theorem isConsistent_def : G.IsConsistent ↔
    ∃ lam : G.E → ℝ, (∀ e : G.E, 0 < lam e) ∧ ∑ e : G.E, lam e • reactionVec e.1 = 0 := Iff.rfl
theorem IsWeaklyReversible.isConsistent (hwr : G.IsWeaklyReversible) : G.IsConsistent :=
  EuclideanReactionNetwork.IsWeaklyReversible.isConsistent G hwr
end GraphProperties

/-! ### 2. Mass-Action Kinetics, Stoichiometry, and Steady States (Definitions 2.3 & 2.5) -/

section KineticsAndStoichiometry
variable {σ : Type*} [Fintype σ] (G : ReactionNetwork σ)

/-- Positive reaction rate vector `k : G.E → ℝ`. -/
abbrev HasPosRates (k : G.E → ℝ) : Prop := EuclideanReactionNetwork.HasPosRates G k
/-- Monomial `x^y = ∏ i, (x i) ^ (y i)` on `σ → ℝ`. -/
noncomputable abbrev complexPower (x y : σ → ℝ) : ℝ := EuclideanReactionNetwork.complexPower x y
theorem complexPower_def (x y : σ → ℝ) : complexPower x y = ∏ i : σ, (x i) ^ (y i) := rfl
theorem complexPower_pos {x : σ → ℝ} (hx : ∀ i, 0 < x i) (y : σ → ℝ) : 0 < complexPower x y :=
  EuclideanReactionNetwork.complexPower_pos hx y
theorem complexPower_one (y : σ → ℝ) : complexPower (fun _ : σ ↦ (1 : ℝ)) y = 1 :=
  EuclideanReactionNetwork.complexPower_one y
/-- Mass-action drift vector field `f_{G, k}(x) = ∑_{e ∈ E} k_e x^{e.1} (e.2 - e.1)` (Def. 2.3). -/
noncomputable abbrev massActionDrift (k : G.E → ℝ) (x : σ → ℝ) : σ → ℝ :=
  EuclideanReactionNetwork.massActionDrift G k x
theorem massActionDrift_def (k : G.E → ℝ) (x : σ → ℝ) :
    G.massActionDrift k x = ∑ e : G.E, (k e * complexPower x e.1.1) • reactionVec e.1 := rfl
theorem massActionDrift_apply (k : G.E → ℝ) (x : σ → ℝ) (i : σ) :
    G.massActionDrift k x i = ∑ e : G.E, k e * complexPower x e.1.1 * (e.1.2 i - e.1.1 i) :=
  EuclideanReactionNetwork.massActionDrift_apply G k x i
/-- Every complex vector `y ∈ G.V` has non-negative integer coordinates (Def. 2.3(b)). -/
abbrev HasNatComplexes : Prop := EuclideanReactionNetwork.HasNatComplexes G
/-- Canonical bridge into `ODE.MassActionNetwork` when `G.HasNatComplexes` holds. -/
noncomputable abbrev toMassActionNetwork (hnat : G.HasNatComplexes) (k : G.E → ℝ) :
    ODE.MassActionNetwork σ G.V G.E ℝ := EuclideanReactionNetwork.toMassActionNetwork G hnat k
theorem toMassActionNetwork_massActionDrift_eq (hnat : G.HasNatComplexes) (k : G.E → ℝ)
    (x : σ → ℝ) : (G.toMassActionNetwork hnat k).massActionDrift x = G.massActionDrift k x :=
  EuclideanReactionNetwork.toMassActionNetwork_massActionDrift_eq G hnat k x
end KineticsAndStoichiometry

/-! ### 3. Stoichiometry, Steady States, and Deficiency (Definitions 2.3, 2.5–2.6, Lemma 2.7) -/

section StoichiometryAndDeficiency
variable {σ : Type*} (G : ReactionNetwork σ)

/-- The stoichiometric subspace `𝒮_G = span {y' - y : y → y' ∈ E}` (Definition 2.3(b)). -/
abbrev stoichiometricSubspace : Submodule ℝ (σ → ℝ) :=
  EuclideanReactionNetwork.stoichiometricSubspace G
theorem stoichiometricSubspace_def :
    G.stoichiometricSubspace = Submodule.span ℝ (Set.range fun e : G.E ↦ reactionVec e.1) := rfl
theorem reactionVec_mem_stoichiometricSubspace (e : G.E) :
    reactionVec e.1 ∈ G.stoichiometricSubspace :=
  EuclideanReactionNetwork.reactionVec_mem_stoichiometricSubspace G e
theorem massActionDrift_mem_stoichiometricSubspace [Fintype σ] (k : G.E → ℝ) (x : σ → ℝ) :
    G.massActionDrift k x ∈ G.stoichiometricSubspace :=
  EuclideanReactionNetwork.massActionDrift_mem_stoichiometricSubspace G k x
/-- The stoichiometric compatibility class `𝒮_{x₀} = (x₀ + 𝒮_G) ∩ ℝ_{>0}^σ` (Def. 2.3(b)). -/
abbrev stoichiometricCompatibilityClass (x₀ : σ → ℝ) : Set (σ → ℝ) :=
  EuclideanReactionNetwork.stoichiometricCompatibilityClass G x₀
theorem stoichiometricCompatibilityClass_def (x₀ : σ → ℝ) : G.stoichiometricCompatibilityClass x₀ =
    {x : σ → ℝ | (x - x₀ ∈ G.stoichiometricSubspace) ∧ ∀ i, 0 < x i} := rfl
theorem mem_stoichiometricCompatibilityClass_iff {x₀ x : σ → ℝ} :
    x ∈ G.stoichiometricCompatibilityClass x₀ ↔
      (x - x₀ ∈ G.stoichiometricSubspace) ∧ ∀ i, 0 < x i := Iff.rfl
theorem mem_stoichiometricCompatibilityClass_self {x₀ : σ → ℝ} (hx₀ : ∀ i, 0 < x₀ i) :
    x₀ ∈ G.stoichiometricCompatibilityClass x₀ :=
  EuclideanReactionNetwork.mem_stoichiometricCompatibilityClass_self G hx₀
/-- `x^* ∈ ℝ_{>0}^σ` is a positive steady state of `(G, k)` (Definition 2.5(a)). -/
abbrev IsPosEquilibrium [Fintype σ] (k : G.E → ℝ) (x : σ → ℝ) : Prop :=
  EuclideanReactionNetwork.IsPosEquilibrium G k x
/-- `x^* ∈ ℝ_{>0}^σ` is a complex-balanced steady state of `(G, k)` (Definition 2.5(b)). -/
noncomputable abbrev IsComplexBalancedEquilibrium [Fintype σ] (k : G.E → ℝ) (x : σ → ℝ) :
    Prop := EuclideanReactionNetwork.IsComplexBalancedEquilibrium G k x
theorem IsComplexBalancedEquilibrium.isPosEquilibrium [Fintype σ] {k : G.E → ℝ} {x : σ → ℝ}
    (hcb : G.IsComplexBalancedEquilibrium k x) : G.IsPosEquilibrium k x :=
  EuclideanReactionNetwork.IsComplexBalancedEquilibrium.isPosEquilibrium G hcb
/-- Dimension `s = dim_ℝ 𝒮_G` of the stoichiometric subspace of `G` (Definition 2.6). -/
noncomputable abbrev stoichiometricDim : ℕ := EuclideanReactionNetwork.stoichiometricDim G
theorem stoichiometricDim_def :
    G.stoichiometricDim = Module.finrank ℝ G.stoichiometricSubspace := rfl
/-- The stoichiometric deficiency `δ = |V| - ℓ - s` of `G` (Definition 2.6). -/
noncomputable abbrev deficiency : ℕ := EuclideanReactionNetwork.deficiency G
theorem deficiency_def : G.deficiency = G.V.card - G.linkageClassCount - G.stoichiometricDim := rfl
/-- Stoichiometric subspace associated with a linkage class `L` of `G` (Lemma 2.7(b)). -/
abbrev linkageStoichiometricSubspace (L : G.LinkageClass) : Submodule ℝ (σ → ℝ) :=
  EuclideanReactionNetwork.linkageStoichiometricSubspace G L
theorem linkageStoichiometricSubspace_def (L : G.LinkageClass) :
    G.linkageStoichiometricSubspace L = Submodule.span ℝ {v : σ → ℝ | ∃ e : G.E,
      (⟨e.1.1, G.source_mem e.1 e.2⟩ : G.V) ∈ L.carrier ∧
        (⟨e.1.2, G.target_mem e.1 e.2⟩ : G.V) ∈ L.carrier ∧ reactionVec e.1 = v} := rfl
theorem linkageStoichiometricSubspace_le (L : G.LinkageClass) :
    G.linkageStoichiometricSubspace L ≤ G.stoichiometricSubspace :=
  EuclideanReactionNetwork.linkageStoichiometricSubspace_le G L
theorem iSup_linkageStoichiometricSubspace_eq :
    (⨆ L : G.LinkageClass, G.linkageStoichiometricSubspace L) = G.stoichiometricSubspace :=
  EuclideanReactionNetwork.iSup_linkageStoichiometricSubspace_eq G
theorem linkageStoichiometricSubspace_eq_vectorSpan (L : G.LinkageClass) :
    G.linkageStoichiometricSubspace L = vectorSpan ℝ (Subtype.val '' L.carrier) :=
  EuclideanReactionNetwork.linkageStoichiometricSubspace_eq_vectorSpan G L
/-- The vertices within a linkage class `L` are affinely independent (Lemma 2.7(a)). -/
abbrev IsAffinelyIndependentLinkageClass (L : G.LinkageClass) : Prop :=
  EuclideanReactionNetwork.IsAffinelyIndependentLinkageClass G L
theorem isAffinelyIndependentLinkageClass_def (L : G.LinkageClass) :
    G.IsAffinelyIndependentLinkageClass L ↔ AffineIndependent ℝ (fun u : L.carrier ↦ u.1.1) :=
  Iff.rfl
theorem finrank_linkageStoichiometricSubspace_le (L : G.LinkageClass) :
    Module.finrank ℝ (G.linkageStoichiometricSubspace L) ≤ L.finset.card - 1 :=
  EuclideanReactionNetwork.finrank_linkageStoichiometricSubspace_le G L
theorem finrank_linkageStoichiometricSubspace_eq_iff (L : G.LinkageClass) :
    Module.finrank ℝ (G.linkageStoichiometricSubspace L) = L.finset.card - 1 ↔
      G.IsAffinelyIndependentLinkageClass L :=
  EuclideanReactionNetwork.finrank_linkageStoichiometricSubspace_eq_iff G L
theorem stoichiometricDim_add_linkageClassCount_le_card :
    G.stoichiometricDim + G.linkageClassCount ≤ G.V.card :=
  EuclideanReactionNetwork.stoichiometricDim_add_linkageClassCount_le_card G
theorem deficiency_add_linkageClassCount_add_stoichiometricDim :
    G.deficiency + G.linkageClassCount + G.stoichiometricDim = G.V.card :=
  EuclideanReactionNetwork.deficiency_add_linkageClassCount_add_stoichiometricDim G
theorem deficiency_eq_zero_iff : G.deficiency = 0 ↔
    (∀ L : G.LinkageClass, G.IsAffinelyIndependentLinkageClass L) ∧
      iSupIndep G.linkageStoichiometricSubspace :=
  EuclideanReactionNetwork.deficiency_eq_zero_iff G
end StoichiometryAndDeficiency

/-! ### 4. Example 2.4 -/

section Example24

/-- The reaction network `X₁ + X₂ → 2X₁`, `X₂ + X₃ → X₁ + X₃`, `X₁ + X₃ → 2X₁` in `ℝ³`
from Example 2.4. -/
@[expose] noncomputable def example24Network : ReactionNetwork (Fin 3) where
  V := ({(![1, 1, 0] : Fin 3 → ℝ), ![2, 0, 0], ![0, 1, 1], ![1, 0, 1]} : Finset (Fin 3 → ℝ))
  E := ({((![1, 1, 0] : Fin 3 → ℝ), ![2, 0, 0]), (![0, 1, 1], ![1, 0, 1]),
    (![1, 0, 1], ![2, 0, 0])} : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)))
  source_mem := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl | rfl <;> simp only [true_or, or_true]
  target_mem := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl | rfl <;> simp only [true_or, or_true]
  no_self_loop := by
    intro e he h; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact absurd (congrFun h 0) (by norm_num)
  no_isolated := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨(![1, 1, 0], ![2, 0, 0]), by simp, Or.inl rfl⟩
    · exact ⟨(![1, 1, 0], ![2, 0, 0]), by simp, Or.inr rfl⟩
    · exact ⟨(![0, 1, 1], ![1, 0, 1]), by simp, Or.inl rfl⟩
    · exact ⟨(![0, 1, 1], ![1, 0, 1]), by simp, Or.inr rfl⟩

theorem example2_4Network_V : example24Network.V =
    ({(![1, 1, 0] : Fin 3 → ℝ), ![2, 0, 0], ![0, 1, 1], ![1, 0, 1]} : Finset (Fin 3 → ℝ)) := rfl
theorem example2_4Network_E : example24Network.E =
    ({((![1, 1, 0] : Fin 3 → ℝ), ![2, 0, 0]), (![0, 1, 1], ![1, 0, 1]),
      (![1, 0, 1], ![2, 0, 0])} : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ))) := rfl

/-- The stoichiometric subspace of `example24Network` is `span {(1, -1, 0), (1, 0, -1)}`. -/
theorem stoichiometricSubspace_example2_4Network :
    example24Network.stoichiometricSubspace =
      Submodule.span ℝ ({(![1, -1, 0] : Fin 3 → ℝ), ![1, 0, -1]} : Set (Fin 3 → ℝ)) := by
  have h12 : reactionVec ((![1, 1, 0] : Fin 3 → ℝ), ![2, 0, 0]) = ![1, -1, 0] := by
    ext i; fin_cases i <;> norm_num [reactionVec_apply]
  have h23 : reactionVec ((![0, 1, 1] : Fin 3 → ℝ), ![1, 0, 1]) = ![1, -1, 0] := by
    ext i; fin_cases i <;> norm_num [reactionVec_apply]
  have h13 : reactionVec ((![1, 0, 1] : Fin 3 → ℝ), ![2, 0, 0]) = ![1, 0, -1] := by
    ext i; fin_cases i <;> norm_num [reactionVec_apply]
  apply le_antisymm
  · rw [stoichiometricSubspace_def, Submodule.span_le]; rintro _ ⟨⟨e, he⟩, rfl⟩; dsimp only
    simp only [example2_4Network_E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> [rw [h12]; rw [h23]; rw [h13]] <;>
      exact Submodule.subset_span (by simp)
  · rw [Submodule.span_le]; rintro v (rfl | rfl)
    · rw [← h12]; exact example24Network.reactionVec_mem_stoichiometricSubspace
        ⟨(![1, 1, 0], ![2, 0, 0]), by simp [example2_4Network_E]⟩
    · rw [← h13]; exact example24Network.reactionVec_mem_stoichiometricSubspace
        ⟨(![1, 0, 1], ![2, 0, 0]), by simp [example2_4Network_E]⟩

/-- The stoichiometric compatibility class of `x₀` in `example24Network` is
`{x ∈ ℝ_{>0}³ | x 0 + x 1 + x 2 = x₀ 0 + x₀ 1 + x₀ 2}`. -/
theorem stoichiometricCompatibilityClass_example2_4Network (x₀ x : Fin 3 → ℝ) :
    x ∈ example24Network.stoichiometricCompatibilityClass x₀ ↔
      (∀ i, 0 < x i) ∧ x 0 + x 1 + x 2 = x₀ 0 + x₀ 1 + x₀ 2 := by
  rw [mem_stoichiometricCompatibilityClass_iff, stoichiometricSubspace_example2_4Network, and_comm]
  refine and_congr_right fun _ ↦ ⟨fun hsub ↦ ?_, fun hsum ↦ ?_⟩
  · have horth : ∀ v ∈ Submodule.span ℝ
        ({(![1, -1, 0] : Fin 3 → ℝ), ![1, 0, -1]} : Set (Fin 3 → ℝ)), v 0 + v 1 + v 2 = 0 :=
      fun v hv ↦ Submodule.span_induction (by rintro _ (rfl | rfl) <;> norm_num) (by simp)
        (fun _ _ _ _ h1 h2 ↦ by simp only [Pi.add_apply]; linarith)
        (fun a _ _ h1 ↦ by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination a * h1) hv
    have h0 := horth (x - x₀) hsub; simp only [Pi.sub_apply] at h0; linarith
  · have hdecomp : x - x₀ = (x₀ 1 - x 1) • (![1, -1, 0] : Fin 3 → ℝ) +
        (x₀ 2 - x 2) • (![1, 0, -1] : Fin 3 → ℝ) := by
      ext i; fin_cases i <;> dsimp <;> linarith
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- All complex coordinates in `example24Network` are natural numbers. -/
theorem example2_4Network_hasNatComplexes : example24Network.HasNatComplexes := by
  intro y hy i; simp only [example2_4Network_V, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> fin_cases i <;> dsimp <;> first
    | exact ⟨0, Nat.cast_zero.symm⟩ | exact ⟨1, Nat.cast_one.symm⟩
    | exact ⟨2, (Nat.cast_ofNat (n := 2)).symm⟩

/-- `example24Network` is not weakly reversible (no reaction leaves complex `(2, 0, 0)`). -/
theorem example2_4Network_not_weaklyReversible : ¬ example24Network.IsWeaklyReversible := by
  intro hwr
  let u : example24Network.V := ⟨![1, 1, 0], by simp [example2_4Network_V]⟩
  let v : example24Network.V := ⟨![2, 0, 0], by simp [example2_4Network_V]⟩
  have hadj : example24Network.toDigraph.Adj u v := by simp [example2_4Network_E, u, v]
  have hret := (isWeaklyReversible_iff_forall_adj example24Network).mp hwr u v hadj
  rcases ReflTransGen.cases_head hret with hvu | ⟨w, hvw, _⟩
  · exact absurd (congrFun (congrArg Subtype.val hvu) 0) (by norm_num [u, v])
  · simp only [toDigraph_adj_iff, example2_4Network_E, Finset.mem_insert, Finset.mem_singleton,
      v] at hvw
    rcases hvw with h | h | h <;> exact absurd (congrFun (congrArg Prod.fst h) 0) (by norm_num)

/-- Every stoichiometric compatibility class of `example24Network` is bounded. -/
theorem example2_4Network_stoichiometricCompatibilityClass_isBounded (xhat : Fin 3 → ℝ) :
    Bornology.IsBounded (example24Network.stoichiometricCompatibilityClass xhat) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨|xhat 0 + xhat 1 + xhat 2|, fun x hx ↦ ?_⟩
  obtain ⟨hx_pos, hx_sum⟩ := (stoichiometricCompatibilityClass_example2_4Network xhat x).mp hx
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro i; rw [Real.norm_eq_abs, abs_of_pos (hx_pos i)]
  exact (by fin_cases i <;> dsimp <;> linarith [hx_pos 0, hx_pos 1, hx_pos 2] :
    x i ≤ xhat 0 + xhat 1 + xhat 2).trans (le_abs_self _)
end Example24
end ReactionNetwork
end Papers.arxiv_2601_08801

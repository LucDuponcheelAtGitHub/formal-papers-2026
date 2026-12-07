module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës,
"An Information Theoretic Proof of the Radon-Nikodym Theorem",
arXiv:2601.09308 (v2), https://arxiv.org/abs/2601.09308.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Fintype.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Closure
public import Mathlib.Order.Concept
public import Mathlib.Topology.Sets.Opens
public import PaperLib.Order.Lattice.AntichainBirkhoff
public import PaperLib.Order.Lattice.MetricLattice.Valuation

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Lattices, Concept Lattices, and Valuations

Formalization of Section II ("Lattices and valuations", `RadonArXiv.tex` lines 105–372) of
Peter Harremoës, *An Information Theoretic Proof of the Radon-Nikodym Theorem*
(`arXiv:2601.09308v2`).

We formalize:
1. **Shannon inequalities and functional dependency lattices** (Section II-A, `RadonArXiv.tex`
   lines 118–174): `IsShannonSubmodular` (strictness $H(\emptyset) = 0$, monotonicity, and
   submodularity $H(S \cap T) + H(S \cup T) \le H(S) + H(T)$), the functional dependency closure
   operator `funcDepClosure` ($cl(S) = \bigcup \{T \supseteq S \mid H(T) = H(S)\}$), its closure
   properties (`le_funcDepClosure`, `eval_funcDepClosure`, `monotone_funcDepClosure`,
   `funcDepClosure_idem`), the lattice `FuncDepClosed H` of functionally closed subsets with
   meet $S \cap T$ and join $cl(S \cup T)$, and strictness, monotonicity, strict monotonicity,
   and submodularity of the restricted entropy function on `FuncDepClosed H`.
2. **Concept lattices and co-closure operators** (Section II-B, `RadonArXiv.tex` lines 176–230):
   the canonical order isomorphism `orderIsoConceptSelf` from any complete lattice $L$ to
   $\mathrm{Concept}\,L\,L\,(\cdot \le \cdot)$, cardinality monotonicity, strict monotonicity,
   and supermodularity `supermodular_conceptCard` on finite concept lattices, the co-closure
   operator `cocl` ($\mathrm{cocl}_v(x) = \inf \{y \le x \mid v(y) = v(x)\}$) associated with a
   strict, monotone, supermodular function (`IsStrictMonotoneSupermodular`), its lattice of
   co-closed elements `CoClosedElements v`, and strict monotonicity and supermodularity of the
   restricted valuation on `CoClosedElements v`.
3. **Valuations, modularity, distributivity, and maximal-chain join-irreducibles** (Section II-C,
   `RadonArXiv.tex` lines 231–372):
   - `IsLatticeValuation` ($v(\bot) = 0$, monotonicity, and `Order.IsValuation`), together with
     extended-real co-closedness `IsCoClosed`.
   - **Proposition 1** (`instModularLatticeCoClosedElements`,
     `instModularLatticeCoClosedElements_ennreal`, `exists_boolProd_coClosed_not_lattice_of_top`):
     for a finite lattice $L$ equipped with a finite-valued lattice valuation
     $v : L \to \mathbb{R}$ (or $\mu : L \to [0, \infty]$ with $\mu(x) \ne \top$),
     `CoClosedElements` is a modular lattice, whereas co-closed elements need not form a lattice
     when a $[0, \infty]$-valued valuation attains $\infty$.
   - **Proposition 2** (`concept_sup_extent_eq_union_of_card_valuation`,
     `distribLattice_concept_of_card_valuation`,
     `exists_infinite_concept_encard_valuation_not_distrib`): if `conceptCard` is a valuation on
     a finite concept lattice $\mathrm{Concept}\,G\,M\,r$, then $(c_1 \sqcup c_2).\mathrm{extent}
     = c_1.\mathrm{extent} \cup c_2.\mathrm{extent}$ and $\mathrm{Concept}\,G\,M\,r$ is a
     distributive lattice; on an infinite object set $G$, extent cardinality can be a valuation
     while $\mathrm{Concept}\,G\,M\,r$ fails to be distributive.
   - **Join-irreducible lower covers and Proposition 3**
     (`irredLowerCover`, `irredLowerCover_covBy`, `eq_irredLowerCover_of_covBy`,
     `exists_supIrred_chain_decomposition`): in a finite distributive lattice $L$, any maximal
     chain $m_0 \lessdot m_1 \lessdot \dots \lessdot m_r$ admits a sequence $j_0, \dots, j_{r-1}$
     of join-irreducible elements with $m_{i+1} = m_i \sqcup j_i$ and
     $m_i \sqcap j_i = j_i^-$.
   - **Example 4** (`opensDistribLattice`, `opens_measurableSet_borel`,
     `opensOrderEmbeddingBorelSubtype`, `exists_not_isCompl_opens_real`): the open sets
     `TopologicalSpace.Opens X` form a distributive lattice that order-embeds into the Borel
     $\sigma$-algebra `borel X`, while failing to be Boolean in general (witnessed on $\mathbb{R}$).
   - **Concrete non-vacuity and benchmark witnesses** on `Finset (Fin 3)`,
     `Concept (Fin 2) (Fin 2)`, `Concept (Fin 3) (Fin 2)`, `Finset (Fin 2)`, and
     `Fin 2 × Fin 2`.

## Main declarations

* `Papers.arxiv_2601_09308.IsShannonSubmodular`
* `Papers.arxiv_2601_09308.funcDepClosure`, `Papers.arxiv_2601_09308.funcDepClosureOp`,
  `Papers.arxiv_2601_09308.FuncDepClosed`
* `Papers.arxiv_2601_09308.funcDepClosed_bot_eval`,
  `Papers.arxiv_2601_09308.funcDepClosed_monotone`,
  `Papers.arxiv_2601_09308.funcDepClosed_strictMono`,
  `Papers.arxiv_2601_09308.funcDepClosed_submod`
* `Papers.arxiv_2601_09308.orderIsoConceptSelf`
* `Papers.arxiv_2601_09308.conceptCard`, `Papers.arxiv_2601_09308.monotone_conceptCard`,
  `Papers.arxiv_2601_09308.supermodular_conceptCard`,
  `Papers.arxiv_2601_09308.conceptCard_bot_eq_zero`
* `Papers.arxiv_2601_09308.IsStrictMonotoneSupermodular`, `Papers.arxiv_2601_09308.cocl`,
  `Papers.arxiv_2601_09308.CoClosedElements`, `Papers.arxiv_2601_09308.coClosed_strictMono`
* `Papers.arxiv_2601_09308.IsLatticeValuation`,
  `Papers.arxiv_2601_09308.IsCoClosed`,
  `Papers.arxiv_2601_09308.instModularLatticeCoClosedElements`,
  `Papers.arxiv_2601_09308.isLatticeValuation_toReal_of_ne_top`,
  `Papers.arxiv_2601_09308.instModularLatticeCoClosedElements_ennreal`,
  `Papers.arxiv_2601_09308.exists_boolProd_coClosed_not_lattice_of_top`
* `Papers.arxiv_2601_09308.concept_sup_extent_eq_union_of_card_valuation`,
  `Papers.arxiv_2601_09308.distribLattice_concept_of_card_valuation`,
  `Papers.arxiv_2601_09308.exists_infinite_concept_encard_valuation_not_distrib`
* `Papers.arxiv_2601_09308.irredLowerCover`, `Papers.arxiv_2601_09308.irredLowerCover_covBy`,
  `Papers.arxiv_2601_09308.eq_irredLowerCover_of_covBy`,
  `Papers.arxiv_2601_09308.exists_supIrred_chain_decomposition`
* `Papers.arxiv_2601_09308.opensDistribLattice`,
  `Papers.arxiv_2601_09308.opens_measurableSet_borel`,
  `Papers.arxiv_2601_09308.opensOrderEmbeddingBorelSubtype`,
  `Papers.arxiv_2601_09308.exists_not_isCompl_opens_real`

## Source correspondence

* `RadonArXiv.tex` (`arXiv:2601.09308v2`, Section II,
  lines 105–372):
  - Section II-A (lines 118–174): `IsShannonSubmodular`, `funcDepClosure`, `funcDepClosureOp`,
    `FuncDepClosed`, `funcDepClosed_bot_eval`, `funcDepClosed_monotone`,
    `funcDepClosed_strictMono`, `funcDepClosed_submod`.
  - Section II-B (lines 176–230): `orderIsoConceptSelf`, `conceptCard`, `monotone_conceptCard`,
    `supermodular_conceptCard`, `conceptCard_bot_eq_zero`, `IsStrictMonotoneSupermodular`,
    `cocl`, `CoClosedElements`, `coClosed_strictMono`, `coClosed_supermodular`.
  - Section II-C (lines 231–372): `IsLatticeValuation`, `IsCoClosed`, Proposition 1
    (`lines 234–239`, `instModularLatticeCoClosedElements`,
    `instModularLatticeCoClosedElements_ennreal`, `exists_boolProd_coClosed_not_lattice_of_top`),
    Proposition 2 (`lines 274–278`, `concept_sup_extent_eq_union_of_card_valuation`,
    `distribLattice_concept_of_card_valuation`,
    `exists_infinite_concept_encard_valuation_not_distrib`), join-irreducible lower cover and
    Proposition 3 (, `lines 290–303`, `irredLowerCover`,
    `irredLowerCover_covBy`, `eq_irredLowerCover_of_covBy`,
    `exists_supIrred_chain_decomposition`), and Example 4 (`lines 324–330`, `opensDistribLattice`,
    `opens_measurableSet_borel`, `opensOrderEmbeddingBorelSubtype`,
    `exists_not_isCompl_opens_real`).

## Formalization notes

* `RadonArXiv.tex` lines 234–239 (`arXiv:2601.09308v2`, Section II-C, Proposition 1): valuations
  are introduced as functions $\mu : L \to [0, \infty]$, and Proposition 1 states that the set of
  co-closed elements is a modular lattice without assuming $L$ is finite or $\mu$ is finite-valued.
  When $\mu$ attains $\infty$, co-closed elements (`IsCoClosed`) need not form a lattice: on
  $\mathrm{Bool} \times \mathrm{Bool}$ with $\mu(\bot) = 0$ and $\mu(x) = \infty$ otherwise,
  $(\mathrm{true}, \mathrm{false})$ and $(\mathrm{false}, \mathrm{true})$ are co-closed while
  $(\mathrm{true}, \mathrm{true})$ is not, leaving no co-closed upper bound above both atoms
  (`exists_boolProd_coClosed_not_lattice_of_top`). Under `[Finite L]` and finiteness
  (`∀ x, μ x ≠ ⊤`, or real-valued `IsLatticeValuation`), `CoClosedElements` is a modular lattice
  (`instModularLatticeCoClosedElements`, `instModularLatticeCoClosedElements_ennreal`).
* `RadonArXiv.tex` lines 274–278 (`arXiv:2601.09308v2`, Section II-C, Proposition 2): states that
  if object-extent cardinality $\mu(X) = \lvert X \rvert$ is a valuation on a concept lattice, then
  the concept lattice is distributive, without assuming $G$ is finite. For $G = \mathbb{N} \times
  \mathrm{Fin}\,3$, $M = \mathrm{Fin}\,3$, and $r((n, i), j) \iff i = j$, every non-bottom
  concept has infinite extent, so both $[0, \infty]$-valued extent cardinality and `conceptCard`
  satisfy the valuation equations, yet the concept lattice contains an $M_3$ diamond and fails to
  be distributive (`exists_infinite_concept_encard_valuation_not_distrib`). Under `[Finite G]`, the
  extent-union and distributivity conclusions hold (`concept_sup_extent_eq_union_of_card_valuation`,
  `distribLattice_concept_of_card_valuation`).
-/

public section

namespace Papers.arxiv_2601_09308

open PaperLib
open scoped ENNReal

/-! ### 1. Section II-A: Shannon Inequalities on Functional Dependency Lattices -/

section FunctionalDependencies

/-- A real-valued set function $H : \mathrm{Finset}\,\alpha \to \mathbb{R}$ satisfies the three
Shannon inequalities if $H(\emptyset) = 0$, $H$ is monotone with respect to subset inclusion, and
$H(S \cap T) + H(S \cup T) \le H(S) + H(T)$ for all $S, T$. -/
@[expose]
def IsShannonSubmodular {α : Type*} [DecidableEq α] (H : Finset α → ℝ) : Prop :=
  H ∅ = 0 ∧ Monotone H ∧ ∀ S T : Finset α, H (S ∩ T) + H (S ∪ T) ≤ H S + H T

/-- Definitional unfolding of `IsShannonSubmodular`. -/
lemma isShannonSubmodular_def {α : Type*} [DecidableEq α] (H : Finset α → ℝ) :
    IsShannonSubmodular H =
      (H ∅ = 0 ∧ Monotone H ∧ ∀ S T : Finset α, H (S ∩ T) + H (S ∪ T) ≤ H S + H T) :=
  rfl

/-- Characterization of `IsShannonSubmodular`. -/
lemma isShannonSubmodular_iff {α : Type*} [DecidableEq α] {H : Finset α → ℝ} :
    IsShannonSubmodular H ↔
      H ∅ = 0 ∧ Monotone H ∧ ∀ S T : Finset α, H (S ∩ T) + H (S ∪ T) ≤ H S + H T :=
  Iff.rfl

theorem IsShannonSubmodular.empty_eq_zero {α : Type*} [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) : H ∅ = 0 :=
  hH.1

theorem IsShannonSubmodular.monotone {α : Type*} [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) : Monotone H :=
  hH.2.1

theorem IsShannonSubmodular.submod {α : Type*} [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) (S T : Finset α) :
    H (S ∩ T) + H (S ∪ T) ≤ H S + H T :=
  hH.2.2 S T

theorem IsShannonSubmodular.nonneg {α : Type*} [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) (S : Finset α) : 0 ≤ H S :=
  hH.empty_eq_zero ▸ hH.monotone (Finset.empty_subset S)

/-- The functional dependency closure of a subset $S \subseteq \alpha$ with respect to
$H : \mathrm{Finset}\,\alpha \to \mathbb{R}$, consisting of all $x \in \alpha$ belonging to some
$T \supseteq S$ with $H(T) = H(S)$. -/
noncomputable def funcDepClosure {α : Type*} [Fintype α] (H : Finset α → ℝ)
    (S : Finset α) : Finset α := by
  classical
  exact Finset.univ.filter fun x ↦ ∃ T : Finset α, S ⊆ T ∧ H T = H S ∧ x ∈ T

/-- Membership characterization for `funcDepClosure H S`: an element $x \in \alpha$ belongs to
$\mathrm{funcDepClosure}\,H\,S$ if and only if $x \in T$ for some $T \supseteq S$ with
$H(T) = H(S)$. -/
@[grind =]
theorem mem_funcDepClosure_iff {α : Type*} [Fintype α] (H : Finset α → ℝ)
    (S : Finset α) (x : α) :
    x ∈ funcDepClosure H S ↔ ∃ T : Finset α, S ⊆ T ∧ H T = H S ∧ x ∈ T := by
  classical
  simp [funcDepClosure]

/-- Every set $S$ is contained in its functional dependency closure $\mathrm{funcDepClosure}\,H\,S$.
-/
theorem le_funcDepClosure {α : Type*} [Fintype α] (H : Finset α → ℝ) (S : Finset α) :
    S ⊆ funcDepClosure H S := fun x hx ↦
  (mem_funcDepClosure_iff H S x).mpr ⟨S, Finset.Subset.rfl, rfl, hx⟩

private lemma eval_union_eq_of_isShannonSubmodular {α : Type*} [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) {S T₁ T₂ : Finset α}
    (hST₁ : S ⊆ T₁) (hHT₁ : H T₁ = H S) (hST₂ : S ⊆ T₂) (hHT₂ : H T₂ = H S) :
    H (T₁ ∪ T₂) = H S := by
  refine le_antisymm ?_ (hHT₁ ▸ hH.monotone Finset.subset_union_left)
  have hsub := hH.submod T₁ T₂
  have hinter : H S ≤ H (T₁ ∩ T₂) := hH.monotone (Finset.subset_inter hST₁ hST₂)
  linarith

private lemma eval_union_biUnion_eq {α : Type*} [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) (S : Finset α) :
    ∀ 𝒢 : Finset (Finset α), (∀ T ∈ 𝒢, S ⊆ T ∧ H T = H S) →
      H (S ∪ 𝒢.biUnion id) = H S := by
  intro 𝒢
  induction 𝒢 using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert T 𝒢 hT ih =>
    intro h𝒢
    have hT' : S ⊆ T ∧ H T = H S := h𝒢 T (Finset.mem_insert_self T 𝒢)
    have h𝒢' : ∀ U ∈ 𝒢, S ⊆ U ∧ H U = H S := fun U hU ↦ h𝒢 U (Finset.mem_insert_of_mem hU)
    have heq : S ∪ (insert T 𝒢).biUnion id = T ∪ (S ∪ 𝒢.biUnion id) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert, id_eq]
      constructor
      · rintro (hx | ⟨U, rfl | hU, hxU⟩)
        · exact Or.inr (Or.inl hx)
        · exact Or.inl hxU
        · exact Or.inr (Or.inr ⟨U, hU, hxU⟩)
      · rintro (hxT | hx | ⟨U, hU, hxU⟩)
        · exact Or.inr ⟨T, Or.inl rfl, hxT⟩
        · exact Or.inl hx
        · exact Or.inr ⟨U, Or.inr hU, hxU⟩
    rw [heq]
    exact eval_union_eq_of_isShannonSubmodular hH hT'.1 hT'.2 Finset.subset_union_left (ih h𝒢')

/-- Evaluating $H$ at the functional dependency closure $\mathrm{funcDepClosure}\,H\,S$ leaves the
value $H(S)$ unchanged. -/
theorem eval_funcDepClosure {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) (S : Finset α) :
    H (funcDepClosure H S) = H S := by
  classical
  let ℱ : Finset (Finset α) := Finset.univ.filter fun T ↦ S ⊆ T ∧ H T = H S
  have hℱ : ∀ T ∈ ℱ, S ⊆ T ∧ H T = H S := fun T hT ↦ (Finset.mem_filter.mp hT).2
  have hcl : funcDepClosure H S = S ∪ ℱ.biUnion id := by
    ext x
    simp only [mem_funcDepClosure_iff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, id_eq, ℱ]
    constructor
    · rintro ⟨T, hST, hHT, hxT⟩
      exact Or.inr ⟨T, ⟨hST, hHT⟩, hxT⟩
    · rintro (hx | ⟨T, ⟨hST, hHT⟩, hxT⟩)
      · exact ⟨S, Finset.Subset.rfl, rfl, hx⟩
      · exact ⟨T, hST, hHT, hxT⟩
  rw [hcl]
  exact eval_union_biUnion_eq hH S ℱ hℱ

/-- The functional dependency closure operator $\mathrm{funcDepClosure}\,H$ is monotone whenever
$H$ satisfies the Shannon inequalities. -/
theorem monotone_funcDepClosure {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) : Monotone (funcDepClosure H) := by
  intro S₁ S₂ hS
  let T : Finset α := S₂ ∪ funcDepClosure H S₁
  have hS₂T : S₂ ⊆ T := Finset.subset_union_left
  have hHT : H T = H S₂ := by
    refine le_antisymm ?_ (hH.monotone hS₂T)
    have hsub := hH.submod S₂ (funcDepClosure H S₁)
    have hinter : H S₁ ≤ H (S₂ ∩ funcDepClosure H S₁) :=
      hH.monotone (Finset.subset_inter hS (le_funcDepClosure H S₁))
    rw [eval_funcDepClosure hH S₁] at hsub
    linarith
  intro x hx
  exact (mem_funcDepClosure_iff H S₂ x).mpr ⟨T, hS₂T, hHT, Finset.mem_union_right _ hx⟩

/-- The functional dependency closure operator $\mathrm{funcDepClosure}\,H$ is idempotent whenever
$H$ satisfies the Shannon inequalities. -/
theorem funcDepClosure_idem {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) (S : Finset α) :
    funcDepClosure H (funcDepClosure H S) = funcDepClosure H S := by
  refine Finset.Subset.antisymm (fun x hx ↦ ?_) (le_funcDepClosure H _)
  obtain ⟨T, hclT, hHT, hxT⟩ := (mem_funcDepClosure_iff H _ x).mp hx
  rw [eval_funcDepClosure hH S] at hHT
  exact (mem_funcDepClosure_iff H S x).mpr ⟨T, (le_funcDepClosure H S).trans hclT, hHT, hxT⟩

/-- Packaging `funcDepClosure H` as a Mathlib `ClosureOperator (Finset α)` when `H` satisfies the
Shannon inequalities. -/
noncomputable def funcDepClosureOp {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) : ClosureOperator (Finset α) where
  toFun := funcDepClosure H
  monotone' := monotone_funcDepClosure hH
  le_closure' := le_funcDepClosure H
  idempotent' := funcDepClosure_idem hH

/-- The subtype of functionally closed subsets $S \subseteq \alpha$ satisfying
$\mathrm{funcDepClosure}\,H\,S = S$. -/
@[expose]
def FuncDepClosed {α : Type*} [Fintype α] (H : Finset α → ℝ) : Type _ :=
  {S : Finset α // funcDepClosure H S = S}

/-- Definitional unfolding of `FuncDepClosed`. -/
lemma funcDepClosed_def {α : Type*} [Fintype α] (H : Finset α → ℝ) :
    FuncDepClosed H = {S : Finset α // funcDepClosure H S = S} :=
  rfl

/-- Induced partial order on `FuncDepClosed H` from subset inclusion on `Finset α`. -/
local instance instPartialOrderFuncDepClosed {α : Type*} [Fintype α] (H : Finset α → ℝ) :
    PartialOrder (FuncDepClosed H) :=
  Subtype.partialOrder _

theorem funcDepClosed_inter_closed {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) {S T : Finset α}
    (hS : funcDepClosure H S = S) (hT : funcDepClosure H T = T) :
    funcDepClosure H (S ∩ T) = S ∩ T := by
  refine Finset.Subset.antisymm (Finset.subset_inter ?_ ?_) (le_funcDepClosure H _)
  · exact (monotone_funcDepClosure hH Finset.inter_subset_left).trans_eq hS
  · exact (monotone_funcDepClosure hH Finset.inter_subset_right).trans_eq hT

/-- The functionally closed subsets form a lattice with meet $S \cap T$ and join
$S \uplus T = \mathrm{funcDepClosure}\,H\,(S \cup T)$. -/
@[expose, instance_reducible]
noncomputable def instLatticeFuncDepClosed {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset α → ℝ} (hH : IsShannonSubmodular H) :
    Lattice (FuncDepClosed H) where
  sup S T := ⟨funcDepClosure H (S.1 ∪ T.1), funcDepClosure_idem hH _⟩
  le_sup_left _ _ := Finset.subset_union_left.trans (le_funcDepClosure H _)
  le_sup_right _ _ := Finset.subset_union_right.trans (le_funcDepClosure H _)
  sup_le _ _ U hSU hTU :=
    (monotone_funcDepClosure hH (Finset.union_subset hSU hTU)).trans_eq U.2
  inf S T := ⟨S.1 ∩ T.1, funcDepClosed_inter_closed hH S.2 T.2⟩
  inf_le_left _ _ := Finset.inter_subset_left
  inf_le_right _ _ := Finset.inter_subset_right
  le_inf _ _ _ hUS hUT := Finset.subset_inter hUS hUT

/-- The functionally closed subsets form a bounded order with bottom
$\mathrm{funcDepClosure}\,H\,\emptyset$ and top $\mathrm{Finset.univ}$. -/
@[expose, instance_reducible]
noncomputable def instBoundedOrderFuncDepClosed {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset α → ℝ} (hH : IsShannonSubmodular H) :
    BoundedOrder (FuncDepClosed H) where
  top := ⟨Finset.univ, Finset.Subset.antisymm (Finset.subset_univ _) (le_funcDepClosure H _)⟩
  le_top _ := Finset.subset_univ _
  bot := ⟨funcDepClosure H ∅, funcDepClosure_idem hH ∅⟩
  bot_le S := (monotone_funcDepClosure hH (Finset.empty_subset S.1)).trans_eq S.2

@[simp, grind =]
theorem coe_inf_funcDepClosed {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) (S T : FuncDepClosed H) :
    (@Min.min (FuncDepClosed H) (instLatticeFuncDepClosed hH).toMin S T).1 = S.1 ∩ T.1 :=
  rfl

@[simp, grind =]
theorem coe_sup_funcDepClosed {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) (S T : FuncDepClosed H) :
    (@Max.max (FuncDepClosed H) (instLatticeFuncDepClosed hH).toMax S T).1 =
      funcDepClosure H (S.1 ∪ T.1) :=
  rfl

theorem coe_bot_funcDepClosed {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) :
    (@Bot.bot (FuncDepClosed H) (instBoundedOrderFuncDepClosed hH).toBot).1 =
      funcDepClosure H ∅ :=
  rfl

/-- Strictness of $H$ at the bottom element of `FuncDepClosed H`: $H(\bot) = 0$. -/
theorem funcDepClosed_bot_eval {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) :
    H (@Bot.bot (FuncDepClosed H) (instBoundedOrderFuncDepClosed hH).toBot).1 = 0 := by
  rw [coe_bot_funcDepClosed, eval_funcDepClosure hH ∅, hH.empty_eq_zero]

/-- Nonnegativity of $H$ restricted to `FuncDepClosed H`. -/
theorem funcDepClosed_nonneg {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) (S : FuncDepClosed H) : 0 ≤ H S.1 :=
  hH.nonneg S.1

/-- Monotonicity of $H$ restricted to `FuncDepClosed H`. -/
theorem funcDepClosed_monotone {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) : Monotone (fun S : FuncDepClosed H ↦ H S.1) :=
  fun _ _ hST ↦ hH.monotone hST

/-- Strict monotonicity of $H$ restricted to `FuncDepClosed H`. -/
theorem funcDepClosed_strictMono {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) : StrictMono (fun S : FuncDepClosed H ↦ H S.1) := by
  intro S T hST
  refine lt_of_le_of_ne (hH.monotone hST.le) fun heq ↦ hST.not_ge ?_
  have hsub : T.1 ⊆ funcDepClosure H S.1 := fun x hx ↦
    (mem_funcDepClosure_iff H S.1 x).mpr ⟨T.1, hST.le, heq.symm, hx⟩
  exact hsub.trans_eq S.2

/-- Submodularity of $H$ restricted to `FuncDepClosed H` with respect to meet $S \cap T$ and join
$S \uplus T = \mathrm{funcDepClosure}\,H\,(S \cup T)$. -/
theorem funcDepClosed_submod {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α → ℝ}
    (hH : IsShannonSubmodular H) (S T : FuncDepClosed H) :
    let _ : Lattice (FuncDepClosed H) := instLatticeFuncDepClosed hH
    H (S ⊓ T).1 + H (S ⊔ T).1 ≤ H S.1 + H T.1 := by
  dsimp only
  change H (S.1 ∩ T.1) + H (funcDepClosure H (S.1 ∪ T.1)) ≤ H S.1 + H T.1
  rw [eval_funcDepClosure hH (S.1 ∪ T.1)]
  exact hH.submod S.1 T.1

end FunctionalDependencies

/-! ### 2. Section II-B: Concept Lattices and Co-Closure Operators -/

section ConceptAndCoClosure

/-- Every complete lattice $L$ is canonically order-isomorphic to the concept lattice
$\mathrm{Concept}\,L\,L\,(\cdot \le \cdot)$ via $x \mapsto (\mathrm{Iic}\,x, \mathrm{Ici}\,x)$. -/
@[expose, simps!]
def orderIsoConceptSelf (L : Type*) [CompleteLattice L] :
    L ≃o Concept L L (· ≤ ·) where
  toFun x :=
    { extent := Set.Iic x
      intent := Set.Ici x
      upperPolar_extent := by
        ext y
        simp only [upperPolar_le, mem_upperBounds]
        exact ⟨fun h ↦ h x (Set.mem_Iic.mpr le_rfl), fun hxy _ hzx ↦ hzx.trans hxy⟩
      lowerPolar_intent := by
        ext y
        simp only [lowerPolar_le, mem_lowerBounds]
        exact ⟨fun h ↦ h x (Set.mem_Ici.mpr le_rfl), fun hyx _ hxz ↦ hyx.trans hxz⟩ }
  invFun c := sSup c.extent
  left_inv x := le_antisymm (sSup_le fun _ hy ↦ hy) (le_sSup (le_rfl : x ≤ x))
  right_inv c := by
    apply Concept.ext
    ext y
    change y ≤ sSup c.extent ↔ y ∈ c.extent
    refine ⟨fun hy ↦ ?_, fun hy ↦ le_sSup hy⟩
    have hsup_mem : sSup c.extent ∈ lowerPolar (· ≤ ·) c.intent := by
      rw [lowerPolar_le, mem_lowerBounds]
      intro z hz
      exact sSup_le fun w hw ↦ c.rel_extent_intent hw hz
    rw [c.lowerPolar_intent] at hsup_mem
    exact c.isLowerSet_extent_le hy hsup_mem
  map_rel_iff' := Set.Iic_subset_Iic

/-- The inverse of `orderIsoConceptSelf` also equals the infimum of the intent. -/
theorem orderIsoConceptSelf_symm_apply_eq_sInf {L : Type*} [CompleteLattice L]
    (c : Concept L L (· ≤ ·)) :
    (orderIsoConceptSelf L).symm c = sInf c.intent := by
  dsimp only [orderIsoConceptSelf]
  refine le_antisymm ?_ ?_
  · exact sSup_le fun x hx ↦ le_sInf fun y hy ↦ c.rel_extent_intent hx hy
  · have hinf_mem : sInf c.intent ∈ lowerPolar (· ≤ ·) c.intent := by
      rw [lowerPolar_le, mem_lowerBounds]
      intro y hy
      exact sInf_le hy
    rw [c.lowerPolar_intent] at hinf_mem
    exact le_sSup hinf_mem

/-- The object-extent cardinality $\mu(c) = \lvert c.\mathrm{extent} \rvert \in \mathbb{R}$ of a
formal concept $c$ over an object set $G$. -/
@[expose]
noncomputable def conceptCard {G M : Type*} {r : G → M → Prop}
    (c : Concept G M r) : ℝ :=
  (Nat.card c.extent : ℝ)

/-- Definitional unfolding of `conceptCard`. -/
lemma conceptCard_def {G M : Type*} {r : G → M → Prop} (c : Concept G M r) :
    conceptCard c = (Nat.card c.extent : ℝ) :=
  rfl

private lemma conceptCard_eq_toFinset_card {G M : Type*} [Finite G] {r : G → M → Prop}
    (c : Concept G M r) :
    conceptCard c = ((Set.toFinite c.extent).toFinset.card : ℝ) := by
  rw [conceptCard_def, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

theorem conceptCard_nonneg {G M : Type*} {r : G → M → Prop} (c : Concept G M r) :
    0 ≤ conceptCard c :=
  Nat.cast_nonneg _

/-- On a finite concept lattice, `conceptCard` is monotone. -/
theorem monotone_conceptCard {G M : Type*} [Finite G] {r : G → M → Prop} :
    Monotone (conceptCard (r := r)) := by
  intro c₁ c₂ hle
  rw [conceptCard_eq_toFinset_card c₁, conceptCard_eq_toFinset_card c₂]
  exact Nat.cast_le.mpr (Finset.card_le_card ((Set.Finite.toFinset_subset_toFinset).mpr hle))

/-- On a finite concept lattice, `conceptCard` is strictly monotone. -/
theorem strictMono_conceptCard {G M : Type*} [Finite G] {r : G → M → Prop} :
    StrictMono (conceptCard (r := r)) := by
  intro c₁ c₂ hlt
  have hssub : c₁.extent ⊂ c₂.extent := Concept.extent_ssubset_extent_iff.mpr hlt
  rw [conceptCard_eq_toFinset_card c₁, conceptCard_eq_toFinset_card c₂]
  exact Nat.cast_lt.mpr (Finset.card_lt_card ((Set.Finite.toFinset_ssubset_toFinset).mpr hssub))

/-- The bottom concept has zero extent cardinality if and only if no object satisfies every
attribute (`lowerPolar r Set.univ = ∅`). -/
theorem conceptCard_bot_eq_zero_iff {G M : Type*} [Finite G] {r : G → M → Prop} :
    conceptCard (⊥ : Concept G M r) = 0 ↔ lowerPolar r Set.univ = ∅ := by
  rw [conceptCard_eq_toFinset_card]
  simp [Concept.extent_bot]

/-- Strictness of `conceptCard` at $\bot$ when no object satisfies every attribute. -/
theorem conceptCard_bot_eq_zero {G M : Type*} [Finite G] {r : G → M → Prop}
    (h : lowerPolar r Set.univ = ∅) :
    conceptCard (⊥ : Concept G M r) = 0 :=
  conceptCard_bot_eq_zero_iff.mpr h

private lemma concept_union_extent_subset_sup {G M : Type*} {r : G → M → Prop}
    (c₁ c₂ : Concept G M r) :
    c₁.extent ∪ c₂.extent ⊆ (c₁ ⊔ c₂).extent := by
  rw [Concept.extent_sup, ← c₁.upperPolar_extent, ← c₂.upperPolar_extent, ← upperPolar_union]
  exact subset_lowerPolar_upperPolar r (c₁.extent ∪ c₂.extent)

/-- On any finite concept lattice, `conceptCard` is supermodular:
$\mu(c_1) + \mu(c_2) \le \mu(c_1 \sqcap c_2) + \mu(c_1 \sqcup c₂)$. -/
theorem supermodular_conceptCard {G M : Type*} [Finite G] {r : G → M → Prop}
    (c₁ c₂ : Concept G M r) :
    conceptCard c₁ + conceptCard c₂ ≤ conceptCard (c₁ ⊓ c₂) + conceptCard (c₁ ⊔ c₂) := by
  classical
  let s₁ : Finset G := (Set.toFinite c₁.extent).toFinset
  let s₂ : Finset G := (Set.toFinite c₂.extent).toFinset
  let sinf : Finset G := (Set.toFinite (c₁ ⊓ c₂).extent).toFinset
  let ssup : Finset G := (Set.toFinite (c₁ ⊔ c₂).extent).toFinset
  have hmod : (s₁ ∩ s₂).card + (s₁ ∪ s₂).card = s₁.card + s₂.card :=
    Finset.card_inter_add_card_union s₁ s₂
  have hinf_eq : sinf = s₁ ∩ s₂ := by
    ext x
    simp [sinf, s₁, s₂]
  have hunion_sub : s₁ ∪ s₂ ⊆ ssup := by
    intro x hx
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, s₁, s₂, ssup] at hx ⊢
    exact concept_union_extent_subset_sup c₁ c₂ hx
  have hcard_le : sinf.card + (s₁ ∪ s₂).card ≤ sinf.card + ssup.card :=
    Nat.add_le_add_left (Finset.card_le_card hunion_sub) _
  have hnat : s₁.card + s₂.card ≤ sinf.card + ssup.card := by
    rw [hinf_eq] at hcard_le ⊢
    omega
  rw [conceptCard_eq_toFinset_card c₁, conceptCard_eq_toFinset_card c₂,
    conceptCard_eq_toFinset_card (c₁ ⊓ c₂), conceptCard_eq_toFinset_card (c₁ ⊔ c₂)]
  exact_mod_cast hnat

/-- A real-valued function $v : L \to \mathbb{R}$ on a lattice with least element $\bot$ is
strict, monotone, and supermodular if $v(\bot) = 0$, $v$ is monotone, and
$v(x) + v(y) \le v(x \sqcap y) + v(x \sqcup y)$ for all $x, y \in L$. -/
@[expose]
def IsStrictMonotoneSupermodular {L : Type*} [Lattice L] [OrderBot L] (v : L → ℝ) : Prop :=
  v ⊥ = 0 ∧ Monotone v ∧ ∀ x y : L, v x + v y ≤ v (x ⊓ y) + v (x ⊔ y)

/-- Definitional unfolding of `IsStrictMonotoneSupermodular`. -/
lemma isStrictMonotoneSupermodular_def {L : Type*} [Lattice L] [OrderBot L] (v : L → ℝ) :
    IsStrictMonotoneSupermodular v =
      (v ⊥ = 0 ∧ Monotone v ∧ ∀ x y : L, v x + v y ≤ v (x ⊓ y) + v (x ⊔ y)) :=
  rfl

/-- Characterization of `IsStrictMonotoneSupermodular`. -/
lemma isStrictMonotoneSupermodular_iff {L : Type*} [Lattice L] [OrderBot L] {v : L → ℝ} :
    IsStrictMonotoneSupermodular v ↔
      v ⊥ = 0 ∧ Monotone v ∧ ∀ x y : L, v x + v y ≤ v (x ⊓ y) + v (x ⊔ y) :=
  Iff.rfl

/-- The co-closure $\mathrm{cocl}_v(x) = \inf \{y \in L \mid y \le x \wedge v(y) = v(x)\}$ of an
element $x$ in a finite lattice $L$ with respect to $v : L \to \mathbb{R}$. -/
@[expose]
noncomputable def cocl {L : Type*} [Lattice L] [Finite L] (v : L → ℝ) (x : L) : L := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let S : Finset L := Finset.univ.filter fun y ↦ y ≤ x ∧ v y = v x
  have hS : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl, rfl⟩⟩
  exact S.inf' hS id

/-- For any element $x$ in a finite lattice $L$, $\mathrm{cocl}_v(x) \le x$. -/
theorem cocl_le {L : Type*} [Lattice L] [Finite L] (v : L → ℝ) (x : L) :
    cocl v x ≤ x := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let S : Finset L := Finset.univ.filter fun y ↦ y ≤ x ∧ v y = v x
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl, rfl⟩
  exact Finset.inf'_le id hxS

/-- Any element $y \le x$ satisfying $v(y) = v(x)$ bounds $\mathrm{cocl}_v(x)$ from above:
$\mathrm{cocl}_v(x) \le y$. -/
theorem cocl_le_of_le_of_eval_eq {L : Type*} [Lattice L] [Finite L] (v : L → ℝ) {y x : L}
    (hyx : y ≤ x) (hvy : v y = v x) :
    cocl v x ≤ y := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let S : Finset L := Finset.univ.filter fun z ↦ z ≤ x ∧ v z = v x
  have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyx, hvy⟩
  exact Finset.inf'_le id hyS

private lemma eval_inf_eq_of_supermodular {L : Type*} [Lattice L] {v : L → ℝ}
    (hm : Monotone v) (hsup : ∀ a b : L, v a + v b ≤ v (a ⊓ b) + v (a ⊔ b))
    {x a b : L} (hax : a ≤ x) (hva : v a = v x) (hbx : b ≤ x) (hvb : v b = v x) :
    v (a ⊓ b) = v x := by
  refine le_antisymm (hva ▸ hm inf_le_left) ?_
  have h := hsup a b
  have hsup_le : v (a ⊔ b) ≤ v x := hm (sup_le hax hbx)
  linarith

/-- Evaluating a monotone supermodular function $v$ at $\mathrm{cocl}_v(x)$ preserves $v(x)$. -/
theorem eval_cocl {L : Type*} [Lattice L] [Finite L] {v : L → ℝ}
    (hm : Monotone v) (hsup : ∀ a b : L, v a + v b ≤ v (a ⊓ b) + v (a ⊔ b)) (x : L) :
    v (cocl v x) = v x := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let S : Finset L := Finset.univ.filter fun y ↦ y ≤ x ∧ v y = v x
  have hS : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl, rfl⟩⟩
  have hprop : ∀ T : Finset L, (hT : T.Nonempty) → (∀ y ∈ T, y ≤ x ∧ v y = v x) →
      T.inf' hT id ≤ x ∧ v (T.inf' hT id) = v x := by
    intro T hT
    induction hT using Finset.Nonempty.cons_induction with
    | singleton a =>
      intro ha
      exact ha a (Finset.mem_singleton_self a)
    | cons a T haT hT ih =>
      intro hall
      rw [Finset.inf'_cons hT]
      have ha := hall a (Finset.mem_cons_self a T)
      obtain ⟨hTle, hTv⟩ := ih fun y hy ↦ hall y (Finset.mem_cons_of_mem hy)
      exact ⟨inf_le_of_left_le ha.1,
        eval_inf_eq_of_supermodular hm hsup ha.1 ha.2 hTle hTv⟩
  exact (hprop S hS fun y hy ↦ (Finset.mem_filter.mp hy).2).2

/-- The co-closure operator $\mathrm{cocl}_v$ is idempotent. -/
theorem cocl_idem {L : Type*} [Lattice L] [Finite L] {v : L → ℝ}
    (hm : Monotone v) (hsup : ∀ a b : L, v a + v b ≤ v (a ⊓ b) + v (a ⊔ b)) (x : L) :
    cocl v (cocl v x) = cocl v x :=
  le_antisymm (cocl_le v (cocl v x))
    (cocl_le_of_le_of_eval_eq v ((cocl_le v (cocl v x)).trans (cocl_le v x))
      ((eval_cocl hm hsup (cocl v x)).trans (eval_cocl hm hsup x)))

/-- The co-closure operator $\mathrm{cocl}_v$ is monotone. -/
theorem monotone_cocl {L : Type*} [Lattice L] [Finite L] {v : L → ℝ}
    (hm : Monotone v) (hsup : ∀ a b : L, v a + v b ≤ v (a ⊓ b) + v (a ⊔ b)) :
    Monotone (cocl v) := by
  intro x y hxy
  let a := cocl v x
  let b := cocl v y
  have ha_le : a ≤ x := cocl_le v x
  have hb_le : b ≤ y := cocl_le v y
  have hva : v a = v x := eval_cocl hm hsup x
  have hvb : v b = v y := eval_cocl hm hsup y
  have hsup_le : v (a ⊔ b) ≤ v y := hm (sup_le (ha_le.trans hxy) hb_le)
  have hle_sup : v a ≤ v (a ⊔ b) := hm le_sup_left
  have hinf_eq : v (a ⊓ b) = v x := by
    refine le_antisymm (hva ▸ hm inf_le_left) ?_
    have h := hsup a b
    linarith
  have ha_le_inf : a ≤ a ⊓ b := cocl_le_of_le_of_eval_eq v (inf_le_of_left_le ha_le) hinf_eq
  exact ha_le_inf.trans inf_le_right

/-- Packaging $\mathrm{cocl}_v$ on the order dual $L^{\mathrm{op}}$ as a Mathlib
`ClosureOperator Lᵒᵈ`. -/
noncomputable def coclClosureOperatorDual {L : Type*} [Lattice L] [Finite L] {v : L → ℝ}
    (hm : Monotone v) (hsup : ∀ a b : L, v a + v b ≤ v (a ⊓ b) + v (a ⊔ b)) :
    ClosureOperator Lᵒᵈ where
  toFun x := OrderDual.toDual (cocl v (OrderDual.ofDual x))
  monotone' _ _ hxy :=
    (OrderDual.toDual_le_toDual (α := L)).mpr
      (monotone_cocl hm hsup ((OrderDual.ofDual_le_ofDual (α := L)).mp hxy))
  le_closure' x := (OrderDual.toDual_le_toDual (α := L)).mpr (cocl_le v (OrderDual.ofDual x))
  idempotent' x := congrArg OrderDual.toDual (cocl_idem hm hsup (OrderDual.ofDual x))

/-- The subtype of co-closed elements $x \in L$ satisfying $\mathrm{cocl}_v(x) = x$. -/
@[expose]
def CoClosedElements {L : Type*} [Lattice L] [Finite L] (v : L → ℝ) : Type _ :=
  {x : L // cocl v x = x}

/-- Definitional unfolding of `CoClosedElements`. -/
lemma coClosedElements_def {L : Type*} [Lattice L] [Finite L] (v : L → ℝ) :
    CoClosedElements v = {x : L // cocl v x = x} :=
  rfl

/-- Induced partial order on `CoClosedElements v` from the ambient lattice `L`. -/
local instance instPartialOrderCoClosedElements {L : Type*} [Lattice L] [Finite L]
    (v : L → ℝ) : PartialOrder (CoClosedElements v) :=
  Subtype.partialOrder _

theorem coClosed_sup_closed {L : Type*} [Lattice L] [Finite L] {v : L → ℝ}
    (hm : Monotone v) (hsup : ∀ a b : L, v a + v b ≤ v (a ⊓ b) + v (a ⊔ b))
    {x y : L} (hx : cocl v x = x) (hy : cocl v y = y) :
    cocl v (x ⊔ y) = x ⊔ y := by
  refine le_antisymm (cocl_le v (x ⊔ y)) (sup_le ?_ ?_)
  · exact calc x = cocl v x := hx.symm
      _ ≤ cocl v (x ⊔ y) := monotone_cocl hm hsup le_sup_left
  · exact calc y = cocl v y := hy.symm
      _ ≤ cocl v (x ⊔ y) := monotone_cocl hm hsup le_sup_right

/-- The co-closed elements form a lattice with join $x \sqcup y$ and meet
$\mathrm{cocl}_v(x \sqcap y)$. -/
@[expose, instance_reducible]
noncomputable def instLatticeCoClosedElements {L : Type*} [Lattice L] [Finite L] {v : L → ℝ}
    (hm : Monotone v) (hsup : ∀ a b : L, v a + v b ≤ v (a ⊓ b) + v (a ⊔ b)) :
    Lattice (CoClosedElements v) where
  sup x y := ⟨x.1 ⊔ y.1, coClosed_sup_closed hm hsup x.2 y.2⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ hxz hyz := sup_le hxz hyz
  inf x y := ⟨cocl v (x.1 ⊓ y.1), cocl_idem hm hsup (x.1 ⊓ y.1)⟩
  inf_le_left _ _ := (cocl_le v _).trans inf_le_left
  inf_le_right _ _ := (cocl_le v _).trans inf_le_right
  le_inf z x y hzx hzy :=
    calc z.1 = cocl v z.1 := z.2.symm
      _ ≤ cocl v (x.1 ⊓ y.1) := monotone_cocl hm hsup (le_inf hzx hzy)

/-- When $L$ has a least element $\bot$, $\mathrm{CoClosedElements}\,v$ has least element $\bot$. -/
@[expose, instance_reducible]
noncomputable def instOrderBotCoClosedElements {L : Type*} [Lattice L] [OrderBot L] [Finite L]
    (v : L → ℝ) : OrderBot (CoClosedElements v) where
  bot := ⟨⊥, le_antisymm (cocl_le v ⊥) bot_le⟩
  bot_le _ := bot_le

@[simp, grind =]
theorem coe_sup_coClosedElements {L : Type*} [Lattice L] [Finite L] {v : L → ℝ}
    (hm : Monotone v) (hsup : ∀ a b : L, v a + v b ≤ v (a ⊓ b) + v (a ⊔ b))
    (x y : CoClosedElements v) :
    (@Max.max (CoClosedElements v) (instLatticeCoClosedElements hm hsup).toMax x y).1 =
      x.1 ⊔ y.1 :=
  rfl

@[simp, grind =]
theorem coe_inf_coClosedElements {L : Type*} [Lattice L] [Finite L] {v : L → ℝ}
    (hm : Monotone v) (hsup : ∀ a b : L, v a + v b ≤ v (a ⊓ b) + v (a ⊔ b))
    (x y : CoClosedElements v) :
    (@Min.min (CoClosedElements v) (instLatticeCoClosedElements hm hsup).toMin x y).1 =
      cocl v (x.1 ⊓ y.1) :=
  rfl

/-- Strict monotonicity of $v$ restricted to $\mathrm{CoClosedElements}\,v$. -/
theorem coClosed_strictMono {L : Type*} [Lattice L] [Finite L] {v : L → ℝ}
    (hm : Monotone v) :
    StrictMono (fun x : CoClosedElements v ↦ v x.1) := by
  intro x y hxy
  refine lt_of_le_of_ne (hm hxy.le) fun heq ↦ hxy.not_ge ?_
  have hle : cocl v y.1 ≤ x.1 := cocl_le_of_le_of_eval_eq v hxy.le heq
  rw [y.2] at hle
  exact hle

/-- Supermodularity of $v$ restricted to $\mathrm{CoClosedElements}\,v$. -/
theorem coClosed_supermodular {L : Type*} [Lattice L] [Finite L] {v : L → ℝ}
    (hm : Monotone v) (hsup : ∀ a b : L, v a + v b ≤ v (a ⊓ b) + v (a ⊔ b))
    (x y : CoClosedElements v) :
    let _ : Lattice (CoClosedElements v) := instLatticeCoClosedElements hm hsup
    v x.1 + v y.1 ≤ v (x ⊓ y).1 + v (x ⊔ y).1 := by
  dsimp only
  change v x.1 + v y.1 ≤ v (cocl v (x.1 ⊓ y.1)) + v (x.1 ⊔ y.1)
  rw [eval_cocl hm hsup]
  exact hsup x.1 y.1

/-- A valuation $v$ restricted to $\mathrm{CoClosedElements}\,v$ remains a valuation. -/
theorem coClosed_isValuation {L : Type*} [Lattice L] [Finite L] {v : L → ℝ}
    (hv : Order.IsValuation v) (hm : Monotone v) (x y : CoClosedElements v) :
    let _ : Lattice (CoClosedElements v) :=
      instLatticeCoClosedElements hm (fun a b ↦ (hv a b).le)
    v x.1 + v y.1 = v (x ⊓ y).1 + v (x ⊔ y).1 := by
  dsimp only
  change v x.1 + v y.1 = v (cocl v (x.1 ⊓ y.1)) + v (x.1 ⊔ y.1)
  rw [eval_cocl hm (fun a b ↦ (hv a b).le)]
  exact hv x.1 y.1

end ConceptAndCoClosure

/-! ### 3. Section II-C: Valuations, Modularity, Distributivity, and Join-Irreducibles -/

section ValuationsAndIrreducibles

/-- A real-valued function $v : L \to \mathbb{R}$ on a lattice with least element $\bot$ is a
lattice valuation if $v(\bot) = 0$, $v$ is monotone, and
$v(x) + v(y) = v(x \sqcap y) + v(x \sqcup y)$ for all $x, y \in L$. -/
@[expose]
def IsLatticeValuation {L : Type*} [Lattice L] [OrderBot L] (v : L → ℝ) : Prop :=
  v ⊥ = 0 ∧ Monotone v ∧ Order.IsValuation v

/-- Definitional unfolding of `IsLatticeValuation`. -/
lemma isLatticeValuation_def {L : Type*} [Lattice L] [OrderBot L] (v : L → ℝ) :
    IsLatticeValuation v = (v ⊥ = 0 ∧ Monotone v ∧ Order.IsValuation v) :=
  rfl

/-- Characterization of `IsLatticeValuation`. -/
lemma isLatticeValuation_iff {L : Type*} [Lattice L] [OrderBot L] {v : L → ℝ} :
    IsLatticeValuation v ↔ v ⊥ = 0 ∧ Monotone v ∧ Order.IsValuation v :=
  Iff.rfl

theorem IsLatticeValuation.empty_eq_zero {L : Type*} [Lattice L] [OrderBot L] {v : L → ℝ}
    (hv : IsLatticeValuation v) : v ⊥ = 0 :=
  hv.1

theorem IsLatticeValuation.monotone {L : Type*} [Lattice L] [OrderBot L] {v : L → ℝ}
    (hv : IsLatticeValuation v) : Monotone v :=
  hv.2.1

theorem IsLatticeValuation.isValuation {L : Type*} [Lattice L] [OrderBot L] {v : L → ℝ}
    (hv : IsLatticeValuation v) : Order.IsValuation v :=
  hv.2.2

theorem IsLatticeValuation.toIsStrictMonotoneSupermodular {L : Type*} [Lattice L] [OrderBot L]
    {v : L → ℝ} (hv : IsLatticeValuation v) : IsStrictMonotoneSupermodular v :=
  ⟨hv.1, hv.2.1, fun x y ↦ (hv.2.2 x y).le⟩

/-- On a finite lattice $L$ with least element $\bot$ and a lattice valuation
$v : L \to \mathbb{R}$, the lattice of co-closed elements $\mathrm{CoClosedElements}\,v$ is
modular. -/
theorem instModularLatticeCoClosedElements {L : Type*} [Lattice L] [OrderBot L]
    [Finite L] {v : L → ℝ} (hv : IsLatticeValuation v) :
    let _ : Lattice (CoClosedElements v) :=
      instLatticeCoClosedElements hv.monotone (fun x y ↦ (hv.isValuation x y).le)
    IsModularLattice (CoClosedElements v) := by
  let _ : Lattice (CoClosedElements v) :=
    instLatticeCoClosedElements hv.monotone (fun x y ↦ (hv.isValuation x y).le)
  exact Order.IsValuation.isModularLattice
    (v := fun x : CoClosedElements v ↦ v x.1)
    (coClosed_isValuation hv.isValuation hv.monotone)
    (coClosed_strictMono hv.monotone)

/-- An element $x$ of a lattice $L$ is co-closed with respect to an extended-real function
$v : L \to [0, \infty]$ if $v(y) < v(x)$ for every $y < x$. -/
def IsCoClosed {L : Type*} [Lattice L] (v : L → ℝ≥0∞) (x : L) : Prop :=
  ∀ y < x, v y < v x

/-- Characterization of `IsCoClosed`. -/
theorem isCoClosed_iff {L : Type*} [Lattice L] {v : L → ℝ≥0∞} {x : L} :
    IsCoClosed v x ↔ ∀ y < x, v y < v x :=
  Iff.rfl

/-- For the $[0, \infty]$-valued valuation $\mu(x) = 0$ if $x = \bot$ and $\mu(x) = \infty$
otherwise on $\mathrm{Bool} \times \mathrm{Bool}$, $(\mathrm{true}, \mathrm{false})$ and
$(\mathrm{false}, \mathrm{true})$ are co-closed while $(\mathrm{true}, \mathrm{true})$ is not,
so no co-closed element lies above both atoms. -/
theorem exists_boolProd_coClosed_not_lattice_of_top :
    let μ : Bool × Bool → ℝ≥0∞ := fun x ↦ if x = ⊥ then 0 else ⊤
    (μ ⊥ = 0 ∧ Monotone μ ∧ ∀ x y : Bool × Bool, μ x + μ y = μ (x ⊓ y) + μ (x ⊔ y)) ∧
      IsCoClosed μ (true, false) ∧ IsCoClosed μ (false, true) ∧ ¬ IsCoClosed μ (true, true) ∧
      ¬ ∃ z : Bool × Bool, (true, false) ≤ z ∧ (false, true) ≤ z ∧ IsCoClosed μ z := by
  intro μ
  have hbot : (⊥ : Bool × Bool) = (false, false) := rfl
  have hval :
      μ ⊥ = 0 ∧ Monotone μ ∧ ∀ x y : Bool × Bool, μ x + μ y = μ (x ⊓ y) + μ (x ⊔ y) := by
    refine ⟨by simp [μ], fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
    · by_cases hx : x = ⊥
      · simp [μ, hx]
      · simp [μ, hx, show y ≠ ⊥ from fun h ↦ hx (le_bot_iff.mp (hxy.trans_eq h))]
    · by_cases hx : x = ⊥
      · subst hx; simp [μ]
      · by_cases hy : y = ⊥
        · subst hy; simp [μ]
        · have hsup : x ⊔ y ≠ ⊥ := fun h ↦ hx (le_bot_iff.mp (le_sup_left.trans_eq h))
          simp [μ, hx, hy, hsup]
  have htf : IsCoClosed μ (true, false) := by
    rintro ⟨a, b⟩ hy
    rw [lt_iff_le_not_ge, Prod.le_def, Prod.le_def] at hy
    cases a <;> cases b <;> first | (simp [μ, hbot]; done) | exact absurd hy (by decide)
  have hft : IsCoClosed μ (false, true) := by
    rintro ⟨a, b⟩ hy
    rw [lt_iff_le_not_ge, Prod.le_def, Prod.le_def] at hy
    cases a <;> cases b <;> first | (simp [μ, hbot]; done) | exact absurd hy (by decide)
  have htt : ¬ IsCoClosed μ (true, true) := by
    intro h
    have hlt : (true, false) < (true, true) := by
      rw [lt_iff_le_not_ge, Prod.le_def, Prod.le_def]; decide
    simpa [μ, hbot] using h (true, false) hlt
  refine ⟨hval, htf, hft, htt, ?_⟩
  rintro ⟨⟨a, b⟩, h1, h2, hz⟩
  rw [Prod.le_def] at h1 h2
  dsimp only at h1 h2
  cases a <;> cases b <;> first
    | exact absurd h1.1 (by decide) | exact absurd h2.2 (by decide) | exact htt hz

/-- On a lattice with least element $\bot$, a finite-valued extended valuation
$\mu : L \to [0, \infty]$ induces a real-valued `IsLatticeValuation` via `ENNReal.toReal`. -/
theorem isLatticeValuation_toReal_of_ne_top {L : Type*} [Lattice L] [OrderBot L]
    {μ : L → ℝ≥0∞}
    (hμ : μ ⊥ = 0 ∧ Monotone μ ∧ ∀ x y : L, μ x + μ y = μ (x ⊓ y) + μ (x ⊔ y))
    (hfin : ∀ x : L, μ x ≠ ⊤) :
    IsLatticeValuation (fun x ↦ (μ x).toReal) := by
  refine ⟨by simp [hμ.1], fun x y hxy ↦ ENNReal.toReal_mono (hfin y) (hμ.2.1 hxy), fun x y ↦ ?_⟩
  have h := congrArg ENNReal.toReal (hμ.2.2 x y)
  simpa [ENNReal.toReal_add (hfin x) (hfin y),
    ENNReal.toReal_add (hfin (x ⊓ y)) (hfin (x ⊔ y))] using h

/-- On a finite lattice $L$ with least element $\bot$ and a finite-valued extended valuation
$\mu : L \to [0, \infty]$ ($\mu(x) \ne \top$ for all $x \in L$), the lattice of co-closed elements
$\mathrm{CoClosedElements}\,(\mathrm{ENNReal.toReal} \circ \mu)$ is modular. -/
theorem instModularLatticeCoClosedElements_ennreal {L : Type*} [Lattice L] [OrderBot L]
    [Finite L] {μ : L → ℝ≥0∞}
    (hμ : μ ⊥ = 0 ∧ Monotone μ ∧ ∀ x y : L, μ x + μ y = μ (x ⊓ y) + μ (x ⊔ y))
    (hfin : ∀ x : L, μ x ≠ ⊤) :
    let hv := isLatticeValuation_toReal_of_ne_top hμ hfin
    let _ : Lattice (CoClosedElements (fun x ↦ (μ x).toReal)) :=
      instLatticeCoClosedElements hv.monotone (fun x y ↦ (hv.isValuation x y).le)
    IsModularLattice (CoClosedElements (fun x ↦ (μ x).toReal)) :=
  instModularLatticeCoClosedElements (isLatticeValuation_toReal_of_ne_top hμ hfin)

/-- If the object-extent cardinality $\mathrm{conceptCard}$ is a valuation on the concept lattice
$\mathrm{Concept}\,G\,M\,r$ over finite types $G, M$, then the join of any two concepts has
extent equal to the set-theoretic union of their extents. -/
theorem concept_sup_extent_eq_union_of_card_valuation {G M : Type*} [Finite G]
    {r : G → M → Prop} (hv : Order.IsValuation (conceptCard (r := r)))
    (c₁ c₂ : Concept G M r) :
    (c₁ ⊔ c₂).extent = c₁.extent ∪ c₂.extent := by
  classical
  let s₁ : Finset G := (Set.toFinite c₁.extent).toFinset
  let s₂ : Finset G := (Set.toFinite c₂.extent).toFinset
  let sinf : Finset G := (Set.toFinite (c₁ ⊓ c₂).extent).toFinset
  let ssup : Finset G := (Set.toFinite (c₁ ⊔ c₂).extent).toFinset
  have hmod : (s₁ ∩ s₂).card + (s₁ ∪ s₂).card = s₁.card + s₂.card :=
    Finset.card_inter_add_card_union s₁ s₂
  have hinf_eq : sinf = s₁ ∩ s₂ := by
    ext x
    simp [sinf, s₁, s₂]
  have hval := hv c₁ c₂
  rw [conceptCard_eq_toFinset_card c₁, conceptCard_eq_toFinset_card c₂,
    conceptCard_eq_toFinset_card (c₁ ⊓ c₂), conceptCard_eq_toFinset_card (c₁ ⊔ c₂)] at hval
  have hval_nat : s₁.card + s₂.card = sinf.card + ssup.card := by
    exact_mod_cast hval
  have hcard_eq : (s₁ ∪ s₂).card = ssup.card := by
    rw [hinf_eq] at hval_nat
    omega
  have hunion_sub : s₁ ∪ s₂ ⊆ ssup := by
    intro x hx
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, s₁, s₂, ssup] at hx ⊢
    exact concept_union_extent_subset_sup c₁ c₂ hx
  have hfin_eq : s₁ ∪ s₂ = ssup := Finset.eq_of_subset_of_card_le hunion_sub hcard_eq.ge
  ext x
  have hx := Finset.ext_iff.mp hfin_eq x
  simpa only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_union, s₁, s₂, ssup] using hx.symm

/-- If the object-extent cardinality $\mathrm{conceptCard}$ is a valuation on the concept lattice
$\mathrm{Concept}\,G\,M\,r$ over finite types $G, M$, then $\mathrm{Concept}\,G\,M\,r$ is a
distributive lattice. -/
@[expose, instance_reducible]
noncomputable def distribLattice_concept_of_card_valuation {G M : Type*} [Finite G]
    {r : G → M → Prop} (hv : Order.IsValuation (conceptCard (r := r))) :
    DistribLattice (Concept G M r) where
  le_sup_inf x y z := by
    change ((x ⊔ y) ⊓ (x ⊔ z)).extent ⊆ (x ⊔ y ⊓ z).extent
    rw [Concept.extent_inf, concept_sup_extent_eq_union_of_card_valuation hv x y,
      concept_sup_extent_eq_union_of_card_valuation hv x z,
      concept_sup_extent_eq_union_of_card_valuation hv x (y ⊓ z), Concept.extent_inf]
    intro a ha
    rcases ha with ⟨hax | hay, hax' | haz⟩
    · exact Or.inl hax
    · exact Or.inl hax
    · exact Or.inl hax'
    · exact Or.inr ⟨hay, haz⟩

/-- For the infinite formal context $G = \mathbb{N} \times \mathrm{Fin}\,3$, $M = \mathrm{Fin}\,3$,
and $r((n, i), j) \iff i = j$, every non-bottom concept has infinite extent, so both the
$[0, \infty]$-valued extent cardinality $c \mapsto \lvert c.\mathrm{extent} \rvert \in [0, \infty]$
and the totalized `conceptCard` satisfy the valuation equations, yet the concept lattice is
not distributive. -/
theorem exists_infinite_concept_encard_valuation_not_distrib :
    let G := ℕ × Fin 3
    let M := Fin 3
    let r : G → M → Prop := fun p j ↦ p.2 = j
    let v : Concept G M r → ℝ≥0∞ := fun c ↦ (c.extent.encard : ℝ≥0∞)
    (v ⊥ = 0 ∧ Monotone v ∧ ∀ x y : Concept G M r, v x + v y = v (x ⊓ y) + v (x ⊔ y)) ∧
      Order.IsValuation (conceptCard (r := r)) ∧
      ∃ a b c : Concept G M r, a ⊓ (b ⊔ c) ≠ (a ⊓ b) ⊔ (a ⊓ c) := by
  intro G M r v
  have hbot_ext : (⊥ : Concept G M r).extent = ∅ := by
    ext ⟨n, j⟩
    simp only [Concept.extent_bot, lowerPolar, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_forall, r]
    refine ⟨j + 1, Set.mem_univ _, by fin_cases j <;> decide⟩
  have hbot_iff (c : Concept G M r) : c = ⊥ ↔ c.extent = ∅ :=
    ⟨fun h ↦ h ▸ hbot_ext, fun h ↦ Concept.ext (h.trans hbot_ext.symm)⟩
  have hinf (c : Concept G M r) (hc : c ≠ ⊥) : c.extent.Infinite := by
    obtain ⟨⟨n₀, j₀⟩, hp⟩ := Set.nonempty_iff_ne_empty.mpr ((hbot_iff c).not.mp hc)
    have hsub : Set.range (fun n : ℕ ↦ (n, j₀)) ⊆ c.extent := by
      rintro _ ⟨n, rfl⟩
      rw [← c.lowerPolar_intent]
      exact fun m hm ↦ (c.rel_extent_intent hp hm : j₀ = m)
    exact (Set.infinite_range_of_injective fun _ _ h ↦ (Prod.ext_iff.mp h).1).mono hsub
  have hv_top (c : Concept G M r) (hc : c ≠ ⊥) : v c = ⊤ := by
    simp only [v, (hinf c hc).encard_eq, ENat.toENNReal_top]
  have hv_val :
      v ⊥ = 0 ∧ Monotone v ∧ ∀ x y : Concept G M r, v x + v y = v (x ⊓ y) + v (x ⊔ y) := by
    refine ⟨by simp [v, hbot_ext], fun x y hxy ↦ ENat.toENNReal_mono (Set.encard_le_encard hxy),
      fun x y ↦ ?_⟩
    by_cases hx : x = ⊥
    · subst hx; simp [v, hbot_ext]
    · by_cases hy : y = ⊥
      · subst hy; simp [v, hbot_ext]
      · have hsup : x ⊔ y ≠ ⊥ := fun h ↦ hx (le_bot_iff.mp (le_sup_left.trans_eq h))
        simp [hv_top x hx, hv_top y hy, hv_top (x ⊔ y) hsup]
  have hcard_zero (c : Concept G M r) : conceptCard c = 0 := by
    by_cases hc : c = ⊥
    · subst hc; simp [conceptCard, hbot_ext]
    · have : Infinite c.extent := (hinf c hc).to_subtype
      simp [conceptCard, Nat.card_eq_zero_of_infinite]
  let mkAtom : Fin 3 → Concept G M r := fun i ↦
    { extent := {p : G | p.2 = i}
      intent := {i}
      upperPolar_extent := by
        ext j
        simp only [upperPolar, Set.mem_ofPred_eq, Set.mem_singleton_iff, r]
        exact ⟨fun h ↦ (@h (0, i) rfl).symm, fun h _ hp ↦ h ▸ hp⟩
      lowerPolar_intent := by ext p; simp [lowerPolar, r] }
  have hdisj (i j : Fin 3) (hij : i ≠ j) : mkAtom i ⊓ mkAtom j = ⊥ := by
    rw [hbot_iff, Concept.extent_inf]
    ext ⟨n, k⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      mkAtom]
    exact fun h1 h2 ↦ hij (h1.symm.trans h2)
  have hsup12 : mkAtom 1 ⊔ mkAtom 2 = ⊤ := by
    apply Concept.ext; ext ⟨n, j⟩; simp [Concept.extent_top, lowerPolar, mkAtom]
  refine ⟨hv_val, fun x y ↦ by simp [hcard_zero], mkAtom 0, mkAtom 1, mkAtom 2, fun hdist ↦ ?_⟩
  have hmem : ((0 : ℕ), (0 : Fin 3)) ∈ (mkAtom 0 ⊓ (mkAtom 1 ⊔ mkAtom 2)).extent := by
    rw [hsup12, inf_top_eq]; rfl
  rw [hdist, hdisj 0 1 (by decide), hdisj 0 2 (by decide), bot_sup_eq, hbot_ext] at hmem
  exact hmem

/-- For an element $j$ in a finite lattice $L$ with least element $\bot$,
$\mathrm{irredLowerCover}\,j = \sup \{x \in L \mid x < j\}$ denotes $j^-$, the unique element
covered by $j$ whenever $j$ is join-irreducible. -/
@[expose]
noncomputable def irredLowerCover {L : Type*} [Lattice L] [OrderBot L] [Finite L] (j : L) : L := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  exact (Finset.univ.filter fun x : L ↦ x < j).sup id

/-- For any join-irreducible element $j$ of a finite lattice $L$ with least element $\bot$,
$\mathrm{irredLowerCover}\,j$ coincides with `SupIrred.uniqueCover`. -/
theorem irredLowerCover_eq_uniqueCover {L : Type*} [Lattice L] [OrderBot L] [Finite L]
    {j : L} (hj : SupIrred j) :
    irredLowerCover j = hj.uniqueCover := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun x hx ↦ ?_
    exact (hj.lt_iff_le_uniqueCover).mp (Finset.mem_filter.mp hx).2
  · exact Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.uniqueCover_covBy.lt⟩)

/-- For any join-irreducible element $j$ of a finite lattice $L$ with least element $\bot$,
$\mathrm{irredLowerCover}\,j$ is covered by $j$ ($\mathrm{irredLowerCover}\,j \lessdot j$). -/
@[simp]
theorem irredLowerCover_covBy {L : Type*} [Lattice L] [OrderBot L] [Finite L]
    {j : L} (hj : SupIrred j) :
    irredLowerCover j ⋖ j := by
  rw [irredLowerCover_eq_uniqueCover hj]
  exact hj.uniqueCover_covBy

/-- Any lower cover $d$ of a join-irreducible element $j$ in a finite lattice $L$ with least
element $\bot$ equals $\mathrm{irredLowerCover}\,j$. -/
theorem eq_irredLowerCover_of_covBy {L : Type*} [Lattice L] [OrderBot L] [Finite L]
    {j d : L} (hj : SupIrred j) (hd : d ⋖ j) :
    d = irredLowerCover j := by
  rw [irredLowerCover_eq_uniqueCover hj]
  exact hj.eq_uniqueCover_of_covBy hd

/-- In a finite distributive lattice $L$ with least element $\bot$, every covering step
$a \lessdot b$ is generated by a unique join-irreducible element $j \in L$ satisfying
$b = a \sqcup j$ and $a \sqcap j = \mathrm{irredLowerCover}\,j$. -/
theorem existsUnique_supIrred_of_covBy {L : Type*} [DistribLattice L] [OrderBot L] [Finite L]
    {a b : L} (hab : a ⋖ b) :
    ∃! j : L, SupIrred j ∧ b = a ⊔ j ∧ a ⊓ j = irredLowerCover j := by
  have hnotle : ¬ b ≤ a := hab.lt.not_ge
  rw [le_iff_forall_supIrred] at hnotle
  push Not at hnotle
  obtain ⟨j, hj, hjb, hja⟩ := hnotle
  have hsup_eq : a ⊔ j = b := by
    have hle : a ⊔ j ≤ b := sup_le hab.le hjb
    have hne : a ⊔ j ≠ a := fun h ↦ hja (h ▸ le_sup_right)
    exact ((covBy_iff_lt_and_eq_or_eq.mp hab).2 (a ⊔ j) le_sup_left hle).resolve_left hne
  have hinf_le_cov : a ⊓ j ≤ irredLowerCover j := by
    rw [irredLowerCover_eq_uniqueCover hj, ← hj.lt_iff_le_uniqueCover]
    exact lt_of_le_of_ne inf_le_right fun h ↦ hja (h ▸ inf_le_left)
  have hcov_le_a : irredLowerCover j ≤ a := by
    by_contra hnot
    have hsup_cov : a ⊔ irredLowerCover j = b := by
      have hle : a ⊔ irredLowerCover j ≤ b :=
        sup_le hab.le ((irredLowerCover_covBy hj).le.trans hjb)
      have hne : a ⊔ irredLowerCover j ≠ a := fun h ↦ hnot (h ▸ le_sup_right)
      exact ((covBy_iff_lt_and_eq_or_eq.mp hab).2
        (a ⊔ irredLowerCover j) le_sup_left hle).resolve_left hne
    have hmeet : b ⊓ j = j := inf_eq_right.mpr hjb
    have hdist : (a ⊔ irredLowerCover j) ⊓ j = (a ⊓ j) ⊔ (irredLowerCover j ⊓ j) :=
      inf_sup_right a (irredLowerCover j) j
    have hcov_inf : irredLowerCover j ⊓ j = irredLowerCover j :=
      inf_eq_left.mpr (irredLowerCover_covBy hj).le
    rw [hsup_cov, hmeet, hcov_inf, sup_eq_right.mpr hinf_le_cov] at hdist
    exact (irredLowerCover_covBy hj).ne hdist.symm
  have hinf_eq : a ⊓ j = irredLowerCover j :=
    le_antisymm hinf_le_cov (le_inf hcov_le_a (irredLowerCover_covBy hj).le)
  refine ⟨j, ⟨hj, hsup_eq.symm, hinf_eq⟩, ?_⟩
  rintro j' ⟨hj', hsup', _⟩
  have hj'_not_a : ¬ j' ≤ a := fun h ↦ hab.ne (hsup'.trans (sup_eq_left.mpr h)).symm
  have hj'_le_sup : j' ≤ a ⊔ j := by
    rw [hsup_eq, hsup']
    exact le_sup_right
  have hj_le_sup' : j ≤ a ⊔ j' := by
    rw [← hsup', ← hsup_eq]
    exact le_sup_right
  have hj'j : j' ≤ j :=
    ((supIrred_iff_ne_bot_and_le_sup_or.mp hj').2 a j hj'_le_sup).resolve_left hj'_not_a
  have hjj' : j ≤ j' :=
    ((supIrred_iff_ne_bot_and_le_sup_or.mp hj).2 a j' hj_le_sup').resolve_left hja
  exact le_antisymm hj'j hjj'

/-- In a finite distributive lattice $L$ with least element $\bot$ and greatest element $\top$, for
any maximal chain $m_0 \lessdot m_1 \lessdot \dots \lessdot m_r$ from $\bot$ to $\top$, there
exists a sequence $j_0, \dots, j_{r-1}$ of join-irreducible elements such that
$m_{i+1} = m_i \sqcup j_i$ and $m_i \sqcap j_i = j_i^-$ for every $i < r$, and
$\bigsqcup_{i < r} j_i = \top$. -/
theorem exists_supIrred_chain_decomposition {L : Type*} [DistribLattice L] [BoundedOrder L]
    [Finite L] {r : ℕ} (m : Fin (r + 1) → L)
    (hm0 : m 0 = ⊥) (hmr : m (Fin.last r) = ⊤)
    (hcov : ∀ i : Fin r, m i.castSucc ⋖ m i.succ) :
    ∃ j : Fin r → L, (∀ i : Fin r,
      SupIrred (j i) ∧ m i.succ = m i.castSucc ⊔ j i ∧
        m i.castSucc ⊓ j i = irredLowerCover (j i)) ∧
      Finset.univ.sup j = ⊤ := by
  let hstep : ∀ i : Fin r, ∃ x : L,
      SupIrred x ∧ m i.succ = m i.castSucc ⊔ x ∧ m i.castSucc ⊓ x = irredLowerCover x :=
    fun i ↦ (existsUnique_supIrred_of_covBy (hcov i)).exists
  let j : Fin r → L := fun i ↦ (hstep i).choose
  have hj : ∀ i : Fin r,
      SupIrred (j i) ∧ m i.succ = m i.castSucc ⊔ j i ∧
        m i.castSucc ⊓ j i = irredLowerCover (j i) :=
    fun i ↦ (hstep i).choose_spec
  have hprefix : ∀ (k : ℕ) (hk : k ≤ r),
      m ⟨k, Nat.lt_succ_of_le hk⟩ =
        (Finset.univ.filter fun i : Fin r ↦ (i : ℕ) < k).sup j := by
    intro k
    induction k with
    | zero =>
      intro _
      have hfilt : (Finset.univ.filter fun i : Fin r ↦ (i : ℕ) < 0) = ∅ := by
        ext i
        simp
      rw [hfilt, Finset.sup_empty]
      exact hm0
    | succ k ih =>
      intro hk
      have hk_lt : k < r := Nat.lt_of_succ_le hk
      let ik : Fin r := ⟨k, hk_lt⟩
      have hsucc_eq : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (r + 1)) = ik.succ := rfl
      have hcast_eq : (⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk_lt)⟩ : Fin (r + 1)) =
          ik.castSucc := rfl
      have hfilt : (Finset.univ.filter fun i : Fin r ↦ (i : ℕ) < k + 1) =
          insert ik (Finset.univ.filter fun i : Fin r ↦ (i : ℕ) < k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, ik]
        omega
      rw [hsucc_eq, (hj ik).2.1, ← hcast_eq, ih (Nat.le_of_lt hk_lt), hfilt, Finset.sup_insert,
        sup_comm]
  refine ⟨j, hj, ?_⟩
  have hlast := hprefix r le_rfl
  have hall : (Finset.univ.filter fun i : Fin r ↦ (i : ℕ) < r) = Finset.univ := by
    ext i
    simp
  rw [hall] at hlast
  exact hlast.symm.trans hmr

/-- The lattice of open sets `TopologicalSpace.Opens X` of any topological space is distributive. -/
@[expose, instance_reducible]
def opensDistribLattice (X : Type*) [TopologicalSpace X] :
    DistribLattice (TopologicalSpace.Opens X) :=
  inferInstance

/-- Every open set $U \in \mathrm{TopologicalSpace.Opens}\,X$ is Borel measurable. -/
theorem opens_measurableSet_borel {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.Opens X) :
    @MeasurableSet X (borel X) (U : Set X) :=
  @MeasurableSpace.measurableSet_generateFrom X {s : Set X | IsOpen s} (U : Set X) U.isOpen

/-- Canonical order embedding of `TopologicalSpace.Opens X` into the Borel measurable subsets
`{s : Set X // MeasurableSet[borel X] s}`. -/
@[expose]
def opensOrderEmbeddingBorelSubtype (X : Type*) [TopologicalSpace X] :
    TopologicalSpace.Opens X ↪o {s : Set X // @MeasurableSet X (borel X) s} where
  toFun U := ⟨(U : Set X), opens_measurableSet_borel U⟩
  inj' _ _ h := TopologicalSpace.Opens.ext (congrArg Subtype.val h)
  map_rel_iff' := Iff.rfl

/-- Witness that `TopologicalSpace.Opens ℝ` is not a Boolean algebra: the open ray $(0, \infty)$
has no complement in `TopologicalSpace.Opens ℝ`. -/
theorem exists_not_isCompl_opens_real :
    ∃ U : TopologicalSpace.Opens ℝ, ∀ V : TopologicalSpace.Opens ℝ, ¬ IsCompl U V := by
  refine ⟨⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, fun V hUV ↦ ?_⟩
  have hdisj : Disjoint (Set.Ioi (0 : ℝ)) (V : Set ℝ) :=
    TopologicalSpace.Opens.coe_disjoint.mpr hUV.1
  have hcodisj : (Set.Ioi (0 : ℝ)) ∪ (V : Set ℝ) = Set.univ := by
    have hsup := congrArg (SetLike.coe : TopologicalSpace.Opens ℝ → Set ℝ) hUV.2.eq_top
    simpa using hsup
  have hV_eq : (V : Set ℝ) = Set.Iic (0 : ℝ) := by
    ext x
    simp only [Set.mem_Iic]
    refine ⟨fun hxV ↦ ?_, fun hx0 ↦ ?_⟩
    · by_contra hgt
      push Not at hgt
      exact Set.disjoint_left.mp hdisj hgt hxV
    · have huniv : x ∈ (Set.Ioi (0 : ℝ)) ∪ (V : Set ℝ) := hcodisj ▸ Set.mem_univ x
      rcases huniv with hgt | hxV
      · exact (not_lt_of_ge hx0 hgt).elim
      · exact hxV
  have h0_mem : (0 : ℝ) ∈ V := by
    change (0 : ℝ) ∈ (V : Set ℝ)
    rw [hV_eq]
    exact Set.mem_Iic.mpr le_rfl
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp V.isOpen 0 h0_mem
  have hhalf_ball : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε_pos)]
    exact half_lt_self hε_pos
  have hhalf_V : ε / 2 ∈ (V : Set ℝ) := hball hhalf_ball
  rw [hV_eq] at hhalf_V
  linarith [Set.mem_Iic.mp hhalf_V]

end ValuationsAndIrreducibles

/-! ### 4. Concrete Non-Vacuity and Benchmark Witnesses -/

section BenchmarkWitnesses

/-- Benchmark Shannon submodular entropy on `Finset (Fin 3)` assigning `0` to `∅`, `1` to nonempty
subsets of `{0, 1}`, and `2` otherwise. -/
noncomputable def benchmarkEntropyFin3 (S : Finset (Fin 3)) : ℝ :=
  if S = ∅ then 0 else if S ⊆ ({0, 1} : Finset (Fin 3)) then 1 else 2

private lemma benchmarkEntropyFin3_isShannonSubmodular :
    IsShannonSubmodular benchmarkEntropyFin3 := by
  refine ⟨by simp [benchmarkEntropyFin3], fun S T hST ↦ ?_, fun S T ↦ ?_⟩
  · by_cases hS0 : S = ∅
    · subst hS0
      simp only [benchmarkEntropyFin3, ↓reduceIte]
      split_ifs <;> norm_num
    · have hT0 : T ≠ ∅ := fun h ↦ hS0 (Finset.subset_empty.mp (h ▸ hST))
      by_cases hT1 : T ⊆ ({0, 1} : Finset (Fin 3))
      · have hS1 : S ⊆ ({0, 1} : Finset (Fin 3)) := hST.trans hT1
        simp [benchmarkEntropyFin3, hS0, hT0, hS1, hT1]
      · by_cases hS1 : S ⊆ ({0, 1} : Finset (Fin 3))
        · simp [benchmarkEntropyFin3, hS0, hT0, hS1, hT1]
        · simp [benchmarkEntropyFin3, hS0, hT0, hS1, hT1]
  · have hcases : ∀ U : Finset (Fin 3),
        U = ∅ ∨ (U ≠ ∅ ∧ U ⊆ ({0, 1} : Finset (Fin 3))) ∨
          (U ≠ ∅ ∧ ¬ U ⊆ ({0, 1} : Finset (Fin 3))) := by
      intro U
      by_cases h0 : U = ∅
      · exact Or.inl h0
      · by_cases h1 : U ⊆ ({0, 1} : Finset (Fin 3))
        · exact Or.inr (Or.inl ⟨h0, h1⟩)
        · exact Or.inr (Or.inr ⟨h0, h1⟩)
    rcases hcases S with rfl | ⟨hS0, hS1⟩ | ⟨hS0, hS1⟩ <;>
      rcases hcases T with rfl | ⟨hT0, hT1⟩ | ⟨hT0, hT1⟩
    · simp [benchmarkEntropyFin3]
    · simp [benchmarkEntropyFin3, hT0, hT1]
    · simp [benchmarkEntropyFin3, hT0, hT1]
    · simp [benchmarkEntropyFin3, hS0, hS1]
    · have hunion_ne : S ∪ T ≠ ∅ := Finset.union_eq_empty.not.mpr (not_and_of_not_left _ hS0)
      have hunion_sub : S ∪ T ⊆ ({0, 1} : Finset (Fin 3)) := Finset.union_subset hS1 hT1
      have hinter_le : benchmarkEntropyFin3 (S ∩ T) ≤ 1 := by
        simp only [benchmarkEntropyFin3]
        split_ifs with hi0 hi1
        · norm_num
        · norm_num
        · exact absurd (Finset.inter_subset_left.trans hS1) hi1
      dsimp only [benchmarkEntropyFin3] at hinter_le
      simp only [benchmarkEntropyFin3, hS0, hS1, hT0, hT1, hunion_ne, hunion_sub, ↓reduceIte]
      linarith
    · have hunion_ne : S ∪ T ≠ ∅ := Finset.union_eq_empty.not.mpr (not_and_of_not_left _ hS0)
      have hunion_nsub : ¬ S ∪ T ⊆ ({0, 1} : Finset (Fin 3)) :=
        fun h ↦ hT1 (Finset.subset_union_right.trans h)
      have hinter_le : benchmarkEntropyFin3 (S ∩ T) ≤ 1 := by
        simp only [benchmarkEntropyFin3]
        split_ifs with hi0 hi1
        · norm_num
        · norm_num
        · exact absurd (Finset.inter_subset_left.trans hS1) hi1
      dsimp only [benchmarkEntropyFin3] at hinter_le
      simp only [benchmarkEntropyFin3, hS0, hS1, hT0, hT1, hunion_ne, hunion_nsub, ↓reduceIte]
      linarith
    · simp [benchmarkEntropyFin3, hS0, hS1]
    · have hunion_ne : S ∪ T ≠ ∅ := Finset.union_eq_empty.not.mpr (not_and_of_not_left _ hS0)
      have hunion_nsub : ¬ S ∪ T ⊆ ({0, 1} : Finset (Fin 3)) :=
        fun h ↦ hS1 (Finset.subset_union_left.trans h)
      have hinter_le : benchmarkEntropyFin3 (S ∩ T) ≤ 1 := by
        simp only [benchmarkEntropyFin3]
        split_ifs with hi0 hi1
        · norm_num
        · norm_num
        · exact absurd (Finset.inter_subset_right.trans hT1) hi1
      dsimp only [benchmarkEntropyFin3] at hinter_le
      simp only [benchmarkEntropyFin3, hS0, hS1, hT0, hT1, hunion_ne, hunion_nsub, ↓reduceIte]
      linarith
    · have hunion_ne : S ∪ T ≠ ∅ := Finset.union_eq_empty.not.mpr (not_and_of_not_left _ hS0)
      have hunion_nsub : ¬ S ∪ T ⊆ ({0, 1} : Finset (Fin 3)) :=
        fun h ↦ hS1 (Finset.subset_union_left.trans h)
      have hinter_le : benchmarkEntropyFin3 (S ∩ T) ≤ 2 := by
        simp only [benchmarkEntropyFin3]
        split_ifs <;> norm_num
      dsimp only [benchmarkEntropyFin3] at hinter_le
      simp only [benchmarkEntropyFin3, hS0, hS1, hT0, hT1, hunion_ne, hunion_nsub, ↓reduceIte]
      linarith

/-- Benchmark witness on `Finset (Fin 3)`: for `benchmarkEntropyFin3`, the functional dependency
closure of `{0}` is `{0, 1}`. -/
theorem witness_funcDepClosure_fin3 :
    IsShannonSubmodular benchmarkEntropyFin3 ∧
      funcDepClosure benchmarkEntropyFin3 ({0} : Finset (Fin 3)) = {0, 1} := by
  refine ⟨benchmarkEntropyFin3_isShannonSubmodular, ?_⟩
  ext x
  rw [mem_funcDepClosure_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨T, h0T, hHT, hxT⟩
    have hT_ne : T ≠ ∅ := Finset.ne_empty_of_mem (h0T (Finset.mem_singleton_self 0))
    have hH0 : benchmarkEntropyFin3 ({0} : Finset (Fin 3)) = 1 := by
      simp [benchmarkEntropyFin3]
    rw [hH0] at hHT
    have hT_sub : T ⊆ ({0, 1} : Finset (Fin 3)) := by
      by_contra hnot
      have h2 : benchmarkEntropyFin3 T = 2 := by
        simp [benchmarkEntropyFin3, hT_ne, hnot]
      linarith
    exact hT_sub hxT
  · intro hx
    refine ⟨{0, 1}, by decide, ?_, hx⟩
    simp [benchmarkEntropyFin3]

/-- Benchmark witness on `Concept (Fin 2) (Fin 2) (· = ·)`: `conceptCard` is a lattice valuation
and `Concept (Fin 2) (Fin 2) (· = ·)` is a distributive lattice. -/
theorem witness_concept_fin2_diag_distrib :
    IsLatticeValuation (conceptCard (r := (· = · : Fin 2 → Fin 2 → Prop))) ∧
      Nonempty (DistribLattice (Concept (Fin 2) (Fin 2) (· = ·))) := by
  have hbot : lowerPolar (· = · : Fin 2 → Fin 2 → Prop) Set.univ = ∅ := by
    ext x
    simp only [lowerPolar, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    fin_cases x
    · intro h
      exact absurd (h (Set.mem_univ 1)) (by decide)
    · intro h
      exact absurd (h (Set.mem_univ 0)) (by decide)
  have hval : Order.IsValuation (conceptCard (r := (· = · : Fin 2 → Fin 2 → Prop))) := by
    intro c₁ c₂
    refine le_antisymm (supermodular_conceptCard c₁ c₂) ?_
    classical
    let s₁ : Finset (Fin 2) := (Set.toFinite c₁.extent).toFinset
    let s₂ : Finset (Fin 2) := (Set.toFinite c₂.extent).toFinset
    let sinf : Finset (Fin 2) := (Set.toFinite (c₁ ⊓ c₂).extent).toFinset
    let ssup : Finset (Fin 2) := (Set.toFinite (c₁ ⊔ c₂).extent).toFinset
    have hmod : (s₁ ∩ s₂).card + (s₁ ∪ s₂).card = s₁.card + s₂.card :=
      Finset.card_inter_add_card_union s₁ s₂
    have hinf_eq : sinf = s₁ ∩ s₂ := by
      ext x
      simp [sinf, s₁, s₂]
    have hsup_sub : ssup ⊆ s₁ ∪ s₂ := by
      intro x hx
      by_cases hx1 : x ∈ s₁
      · exact Finset.mem_union_left _ hx1
      · by_cases hx2 : x ∈ s₂
        · exact Finset.mem_union_right _ hx2
        · exfalso
          simp only [Set.Finite.mem_toFinset, s₁, s₂, ssup] at hx hx1 hx2
          let y : Fin 2 := 1 - x
          have hy1 : y ∈ c₁.intent := by
            rw [← c₁.upperPolar_extent]
            intro z hz
            fin_cases x <;> fin_cases z <;> simp_all [y]
          have hy2 : y ∈ c₂.intent := by
            rw [← c₂.upperPolar_extent]
            intro z hz
            fin_cases x <;> fin_cases z <;> simp_all [y]
          have hrel : x = y := Concept.rel_extent_intent (c := c₁ ⊔ c₂) hx ⟨hy1, hy2⟩
          fin_cases x <;> simp [y] at hrel
    have hcard_le : sinf.card + ssup.card ≤ s₁.card + s₂.card := by
      have h1 : ssup.card ≤ (s₁ ∪ s₂).card := Finset.card_le_card hsup_sub
      rw [hinf_eq]
      omega
    rw [conceptCard_eq_toFinset_card c₁, conceptCard_eq_toFinset_card c₂,
      conceptCard_eq_toFinset_card (c₁ ⊓ c₂), conceptCard_eq_toFinset_card (c₁ ⊔ c₂)]
    exact_mod_cast hcard_le
  have hlat : IsLatticeValuation (conceptCard (r := (· = · : Fin 2 → Fin 2 → Prop))) :=
    ⟨conceptCard_bot_eq_zero hbot, monotone_conceptCard, hval⟩
  exact ⟨hlat, ⟨distribLattice_concept_of_card_valuation hval⟩⟩

/-- Benchmark indicator valuation `v S = if 0 ∈ S then 1 else 0` on `Finset (Fin 2)`. -/
noncomputable def benchmarkValFin2 (S : Finset (Fin 2)) : ℝ :=
  if 0 ∈ S then 1 else 0

lemma benchmarkValFin2_isLatticeValuation : IsLatticeValuation benchmarkValFin2 := by
  refine ⟨by simp [benchmarkValFin2], fun S T hST ↦ ?_, fun S T ↦ ?_⟩
  · simp only [benchmarkValFin2]
    split_ifs with hS hT
    all_goals first | rfl | norm_num
    exact absurd (hST hS) hT
  · simp only [benchmarkValFin2, Finset.mem_inter, Finset.mem_union]
    by_cases hS : (0 : Fin 2) ∈ S <;> by_cases hT : (0 : Fin 2) ∈ T <;>
      simp [hS, hT]

/-- Benchmark witness on `Finset (Fin 2)`: for `benchmarkValFin2`, `cocl v {0, 1} = {0}` and
`CoClosedElements v` is a modular lattice. -/
theorem witness_coClosed_fin2 :
    IsLatticeValuation benchmarkValFin2 ∧
      cocl benchmarkValFin2 ({0, 1} : Finset (Fin 2)) = {0} ∧
      @IsModularLattice (CoClosedElements benchmarkValFin2)
        (instLatticeCoClosedElements benchmarkValFin2_isLatticeValuation.monotone
          (fun a b ↦ (benchmarkValFin2_isLatticeValuation.isValuation a b).le)) := by
  refine ⟨benchmarkValFin2_isLatticeValuation, ?_,
    instModularLatticeCoClosedElements benchmarkValFin2_isLatticeValuation⟩
  refine le_antisymm ?_ ?_
  · refine cocl_le_of_le_of_eval_eq benchmarkValFin2
      (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) ?_
    simp [benchmarkValFin2]
  · intro x hx
    have hx0 : x = 0 := Finset.mem_singleton.mp hx
    subst hx0
    by_contra hnot
    have hev := eval_cocl benchmarkValFin2_isLatticeValuation.monotone
      (fun a b ↦ (benchmarkValFin2_isLatticeValuation.isValuation a b).le)
      ({0, 1} : Finset (Fin 2))
    have h0 : benchmarkValFin2 (cocl benchmarkValFin2 ({0, 1} : Finset (Fin 2))) = 0 :=
      ite_eq_right (fun h ↦ (hnot h).elim)
    have h1 : benchmarkValFin2 ({0, 1} : Finset (Fin 2)) = 1 := by
      simp [benchmarkValFin2]
    linarith

/-- Benchmark witness for maximal-chain join-irreducible decomposition on `Fin 2 × Fin 2` along
the maximal chain `(0, 0) ⋖ (1, 0) ⋖ (1, 1)`. -/
theorem witness_chain_decomposition_fin2_prod :
    let m : Fin 3 → Fin 2 × Fin 2 := ![((0, 0)), ((1, 0)), ((1, 1))]
    ∃ j : Fin 2 → Fin 2 × Fin 2, (∀ i : Fin 2,
      SupIrred (j i) ∧ m i.succ = m i.castSucc ⊔ j i ∧
        m i.castSucc ⊓ j i = irredLowerCover (j i)) ∧
      Finset.univ.sup j = ⊤ := by
  intro m
  refine exists_supIrred_chain_decomposition m rfl rfl fun i ↦ ?_
  fin_cases i
  · change ((0, 0) : Fin 2 × Fin 2) ⋖ (1, 0)
    rw [covBy_iff_lt_and_eq_or_eq]
    refine ⟨by rw [lt_iff_le_and_ne]; decide, fun c hac hcb ↦ ?_⟩
    rcases c with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp_all [Prod.le_def]
  · change ((1, 0) : Fin 2 × Fin 2) ⋖ (1, 1)
    rw [covBy_iff_lt_and_eq_or_eq]
    refine ⟨by rw [lt_iff_le_and_ne]; decide, fun c hac hcb ↦ ?_⟩
    rcases c with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp_all [Prod.le_def]

end BenchmarkWitnesses

end Papers.arxiv_2601_09308

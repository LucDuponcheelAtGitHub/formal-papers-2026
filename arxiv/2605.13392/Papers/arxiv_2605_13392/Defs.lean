module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Lev-Ran, Pavel Arkhipov, Vladimir
   Kolmogorov, "Tighter relaxations for MAP-MRF optimization via Singleton Arc Consistency",
   arXiv:2605.13392, https://arxiv.org/abs/2605.13392. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for MAP-MRF Relaxations, Reparameterizations, and CSPs

This module formalizes the foundational definitions and basic identities from Sections 1–2 of
Asaf Lev-Ran, Pavel Arkhipov, and Vladimir Kolmogorov, *Tighter relaxations for MAP-MRF
optimization via Singleton Arc Consistency* (`arXiv:2605.13392`):

- Global and local labelings `Labeling`, `LocalLabeling`, restriction maps `restrict` /
  `restrictSub`, and agreement `AgreeOn` (`main.tex:104-107, 210-213, 237-239`).
- Factor DAGs `FactorDAG` and Hasse-diagram edges `hasseEdges` (`main.tex:223-224, 247-249`).
- The MAP-MRF objective `objective` (`f[θ](x)`), the `J`-based local polytope `LocalPolytope`
  (`ℒ(J)`), the LP relaxation objective `lpObjective`, reparameterizations `reparam` (`θ^λ`),
  and the dual lower bound `dualBound` (`Φ(θ)`) (`main.tex:206-282`), together with invariance of
  `objective` and `lpObjective` under reparameterization and weak LP duality.
- Constraint satisfaction problem instances `CSPInstance`, `J`-arc-consistency
  `IsJArcConsistent`, `J`-consistency `IsJConsistent` (Definition 1, `main.tex:333-338`),
  threshold instances `cspEps` / `cspEpsLeTwo`, 2-CSP arc consistency `IsArcConsistent`, and
  singleton arc consistency `IsSingletonArcConsistent` (`main.tex:322-382`).
-/

public section

namespace Papers.arxiv_2605_13392

open scoped BigOperators

section Labelings

variable {V : Type*} (X : V → Type*)

/-- A global labeling assigns a label in `X v` to every node `v : V`. -/
public abbrev Labeling := (v : V) → X v

/-- A local labeling on a factor `α : Finset V` assigns a label in `X v` to each `v ∈ α`. -/
public abbrev LocalLabeling (α : Finset V) := (v : α) → X v

variable {X}

/-- Restriction of a global labeling `x` to a factor `α`. -/
@[expose] public def restrict (x : Labeling X) (α : Finset V) : LocalLabeling X α :=
  fun v ↦ x v.1

/-- Restriction of a local labeling on `α` to a subfactor `β ⊆ α`. -/
@[expose] public def restrictSub {α β : Finset V} (h : β ⊆ α) (x : LocalLabeling X α) :
    LocalLabeling X β :=
  fun v ↦ x ⟨v.1, h v.2⟩

/-- Two local labelings agree (`x_α ~ x_β`) if they assign the same label on `α ∩ β`. -/
@[expose] public def AgreeOn {α β : Finset V} (x : LocalLabeling X α) (y : LocalLabeling X β) :
    Prop :=
  ∀ (v : V) (hα : v ∈ α) (hβ : v ∈ β), x ⟨v, hα⟩ = y ⟨v, hβ⟩

@[simp]
theorem restrict_apply (x : Labeling X) (α : Finset V) (v : α) :
    restrict x α v = x v.1 := rfl

@[simp]
theorem restrictSub_apply {α β : Finset V} (h : β ⊆ α) (x : LocalLabeling X α) (v : β) :
    restrictSub h x v = x ⟨v.1, h v.2⟩ := rfl

@[simp]
theorem restrictSub_restrict {α β : Finset V} (h : β ⊆ α) (x : Labeling X) :
    restrictSub h (restrict x α) = restrict x β := rfl

@[simp]
theorem restrictSub_restrictSub {α β γ : Finset V} (h₁ : β ⊆ α) (h₂ : γ ⊆ β)
    (x : LocalLabeling X α) :
    restrictSub h₂ (restrictSub h₁ x) = restrictSub (h₂.trans h₁) x := rfl

theorem agreeOn_iff_restrictSub_eq {α β : Finset V} (h : β ⊆ α)
    (x : LocalLabeling X α) (y : LocalLabeling X β) :
    AgreeOn x y ↔ restrictSub h x = y := by
  constructor
  · intro hxy
    funext v
    exact hxy v.1 (h v.2) v.2
  · intro hxy v hα hβ
    have := congrFun hxy ⟨v, hβ⟩
    simpa [restrictSub] using this

theorem agreeOn_comm {α β : Finset V} {x : LocalLabeling X α} {y : LocalLabeling X β} :
    AgreeOn x y ↔ AgreeOn y x :=
  ⟨fun h v hβ hα ↦ (h v hα hβ).symm, fun h v hα hβ ↦ (h v hβ hα).symm⟩

/-- Every local labeling on a subfactor extends to a global labeling when all label sets are
nonempty. -/
theorem exists_global_extension [∀ v, Nonempty (X v)]
    {α : Finset V} (xα : LocalLabeling X α) :
    ∃ x : Labeling X, restrict x α = xα := by
  classical
  refine ⟨fun v ↦ if hv : v ∈ α then xα ⟨v, hv⟩ else Classical.arbitrary (X v), ?_⟩
  funext v
  simp [restrict, v.2]

/-- Every local labeling on `β ⊆ α` extends to a local labeling on `α`. -/
theorem exists_local_extension [∀ v, Nonempty (X v)]
    {α β : Finset V} (h : β ⊆ α) (xβ : LocalLabeling X β) :
    ∃ xα : LocalLabeling X α, restrictSub h xα = xβ := by
  obtain ⟨x, hx⟩ := exists_global_extension xβ
  exact ⟨restrict x α, by simpa using hx⟩

/-- Construct a local labeling on a singleton factor `{v}` from a label `a : X v`. -/
@[expose] public def mkSingleton (v : V) (a : X v) : LocalLabeling X {v} :=
  fun w ↦ (Finset.mem_singleton.mp w.2).symm ▸ a

theorem mkSingleton_apply (v : V) (a : X v) (h : v ∈ ({v} : Finset V)) :
    mkSingleton v a ⟨v, h⟩ = a := rfl

/-- Extract the label at `v` from a local labeling on `{v}`. -/
@[expose] public def evalSingleton {v : V} (x : LocalLabeling X {v}) : X v :=
  x ⟨v, Finset.mem_singleton_self v⟩

theorem evalSingleton_eq {v : V} (x : LocalLabeling X {v}) :
    evalSingleton x = x ⟨v, Finset.mem_singleton_self v⟩ := rfl

@[simp]
theorem evalSingleton_mkSingleton (v : V) (a : X v) :
    evalSingleton (mkSingleton v a) = a := by
  simp [evalSingleton, mkSingleton]

@[simp]
theorem mkSingleton_evalSingleton {v : V} (x : LocalLabeling X {v}) :
    mkSingleton v (evalSingleton x) = x := by
  funext ⟨w, hw⟩
  rcases Finset.mem_singleton.mp hw with rfl
  simp [mkSingleton, evalSingleton]

@[simp]
theorem evalSingleton_restrict (x : Labeling X) (v : V) :
    evalSingleton (restrict x {v}) = x v := rfl

/-- Construct a local labeling on a two-element factor `{u, v}` (`u ≠ v`) from `(a, b)`. -/
@[expose] public def mkPair [DecidableEq V] {u v : V} (_huv : u ≠ v) (a : X u) (b : X v) :
    LocalLabeling X {u, v} :=
  fun w ↦
    if hu : w.1 = u then hu.symm ▸ a
    else
      have hv : w.1 = v := by
        rcases Finset.mem_insert.mp w.2 with h' | h'
        · exact (hu h').elim
        · exact Finset.mem_singleton.mp h'
      hv.symm ▸ b

/-- Extract the label at `u` from a local labeling on `{u, v}`. -/
@[expose] public def evalPairLeft [DecidableEq V] {u v : V} (x : LocalLabeling X {u, v}) : X u :=
  x ⟨u, Finset.mem_insert_self u {v}⟩

/-- Extract the label at `v` from a local labeling on `{u, v}`. -/
@[expose] public def evalPairRight [DecidableEq V] {u v : V} (x : LocalLabeling X {u, v}) : X v :=
  x ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩

theorem mkPair_apply_left [DecidableEq V] {u v : V} (huv : u ≠ v) (a : X u) (b : X v)
    (h : u ∈ ({u, v} : Finset V)) :
    mkPair huv a b ⟨u, h⟩ = a := by
  simp [mkPair]

theorem mkPair_apply_right [DecidableEq V] {u v : V} (huv : u ≠ v) (a : X u) (b : X v)
    (h : v ∈ ({u, v} : Finset V)) :
    mkPair huv a b ⟨v, h⟩ = b := by
  simp [mkPair, huv.symm]

theorem evalPairLeft_eq [DecidableEq V] {u v : V} (x : LocalLabeling X {u, v}) :
    evalPairLeft x = x ⟨u, Finset.mem_insert_self u {v}⟩ := rfl

theorem evalPairRight_eq [DecidableEq V] {u v : V} (x : LocalLabeling X {u, v}) :
    evalPairRight x = x ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩ := rfl

@[simp]
theorem evalPairLeft_mkPair [DecidableEq V] {u v : V} (huv : u ≠ v) (a : X u) (b : X v) :
    evalPairLeft (mkPair huv a b) = a := by
  simp [evalPairLeft, mkPair]

@[simp]
theorem evalPairRight_mkPair [DecidableEq V] {u v : V} (huv : u ≠ v) (a : X u) (b : X v) :
    evalPairRight (mkPair huv a b) = b := by
  simp [evalPairRight, mkPair, huv.symm]

@[simp]
theorem mkPair_evalPair [DecidableEq V] {u v : V} (huv : u ≠ v) (x : LocalLabeling X {u, v}) :
    mkPair huv (evalPairLeft x) (evalPairRight x) = x := by
  funext ⟨w, hw⟩
  rcases Finset.mem_insert.mp hw with rfl | hw'
  · simp [mkPair, evalPairLeft]
  · rcases Finset.mem_singleton.mp hw' with rfl
    simp [mkPair, evalPairRight, huv.symm]

@[simp]
theorem evalPairLeft_restrict [DecidableEq V] (x : Labeling X) (u v : V) :
    evalPairLeft (restrict x {u, v}) = x u := rfl

@[simp]
theorem evalPairRight_restrict [DecidableEq V] (x : Labeling X) (u v : V) :
    evalPairRight (restrict x {u, v}) = x v := rfl

end Labelings

section FactorDAGs

/-- A directed acyclic factor graph `(ℱ, J)` whose factors are nonempty subsets of `V` and whose
directed edges `(α, β) ∈ J` satisfy `β ⊂ α` (`main.tex:210, 223-224`). -/
@[ext]
public structure FactorDAG (V : Type*) where
  /-- The finite set of factors `ℱ ⊆ 2^V`. -/
  factors : Finset (Finset V)
  /-- Every factor in `ℱ` is nonempty. -/
  nonempty_factors : ∀ α ∈ factors, α.Nonempty
  /-- Directed inclusion edges `J ⊆ ℱ × ℱ`. -/
  edges : Finset (Finset V × Finset V)
  /-- Every edge `(α, β) ∈ J` has both endpoints in `ℱ` and satisfies strict inclusion `β ⊂ α`. -/
  edges_valid : ∀ e ∈ edges, e.1 ∈ factors ∧ e.2 ∈ factors ∧ e.2 ⊂ e.1

variable {V : Type*}

/-- The Hasse-diagram edge set `{(α, β) ∈ ℱ × ℱ | β ⊂ α ∧ |α| = |β| + 1}` (`main.tex:249`). -/
@[expose] public def hasseEdges [DecidableEq V] (F : Finset (Finset V)) :
    Finset (Finset V × Finset V) :=
  (F ×ˢ F).filter (fun e ↦ e.2 ⊂ e.1 ∧ e.1.card = e.2.card + 1)

theorem mem_hasseEdges [DecidableEq V] {F : Finset (Finset V)} {e : Finset V × Finset V} :
    e ∈ hasseEdges F ↔ e.1 ∈ F ∧ e.2 ∈ F ∧ e.2 ⊂ e.1 ∧ e.1.card = e.2.card + 1 := by
  simp [hasseEdges, and_assoc]

/-- Construct the Hasse-diagram `FactorDAG` on a collection of nonempty factors `F`. -/
@[expose] public def hasseDAG [DecidableEq V] (F : Finset (Finset V))
    (hF : ∀ α ∈ F, α.Nonempty) : FactorDAG V where
  factors := F
  nonempty_factors := hF
  edges := hasseEdges F
  edges_valid e he := by
    rw [mem_hasseEdges] at he
    exact ⟨he.1, he.2.1, he.2.2.1⟩

theorem hasseDAG_factors [DecidableEq V] (F : Finset (Finset V))
    (hF : ∀ α ∈ F, α.Nonempty) : (hasseDAG F hF).factors = F := rfl

theorem hasseDAG_edges [DecidableEq V] (F : Finset (Finset V))
    (hF : ∀ α ∈ F, α.Nonempty) : (hasseDAG F hF).edges = hasseEdges F := rfl

/-- The factor set `V ∪ E` of a pairwise graph `G` (`main.tex:104-106, 356`). -/
@[expose] public def graphFactors [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.image (fun v ↦ ({v} : Finset V)) ∪
    ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2)).image
      (fun p ↦ ({p.1, p.2} : Finset V))

theorem singleton_mem_graphFactors [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    {v} ∈ graphFactors G := by
  simp [graphFactors]

theorem pair_mem_graphFactors [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    {u, v} ∈ graphFactors G := by
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨(u, v), by simp [hadj], rfl⟩

theorem card_le_two_of_mem_graphFactors [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α : Finset V} (hα : α ∈ graphFactors G) :
    α.card ≤ 2 := by
  rcases Finset.mem_union.mp hα with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨v, _, rfl⟩
    simp
  · rcases Finset.mem_image.mp h2 with ⟨⟨u, v⟩, _, rfl⟩
    exact Finset.card_le_two

theorem nonempty_of_mem_graphFactors [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α : Finset V} (hα : α ∈ graphFactors G) :
    α.Nonempty := by
  rcases Finset.mem_union.mp hα with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨v, _, rfl⟩
    exact Finset.singleton_nonempty v
  · rcases Finset.mem_image.mp h2 with ⟨⟨u, v⟩, _, rfl⟩
    exact Finset.insert_nonempty u {v}

theorem pair_mem_graphFactors_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) :
    {u, v} ∈ graphFactors G ↔ G.Adj u v := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨w, _, hw⟩
      have hcard : ({u, v} : Finset V).card = 1 := by
        rw [← hw]
        simp
      rw [Finset.card_pair huv] at hcard
      omega
    · rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hab, heq⟩
      have hadj : G.Adj a b := (Finset.mem_filter.mp hab).2
      have hu : u ∈ ({a, b} : Finset V) := by rw [heq]; simp
      have hv : v ∈ ({a, b} : Finset V) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (huv rfl).elim
  · exact pair_mem_graphFactors G

/-- The 2-CSP Hasse `FactorDAG` on `graphFactors G` (`main.tex:356-358`). -/
@[expose] public def graphDAG [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : FactorDAG V :=
  hasseDAG (graphFactors G) (fun _ hα ↦ nonempty_of_mem_graphFactors hα)

theorem graphDAG_factors [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (graphDAG G).factors = graphFactors G := rfl

theorem graphDAG_edges [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (graphDAG G).edges = hasseEdges (graphFactors G) := rfl

end FactorDAGs

section CostsAndLP

variable {V : Type*} {X : V → Type*}

/-- A cost vector `θ` assigns a real cost `θ_α(x_α)` to every local labeling `x_α ∈ 𝒳_α`. -/
public abbrev CostVec (X : V → Type*) :=
  (α : Finset V) → LocalLabeling X α → ℝ

/-- A message vector `λ` assigns a message `λ_{αβ}(x_β)` for each pair of factors `(α, β)`. -/
public abbrev MessageVec (X : V → Type*) :=
  (α β : Finset V) → LocalLabeling X β → ℝ

/-- Congruence helper for evaluating a `CostVec` on equal factors (e.g. `{u, v} = {v, u}`). -/
theorem costVec_congr (θ : CostVec X) {α β : Finset V} (h : α = β)
    {x : LocalLabeling X α} {y : LocalLabeling X β}
    (hxy : ∀ (v : V) (hα : v ∈ α) (hβ : v ∈ β), x ⟨v, hα⟩ = y ⟨v, hβ⟩) :
    θ α x = θ β y := by
  subst h
  congr 1
  funext v
  exact hxy v.1 v.2 v.2

/-- Unary cost `θ_v(a)` at node `v` and label `a`. -/
@[expose] public def unaryCost (θ : CostVec X) (v : V) (a : X v) : ℝ :=
  θ {v} (mkSingleton v a)

theorem unaryCost_eq_cost (θ : CostVec X) (v : V) (a : X v) :
    unaryCost θ v a = θ {v} (mkSingleton v a) := rfl

/-- Pairwise cost `θ_{uv}(a, b)` on `{u, v}` (`u ≠ v`). -/
@[expose] public def pairCost [DecidableEq V] (θ : CostVec X) {u v : V} (huv : u ≠ v)
    (a : X u) (b : X v) : ℝ :=
  θ {u, v} (mkPair huv a b)

theorem pairCost_eq_cost [DecidableEq V] (θ : CostVec X) {u v : V} (huv : u ≠ v)
    (a : X u) (b : X v) :
    pairCost θ huv a b = θ {u, v} (mkPair huv a b) := rfl

theorem pairCost_congr [DecidableEq V] (θ : CostVec X) {u₁ v₁ u₂ v₂ : V}
    (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂) (hu : u₁ = u₂) (hv : v₁ = v₂)
    {a₁ : X u₁} {b₁ : X v₁} {a₂ : X u₂} {b₂ : X v₂}
    (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) :
    pairCost θ h1 a₁ b₁ = pairCost θ h2 a₂ b₂ := by
  subst hu hv; cases eq_of_heq ha; cases eq_of_heq hb; rfl

theorem pairCost_comm [DecidableEq V] (θ : CostVec X) {u v : V} (huv : u ≠ v)
    (a : X u) (b : X v) :
    pairCost θ huv a b = pairCost θ huv.symm b a := by
  apply costVec_congr θ (Finset.pair_comm u v)
  intro w h1 h2
  rcases Finset.mem_insert.mp h1 with rfl | h1'
  · simp [mkPair, huv]
  · rcases Finset.mem_singleton.mp h1' with rfl
    simp [mkPair, huv.symm]

/-- MAP-MRF objective `f[θ](x) = ∑_{α ∈ ℱ} θ_α(x_α)` (`main.tex:208`). -/
@[expose] public def objective (F : Finset (Finset V)) (θ : CostVec X) (x : Labeling X) : ℝ :=
  ∑ α ∈ F, θ α (restrict x α)

theorem objective_eq_sum (F : Finset (Finset V)) (θ : CostVec X) (x : Labeling X) :
    objective F θ x = ∑ α ∈ F, θ α (restrict x α) := rfl

/-- Minimum cost of factor `α`: `min_{x_α ∈ 𝒳_α} θ_α(x_α)`. -/
@[expose] public noncomputable def factorMin [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    (θ : CostVec X) (α : Finset V) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (θ α)

theorem factorMin_le [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    (θ : CostVec X) (α : Finset V) (x : LocalLabeling X α) :
    factorMin θ α ≤ θ α x :=
  Finset.inf'_le (θ α) (Finset.mem_univ x)

theorem le_factorMin_iff [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    {θ : CostVec X} {α : Finset V} {c : ℝ} :
    c ≤ factorMin θ α ↔ ∀ x : LocalLabeling X α, c ≤ θ α x := by
  simp [factorMin, Finset.le_inf'_iff]

theorem lt_factorMin_iff [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    {θ : CostVec X} {α : Finset V} {c : ℝ} :
    c < factorMin θ α ↔ ∀ x : LocalLabeling X α, c < θ α x := by
  simp [factorMin, Finset.lt_inf'_iff]

theorem exists_eq_factorMin [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    (θ : CostVec X) (α : Finset V) :
    ∃ x : LocalLabeling X α, θ α x = factorMin θ α := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (θ α)
  exact ⟨x, hx.symm⟩

theorem factorMin_zero [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    (α : Finset V) :
    factorMin (0 : CostVec X) α = 0 := by
  apply le_antisymm
  · obtain ⟨x⟩ := (inferInstance : Nonempty (LocalLabeling X α))
    exact factorMin_le (0 : CostVec X) α x
  · rw [le_factorMin_iff]
    intro x
    rfl

theorem factorMin_congr [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    {θ₁ θ₂ : CostVec X} {α : Finset V} (h : ∀ x, θ₁ α x = θ₂ α x) :
    factorMin θ₁ α = factorMin θ₂ α := by
  have heq : θ₁ α = θ₂ α := funext h
  simp [factorMin, heq]

/-- Dual lower bound `Φ(θ) = ∑_{α ∈ ℱ} min_{x_α} θ_α(x_α)` (`main.tex:275`). -/
@[expose] public noncomputable def dualBound [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    (F : Finset (Finset V)) (θ : CostVec X) : ℝ :=
  ∑ α ∈ F, factorMin θ α

theorem dualBound_eq_sum [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    (F : Finset (Finset V)) (θ : CostVec X) :
    dualBound F θ = ∑ α ∈ F, factorMin θ α := rfl

theorem dualBound_le_objective [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    (F : Finset (Finset V)) (θ : CostVec X) (x : Labeling X) :
    dualBound F θ ≤ objective F θ x := by
  unfold dualBound objective
  exact Finset.sum_le_sum fun α _ ↦ factorMin_le θ α (restrict x α)

/-- A pseudo-marginal vector `μ` lies in the `J`-based local polytope `ℒ(J)`
(`main.tex:227-236`). -/
@[expose] public def LocalPolytope [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] (D : FactorDAG V) (μ : CostVec X) : Prop :=
  (∀ α ∈ D.factors, ∀ xα, 0 ≤ μ α xα) ∧
  (∀ α ∈ D.factors, ∑ xα : LocalLabeling X α, μ α xα = 1) ∧
  (∀ e ∈ D.edges, ∀ xβ : LocalLabeling X e.2,
    ∑ xα : LocalLabeling X e.1,
      (if h : e.2 ⊆ e.1 then if restrictSub h xα = xβ then μ e.1 xα else 0 else 0) =
    μ e.2 xβ)

/-- LP relaxation objective `∑_{α ∈ ℱ} ∑_{x_α} θ_α(x_α) μ_α(x_α)` (`main.tex:242`). -/
@[expose] public def lpObjective [DecidableEq V] [∀ v, Fintype (X v)]
    (F : Finset (Finset V)) (θ μ : CostVec X) : ℝ :=
  ∑ α ∈ F, ∑ xα : LocalLabeling X α, θ α xα * μ α xα

theorem lpObjective_eq_sum [DecidableEq V] [∀ v, Fintype (X v)]
    (F : Finset (Finset V)) (θ μ : CostVec X) :
    lpObjective F θ μ = ∑ α ∈ F, ∑ xα : LocalLabeling X α, θ α xα * μ α xα := rfl

/-- Reparameterization shift `Δ(λ)_β(x_β) = ∑_{(α,β) ∈ J} λ_{αβ}(x_β) -
∑_{(β,γ) ∈ J} λ_{βγ}(x_γ)` (`main.tex:266`). -/
@[expose] public def reparamDelta [DecidableEq V] (D : FactorDAG V) (lam : MessageVec X)
    (β : Finset V) (xβ : LocalLabeling X β) : ℝ :=
  ∑ e ∈ D.edges.filter (fun e ↦ e.2 = β), lam e.1 β xβ -
  ∑ e ∈ D.edges.filter (fun e ↦ e.1 = β),
    if h : e.2 ⊆ β then lam β e.2 (restrictSub h xβ) else 0

theorem reparamDelta_eq_sub [DecidableEq V] (D : FactorDAG V) (lam : MessageVec X)
    (β : Finset V) (xβ : LocalLabeling X β) :
    reparamDelta D lam β xβ =
      ∑ e ∈ D.edges.filter (fun e ↦ e.2 = β), lam e.1 β xβ -
      ∑ e ∈ D.edges.filter (fun e ↦ e.1 = β),
        if h : e.2 ⊆ β then lam β e.2 (restrictSub h xβ) else 0 := rfl

/-- Reparameterized cost vector `θ^λ = θ + Δ(λ)` (`main.tex:266-270`). -/
@[expose] public def reparam [DecidableEq V] (D : FactorDAG V) (θ : CostVec X)
    (lam : MessageVec X) : CostVec X :=
  fun β xβ ↦ θ β xβ + reparamDelta D lam β xβ

theorem reparam_eq_add [DecidableEq V] (D : FactorDAG V) (θ : CostVec X)
    (lam : MessageVec X) (β : Finset V) (xβ : LocalLabeling X β) :
    reparam D θ lam β xβ = θ β xβ + reparamDelta D lam β xβ := rfl

/-- Elementary message sending `f` along a single edge `(α, β)` (`main.tex:259-262`). -/
@[expose] public def elemMessage [DecidableEq V]
    (α β : Finset V) (f : LocalLabeling X β → ℝ) : MessageVec X :=
  fun α' β' x ↦ if h : α' = α ∧ β' = β then f (h.2 ▸ x) else 0

theorem elemMessage_eq_zero [DecidableEq V] {α β α' β' : Finset V}
    {f : LocalLabeling X β → ℝ} (h : ¬ (α' = α ∧ β' = β)) (x : LocalLabeling X β') :
    elemMessage α β f α' β' x = 0 := by
  simp [elemMessage, h]

theorem reparamDelta_zero [DecidableEq V] (D : FactorDAG V) (β : Finset V)
    (xβ : LocalLabeling X β) :
    reparamDelta D (0 : MessageVec X) β xβ = 0 := by
  rw [reparamDelta_eq_sub D]
  simp

theorem reparam_zero [DecidableEq V] (D : FactorDAG V) (θ : CostVec X) :
    reparam D θ 0 = θ := by
  funext β xβ
  rw [reparam_eq_add D, reparamDelta_zero D, add_zero]

theorem reparamDelta_add [DecidableEq V] (D : FactorDAG V) (lam₁ lam₂ : MessageVec X)
    (β : Finset V) (xβ : LocalLabeling X β) :
    reparamDelta D (lam₁ + lam₂) β xβ =
      reparamDelta D lam₁ β xβ + reparamDelta D lam₂ β xβ := by
  unfold reparamDelta
  have h1 :
      ∑ e ∈ D.edges.filter (fun e ↦ e.2 = β), (lam₁ + lam₂) e.1 β xβ =
      (∑ e ∈ D.edges.filter (fun e ↦ e.2 = β), lam₁ e.1 β xβ) +
      (∑ e ∈ D.edges.filter (fun e ↦ e.2 = β), lam₂ e.1 β xβ) := by
    rw [← Finset.sum_add_distrib]
    rfl
  have h2 :
      ∑ e ∈ D.edges.filter (fun e ↦ e.1 = β),
        (if h : e.2 ⊆ β then (lam₁ + lam₂) β e.2 (restrictSub h xβ) else 0) =
      (∑ e ∈ D.edges.filter (fun e ↦ e.1 = β),
        if h : e.2 ⊆ β then lam₁ β e.2 (restrictSub h xβ) else 0) +
      (∑ e ∈ D.edges.filter (fun e ↦ e.1 = β),
        if h : e.2 ⊆ β then lam₂ β e.2 (restrictSub h xβ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  rw [h1, h2]
  ring

theorem reparamDelta_smul [DecidableEq V] (D : FactorDAG V) (c : ℝ) (lam : MessageVec X)
    (β : Finset V) (xβ : LocalLabeling X β) :
    reparamDelta D (c • lam) β xβ = c * reparamDelta D lam β xβ := by
  unfold reparamDelta
  have h1 :
      ∑ e ∈ D.edges.filter (fun e ↦ e.2 = β), (c • lam) e.1 β xβ =
      c * ∑ e ∈ D.edges.filter (fun e ↦ e.2 = β), lam e.1 β xβ := by
    rw [Finset.mul_sum]
    rfl
  have h2 :
      ∑ e ∈ D.edges.filter (fun e ↦ e.1 = β),
        (if h : e.2 ⊆ β then (c • lam) β e.2 (restrictSub h xβ) else 0) =
      c * ∑ e ∈ D.edges.filter (fun e ↦ e.1 = β),
        if h : e.2 ⊆ β then lam β e.2 (restrictSub h xβ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  rw [h1, h2]
  ring

theorem reparamDelta_sum [DecidableEq V] {ι : Type*} (s : Finset ι) (D : FactorDAG V)
    (lams : ι → MessageVec X) (β : Finset V) (xβ : LocalLabeling X β) :
    reparamDelta D (∑ i ∈ s, lams i) β xβ = ∑ i ∈ s, reparamDelta D (lams i) β xβ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reparamDelta_zero D]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, reparamDelta_add, Finset.sum_insert ha, ih]

theorem reparam_reparam [DecidableEq V] (D : FactorDAG V) (θ : CostVec X)
    (lam₁ lam₂ : MessageVec X) :
    reparam D (reparam D θ lam₁) lam₂ = reparam D θ (lam₁ + lam₂) := by
  funext β xβ
  simp only [reparam_eq_add D, reparamDelta_add D]
  ring

theorem reparamDelta_elemMessage [DecidableEq V]
    (D : FactorDAG V) {α β : Finset V} (he : (α, β) ∈ D.edges)
    (f : LocalLabeling X β → ℝ) (γ : Finset V) (xγ : LocalLabeling X γ) :
    reparamDelta D (elemMessage α β f) γ xγ =
      (if h : γ = β then f (h ▸ xγ) else 0) -
      (if h : γ = α then f (restrictSub (h ▸ (D.edges_valid (α, β) he).2.2.subset) xγ) else 0) := by
  unfold reparamDelta
  congr 1
  · rw [Finset.sum_eq_single (α, β)]
    · by_cases hγ : γ = β
      · rcases hγ with rfl
        simp [elemMessage]
      · simp [elemMessage, hγ]
    · intro e he' hne
      simp only [elemMessage]
      split_ifs with h
      · exfalso
        apply hne
        exact Prod.ext h.1 ((Finset.mem_filter.mp he').2.trans h.2)
      · rfl
    · intro hnot
      by_cases hγ : γ = β
      · exfalso
        exact hnot (Finset.mem_filter.mpr ⟨he, hγ.symm⟩)
      · simp [elemMessage, hγ]
  · rw [Finset.sum_eq_single (α, β)]
    · by_cases hγ : γ = α
      · rcases hγ with rfl
        have hsub : β ⊆ γ := (D.edges_valid (γ, β) he).2.2.subset
        simp [elemMessage, hsub]
      · simp [elemMessage, hγ]
    · intro e he' hne
      split_ifs with hsub
      · simp only [elemMessage]
        split_ifs with h
        · exfalso
          apply hne
          exact Prod.ext ((Finset.mem_filter.mp he').2.trans h.1) h.2
        · rfl
      · rfl
    · intro hnot
      by_cases hγ : γ = α
      · exfalso
        exact hnot (Finset.mem_filter.mpr ⟨he, hγ.symm⟩)
      · simp [elemMessage, hγ]

/-- Reparameterizations preserve the MAP-MRF objective `f[θ^λ](x) = f[θ](x)` (`main.tex:271`). -/
theorem objective_reparam [DecidableEq V] (D : FactorDAG V) (θ : CostVec X)
    (lam : MessageVec X) (x : Labeling X) :
    objective D.factors (reparam D θ lam) x = objective D.factors θ x := by
  unfold objective reparam
  rw [Finset.sum_add_distrib]
  suffices h0 : ∑ β ∈ D.factors, reparamDelta D lam β (restrict x β) = 0 by linarith
  unfold reparamDelta
  rw [Finset.sum_sub_distrib]
  have h1 :
      ∑ β ∈ D.factors, ∑ e ∈ D.edges.filter (fun e ↦ e.2 = β), lam e.1 β (restrict x β) =
      ∑ e ∈ D.edges, lam e.1 e.2 (restrict x e.2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd)
      (fun e he ↦ (D.edges_valid e he).2.1)]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
    have hβ : e.2 = β := (Finset.mem_filter.mp he).2
    subst hβ
    rfl
  have h2 :
      ∑ β ∈ D.factors, ∑ e ∈ D.edges.filter (fun e ↦ e.1 = β),
        (if h : e.2 ⊆ β then lam β e.2 (restrictSub h (restrict x β)) else 0) =
      ∑ e ∈ D.edges, lam e.1 e.2 (restrict x e.2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
      (fun e he ↦ (D.edges_valid e he).1)]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
    have he' := Finset.mem_filter.mp he
    have hβ : e.1 = β := he'.2
    have hsub : e.2 ⊆ β := hβ ▸ (D.edges_valid e he'.1).2.2.subset
    simp only [hsub, ↓reduceDIte]
    subst hβ
    rfl
  rw [h1, h2, sub_self]

/-- Reparameterizations preserve the LP relaxation objective on the local polytope `ℒ(J)`. -/
theorem lpObjective_reparam [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (D : FactorDAG V) (θ μ : CostVec X) (lam : MessageVec X)
    (hμ : LocalPolytope D μ) :
    lpObjective D.factors (reparam D θ lam) μ = lpObjective D.factors θ μ := by
  unfold lpObjective reparam
  have hsplit :
      ∑ α ∈ D.factors, ∑ xα : LocalLabeling X α,
        (θ α xα + reparamDelta D lam α xα) * μ α xα =
      (∑ α ∈ D.factors, ∑ xα : LocalLabeling X α, θ α xα * μ α xα) +
      (∑ α ∈ D.factors, ∑ xα : LocalLabeling X α, reparamDelta D lam α xα * μ α xα) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun xα _ ↦ ?_
    ring
  rw [hsplit]
  suffices h0 : ∑ β ∈ D.factors, ∑ xβ : LocalLabeling X β, reparamDelta D lam β xβ * μ β xβ = 0 by
    linarith
  have hsub_split :
      ∑ β ∈ D.factors, ∑ xβ : LocalLabeling X β, reparamDelta D lam β xβ * μ β xβ =
      (∑ β ∈ D.factors, ∑ xβ : LocalLabeling X β,
        (∑ e ∈ D.edges.filter (fun e ↦ e.2 = β), lam e.1 β xβ) * μ β xβ) -
      (∑ β ∈ D.factors, ∑ xβ : LocalLabeling X β,
        (∑ e ∈ D.edges.filter (fun e ↦ e.1 = β),
          if h : e.2 ⊆ β then lam β e.2 (restrictSub h xβ) else 0) * μ β xβ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun xβ _ ↦ ?_
    unfold reparamDelta
    ring
  rw [hsub_split]
  have h1 :
      ∑ β ∈ D.factors, ∑ xβ : LocalLabeling X β,
        (∑ e ∈ D.edges.filter (fun e ↦ e.2 = β), lam e.1 β xβ) * μ β xβ =
      ∑ e ∈ D.edges, ∑ xβ : LocalLabeling X e.2, lam e.1 e.2 xβ * μ e.2 xβ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd)
      (fun e he ↦ (D.edges_valid e he).2.1)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hβ : e.2 = β := (Finset.mem_filter.mp he).2
    subst hβ
    rfl
  have h2 :
      ∑ β ∈ D.factors, ∑ xβ : LocalLabeling X β,
        (∑ e ∈ D.edges.filter (fun e ↦ e.1 = β),
          if h : e.2 ⊆ β then lam β e.2 (restrictSub h xβ) else 0) * μ β xβ =
      ∑ e ∈ D.edges, ∑ xγ : LocalLabeling X e.2, lam e.1 e.2 xγ * μ e.2 xγ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
      (fun e he ↦ (D.edges_valid e he).1)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he' := Finset.mem_filter.mp he
    have hβ : e.1 = β := he'.2
    subst hβ
    have hsub : e.2 ⊆ e.1 := (D.edges_valid e he'.1).2.2.subset
    calc
      ∑ xα : LocalLabeling X e.1,
          (if h : e.2 ⊆ e.1 then lam e.1 e.2 (restrictSub h xα) else 0) * μ e.1 xα
        = ∑ xα : LocalLabeling X e.1, lam e.1 e.2 (restrictSub hsub xα) * μ e.1 xα := by
            refine Finset.sum_congr rfl fun xα _ ↦ by
              simp only [hsub, ↓reduceDIte]
      _ = ∑ xγ : LocalLabeling X e.2,
            ∑ xα ∈ Finset.univ.filter (fun xα : LocalLabeling X e.1 ↦ restrictSub hsub xα = xγ),
              lam e.1 e.2 (restrictSub hsub xα) * μ e.1 xα := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := restrictSub hsub)
              (fun _ _ ↦ Finset.mem_univ _)]
      _ = ∑ xγ : LocalLabeling X e.2, lam e.1 e.2 xγ * μ e.2 xγ := by
            refine Finset.sum_congr rfl fun xγ _ ↦ ?_
            have hmarg := hμ.2.2 e he'.1 xγ
            have hmarg' :
                ∑ xα ∈ Finset.univ.filter (fun xα : LocalLabeling X e.1 ↦
                  restrictSub hsub xα = xγ), μ e.1 xα = μ e.2 xγ := by
              rw [Finset.sum_filter]
              simpa [hsub] using hmarg
            calc
              ∑ xα ∈ Finset.univ.filter (fun xα : LocalLabeling X e.1 ↦
                  restrictSub hsub xα = xγ),
                  lam e.1 e.2 (restrictSub hsub xα) * μ e.1 xα
                = ∑ xα ∈ Finset.univ.filter (fun xα : LocalLabeling X e.1 ↦
                    restrictSub hsub xα = xγ),
                    lam e.1 e.2 xγ * μ e.1 xα := by
                    refine Finset.sum_congr rfl fun xα hxα ↦ ?_
                    rw [(Finset.mem_filter.mp hxα).2]
              _ = lam e.1 e.2 xγ *
                    ∑ xα ∈ Finset.univ.filter (fun xα : LocalLabeling X e.1 ↦
                      restrictSub hsub xα = xγ), μ e.1 xα := by
                    rw [← Finset.mul_sum]
              _ = lam e.1 e.2 xγ * μ e.2 xγ := by rw [hmarg']
  rw [h1, h2, sub_self]

/-- Weak LP duality: `Φ(θ^λ) ≤ ⟨θ, μ⟩` for every reparameterization `λ` and every `μ ∈ ℒ(J)`
(`main.tex:273-281`). -/
theorem dualBound_reparam_le_lpObjective [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)] [∀ v, DecidableEq (X v)]
    (D : FactorDAG V) (θ μ : CostVec X) (lam : MessageVec X)
    (hμ : LocalPolytope D μ) :
    dualBound D.factors (reparam D θ lam) ≤ lpObjective D.factors θ μ := by
  rw [← lpObjective_reparam D θ μ lam hμ]
  unfold dualBound lpObjective
  refine Finset.sum_le_sum fun α hα ↦ ?_
  calc
    factorMin (reparam D θ lam) α
      = factorMin (reparam D θ lam) α * ∑ xα : LocalLabeling X α, μ α xα := by
          rw [hμ.2.1 α hα, mul_one]
    _ = ∑ xα : LocalLabeling X α, factorMin (reparam D θ lam) α * μ α xα := by
          rw [Finset.mul_sum]
    _ ≤ ∑ xα : LocalLabeling X α, reparam D θ lam α xα * μ α xα := by
          refine Finset.sum_le_sum fun xα _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (factorMin_le (reparam D θ lam) α xα) (hμ.1 α hα xα)

/-- Every reparameterization gives a valid lower bound on `f[θ](x)` (`main.tex:273-281`). -/
theorem dualBound_reparam_le_objective [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    (D : FactorDAG V) (θ : CostVec X) (lam : MessageVec X) (x : Labeling X) :
    dualBound D.factors (reparam D θ lam) ≤ objective D.factors θ x := by
  rw [← objective_reparam D θ lam x]
  exact dualBound_le_objective D.factors (reparam D θ lam) x

end CostsAndLP

section CSPDefinitions

variable {V : Type*} {X : V → Type*}

/-- A Constraint Satisfaction Problem (CSP) instance `(V, 𝒳, ℱ, 𝒴)` (`main.tex:323-325`),
represented by its factor set `factors` and allowed local labelings `rel α ⊆ 𝒳_α`. -/
@[ext]
public structure CSPInstance (X : V → Type*) where
  /-- Factor set `ℱ ⊆ 2^V`. -/
  factors : Finset (Finset V)
  /-- Allowed local labelings `𝒴_α ⊆ 𝒳_α` for each factor `α`. -/
  rel : (α : Finset V) → Set (LocalLabeling X α)

/-- Sub-instance order `𝒴 ⪯ 𝒴'` (`𝒴_α ⊆ 𝒴'_α` for all `α ∈ ℱ`, `main.tex:326`). -/
@[expose] public def SubInstance (I₁ I₂ : CSPInstance X) : Prop :=
  I₁.factors = I₂.factors ∧ ∀ α ∈ I₁.factors, I₁.rel α ⊆ I₂.rel α

/-- A global labeling `x ∈ 𝒳` is a solution of `I` if `x_α ∈ 𝒴_α` for all `α ∈ ℱ`
(`main.tex:327`). -/
@[expose] public def IsSolution (I : CSPInstance X) (x : Labeling X) : Prop :=
  ∀ α ∈ I.factors, restrict x α ∈ I.rel α

/-- A CSP instance is non-empty if `𝒴_α ≠ ∅` for every `α ∈ ℱ` (`main.tex:328`). -/
@[expose] public def IsNonemptyCSP (I : CSPInstance X) : Prop :=
  ∀ α ∈ I.factors, (I.rel α).Nonempty

theorem isNonemptyCSP_iff (I : CSPInstance X) :
    IsNonemptyCSP I ↔ ∀ α ∈ I.factors, (I.rel α).Nonempty := by rfl

/-- A CSP instance is satisfiable if it admits at least one solution (`main.tex:328-329`). -/
@[expose] public def IsSatisfiable (I : CSPInstance X) : Prop :=
  ∃ x : Labeling X, IsSolution I x

/-- Definition 1 (part 1, `main.tex:333-336`): `I` is `J`-arc-consistent if for every
`(α, β) ∈ J`, the projection `{x_β | ∃ x_α ∈ 𝒴_α, x_α ~ x_β}` equals `𝒴_β`. -/
@[expose] public def IsJArcConsistent (D : FactorDAG V) (I : CSPInstance X) : Prop :=
  I.factors = D.factors ∧
  ∀ e ∈ D.edges,
    {xβ : LocalLabeling X e.2 | ∃ xα ∈ I.rel e.1, AgreeOn xα xβ} = I.rel e.2

/-- Definition 1 (part 2, `main.tex:337`): `I` is `J`-consistent if there exists a non-empty
`J`-arc-consistent sub-instance `I' ⪯ I`. -/
@[expose] public def IsJConsistent (D : FactorDAG V) (I : CSPInstance X) : Prop :=
  ∃ I' : CSPInstance X, SubInstance I' I ∧ IsNonemptyCSP I' ∧ IsJArcConsistent D I'

theorem isJArcConsistent_iff_restrictSub {D : FactorDAG V} {I : CSPInstance X} :
    IsJArcConsistent D I ↔
      I.factors = D.factors ∧
      ∀ e (he : e ∈ D.edges), ∀ xβ : LocalLabeling X e.2,
        (∃ xα ∈ I.rel e.1, restrictSub (D.edges_valid e he).2.2.subset xα = xβ) ↔
        xβ ∈ I.rel e.2 := by
  unfold IsJArcConsistent
  constructor
  · rintro ⟨hf, h⟩
    refine ⟨hf, fun e he xβ ↦ ?_⟩
    have hsub := (D.edges_valid e he).2.2.subset
    have hset := Set.ext_iff.mp (h e he) xβ
    simpa [agreeOn_iff_restrictSub_eq hsub] using hset
  · rintro ⟨hf, h⟩
    refine ⟨hf, fun e he ↦ ?_⟩
    ext xβ
    have hsub := (D.edges_valid e he).2.2.subset
    simpa [agreeOn_iff_restrictSub_eq hsub] using h e he xβ

/-- Threshold CSP instance `CSP_ε(θ)` (`main.tex:341-342`):
`𝒴_α = {x_α | θ_α(x_α) ≤ min_{y_α} θ_α(y_α) + ε}`. -/
@[expose] public noncomputable def cspEps [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    (F : Finset (Finset V)) (θ : CostVec X) (ε : ℝ) : CSPInstance X where
  factors := F
  rel α := {xα : LocalLabeling X α | θ α xα ≤ factorMin θ α + ε}

theorem cspEps_factors [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    (F : Finset (Finset V)) (θ : CostVec X) (ε : ℝ) :
    (cspEps F θ ε).factors = F := rfl

/-- A CSP instance is a `k`-CSP if every factor has cardinality at most `k` (`main.tex:352`). -/
@[expose] public def IsKCSP (k : ℕ) (I : CSPInstance X) : Prop :=
  ∀ α ∈ I.factors, α.card ≤ k

/-- 2-CSP restriction `CSP_ε^{≤ 2}(θ)` obtained by keeping only factors of size at most 2
(`main.tex:353-354`). -/
@[expose] public noncomputable def cspEpsLeTwo [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    (F : Finset (Finset V)) (θ : CostVec X) (ε : ℝ) : CSPInstance X :=
  cspEps (F.filter (fun α ↦ α.card ≤ 2)) θ ε

theorem cspEpsLeTwo_isTwoCSP [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    (F : Finset (Finset V)) (θ : CostVec X) (ε : ℝ) :
    IsKCSP 2 (cspEpsLeTwo F θ ε) := by
  intro α hα
  exact (Finset.mem_filter.mp hα).2

theorem isNonemptyCSP_cspEps [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    (F : Finset (Finset V)) (θ : CostVec X) {ε : ℝ} (hε : 0 ≤ ε) :
    IsNonemptyCSP (cspEps F θ ε) := by
  intro α _
  obtain ⟨x, hx⟩ := exists_eq_factorMin θ α
  exact ⟨x, by change θ α x ≤ factorMin θ α + ε; linarith⟩

/-- Unary active set `𝒴_v` of a CSP instance at node `v`. -/
@[expose] public def unaryDomain (I : CSPInstance X) (v : V) : Set (X v) :=
  {a : X v | mkSingleton v a ∈ I.rel {v}}

theorem mem_unaryDomain_iff (I : CSPInstance X) (v : V) (a : X v) :
    a ∈ unaryDomain I v ↔ mkSingleton v a ∈ I.rel {v} := by rfl

/-- Pairwise active set `𝒴_{uv}` of a CSP instance on edge `{u, v}` (`u ≠ v`). -/
@[expose] public def pairDomain [DecidableEq V] (I : CSPInstance X) {u v : V} (huv : u ≠ v) :
    Set (X u × X v) :=
  {p : X u × X v | mkPair huv p.1 p.2 ∈ I.rel {u, v}}

theorem mem_pairDomain_iff [DecidableEq V] (I : CSPInstance X) {u v : V} (huv : u ≠ v)
    (a : X u) (b : X v) :
    (a, b) ∈ pairDomain I huv ↔ mkPair huv a b ∈ I.rel {u, v} := by rfl

theorem mem_unaryDomain_cspEps [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    {F : Finset (Finset V)} {θ : CostVec X} {ε : ℝ} {v : V} {a : X v} :
    a ∈ unaryDomain (cspEps F θ ε) v ↔ unaryCost θ v a ≤ factorMin θ {v} + ε := Iff.rfl

theorem mem_pairDomain_cspEps [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    {F : Finset (Finset V)} {θ : CostVec X} {ε : ℝ} {u v : V} {huv : u ≠ v}
    {a : X u} {b : X v} :
    (a, b) ∈ pairDomain (cspEps F θ ε) huv ↔ pairCost θ huv a b ≤ factorMin θ {u, v} + ε := Iff.rfl

theorem pairDomain_comm [DecidableEq V] (I : CSPInstance X) {u v : V} (huv : u ≠ v)
    (a : X u) (b : X v)
    (hI : ∀ {α β : Finset V}, α = β → ∀ {x : LocalLabeling X α} {y : LocalLabeling X β},
      (∀ w hα hβ, x ⟨w, hα⟩ = y ⟨w, hβ⟩) → (x ∈ I.rel α ↔ y ∈ I.rel β)) :
    (a, b) ∈ pairDomain I huv ↔ (b, a) ∈ pairDomain I huv.symm := by
  rw [mem_pairDomain_iff I, mem_pairDomain_iff I]
  apply hI (Finset.pair_comm u v)
  intro w h1 h2
  rcases Finset.mem_insert.mp h1 with rfl | h1'
  · simp [mkPair, huv]
  · rcases Finset.mem_singleton.mp h1' with rfl
    simp [mkPair, huv.symm]

/-- 2-CSP arc consistency on graph `G`: `J`-arc-consistency with respect to `graphDAG G`
(`main.tex:357-358`). -/
@[expose] public def IsArcConsistent [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : CSPInstance X) : Prop :=
  IsJArcConsistent (graphDAG G) I

theorem isArcConsistent_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : CSPInstance X) :
    IsArcConsistent G I ↔ IsJArcConsistent (graphDAG G) I := by rfl

/-- Fixing node `r` to label `s` replaces `𝒴_r` with `{s}` while leaving all other factors
unchanged (`main.tex:379`). -/
@[expose] public def fixLabel [DecidableEq V] (I : CSPInstance X) (r : V) (s : X r) :
    CSPInstance X where
  factors := I.factors
  rel α := if h : α = {r} then {x | x = h.symm ▸ mkSingleton r s} else I.rel α

@[simp]
theorem fixLabel_factors [DecidableEq V] (I : CSPInstance X) (r : V) (s : X r) :
    (fixLabel I r s).factors = I.factors := rfl

theorem mem_fixLabel_rel_self [DecidableEq V] (I : CSPInstance X) (r : V) (s : X r)
    (x : LocalLabeling X {r}) :
    x ∈ (fixLabel I r s).rel {r} ↔ x = mkSingleton r s := by
  change x ∈ (if h : ({r} : Finset V) = {r} then _ else I.rel {r}) ↔ x = mkSingleton r s
  simp

theorem fixLabel_rel_ne [DecidableEq V] (I : CSPInstance X) (r : V) (s : X r)
    {α : Finset V} (hα : α ≠ {r}) :
    (fixLabel I r s).rel α = I.rel α := by
  change (if h : α = {r} then _ else I.rel α) = I.rel α
  simp [hα]

theorem unaryDomain_fixLabel_self [DecidableEq V] (I : CSPInstance X) (r : V) (s : X r) :
    unaryDomain (fixLabel I r s) r = {s} := by
  ext a
  rw [mem_unaryDomain_iff (fixLabel I r s), mem_fixLabel_rel_self I, Set.mem_singleton_iff]
  constructor
  · intro h
    have := congrArg evalSingleton h
    simpa using this
  · rintro rfl
    rfl

theorem unaryDomain_fixLabel_ne [DecidableEq V] (I : CSPInstance X) {r v : V} (h : v ≠ r)
    (s : X r) :
    unaryDomain (fixLabel I r s) v = unaryDomain I v := by
  ext a
  have hne : ({v} : Finset V) ≠ {r} := fun heq ↦ h (Finset.singleton_injective heq)
  rw [mem_unaryDomain_iff (fixLabel I r s), fixLabel_rel_ne I r s hne]
  rfl

theorem pairDomain_fixLabel [DecidableEq V] (I : CSPInstance X) (r : V) (s : X r)
    {u v : V} (huv : u ≠ v) :
    pairDomain (fixLabel I r s) huv = pairDomain I huv := by
  ext p
  have hne : ({u, v} : Finset V) ≠ {r} := by
    intro heq
    have hc := congrArg Finset.card heq
    rw [Finset.card_pair huv, Finset.card_singleton] at hc
    omega
  rw [mem_pairDomain_iff (fixLabel I r s), fixLabel_rel_ne I r s hne]
  rfl

/-- Singleton Arc Consistency (SAC, `main.tex:377-379`): for every `v ∈ V` and `a ∈ 𝒴_v`,
fixing `v` to `a` still leaves a `graphDAG G`-consistent instance (i.e., running AC yields a
non-empty arc-consistent sub-instance). -/
@[expose] public def IsSingletonArcConsistent [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : CSPInstance X) : Prop :=
  ∀ (v : V), ∀ a ∈ unaryDomain I v, IsJConsistent (graphDAG G) (fixLabel I v a)

end CSPDefinitions

end Papers.arxiv_2605_13392

end

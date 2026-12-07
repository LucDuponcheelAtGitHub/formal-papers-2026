module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Recoverable robust representatives selection problem under interval continuous
   budgeted uncertainty", arXiv:2608.15836, https://arxiv.org/abs/2608.15836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Papers.arxiv_2608_15836.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank lemma and structural observations for the adversarial LP (Section 3, Part 1)

Formalizes the linear-algebraic foundation of Section 3 of `arXiv:2608.15836` over an arbitrary
linearly ordered field `K`:

* `span_eq_top_of_common_ker_eq_zero`: finite-dimensional dual spanning criterion.
* `fin_sum_eq_sub_one` and `fin_sum_eq_n_cases`: counting pigeonhole lemmas for group degrees.
* `vertex_beta_bounds`, `vertex_alpha_pos_iff`, `vertex_alpha_eq_y_of_beta_zero`: basic properties
  of vertices of the adversarial LP polyhedron (Eqs. (15)–(20)).
* `lemma_rank` (Lemma 1): Rank-Lemma characterization of any vertex solution
  `(y, α, β)` with `β > 0`, yielding a square nonsingular tight linear system `E` of size
  `n + |W'| = |Y| + |L| + 1`.
* `obs_at_most_one_all_fixed` (Observation 1): at most one group equality
  constraint has all of its strictly positive `y`-variables fixed to `β` by
  the bound constraints in `W'_y`.
-/

public section

namespace Papers.arxiv_2608_15836

section LinearAlgebraHelpers

/-- Finite-dimensional dual spanning criterion: a set of linear functionals with trivial common
kernel spans the dual space. -/
theorem span_eq_top_of_common_ker_eq_zero {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] [Module.Finite K V] {S : Set (Module.Dual K V)}
    (hker : ∀ v : V, (∀ f ∈ S, f v = 0) → v = 0) :
    Submodule.span K S = ⊤ := by
  have hco : (Submodule.span K S).dualCoannihilator = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply hker v
    intro f hf
    exact (Submodule.mem_dualCoannihilator v).mp hv f (Submodule.subset_span hf)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span K S), hco,
    Submodule.dualAnnihilator_bot]

/-- Counting pigeonhole for `∑ i, f i = n - 1` when at most one `i` has `f i = 0`. -/
theorem fin_sum_eq_sub_one {n : ℕ} (hn : 0 < n) (f : Fin n → ℕ)
    (hsum : ∑ i : Fin n, f i = n - 1)
    (hzero : ∀ i₁ i₂, f i₁ = 0 → f i₂ = 0 → i₁ = i₂) :
    ∃ i₀ : Fin n, f i₀ = 0 ∧ ∀ i ≠ i₀, f i = 1 := by
  classical
  have hex : ∃ i₀ : Fin n, f i₀ = 0 := by
    by_contra h
    push Not at h
    have hge : n ≤ ∑ i : Fin n, f i := by
      calc n = ∑ _i : Fin n, 1 := by simp
        _ ≤ ∑ i : Fin n, f i := Finset.sum_le_sum fun i _ ↦ Nat.pos_of_ne_zero (h i)
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, hi₀, ?_⟩
  have hpos : ∀ i ≠ i₀, 1 ≤ f i := fun i hne ↦
    Nat.pos_of_ne_zero (fun h0 ↦ hne (hzero i i₀ h0 hi₀))
  have hsum_erase : ∑ i ∈ Finset.univ.erase i₀, f i = n - 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, zero_add] at hsum
    exact hsum
  have hcard : (Finset.univ.erase i₀).card = n - 1 := by simp
  intro i hne
  by_contra hne1
  have hge2 : 2 ≤ f i := by have := hpos i hne; omega
  have hsum_gt : n - 1 < ∑ k ∈ Finset.univ.erase i₀, f k := by
    have hi_mem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
    rw [← Finset.add_sum_erase _ _ hi_mem]
    have hrest : ((Finset.univ.erase i₀).erase i).card ≤
        ∑ k ∈ (Finset.univ.erase i₀).erase i, f k := by
      calc ((Finset.univ.erase i₀).erase i).card
          = ∑ _k ∈ (Finset.univ.erase i₀).erase i, 1 := by simp
        _ ≤ ∑ k ∈ (Finset.univ.erase i₀).erase i, f k :=
            Finset.sum_le_sum fun k hk ↦ hpos k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hcard2 : ((Finset.univ.erase i₀).erase i).card + 1 = n - 1 := by
      rw [Finset.card_erase_of_mem hi_mem, hcard]
      have := Finset.card_pos.mpr ⟨i, hi_mem⟩
      omega
    omega
  omega

/-- Counting pigeonhole for `∑ i, f i = n` when at most one `i` has `f i = 0`. -/
theorem fin_sum_eq_n_cases {n : ℕ} (f : Fin n → ℕ)
    (hsum : ∑ i : Fin n, f i = n)
    (hzero : ∀ i₁ i₂, f i₁ = 0 → f i₂ = 0 → i₁ = i₂) :
    (∀ i, f i = 1) ∨
      ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ f i₁ = 2 ∧ f i₂ = 0 ∧ ∀ i, i ≠ i₁ → i ≠ i₂ → f i = 1 := by
  classical
  by_cases hall : ∀ i, f i = 1
  · exact Or.inl hall
  · right
    have hex0 : ∃ i₂ : Fin n, f i₂ = 0 := by
      by_contra h
      push Not at h
      apply hall
      intro i
      by_contra hne1
      have hge2 : 2 ≤ f i := by have := Nat.pos_of_ne_zero (h i); omega
      have hgt : n < ∑ k : Fin n, f k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hrest : (Finset.univ.erase i).card ≤ ∑ k ∈ Finset.univ.erase i, f k := by
          calc (Finset.univ.erase i).card = ∑ _k ∈ Finset.univ.erase i, 1 := by simp
            _ ≤ ∑ k ∈ Finset.univ.erase i, f k :=
                Finset.sum_le_sum fun k _ ↦ Nat.pos_of_ne_zero (h k)
        have hc : (Finset.univ.erase i).card = n - 1 := by simp
        have hn : 1 ≤ n := Fin.pos i
        omega
      omega
    obtain ⟨i₂, hi₂⟩ := hex0
    have hpos : ∀ i ≠ i₂, 1 ≤ f i := fun i hne ↦
      Nat.pos_of_ne_zero (fun h0 ↦ hne (hzero i i₂ h0 hi₂))
    have hsum_er : ∑ i ∈ Finset.univ.erase i₂, f i = n := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₂), hi₂, zero_add] at hsum
      exact hsum
    have hex2 : ∃ i₁ ∈ Finset.univ.erase i₂, 2 ≤ f i₁ := by
      by_contra h
      push Not at h
      have hle : ∑ i ∈ Finset.univ.erase i₂, f i ≤ n - 1 := by
        calc ∑ i ∈ Finset.univ.erase i₂, f i
            ≤ ∑ _i ∈ Finset.univ.erase i₂, 1 := Finset.sum_le_sum fun i hi ↦ by
              have := h i hi; omega
          _ = n - 1 := by simp
      have hn : 1 ≤ n := Fin.pos i₂
      omega
    obtain ⟨i₁, hi₁_mem, hi₁_ge2⟩ := hex2
    have hne12 : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₁_mem).1
    have hrest_sum : ∑ i ∈ (Finset.univ.erase i₂).erase i₁, f i + f i₁ = n := by
      rw [add_comm, Finset.add_sum_erase _ _ hi₁_mem, hsum_er]
    have hrest_ge : n - 2 ≤ ∑ i ∈ (Finset.univ.erase i₂).erase i₁, f i := by
      have hcard : ((Finset.univ.erase i₂).erase i₁).card = n - 2 := by
        rw [Finset.card_erase_of_mem hi₁_mem, Finset.card_erase_of_mem (Finset.mem_univ i₂),
          Finset.card_fin]
        omega
      calc n - 2 = ((Finset.univ.erase i₂).erase i₁).card := hcard.symm
        _ = ∑ _k ∈ (Finset.univ.erase i₂).erase i₁, 1 := by simp
        _ ≤ ∑ k ∈ (Finset.univ.erase i₂).erase i₁, f k :=
            Finset.sum_le_sum fun k hk ↦ hpos k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hn2 : 2 ≤ n := by
      have hcard : ({i₁, i₂} : Finset (Fin n)).card ≤ n := by
        simpa using Finset.card_le_univ ({i₁, i₂} : Finset (Fin n))
      rw [Finset.card_pair hne12] at hcard; exact hcard
    have hi₁_eq2 : f i₁ = 2 := by omega
    refine ⟨i₁, i₂, hne12, hi₁_eq2, hi₂, fun i h1 h2 ↦ ?_⟩
    by_contra hne1
    have hi_in : i ∈ (Finset.univ.erase i₂).erase i₁ :=
      Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ i⟩⟩
    have hi_ge2 : 2 ≤ f i := by have := hpos i h2; omega
    have hrest_gt : n - 2 < ∑ k ∈ (Finset.univ.erase i₂).erase i₁, f k := by
      rw [← Finset.add_sum_erase _ _ hi_in]
      have hcard3 : (((Finset.univ.erase i₂).erase i₁).erase i).card = n - 3 := by
        rw [Finset.card_erase_of_mem hi_in, Finset.card_erase_of_mem hi₁_mem,
          Finset.card_erase_of_mem (Finset.mem_univ i₂), Finset.card_fin]
        omega
      have h3 : n - 3 ≤ ∑ k ∈ ((Finset.univ.erase i₂).erase i₁).erase i, f k := by
        calc n - 3 = (((Finset.univ.erase i₂).erase i₁).erase i).card := hcard3.symm
          _ = ∑ _k ∈ ((Finset.univ.erase i₂).erase i₁).erase i, 1 := by simp
          _ ≤ ∑ k ∈ ((Finset.univ.erase i₂).erase i₁).erase i, f k :=
              Finset.sum_le_sum fun k hk ↦
                hpos k (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
      have hn3 : 3 ≤ n := by
        have hsub : ({i, i₁, i₂} : Finset (Fin n)).card ≤ n := by
          simpa using Finset.card_le_univ ({i, i₁, i₂} : Finset (Fin n))
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair hne12] at hsub
        exact hsub
      omega
    omega

end LinearAlgebraHelpers

section RankDefinitions

variable {K : Type*} [Field K] [LinearOrder K]

/-- Index of an inequality constraint among the cardinality constraint and the
bound constraints of the adversarial LP. -/
inductive AdvIneqCon (inst : RRRSInstance K) : Type
  /-- Cardinality constraint `∑_{ij} x_{ij} y_{ij} ≥ r`. -/
  | card
  /-- Bound constraint `y_{ij} ≤ α_{ij} + β`. -/
  | bound (p : ItemIdx inst)

/-- `AdvIneqCon inst` has decidable equality. -/
instance instDecidableEqAdvIneqCon (inst : RRRSInstance K) : DecidableEq (AdvIneqCon inst) := by
  let g : AdvIneqCon inst → ℕ × ℕ × ℕ
    | AdvIneqCon.card => (0, 0, 0)
    | AdvIneqCon.bound p => (1, p.1.1, p.2.1)
  refine Function.Injective.decidableEq (f := g) ?_
  intro a b h
  cases a <;> cases b <;> simp only [g, Prod.mk.injEq] at h <;> try omega
  · rfl
  · rename_i p₁ p₂
    rcases p₁ with ⟨i₁, j₁⟩
    rcases p₂ with ⟨i₂, j₂⟩
    have hi : i₁ = i₂ := Fin.ext h.2.1
    subst hi
    congr 1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h.2.2))

/-- `AdvIneqCon inst` is a `Fintype` via `Unit ⊕ ItemIdx inst`. -/
instance instFintypeAdvIneqCon (inst : RRRSInstance K) : Fintype (AdvIneqCon inst) :=
  Fintype.ofEquiv (Unit ⊕ ItemIdx inst)
    { toFun := fun u ↦
        match u with
        | Sum.inl () => AdvIneqCon.card
        | Sum.inr p => AdvIneqCon.bound p
      invFun := fun c ↦
        match c with
        | AdvIneqCon.card => Sum.inl ()
        | AdvIneqCon.bound p => Sum.inr p
      left_inv := fun u ↦ by rcases u with ⟨⟩ | p <;> rfl
      right_inv := fun c ↦ by cases c <;> rfl }

/-- Embed `AdvIneqCon inst` into `AdvCon inst`. -/
def AdvIneqCon.toAdvCon {inst : RRRSInstance K} : AdvIneqCon inst → AdvCon inst
  | AdvIneqCon.card => AdvCon.card
  | AdvIneqCon.bound p => AdvCon.bound p

@[simp]
theorem AdvIneqCon.toAdvCon_card {inst : RRRSInstance K} :
    (AdvIneqCon.card : AdvIneqCon inst).toAdvCon = AdvCon.card := by rfl

@[simp]
theorem AdvIneqCon.toAdvCon_bound {inst : RRRSInstance K} (p : ItemIdx inst) :
    (AdvIneqCon.bound p : AdvIneqCon inst).toAdvCon = AdvCon.bound p := by rfl

/-- The set `Y = {(i, j) | y_{ij} > 0}` of strictly positive `y`-variables. -/
noncomputable def posYSet (inst : RRRSInstance K) (z : AdvVar inst → K) :
    Finset (ItemIdx inst) := by
  classical exact Finset.univ.filter (fun p ↦ 0 < advY z p)

/-- The set `L = {(i, j) | α_{ij} > 0}` of strictly positive `α`-variables. -/
noncomputable def posAlphaSet (inst : RRRSInstance K) (z : AdvVar inst → K) :
    Finset (ItemIdx inst) := by
  classical exact Finset.univ.filter (fun p ↦ 0 < advAlpha z p)

/-- Membership in `posYSet`. -/
theorem mem_posYSet_iff {inst : RRRSInstance K} {z : AdvVar inst → K} {p : ItemIdx inst} :
    p ∈ posYSet inst z ↔ 0 < advY z p := by
  classical simp [posYSet]

/-- Membership in `posAlphaSet`. -/
theorem mem_posAlphaSet_iff {inst : RRRSInstance K} {z : AdvVar inst → K} {p : ItemIdx inst} :
    p ∈ posAlphaSet inst z ↔ 0 < advAlpha z p := by
  classical simp [posAlphaSet]

/-- Set `W` of all tight constraints among and at `z`. -/
noncomputable def tightIneqSet (inst : RRRSInstance K) (x : ItemIdx inst → K)
    (z : AdvVar inst → K) : Finset (AdvIneqCon inst) := by
  classical exact Finset.univ.filter (fun c ↦ advDual inst x c.toAdvCon z = advRhs inst c.toAdvCon)

/-- Membership in `tightIneqSet`. -/
theorem mem_tightIneqSet_iff {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : AdvVar inst → K} {c : AdvIneqCon inst} :
    c ∈ tightIneqSet inst x z ↔ advDual inst x c.toAdvCon z = advRhs inst c.toAdvCon := by
  classical simp [tightIneqSet]

/-- Strictly positive variable indices `Y ⊕ L ⊕ {β}` for Lemma 1. -/
abbrev PosVar (inst : RRRSInstance K) (z : AdvVar inst → K) : Type :=
  {p : ItemIdx inst // p ∈ posYSet inst z} ⊕
  {p : ItemIdx inst // p ∈ posAlphaSet inst z} ⊕ Unit

/-- Embed a vector on the strictly positive variables into `AdvVar inst → K` by zero-padding. -/
noncomputable def posVarEmbed (inst : RRRSInstance K) (z : AdvVar inst → K) :
    (PosVar inst z → K) →ₗ[K] (AdvVar inst → K) := by
  classical
  exact
    { toFun := fun v var ↦
        match var with
        | Sum.inl p => if h : p ∈ posYSet inst z then v (Sum.inl ⟨p, h⟩) else 0
        | Sum.inr (Sum.inl p) =>
            if h : p ∈ posAlphaSet inst z then v (Sum.inr (Sum.inl ⟨p, h⟩)) else 0
        | Sum.inr (Sum.inr ()) => v (Sum.inr (Sum.inr ()))
      map_add' := fun v w ↦ by
        funext var
        rcases var with p | (p | ⟨⟩)
        · by_cases h : p ∈ posYSet inst z <;> simp [h]
        · by_cases h : p ∈ posAlphaSet inst z <;> simp [h]
        · rfl
      map_smul' := fun c v ↦ by
        funext var
        rcases var with p | (p | ⟨⟩)
        · by_cases h : p ∈ posYSet inst z <;> simp [h]
        · by_cases h : p ∈ posAlphaSet inst z <;> simp [h]
        · rfl }

/-- Restrict a vector `z : AdvVar inst → K` to its strictly positive variable coordinates. -/
def posVarRestrict (inst : RRRSInstance K) (z : AdvVar inst → K) :
    PosVar inst z → K
  | Sum.inl p => advY z p.1
  | Sum.inr (Sum.inl p) => advAlpha z p.1
  | Sum.inr (Sum.inr ()) => advBeta z

/-- Linear functional of an equation `Fin inst.n ⊕ AdvIneqCon inst` restricted to `PosVar inst z`.
-/
noncomputable def restrictedDual (inst : RRRSInstance K) (x : ItemIdx inst → K)
    (z : AdvVar inst → K) :
    Fin inst.n ⊕ AdvIneqCon inst → Module.Dual K (PosVar inst z → K)
  | Sum.inl i => (advDual inst x (AdvCon.eqPos i)).comp (posVarEmbed inst z)
  | Sum.inr c => (advDual inst x c.toAdvCon).comp (posVarEmbed inst z)

/-- Right-hand side of an equation in `Fin inst.n ⊕ AdvIneqCon inst`. -/
def restrictedRhs (inst : RRRSInstance K) : Fin inst.n ⊕ AdvIneqCon inst → K
  | Sum.inl i => advRhs inst (AdvCon.eqPos i)
  | Sum.inr c => advRhs inst c.toAdvCon

/-- Subset `W'_y` of items `(i, j)` whose bound constraint `y_{ij} = β` (with `α_{ij} = 0`)
appears in `W'`. -/
noncomputable def fixedYSet (inst : RRRSInstance K) (z : AdvVar inst → K)
    (W' : Finset (AdvIneqCon inst)) : Finset (ItemIdx inst) := by
  classical exact Finset.univ.filter (fun p ↦ AdvIneqCon.bound p ∈ W' ∧ p ∉ posAlphaSet inst z)

/-- Membership in `fixedYSet`. -/
theorem mem_fixedYSet_iff {inst : RRRSInstance K} {z : AdvVar inst → K}
    {W' : Finset (AdvIneqCon inst)} {p : ItemIdx inst} :
    p ∈ fixedYSet inst z W' ↔ AdvIneqCon.bound p ∈ W' ∧ p ∉ posAlphaSet inst z := by
  classical simp [fixedYSet]

/-- `posVarEmbed` is injective. -/
theorem posVarEmbed_injective (inst : RRRSInstance K) (z : AdvVar inst → K) :
    Function.Injective (posVarEmbed inst z) := by
  classical
  intro v w hvw
  funext u
  rcases u with ⟨p, hp⟩ | (⟨p, hp⟩ | ⟨⟩)
  · have h := congr_fun hvw (Sum.inl p)
    simpa [posVarEmbed, hp] using h
  · have h := congr_fun hvw (Sum.inr (Sum.inl p))
    simpa [posVarEmbed, hp] using h
  · have h := congr_fun hvw (Sum.inr (Sum.inr ()))
    simpa [posVarEmbed] using h

/-- Evaluation of `restrictedDual` on `Sum.inl i` (equality constraint `i`). -/
theorem restrictedDual_eq {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : AdvVar inst → K} (i : Fin inst.n) (v : PosVar inst z → K) :
    restrictedDual inst x z (Sum.inl i) v =
      ∑ j : Fin (inst.m i),
        if h : ⟨i, j⟩ ∈ posYSet inst z then v (Sum.inl ⟨⟨i, j⟩, h⟩) else 0 := by
  classical
  simp only [restrictedDual, LinearMap.comp_apply, advDual_eqPos, advY_eq_apply, posVarEmbed,
    LinearMap.coe_mk, AddHom.coe_mk]

/-- Evaluation of `restrictedDual` on `Sum.inr (AdvIneqCon.bound p)`. -/
theorem restrictedDual_bound {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : AdvVar inst → K} (p : ItemIdx inst) (v : PosVar inst z → K) :
    restrictedDual inst x z (Sum.inr (AdvIneqCon.bound p)) v =
      (if h : p ∈ posAlphaSet inst z then v (Sum.inr (Sum.inl ⟨p, h⟩)) else 0) +
      v (Sum.inr (Sum.inr ())) -
      (if h : p ∈ posYSet inst z then v (Sum.inl ⟨p, h⟩) else 0) := by
  classical
  simp only [restrictedDual, AdvIneqCon.toAdvCon_bound, LinearMap.comp_apply, advDual_bound,
    advY_eq_apply, advAlpha_eq_apply, advBeta_eq_apply, posVarEmbed,
    LinearMap.coe_mk, AddHom.coe_mk]

/-- Evaluation of `restrictedDual` on `Sum.inr AdvIneqCon.card`. -/
theorem restrictedDual_card {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : AdvVar inst → K} (v : PosVar inst z → K) :
    restrictedDual inst x z (Sum.inr AdvIneqCon.card) v =
      ∑ p : ItemIdx inst,
        x p * (if h : p ∈ posYSet inst z then v (Sum.inl ⟨p, h⟩) else 0) := by
  classical
  simp only [restrictedDual, AdvIneqCon.toAdvCon_card, LinearMap.comp_apply, advDual_card,
    advY_eq_apply, posVarEmbed, LinearMap.coe_mk, AddHom.coe_mk]

end RankDefinitions

section VertexBasics

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every vertex solution of LP (Eqs. (15)–(20)) satisfies `0 ≤ β ≤ 1`. -/
theorem vertex_beta_bounds {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : AdvVar inst → K} (hz : z ∈ Set.extremePoints K (advPolyhedron inst x)) :
    0 ≤ advBeta z ∧ advBeta z ≤ 1 := by
  have hmem := mem_advPolyhedron_iff.mp hz.1
  obtain ⟨heq, _, _, hy0, hα0, hβ0⟩ := hmem
  refine ⟨hβ0, ?_⟩
  by_contra hgt
  push Not at hgt
  have hz' : z ∈ Set.extremePoints K (TauCeti.polyhedron (advDual inst x) (advRhs inst)) := by
    rwa [← advPolyhedron_eq]
  have hker := (TauCeti.mem_extremePoints_polyhedron_iff.mp hz').2
  let w : AdvVar inst → K := advPack 0 0 1
  have hw0 : w = 0 := by
    apply hker w
    intro j hj
    rw [TauCeti.mem_activeSet] at hj
    cases j with
    | eqPos i => simp [w]
    | eqNeg i => simp [w]
    | card => simp [w]
    | bound p =>
      exfalso
      have hyp1 : advY z p ≤ 1 := by
        have hle := Finset.single_le_sum (fun k _ ↦ hy0 ⟨p.1, k⟩) (Finset.mem_univ p.2)
        linarith [heq p.1]
      simp only [advDual_bound, advRhs_bound] at hj
      linarith [hα0 p]
    | yNonneg p => simp [w]
    | alphaNonneg p => simp [w]
    | betaNonneg =>
      exfalso
      simp only [advDual_betaNonneg, advRhs_betaNonneg] at hj
      linarith
  have h1 : advBeta w = 0 := by rw [hw0, advBeta_eq_apply]; rfl
  simp [w] at h1

/-- At any vertex solution of LP (Eqs. (15)–(20)), `α_{ij} > 0` implies the
bound constraint `y_{ij} = α_{ij} + β` is tight, hence `α_{ij} > 0 ↔ y_{ij} > β`. -/
theorem vertex_alpha_pos_iff {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : AdvVar inst → K} (hz : z ∈ Set.extremePoints K (advPolyhedron inst x))
    (p : ItemIdx inst) :
    (0 < advAlpha z p → advY z p = advAlpha z p + advBeta z) ∧
      (0 < advAlpha z p ↔ advBeta z < advY z p) := by
  classical
  have hmem := mem_advPolyhedron_iff.mp hz.1
  obtain ⟨_, _, hbound, _, hα0, _⟩ := hmem
  have htight : 0 < advAlpha z p → advY z p = advAlpha z p + advBeta z := by
    intro hαp
    by_contra hne
    have hlt : advY z p < advAlpha z p + advBeta z := lt_of_le_of_ne (hbound p) hne
    have hz' : z ∈ Set.extremePoints K (TauCeti.polyhedron (advDual inst x) (advRhs inst)) := by
      rwa [← advPolyhedron_eq]
    have hker := (TauCeti.mem_extremePoints_polyhedron_iff.mp hz').2
    let w : AdvVar inst → K := advPack 0 (Pi.single p 1) 0
    have hw0 : w = 0 := by
      apply hker w
      intro j hj
      rw [TauCeti.mem_activeSet] at hj
      cases j with
      | eqPos i => simp [w]
      | eqNeg i => simp [w]
      | card => simp [w]
      | bound q =>
        by_cases hqp : q = p
        · subst hqp
          exfalso
          simp only [advDual_bound, advRhs_bound] at hj
          linarith
        · simp [w, Pi.single_eq_of_ne hqp]
      | yNonneg q => simp [w]
      | alphaNonneg q =>
        by_cases hqp : q = p
        · subst hqp
          exfalso
          simp only [advDual_alphaNonneg, advRhs_alphaNonneg] at hj
          linarith
        · simp [w, Pi.single_eq_of_ne hqp]
      | betaNonneg => simp [w]
    have h1 : advAlpha w p = 0 := by rw [hw0, advAlpha_eq_apply]; rfl
    simp [w] at h1
  refine ⟨htight, ?_⟩
  constructor
  · intro hpos; linarith [htight hpos]
  · intro hgt; linarith [hbound p]

/-- At a vertex with `β = 0`, `α_{ij} = y_{ij}` for every item `(i, j)`. -/
theorem vertex_alpha_eq_y_of_beta_zero {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : AdvVar inst → K} (hz : z ∈ Set.extremePoints K (advPolyhedron inst x))
    (hβ : advBeta z = 0) (p : ItemIdx inst) :
    advAlpha z p = advY z p := by
  have hmem := mem_advPolyhedron_iff.mp hz.1
  obtain ⟨_, _, hbound, hy0, hα0, _⟩ := hmem
  by_cases hpos : 0 < advAlpha z p
  · linarith [(vertex_alpha_pos_iff hz p).1 hpos]
  · have h0 : advAlpha z p = 0 := le_antisymm (not_lt.mp hpos) (hα0 p)
    have hy_le : advY z p ≤ 0 := by linarith [hbound p]
    linarith [hy0 p]

/-- Embedding `posVarRestrict inst z` back into `AdvVar inst → K` recovers `z` whenever `z ≥ 0`. -/
theorem posVarEmbed_posVarRestrict {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : AdvVar inst → K} (hz : z ∈ advPolyhedron inst x) :
    posVarEmbed inst z (posVarRestrict inst z) = z := by
  classical
  have hmem := mem_advPolyhedron_iff.mp hz
  obtain ⟨_, _, _, hy0, hα0, _⟩ := hmem
  funext var
  rcases var with p | (p | ⟨⟩)
  · rw [← advY_eq_apply z p]
    by_cases h : p ∈ posYSet inst z
    · simp [posVarEmbed, posVarRestrict, h]
    · simp only [posVarEmbed, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte]
      rw [mem_posYSet_iff, not_lt] at h
      exact (le_antisymm h (hy0 p)).symm
  · rw [← advAlpha_eq_apply z p]
    by_cases h : p ∈ posAlphaSet inst z
    · simp [posVarEmbed, posVarRestrict, h]
    · simp only [posVarEmbed, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte]
      rw [mem_posAlphaSet_iff, not_lt] at h
      exact (le_antisymm h (hα0 p)).symm
  · rw [← advBeta_eq_apply z]
    simp [posVarEmbed, posVarRestrict]

/-- **Lemma 1** of `arXiv:2608.15836`: for any vertex solution `(y, α, β)` of
LP (Eqs. (15)–(20)) with `β > 0`, there exists a subset `W' ⊆ W` of tight
cardinality/bound constraints such that:
(i) `|Y| + |L| + 1 = n + |W'|`;
(ii) the `n + |W'|` equations of `E` restricted to the positive variables are linearly independent;
(iii) the positive components of `(y, α, β)` are the unique solution to `E`. -/
theorem lemma_rank {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : AdvVar inst → K} (hz : z ∈ Set.extremePoints K (advPolyhedron inst x))
    (hβ : 0 < advBeta z) :
    ∃ W' : Finset (AdvIneqCon inst),
      W' ⊆ tightIneqSet inst x z ∧
      (posYSet inst z).card + (posAlphaSet inst z).card + 1 = inst.n + W'.card ∧
      LinearIndependent K
        (fun e : Fin inst.n ⊕ {c // c ∈ W'} ↦
          restrictedDual inst x z (Sum.map id Subtype.val e)) ∧
      (∀ v : PosVar inst z → K,
        (∀ e : Fin inst.n ⊕ {c // c ∈ W'},
          restrictedDual inst x z (Sum.map id Subtype.val e) v =
            restrictedRhs inst (Sum.map id Subtype.val e)) ↔
        v = posVarRestrict inst z) := by
  classical
  have hmem := mem_advPolyhedron_iff.mp hz.1
  obtain ⟨heq, _, _, hy0, _, _⟩ := hmem
  have hz' : z ∈ Set.extremePoints K (TauCeti.polyhedron (advDual inst x) (advRhs inst)) := by
    rwa [← advPolyhedron_eq]
  -- Step 1: The `n` equality functionals `Sum.inl i` are linearly independent on `PosVar inst z`.
  have hpos_in_group : ∀ i : Fin inst.n, ∃ j : Fin (inst.m i), ⟨i, j⟩ ∈ posYSet inst z := by
    intro i
    by_contra h
    push Not at h
    have hzero : ∀ j : Fin (inst.m i), advY z ⟨i, j⟩ = 0 := fun j ↦ by
      have hle : advY z ⟨i, j⟩ ≤ 0 := not_lt.mp (by simpa [mem_posYSet_iff] using h j)
      exact le_antisymm hle (hy0 ⟨i, j⟩)
    have hsum := heq i
    simp [hzero] at hsum
  have hli_eq : LinearIndepOn K (restrictedDual inst x z)
      (Set.range (Sum.inl : Fin inst.n → Fin inst.n ⊕ AdvIneqCon inst)) := by
    rw [linearIndepOn_iff']
    intro t c ht hsum e he
    obtain ⟨i, rfl⟩ := ht he
    obtain ⟨j₀, hj₀⟩ := hpos_in_group i
    let u : PosVar inst z → K := Pi.single (Sum.inl ⟨⟨i, j₀⟩, hj₀⟩) 1
    have heval : (∑ a ∈ t, c a • restrictedDual inst x z a) u = 0 := by rw [hsum]; rfl
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul] at heval
    rw [Finset.sum_eq_single (Sum.inl i)] at heval
    · have h1 : restrictedDual inst x z (Sum.inl i) u = 1 := by
        rw [restrictedDual_eq, Finset.sum_eq_single j₀]
        · simp [u, hj₀]
        · intro j _ hne
          by_cases h : ⟨i, j⟩ ∈ posYSet inst z
          · simp only [h, ↓reduceDIte, u]
            refine Pi.single_eq_of_ne (fun hEq ↦ hne ?_) 1
            exact eq_of_heq (Sigma.mk.inj (Subtype.mk.inj (Sum.inl.inj hEq))).2
          · simp [h]
        · intro h; exact absurd (Finset.mem_univ _) h
      simpa [h1] using heval
    · intro a ha hne
      obtain ⟨i', rfl⟩ := ht ha
      have hi_ne : i' ≠ i := fun h ↦ hne (congrArg Sum.inl h)
      have h0 : restrictedDual inst x z (Sum.inl i') u = 0 := by
        rw [restrictedDual_eq]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases h : ⟨i', j⟩ ∈ posYSet inst z
        · simp only [h, ↓reduceDIte, u]
          refine Pi.single_eq_of_ne (fun hEq ↦ hi_ne ?_) 1
          exact congrArg Sigma.fst (Subtype.mk.inj (Sum.inl.inj hEq))
        · simp [h]
      simp [h0]
    · intro hnot; exact absurd he hnot
  -- Step 2: The full tight set `T = range inl ∪ inr '' W` spans the dual space.
  let T : Set (Fin inst.n ⊕ AdvIneqCon inst) :=
    Set.range Sum.inl ∪ Sum.inr '' (tightIneqSet inst x z : Set (AdvIneqCon inst))
  have hT_ker : ∀ v : PosVar inst z → K,
      (∀ f ∈ restrictedDual inst x z '' T, f v = 0) → v = 0 := by
    intro v hv
    apply posVarEmbed_injective inst z
    rw [map_zero]
    apply (TauCeti.mem_extremePoints_polyhedron_iff.mp hz').2
    intro j hj
    rw [TauCeti.mem_activeSet] at hj
    cases j with
    | eqPos i =>
      exact hv _ ⟨Sum.inl i, Or.inl ⟨i, rfl⟩, rfl⟩
    | eqNeg i =>
      have hpos : advDual inst x (AdvCon.eqPos i) (posVarEmbed inst z v) = 0 :=
        hv _ ⟨Sum.inl i, Or.inl ⟨i, rfl⟩, rfl⟩
      simp only [advDual_eqPos, advDual_eqNeg] at hpos ⊢
      linarith
    | card =>
      have hcW : AdvIneqCon.card ∈ tightIneqSet inst x z := by
        rw [mem_tightIneqSet_iff]; exact hj
      exact hv _ ⟨Sum.inr AdvIneqCon.card, Or.inr ⟨AdvIneqCon.card, hcW, rfl⟩, rfl⟩
    | bound p =>
      have hcW : AdvIneqCon.bound p ∈ tightIneqSet inst x z := by
        rw [mem_tightIneqSet_iff]; exact hj
      exact hv _ ⟨Sum.inr (AdvIneqCon.bound p), Or.inr ⟨AdvIneqCon.bound p, hcW, rfl⟩, rfl⟩
    | yNonneg p =>
      simp only [advDual_yNonneg, advRhs_yNonneg] at hj ⊢
      have hnot : p ∉ posYSet inst z := by rw [mem_posYSet_iff]; linarith
      simp [advY_eq_apply, posVarEmbed, hnot]
    | alphaNonneg p =>
      simp only [advDual_alphaNonneg, advRhs_alphaNonneg] at hj ⊢
      have hnot : p ∉ posAlphaSet inst z := by rw [mem_posAlphaSet_iff]; linarith
      simp [advAlpha_eq_apply, posVarEmbed, hnot]
    | betaNonneg =>
      exfalso
      simp only [advDual_betaNonneg, advRhs_betaNonneg] at hj
      linarith
  have hT_span : Submodule.span K (restrictedDual inst x z '' T) = ⊤ :=
    span_eq_top_of_common_ker_eq_zero hT_ker
  -- Step 3: Extend `range Sum.inl` inside `T` to a basis `B` of the dual space.
  have hsubT : Set.range (Sum.inl : Fin inst.n → Fin inst.n ⊕ AdvIneqCon inst) ⊆ T :=
    Set.subset_union_left
  obtain ⟨B, hBT, hsubB, hBspan, hBli⟩ := exists_linearIndepOn_extension hli_eq hsubT
  let W' : Finset (AdvIneqCon inst) := (tightIneqSet inst x z).filter (fun c ↦ Sum.inr c ∈ B)
  have hW'_sub : W' ⊆ tightIneqSet inst x z := Finset.filter_subset _ _
  let ι : Fin inst.n ⊕ {c // c ∈ W'} ↪ Fin inst.n ⊕ AdvIneqCon inst :=
    { toFun := Sum.map id Subtype.val
      inj' := fun a b h ↦ by
        rcases a with i | ⟨c, hc⟩ <;> rcases b with i' | ⟨c', hc'⟩ <;> simp_all }
  have hB_eq : Set.range ι = B := by
    ext e
    constructor
    · rintro ⟨a, rfl⟩
      rcases a with i | ⟨c, hc⟩
      · exact hsubB ⟨i, rfl⟩
      · exact (Finset.mem_filter.mp hc).2
    · intro heB
      rcases hBT heB with ⟨i, rfl⟩ | ⟨c, hcW, rfl⟩
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr ⟨c, Finset.mem_filter.mpr ⟨hcW, heB⟩⟩, rfl⟩
  have hli_ι : LinearIndependent K (fun e : Fin inst.n ⊕ {c // c ∈ W'} ↦
      restrictedDual inst x z (ι e)) := by
    have h1 : LinearIndependent K (fun b : B ↦ restrictedDual inst x z b.1) := hBli
    let eqv : (Fin inst.n ⊕ {c // c ∈ W'}) ≃ B :=
      Equiv.ofBijective (fun e ↦ ⟨ι e, hB_eq ▸ ⟨e, rfl⟩⟩)
        ⟨fun a b h ↦ ι.injective (Subtype.mk.inj h), fun ⟨e, he⟩ ↦ by
          obtain ⟨a, ha⟩ := hB_eq.symm ▸ he
          exact ⟨a, Subtype.ext ha⟩⟩
    exact h1.comp eqv eqv.injective
  have hspan_ι : Submodule.span K
      (Set.range (fun e : Fin inst.n ⊕ {c // c ∈ W'} ↦ restrictedDual inst x z (ι e))) = ⊤ := by
    have hrange : Set.range (fun e : Fin inst.n ⊕ {c // c ∈ W'} ↦ restrictedDual inst x z (ι e)) =
        restrictedDual inst x z '' B := by
      change Set.range (restrictedDual inst x z ∘ ι) = _
      rw [Set.range_comp, hB_eq]
    rw [hrange]
    have hle : Submodule.span K (restrictedDual inst x z '' T) ≤
        Submodule.span K (restrictedDual inst x z '' B) := Submodule.span_le.mpr hBspan
    rw [hT_span] at hle
    exact top_le_iff.mp hle
  -- Construct the dual basis to deduce cardinality (i) and uniqueness (iii).
  let bas : Module.Basis (Fin inst.n ⊕ {c // c ∈ W'}) K (Module.Dual K (PosVar inst z → K)) :=
    Module.Basis.mk hli_ι (le_of_eq hspan_ι.symm)
  have hcard_eq : (posYSet inst z).card + (posAlphaSet inst z).card + 1 = inst.n + W'.card := by
    have h1 := Module.finrank_eq_card_basis bas
    have h2 : Module.finrank K (Module.Dual K (PosVar inst z → K)) =
        Fintype.card (PosVar inst z) := by
      rw [Subspace.dual_finrank_eq, Module.finrank_pi]
    have h3 : Fintype.card (PosVar inst z) =
        (posYSet inst z).card + (posAlphaSet inst z).card + 1 := by
      simp [Fintype.card_sum, Fintype.card_coe, add_assoc]
    have h4 : Fintype.card (Fin inst.n ⊕ {c // c ∈ W'}) = inst.n + W'.card := by
      simp [Fintype.card_sum, Fintype.card_coe]
    omega
  have hsat : ∀ e : Fin inst.n ⊕ {c // c ∈ W'},
      restrictedDual inst x z (Sum.map id Subtype.val e) (posVarRestrict inst z) =
        restrictedRhs inst (Sum.map id Subtype.val e) := by
    intro e
    rcases e with i | ⟨c, hc⟩
    · simp only [Sum.map_inl, id_eq, restrictedDual, restrictedRhs, LinearMap.comp_apply,
        posVarEmbed_posVarRestrict hz.1, advDual_eqPos, advRhs_eqPos]
      exact heq i
    · have hcW : c ∈ tightIneqSet inst x z := hW'_sub hc
      rw [mem_tightIneqSet_iff] at hcW
      simp only [Sum.map_inr, restrictedDual, restrictedRhs, LinearMap.comp_apply,
        posVarEmbed_posVarRestrict hz.1]
      exact hcW
  refine ⟨W', hW'_sub, hcard_eq, hli_ι, fun v ↦ ?_⟩
  constructor
  · intro hv
    have hdiff : ∀ f : Module.Dual K (PosVar inst z → K),
        f (v - posVarRestrict inst z) = 0 := by
      intro f
      have hf : f ∈ Submodule.span K (Set.range (fun e ↦ restrictedDual inst x z (ι e))) := by
        rw [hspan_ι]; trivial
      induction hf using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨e, rfl⟩ := hg
        dsimp only
        have heq_e : restrictedDual inst x z (ι e) =
            restrictedDual inst x z (Sum.map id Subtype.val e) := rfl
        rw [heq_e, map_sub, hv e, hsat e, sub_self]
      | zero => simp
      | add g₁ g₂ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
      | smul a g _ ih => simp [ih]
    have hsub0 : v - posVarRestrict inst z = 0 := by
      funext u
      have := hdiff (LinearMap.proj u)
      simpa using this
    exact sub_eq_zero.mp hsub0
  · rintro rfl; exact hsat

/-- **Observation 1** of `arXiv:2608.15836`: in a linearly independent tight
system `E` as in Lemma 1, there is at most one group equality constraint `i ∈ [n]` in which every
strictly positive `y`-variable `y_{ij} ∈ Y` is fixed to `β` by a bound constraint in `W'_y`. -/
theorem obs_at_most_one_all_fixed {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : AdvVar inst → K} (hz : z ∈ advPolyhedron inst x)
    {W' : Finset (AdvIneqCon inst)}
    (hli : LinearIndependent K
      (fun e : Fin inst.n ⊕ {c // c ∈ W'} ↦
        restrictedDual inst x z (Sum.map id Subtype.val e)))
    {i₁ i₂ : Fin inst.n}
    (h₁ : ∀ j : Fin (inst.m i₁), ⟨i₁, j⟩ ∈ posYSet inst z → ⟨i₁, j⟩ ∈ fixedYSet inst z W')
    (h₂ : ∀ j : Fin (inst.m i₂), ⟨i₂, j⟩ ∈ posYSet inst z → ⟨i₂, j⟩ ∈ fixedYSet inst z W') :
    i₁ = i₂ := by
  classical
  have hmem := mem_advPolyhedron_iff.mp hz
  obtain ⟨heq, _, _, hy0, _, _⟩ := hmem
  by_contra hne
  let F : ∀ i : Fin inst.n, Finset (Fin (inst.m i)) := fun i ↦
    Finset.univ.filter (fun j ↦ ⟨i, j⟩ ∈ posYSet inst z)
  have hF_nonempty : ∀ i : Fin inst.n, (F i).Nonempty := by
    intro i
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : ∀ j : Fin (inst.m i), advY z ⟨i, j⟩ = 0 := fun j ↦ by
      have hj : j ∉ F i := by rw [h]; exact Finset.notMem_empty j
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, mem_posYSet_iff, not_lt] at hj
      exact le_antisymm hj (hy0 ⟨i, j⟩)
    have hsum := heq i
    simp [hzero] at hsum
  have hF_pos : ∀ i : Fin inst.n, ((F i).card : K) ≠ 0 := fun i ↦
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hF_nonempty i)).ne'
  have hcomb : ∀ (i : Fin inst.n)
      (hall : ∀ j : Fin (inst.m i), ⟨i, j⟩ ∈ posYSet inst z → ⟨i, j⟩ ∈ fixedYSet inst z W')
      (v : PosVar inst z → K),
      restrictedDual inst x z (Sum.inl i) v +
        ∑ j ∈ F i, restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i, j⟩)) v =
        ((F i).card : K) * v (Sum.inr (Sum.inr ())) := by
    intro i hall v
    rw [restrictedDual_eq]
    have hsum_F : ∑ j : Fin (inst.m i),
        (if h : ⟨i, j⟩ ∈ posYSet inst z then v (Sum.inl ⟨⟨i, j⟩, h⟩) else 0) =
        ∑ j ∈ F i,
        (if h : ⟨i, j⟩ ∈ posYSet inst z then v (Sum.inl ⟨⟨i, j⟩, h⟩) else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hnot : ⟨i, j⟩ ∉ posYSet inst z := by simpa [F] using hj
      simp [hnot]
    rw [hsum_F, ← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ F i,
        (if h : ⟨i, j⟩ ∈ posYSet inst z then v (Sum.inl ⟨⟨i, j⟩, h⟩) else 0) +
        restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i, j⟩)) v =
        v (Sum.inr (Sum.inr ())) := by
      intro j hj
      have hjY : ⟨i, j⟩ ∈ posYSet inst z := (Finset.mem_filter.mp hj).2
      have hjF := mem_fixedYSet_iff.mp (hall j hjY)
      rw [restrictedDual_bound]
      simp only [hjY, hjF.2, ↓reduceDIte, zero_add]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  let l₁ : K := ((F i₁).card : K)
  let l₂ : K := ((F i₂).card : K)
  let coeff : Fin inst.n ⊕ {c // c ∈ W'} → K := fun e ↦
    match e with
    | Sum.inl i => if i = i₁ then l₂ else if i = i₂ then -l₁ else 0
    | Sum.inr ⟨c, _⟩ =>
      match c with
      | AdvIneqCon.card => 0
      | AdvIneqCon.bound p =>
        if p.1 = i₁ ∧ p ∈ posYSet inst z then l₂
        else if p.1 = i₂ ∧ p ∈ posYSet inst z then -l₁
        else 0
  have hsum_zero : ∑ e : Fin inst.n ⊕ {c // c ∈ W'},
      coeff e • restrictedDual inst x z (Sum.map id Subtype.val e) = 0 := by
    apply LinearMap.ext
    intro v
    simp only [Fintype.sum_sum_type, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply, Sum.map_inl, id_eq, Sum.map_inr]
    have hS1 : ∑ i : Fin inst.n, coeff (Sum.inl i) * restrictedDual inst x z (Sum.inl i) v =
        l₂ * restrictedDual inst x z (Sum.inl i₁) v -
        l₁ * restrictedDual inst x z (Sum.inl i₂) v := by
      have hsub : ∀ i ∈ (Finset.univ : Finset (Fin inst.n)),
          i ∉ ({i₁, i₂} : Finset (Fin inst.n)) →
          coeff (Sum.inl i) * restrictedDual inst x z (Sum.inl i) v = 0 := by
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [coeff, hi.1, hi.2]
      rw [← Finset.sum_subset (Finset.subset_univ {i₁, i₂}) hsub, Finset.sum_pair hne]
      simp [coeff, Ne.symm hne]; ring
    have hS2 : ∑ c : {c // c ∈ W'},
        coeff (Sum.inr c) * restrictedDual inst x z (Sum.inr c.1) v =
        l₂ * (∑ j ∈ F i₁, restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i₁, j⟩)) v) -
        l₁ * (∑ j ∈ F i₂, restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i₂, j⟩)) v) := by
      let emb₁ : Fin (inst.m i₁) → AdvIneqCon inst := fun j ↦ AdvIneqCon.bound ⟨i₁, j⟩
      let emb₂ : Fin (inst.m i₂) → AdvIneqCon inst := fun j ↦ AdvIneqCon.bound ⟨i₂, j⟩
      have hW1 : ∀ j ∈ F i₁, emb₁ j ∈ W' := fun j hj ↦
        (mem_fixedYSet_iff.mp (h₁ j (Finset.mem_filter.mp hj).2)).1
      have hW2 : ∀ j ∈ F i₂, emb₂ j ∈ W' := fun j hj ↦
        (mem_fixedYSet_iff.mp (h₂ j (Finset.mem_filter.mp hj).2)).1
      let A₁ : Finset {c // c ∈ W'} :=
        (F i₁).attach.map ⟨fun j ↦ ⟨emb₁ j.1, hW1 j.1 j.2⟩, fun a b h ↦ by
          have h1 := AdvIneqCon.bound.inj (Subtype.mk.inj h)
          exact Subtype.ext (eq_of_heq (Sigma.mk.inj h1).2)⟩
      let A₂ : Finset {c // c ∈ W'} :=
        (F i₂).attach.map ⟨fun j ↦ ⟨emb₂ j.1, hW2 j.1 j.2⟩, fun a b h ↦ by
          have h1 := AdvIneqCon.bound.inj (Subtype.mk.inj h)
          exact Subtype.ext (eq_of_heq (Sigma.mk.inj h1).2)⟩
      have hdisj : Disjoint A₁ A₂ := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        simp only [A₁, A₂, Finset.mem_map, Finset.mem_attach, true_and] at hc1 hc2
        obtain ⟨j₁, hj₁⟩ := hc1
        obtain ⟨j₂, hj₂⟩ := hc2
        have hEq := AdvIneqCon.bound.inj (Subtype.mk.inj (hj₁.trans hj₂.symm))
        exact hne (congrArg Sigma.fst hEq)
      have houtside : ∀ c ∈ (Finset.univ : Finset {c // c ∈ W'}),
          c ∉ A₁ ∪ A₂ → coeff (Sum.inr c) * restrictedDual inst x z (Sum.inr c.1) v = 0 := by
        intro ⟨c, hcW⟩ _ hnot
        rw [Finset.mem_union, not_or] at hnot
        cases c with
        | card => simp [coeff]
        | bound p =>
          have hnot1 : ¬ (p.1 = i₁ ∧ p ∈ posYSet inst z) := by
            rintro ⟨hp1, hpY⟩
            apply hnot.1
            rcases p with ⟨i, j⟩
            dsimp only at hp1
            subst hp1
            simp only [A₁, Finset.mem_map, Finset.mem_attach, true_and]
            exact ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpY⟩⟩, rfl⟩
          have hnot2 : ¬ (p.1 = i₂ ∧ p ∈ posYSet inst z) := by
            rintro ⟨hp2, hpY⟩
            apply hnot.2
            rcases p with ⟨i, j⟩
            dsimp only at hp2
            subst hp2
            simp only [A₂, Finset.mem_map, Finset.mem_attach, true_and]
            exact ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpY⟩⟩, rfl⟩
          simp [coeff, hnot1, hnot2]
      rw [← Finset.sum_subset (Finset.subset_univ (A₁ ∪ A₂)) houtside, Finset.sum_union hdisj]
      have hsum1 : ∑ c ∈ A₁, coeff (Sum.inr c) * restrictedDual inst x z (Sum.inr c.1) v =
          l₂ * ∑ j ∈ F i₁, restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i₁, j⟩)) v := by
        simp only [A₁, Finset.sum_map, emb₁, Finset.mul_sum]
        rw [← Finset.sum_attach (F i₁)]
        refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
        have hjY : ⟨i₁, j⟩ ∈ posYSet inst z := (Finset.mem_filter.mp hj).2
        change coeff (Sum.inr ⟨AdvIneqCon.bound ⟨i₁, j⟩, hW1 j hj⟩) *
            restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i₁, j⟩)) v = _
        simp [coeff, hjY]
      have hsum2 : ∑ c ∈ A₂, coeff (Sum.inr c) * restrictedDual inst x z (Sum.inr c.1) v =
          -(l₁ * ∑ j ∈ F i₂, restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i₂, j⟩)) v) := by
        simp only [A₂, Finset.sum_map, emb₂, Finset.mul_sum, ← Finset.sum_neg_distrib]
        rw [← Finset.sum_attach (F i₂)]
        refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
        have hjY : ⟨i₂, j⟩ ∈ posYSet inst z := (Finset.mem_filter.mp hj).2
        change coeff (Sum.inr ⟨AdvIneqCon.bound ⟨i₂, j⟩, hW2 j hj⟩) *
            restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i₂, j⟩)) v = _
        simp [coeff, hjY, Ne.symm hne]
      rw [hsum1, hsum2]; ring
    rw [hS1, hS2]
    have hc1 := hcomb i₁ h₁ v
    have hc2 := hcomb i₂ h₂ v
    have hcalc : l₂ * (restrictedDual inst x z (Sum.inl i₁) v +
        ∑ j ∈ F i₁, restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i₁, j⟩)) v) -
      l₁ * (restrictedDual inst x z (Sum.inl i₂) v +
        ∑ j ∈ F i₂, restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i₂, j⟩)) v) = 0 := by
      rw [hc1, hc2]; dsimp only [l₁, l₂]; ring
    linarith
  have hc0 := Fintype.linearIndependent_iff.mp hli coeff hsum_zero (Sum.inl i₁)
  simp only [coeff, ↓reduceIte] at hc0
  exact hF_pos i₂ hc0

end VertexBasics

end Papers.arxiv_2608_15836

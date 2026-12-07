module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samruddhi Pednekar, Supartha Podder, "On
   the Approximate Non-Deterministic Degree of Total Boolean Functions", arXiv:2605.23336,
   https://arxiv.org/abs/2605.23336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2605_23336.Alternation
public import Papers.arxiv_2605_23336.Defs
public import Papers.arxiv_2605_23336.MarkovNor
public import Papers.arxiv_2605_23336.ReadKDNF
public import Papers.arxiv_2605_23336.SymmetricAndReadOnce
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph and `k`-Uniform Hypergraph Properties (Section 3.7, Appendix B)

This module formalizes Section 3.7 and Appendix B of Pednekar–Podder (`arXiv:2605.23336`),
establishing polynomial lower bounds on the approximate non-deterministic degree for all
non-constant graph properties (`Corollary graph_property_result`) and `k`-uniform hypergraph
properties (`Theorem thm:hypergraph`), as well as concrete non-degenerate joint non-vacuity
witnesses for the custom predicates defined across the formalization.

## Main definitions

- `Hyperedge`, `hyperedgeEquiv`, `permuteHyperedge`, `permuteBits`, `IsHypergraphProperty`:
  canonical representation of `k`-uniform hypergraphs on `Fin n` and vertex-permutation invariance.
- `IsGraphProperty`, `graphOfBits`, `graphBoolFunc`: canonical graph properties on Mathlib's
  `SimpleGraph (Fin n)` with invariance under graph isomorphism `≃g`.

## Main results

- `hypergraph_property_lower_bound`, `hypergraph_property_rpow_lower_bound`,
  `hypergraph_property_complexity_bound` (**Theorem `thm:hypergraph`**): for every fixed `k ≥ 1`
  and non-constant `k`-uniform hypergraph property `P` on `n` vertices,
  `n ≤ max (16 * k * M(P)²) (1024 * M(P)⁶) ≤ 1024 * k * M(P)⁶`,
  `(n / (1024 * k))^(1/6) ≤ M(P)`, and `D(P) ≤ (1024 * k)^k * M(P)^(6 * k)`.
- `graph_property_lower_bound` (**Corollary `graph_property_result`**): for every non-constant
  graph property `P : SimpleGraph (Fin n) → Bool`, `n ≤ 1024 * M(P)⁶` and
  `D(P) ≤ 1024² * M(P)¹²`.
- `nonvacuity_monotone_and_unate`, `nonvacuity_zebra`, `nonvacuity_readK_dnf`,
  `nonvacuity_symReadOnce`, `nonvacuity_graph_property`: unconditional non-degenerate joint
  non-vacuity witnesses on intended-domain objects.
-/

public section

namespace Papers.arxiv_2605_23336

open Cslib Cslib.BitString Cslib.BooleanFunction Cslib.DecisionTree Cslib.QueryComplexity
open Cslib.Logic.PL Finset

private theorem choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ]
      have h1 : n.choose k ≤ n ^ k := ih k
      have h2 : n.choose (k + 1) ≤ n ^ (k + 1) := ih (k + 1)
      have h3 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
      calc n.choose k + n.choose (k + 1)
          ≤ n ^ k + n ^ (k + 1) := Nat.add_le_add h1 h2
        _ = n ^ k * (n + 1) := by rw [pow_succ]; ring
        _ ≤ (n + 1) ^ k * (n + 1) := Nat.mul_le_mul_right _ h3
        _ = (n + 1) ^ (k + 1) := (pow_succ (n + 1) k).symm

/-! ### `k`-uniform hypergraph properties -/

/-- A `k`-uniform hyperedge on vertex set `Fin n`: a `k`-element subset of `Fin n`. -/
abbrev Hyperedge (n k : ℕ) : Type := {e : Finset (Fin n) // #e = k}

/-- There are `n.choose k` distinct `k`-uniform hyperedges on `Fin n`. -/
theorem card_hyperedge (n k : ℕ) : Fintype.card (Hyperedge n k) = n.choose k := by
  have heq : (univ : Finset (Finset (Fin n))).filter (fun e => #e = k) =
      (univ : Finset (Fin n)).powersetCard k := by
    ext e
    simp [Finset.mem_powersetCard]
  rw [Fintype.card_subtype, heq, Finset.card_powersetCard, Finset.card_fin]

/-- Canonical bijection between `k`-uniform hyperedges on `Fin n` and `Fin (n.choose k)`. -/
noncomputable def hyperedgeEquiv (n k : ℕ) : Hyperedge n k ≃ Fin (n.choose k) :=
  Fintype.equivFinOfCardEq (card_hyperedge n k)

/-- Action of a vertex permutation `π : Equiv.Perm (Fin n)` on a `k`-uniform hyperedge. -/
@[expose] def permuteHyperedge {n k : ℕ} (π : Equiv.Perm (Fin n)) (e : Hyperedge n k) :
    Hyperedge n k :=
  ⟨e.1.map π.toEmbedding, by simp [e.2]⟩

/-- Action of a vertex permutation `π : Equiv.Perm (Fin n)` on the indicator bitstring of a
`k`-uniform hypergraph: `(permuteBits n k π x)` has edge `e` iff `x` has edge `π⁻¹(e)`. -/
@[expose] noncomputable def permuteBits (n k : ℕ) (π : Equiv.Perm (Fin n))
    (x : BitString (n.choose k)) : BitString (n.choose k) :=
  fun idx => x (hyperedgeEquiv n k (permuteHyperedge π⁻¹ ((hyperedgeEquiv n k).symm idx)))

/-- A Boolean function `P : BitString (n.choose k) → Bool` is a `k`-uniform hypergraph property
if it is invariant under all vertex permutations `π : Equiv.Perm (Fin n)`. -/
@[expose] def IsHypergraphProperty (n k : ℕ) (P : BooleanFunction (n.choose k)) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (x : BitString (n.choose k)), P (permuteBits n k π x) = P x

theorem isHypergraphProperty_negBool {n k : ℕ} {P : BooleanFunction (n.choose k)}
    (hP : IsHypergraphProperty n k P) : IsHypergraphProperty n k (negBool P) := fun π x => by
  simp only [negBool_apply, hP π x]

/-- Given two equal-cardinality subsets `A₁, A₂ ⊆ I'` of `Fin n`, there exists a permutation
`π : Equiv.Perm (Fin n)` fixing every vertex outside `I'` and mapping `A₁` bijectively onto `A₂`. -/
private theorem exists_perm_fixing_outside {n : ℕ} {I' A₁ A₂ : Finset (Fin n)}
    (hA₁ : A₁ ⊆ I') (hA₂ : A₂ ⊆ I') (hcard : #A₁ = #A₂) :
    ∃ π : Equiv.Perm (Fin n),
      (∀ v, v ∉ I' → π v = v) ∧
      (∀ v, π v ∈ I' ↔ v ∈ I') ∧
      (∀ v, π v ∈ A₂ ↔ v ∈ A₁) := by
  classical
  have hdiff : #(I' \ A₁) = #(I' \ A₂) := by
    have h1 := card_sdiff_add_card_eq_card hA₁
    have h2 := card_sdiff_add_card_eq_card hA₂
    omega
  let e₁ : A₁ ≃ A₂ := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcard])
  let e₂ : (I' \ A₁ : Finset (Fin n)) ≃ (I' \ A₂ : Finset (Fin n)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hdiff])
  let toFun : Fin n → Fin n := fun v =>
    if h1 : v ∈ A₁ then (e₁ ⟨v, h1⟩).1
    else if h2 : v ∈ I' then (e₂ ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩).1
    else v
  let invFun : Fin n → Fin n := fun v =>
    if h1 : v ∈ A₂ then (e₁.symm ⟨v, h1⟩).1
    else if h2 : v ∈ I' then (e₂.symm ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩).1
    else v
  have hleft : Function.LeftInverse invFun toFun := by
    intro v
    by_cases h1 : v ∈ A₁
    · have hmem : (e₁ ⟨v, h1⟩).1 ∈ A₂ := (e₁ ⟨v, h1⟩).2
      have hsymm : e₁.symm ⟨(e₁ ⟨v, h1⟩).1, hmem⟩ = ⟨v, h1⟩ := by
        change e₁.symm (e₁ ⟨v, h1⟩) = ⟨v, h1⟩
        exact e₁.symm_apply_apply _
      simp only [toFun, invFun, h1, ↓reduceDIte, hmem, hsymm]
    · by_cases h2 : v ∈ I'
      · have hsd : (e₂ ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩).1 ∈ I' \ A₂ :=
          (e₂ ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩).2
        have hnotA2 : (e₂ ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩).1 ∉ A₂ := (mem_sdiff.1 hsd).2
        have hinI' : (e₂ ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩).1 ∈ I' := (mem_sdiff.1 hsd).1
        have hsymm : e₂.symm ⟨(e₂ ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩).1, mem_sdiff.2 ⟨hinI', hnotA2⟩⟩ =
            ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩ := by
          change e₂.symm (e₂ ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩) = _
          exact e₂.symm_apply_apply _
        simp only [toFun, invFun, h1, h2, ↓reduceDIte, hnotA2, hinI', hsymm]
      · have hnotA2 : v ∉ A₂ := fun h => h2 (hA₂ h)
        simp only [toFun, invFun, h1, h2, hnotA2, ↓reduceDIte]
  have hright : Function.RightInverse invFun toFun := by
    intro v
    by_cases h1 : v ∈ A₂
    · have hmem : (e₁.symm ⟨v, h1⟩).1 ∈ A₁ := (e₁.symm ⟨v, h1⟩).2
      have hsymm : e₁ ⟨(e₁.symm ⟨v, h1⟩).1, hmem⟩ = ⟨v, h1⟩ := by
        change e₁ (e₁.symm ⟨v, h1⟩) = ⟨v, h1⟩
        exact e₁.apply_symm_apply _
      simp only [toFun, invFun, h1, ↓reduceDIte, hmem, hsymm]
    · by_cases h2 : v ∈ I'
      · have hsd : (e₂.symm ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩).1 ∈ I' \ A₁ :=
          (e₂.symm ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩).2
        have hnotA1 : (e₂.symm ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩).1 ∉ A₁ := (mem_sdiff.1 hsd).2
        have hinI' : (e₂.symm ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩).1 ∈ I' := (mem_sdiff.1 hsd).1
        have hsymm : e₂ ⟨(e₂.symm ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩).1, mem_sdiff.2 ⟨hinI', hnotA1⟩⟩ =
            ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩ := by
          change e₂ (e₂.symm ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩) = _
          exact e₂.apply_symm_apply _
        simp only [toFun, invFun, h1, h2, ↓reduceDIte, hnotA1, hinI', hsymm]
      · have hnotA1 : v ∉ A₁ := fun h => h2 (hA₁ h)
        simp only [toFun, invFun, h1, h2, hnotA1, ↓reduceDIte]
  let π : Equiv.Perm (Fin n) := ⟨toFun, invFun, hleft, hright⟩
  refine ⟨π, ?_, ?_, ?_⟩
  · intro v hv
    have hnotA1 : v ∉ A₁ := fun h => hv (hA₁ h)
    change toFun v = v
    simp only [toFun, hnotA1, hv, ↓reduceDIte]
  · intro v
    by_cases h1 : v ∈ A₁
    · have hval : π v = (e₁ ⟨v, h1⟩).1 := by
        change toFun v = _; simp only [toFun, h1, ↓reduceDIte]
      rw [hval]
      exact iff_of_true (hA₂ (e₁ ⟨v, h1⟩).2) (hA₁ h1)
    · by_cases h2 : v ∈ I'
      · have hval : π v = (e₂ ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩).1 := by
          change toFun v = _; simp only [toFun, h1, h2, ↓reduceDIte]
        rw [hval]
        exact iff_of_true (mem_sdiff.1 (e₂ ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩).2).1 h2
      · have hval : π v = v := by
          change toFun v = _; simp only [toFun, h1, h2, ↓reduceDIte]
        rw [hval]
  · intro v
    by_cases h1 : v ∈ A₁
    · have hval : π v = (e₁ ⟨v, h1⟩).1 := by
        change toFun v = _; simp only [toFun, h1, ↓reduceDIte]
      rw [hval]
      exact iff_of_true (e₁ ⟨v, h1⟩).2 h1
    · by_cases h2 : v ∈ I'
      · have hval : π v = (e₂ ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩).1 := by
          change toFun v = _; simp only [toFun, h1, h2, ↓reduceDIte]
        rw [hval]
        exact iff_of_false (mem_sdiff.1 (e₂ ⟨v, mem_sdiff.2 ⟨h2, h1⟩⟩).2).2 h1
      · have hval : π v = v := by
          change toFun v = _; simp only [toFun, h1, h2, ↓reduceDIte]
        rw [hval]
        exact iff_of_false (fun h => h2 (hA₂ h)) h1

/-- Every `1`-uniform hypergraph property is a symmetric Boolean function. -/
theorem isSymmetric_of_isHypergraphProperty_one {n : ℕ} {P : BooleanFunction (n.choose 1)}
    (hP : IsHypergraphProperty n 1 P) : P.IsSymmetric := by
  classical
  let f : Fin n → Fin (n.choose 1) := fun v => hyperedgeEquiv n 1 ⟨{v}, card_singleton v⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    have h1 := (hyperedgeEquiv n 1).injective huv
    have h2 : ({u} : Finset (Fin n)) = {v} := congrArg Subtype.val h1
    exact Finset.singleton_injective h2
  have hf_bij : Function.Bijective f := by
    have hcard : Fintype.card (Fin n) = Fintype.card (Fin (n.choose 1)) := by
      simp [Nat.choose_one_right]
    exact (Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, hcard⟩
  let e1 : Fin n ≃ Fin (n.choose 1) := Equiv.ofBijective f hf_bij
  intro x y hxy
  let A₁ : Finset (Fin n) := univ.filter fun v => x (e1 v) = true
  let A₂ : Finset (Fin n) := univ.filter fun v => y (e1 v) = true
  have hcard1 : #A₁ = weight x := by
    have himg : A₁.image e1 = univ.filter fun idx => x idx = true := by
      ext idx
      simp only [mem_image, mem_filter, mem_univ, true_and, A₁]
      exact ⟨fun ⟨v, hv, hve⟩ => hve ▸ hv,
        fun hx => ⟨e1.symm idx, by simpa using hx, e1.apply_symm_apply idx⟩⟩
    rw [weight, ← himg, card_image_of_injective _ e1.injective]
  have hcard2 : #A₂ = weight y := by
    have himg : A₂.image e1 = univ.filter fun idx => y idx = true := by
      ext idx
      simp only [mem_image, mem_filter, mem_univ, true_and, A₂]
      exact ⟨fun ⟨v, hv, hve⟩ => hve ▸ hv,
        fun hy => ⟨e1.symm idx, by simpa using hy, e1.apply_symm_apply idx⟩⟩
    rw [weight, ← himg, card_image_of_injective _ e1.injective]
  obtain ⟨π, _, _, hπA⟩ :=
    exists_perm_fixing_outside (subset_univ A₁) (subset_univ A₂) (by omega)
  have hperm : permuteBits n 1 π x = y := by
    funext idx
    set v := e1.symm idx
    have hv_eq : idx = e1 v := (e1.apply_symm_apply idx).symm
    rw [hv_eq]
    have hsymm_e : (hyperedgeEquiv n 1).symm (e1 v) = ⟨{v}, card_singleton v⟩ := by
      change (hyperedgeEquiv n 1).symm (hyperedgeEquiv n 1 ⟨{v}, card_singleton v⟩) = _
      exact (hyperedgeEquiv n 1).symm_apply_apply _
    have hpe : permuteHyperedge π⁻¹ ⟨{v}, card_singleton v⟩ =
        ⟨{π⁻¹ v}, card_singleton (π⁻¹ v)⟩ :=
      Subtype.ext (by ext w; simp [permuteHyperedge])
    have hbit : permuteBits n 1 π x (e1 v) = x (e1 (π⁻¹ v)) := by
      simp only [permuteBits, hsymm_e, hpe]
      rfl
    rw [hbit]
    have hiff : x (e1 (π⁻¹ v)) = true ↔ y (e1 v) = true := by
      have hπv : π (π⁻¹ v) = v := π.apply_symm_apply v
      have h1 : π⁻¹ v ∈ A₁ ↔ v ∈ A₂ := by
        have := hπA (π⁻¹ v)
        rw [hπv] at this
        exact this.symm
      simpa only [A₁, A₂, mem_filter, mem_univ, true_and] using h1
    cases hx' : x (e1 (π⁻¹ v)) <;> cases hy' : y (e1 v) <;> simp_all
  rw [← hperm, hP π x]

/-- Core lower bound assuming `P (botBit _) = false` and `k ≥ 2`:
`n ≤ max (16 * k * M(P)²) (1024 * M(P)⁶)`. -/
private theorem hypergraph_property_lower_bound_false_empty {n k : ℕ} (hk : 2 ≤ k)
    {P : BooleanFunction (n.choose k)} (hP : IsHypergraphProperty n k P)
    (hbot : P (botBit (n.choose k)) = false) (hnc : ¬ Function.IsConst P) :
    n ≤ max (16 * k * maxApproxNdegThird P ^ 2) (1024 * maxApproxNdegThird P ^ 6) := by
  classical
  set M := maxApproxNdegThird P
  have hex_pos : ∃ x : BitString (n.choose k), P x = true := by
    by_contra hall
    push Not at hall
    exact hnc fun x y => by
      rw [Bool.eq_false_iff.2 (hall x), Bool.eq_false_iff.2 (hall y)]
  let S_pos : Finset (BitString (n.choose k)) := univ.filter fun x => P x = true
  have hS_ne : S_pos.Nonempty := by
    obtain ⟨x, hx⟩ := hex_pos
    exact ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := exists_min_image S_pos weight hS_ne
  have hx₀ : P x₀ = true := (mem_filter.1 hx₀_mem).2
  have hmin : ∀ x, P x = true → weight x₀ ≤ weight x := fun x hx =>
    hx₀_min x (mem_filter.2 ⟨mem_univ x, hx⟩)
  set m := weight x₀
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : weight x₀ = 0 := by omega
    have hx₀_bot : x₀ = botBit (n.choose k) := by
      funext i
      by_contra hne
      have ht : x₀ i = true := Bool.eq_true_of_not_eq_false hne
      have hmem : i ∈ univ.filter fun j => x₀ j = true := mem_filter.2 ⟨mem_univ i, ht⟩
      have hpos : 0 < weight x₀ := card_pos.2 ⟨i, hmem⟩
      omega
    rw [hx₀_bot, hbot] at hx₀
    exact Bool.noConfusion hx₀
  by_cases hcase : n < 2 * k * m
  · -- Case 1: `m > n / (2k)`. Restrict to the `m` hyperedges of `x₀` to obtain `AND_m`.
    let O : Finset (Fin (n.choose k)) := onesSet x₀
    have hO_card : #O = m := rfl
    let eO : Fin m ≃ O := (Fintype.equivOfCardEq (by simp only [Fintype.card_fin,
      Fintype.card_coe, hO_card])).symm
    let σ : Fin (n.choose k) → LiteralSubst m := fun idx =>
      if h : idx ∈ O then LiteralSubst.lit (eO.symm ⟨idx, h⟩) false
      else LiteralSubst.const false
    have hcomp : (fun y => P (applySubst σ y)) = andFunc m := by
      funext y
      by_cases htop : ∀ j : Fin m, y j = true
      · have happ : applySubst σ y = x₀ := by
          funext idx
          by_cases h : idx ∈ O
          · have hx_t : x₀ idx = true := (mem_filter.1 h).2
            simp [applySubst_apply, σ, h, htop, hx_t]
          · have hx_f : x₀ idx = false := by
              cases hx' : x₀ idx with
              | false => rfl
              | true => exact absurd (mem_filter.2 ⟨mem_univ idx, hx'⟩) h
            simp [applySubst_apply, σ, h, hx_f]
        rw [happ, hx₀, (andFunc_eq_true_iff y).2 htop]
      · have handf : andFunc m y = false := by
          cases h : andFunc m y with
          | false => rfl
          | true => exact absurd ((andFunc_eq_true_iff y).1 h) htop
        rw [handf]
        push Not at htop
        obtain ⟨j, hj⟩ := htop
        have hjf : y j = false := Bool.eq_false_iff.2 hj
        have hsub : onesSet (applySubst σ y) ⊂ O := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun idx hidx => ?_, fun heq => ?_⟩
          · have ht : applySubst σ y idx = true := (mem_filter.1 hidx).2
            by_contra hnot
            simp [applySubst_apply, σ, hnot] at ht
          · have hmem : (eO j).1 ∈ onesSet (applySubst σ y) := heq.symm ▸ (eO j).2
            have ht : applySubst σ y (eO j).1 = true := (mem_filter.1 hmem).2
            have hsymm : eO.symm ⟨(eO j).1, (eO j).2⟩ = j := by
              change eO.symm (eO j) = j
              exact eO.symm_apply_apply j
            simp only [applySubst_apply, σ, (eO j).2, ↓reduceDIte, hsymm, hjf] at ht
            exact Bool.noConfusion ht
        have hw_lt : weight (applySubst σ y) < m := by
          change #(onesSet (applySubst σ y)) < #O
          exact card_lt_card hsub
        cases hp : P (applySubst σ y) with
        | false => rfl
        | true => have := hmin _ hp; omega
    have hand_le : approxNdegThird (andFunc m) ≤ M := by
      have h1 : approxNdegThird (andFunc m) ≤ approxNdegThird P := by
        rw [← hcomp]
        exact approxNdeg_comp_subst_le (by norm_num) P σ
      exact h1.trans (le_max_left _ _)
    have hm_le : m ≤ 8 * M ^ 2 :=
      (and_approxNdegThird_lower m).1.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hand_le 2))
    have hn_le : n ≤ 16 * k * M ^ 2 := by
      calc n ≤ 2 * k * m := hcase.le
        _ ≤ 2 * k * (8 * M ^ 2) := Nat.mul_le_mul_left _ hm_le
        _ = 16 * k * M ^ 2 := by ring
    exact hn_le.trans (le_max_left _ _)
  · -- Case 2: `2 * k * m ≤ n`. Identify isolated vertices plus one active vertex `v` via `L_v`.
    have h2km : 2 * k * m ≤ n := by omega
    let E₀ : Finset (Hyperedge n k) :=
      univ.filter fun e => x₀ (hyperedgeEquiv n k e) = true
    have hE₀_card : #E₀ = m := by
      have himg : E₀.image (hyperedgeEquiv n k) = univ.filter fun idx => x₀ idx = true := by
        ext idx
        simp only [mem_image, mem_filter, mem_univ, true_and, E₀]
        exact ⟨fun ⟨e, he, hidx⟩ => hidx ▸ he,
          fun hx => ⟨(hyperedgeEquiv n k).symm idx, by simpa using hx,
            (hyperedgeEquiv n k).apply_symm_apply idx⟩⟩
      change #E₀ = weight x₀
      rw [weight, ← himg, card_image_of_injective _ (hyperedgeEquiv n k).injective]
    let V_act : Finset (Fin n) := E₀.biUnion Subtype.val
    have hV_act_le : #V_act ≤ k * m := by
      calc #V_act ≤ ∑ e ∈ E₀, #e.1 := card_biUnion_le
        _ = ∑ _e ∈ E₀, k := sum_congr rfl fun e _ => e.2
        _ = #E₀ * k := by simp
        _ = k * m := by rw [hE₀_card]; ring
    have h2V_act : 2 * #V_act ≤ n := by
      have h1 : 2 * #V_act ≤ 2 * (k * m) := Nat.mul_le_mul_left 2 hV_act_le
      have h2 : 2 * (k * m) = 2 * k * m := by ring
      omega
    have hE₀_ne : E₀.Nonempty := card_pos.1 (by omega)
    obtain ⟨e₀, he₀⟩ := hE₀_ne
    have he₀_ne : e₀.1.Nonempty := card_pos.1 (by rw [e₀.2]; omega)
    obtain ⟨v, hv_e₀⟩ := he₀_ne
    have hv_act : v ∈ V_act := mem_biUnion.2 ⟨e₀, he₀, hv_e₀⟩
    let I : Finset (Fin n) := univ \ V_act
    let I' : Finset (Fin n) := insert v I
    have hv_not_I : v ∉ I := fun h => (mem_sdiff.1 h).2 hv_act
    have hI'_card : #I' = n - #V_act + 1 := by
      rw [card_insert_of_notMem hv_not_I, card_sdiff_of_subset (subset_univ _), card_fin]
    have hn_le_2I' : n ≤ 2 * #I' := by omega
    let E_v : Finset (Hyperedge n k) := E₀.filter fun e => v ∈ e.1
    let E' : Finset (Hyperedge n k) := E₀.filter fun e => v ∉ e.1
    let L_v : Finset (Finset (Fin n)) := E_v.image fun e => e.1.erase v
    have hE'_disj : ∀ e ∈ E', Disjoint e.1 I' := by
      intro e he
      rw [Finset.disjoint_left]
      intro w hwe hwI'
      have he0 : e ∈ E₀ := (mem_filter.1 he).1
      have hvn : v ∉ e.1 := (mem_filter.1 he).2
      have hw_act : w ∈ V_act := mem_biUnion.2 ⟨e, he0, hwe⟩
      rcases mem_insert.1 hwI' with rfl | hwI
      · exact hvn hwe
      · exact (mem_sdiff.1 hwI).2 hw_act
    have hLv_disj : ∀ S ∈ L_v, Disjoint S I' := by
      intro S hS
      obtain ⟨e, he, rfl⟩ := mem_image.1 hS
      rw [Finset.disjoint_left]
      intro w hwS hwI'
      have he0 : e ∈ E₀ := (mem_filter.1 he).1
      have hwne : w ≠ v := (mem_erase.1 hwS).1
      have hwe : w ∈ e.1 := (mem_erase.1 hwS).2
      have hw_act : w ∈ V_act := mem_biUnion.2 ⟨e, he0, hwe⟩
      rcases mem_insert.1 hwI' with rfl | hwI
      · exact hwne rfl
      · exact (mem_sdiff.1 hwI).2 hw_act
    have huniq_u : ∀ {u₁ u₂ : Fin n} {S₁ S₂ : Finset (Fin n)},
        u₁ ∈ I' → u₂ ∈ I' → S₁ ∈ L_v → S₂ ∈ L_v → insert u₁ S₁ = insert u₂ S₂ → u₁ = u₂ := by
      intro u₁ u₂ S₁ S₂ hu₁ _ _ hS₂ heq
      have hmem : u₁ ∈ insert u₂ S₂ := heq ▸ mem_insert_self u₁ S₁
      rcases mem_insert.1 hmem with rfl | hu₁S₂
      · rfl
      · exact absurd hu₁ (Finset.disjoint_left.1 (hLv_disj S₂ hS₂) hu₁S₂)
    let eI' : Fin #I' ≃ I' := (Fintype.equivOfCardEq (by simp)).symm
    let σ' : Hyperedge n k → LiteralSubst #I' := fun e =>
      if e ∈ E' then LiteralSubst.const true
      else if h : ∃ u ∈ I', ∃ S ∈ L_v, e.1 = insert u S then
        LiteralSubst.lit (eI'.symm ⟨Classical.choose h, (Classical.choose_spec h).1⟩) false
      else LiteralSubst.const false
    let σ : Fin (n.choose k) → LiteralSubst #I' := fun idx => σ' ((hyperedgeEquiv n k).symm idx)
    let g : BooleanFunction #I' := fun y => P (applySubst σ y)
    -- Helper evaluations of `applySubst σ y` in each of the three categories.
    have happ_cat1 : ∀ (y : BitString #I') (idx : Fin (n.choose k)),
        (hyperedgeEquiv n k).symm idx ∈ E' → applySubst σ y idx = true := by
      intro y idx he'
      have hσe : σ idx = LiteralSubst.const true := by simp only [σ, σ', he', ↓reduceIte]
      exact applySubst_const hσe y
    have happ_cat2 : ∀ (y : BitString #I') (idx : Fin (n.choose k))
        (u : Fin n) (hu : u ∈ I') (S : Finset (Fin n)) (hS : S ∈ L_v),
        ((hyperedgeEquiv n k).symm idx).1 = insert u S →
        applySubst σ y idx = y (eI'.symm ⟨u, hu⟩) := by
      intro y idx u hu S hS heq
      set e := (hyperedgeEquiv n k).symm idx
      have he_not_E' : e ∉ E' := fun he' =>
        Finset.disjoint_left.1 (hE'_disj e he') (heq.symm ▸ mem_insert_self u S) hu
      have hex : ∃ u' ∈ I', ∃ S' ∈ L_v, e.1 = insert u' S' := ⟨u, hu, S, hS, heq⟩
      have hch_eq : Classical.choose hex = u := by
        obtain ⟨hu', S', hS', heq'⟩ := Classical.choose_spec hex
        exact huniq_u hu' hu hS' hS (heq'.symm.trans heq)
      have hσe : σ idx = LiteralSubst.lit (eI'.symm ⟨u, hu⟩) false := by
        change σ' e = _
        simp only [σ', he_not_E', ↓reduceIte, hex, ↓reduceDIte]
        have hsub : (⟨Classical.choose hex, (Classical.choose_spec hex).1⟩ : I') = ⟨u, hu⟩ :=
          Subtype.ext hch_eq
        rw [hsub]
      simpa using applySubst_lit hσe y
    have happ_cat3 : ∀ (y : BitString #I') (idx : Fin (n.choose k)),
        (hyperedgeEquiv n k).symm idx ∉ E' →
        (¬ ∃ u ∈ I', ∃ S ∈ L_v, ((hyperedgeEquiv n k).symm idx).1 = insert u S) →
        applySubst σ y idx = false := by
      intro y idx he' hex
      have hσe : σ idx = LiteralSubst.const false := by
        simp only [σ, σ', he', ↓reduceIte, hex, ↓reduceDIte]
      exact applySubst_const hσe y
    -- `g (botBit #I') = false` since `applySubst σ (botBit #I')` has weight `≤ #E' < m`.
    have hg_bot : g (botBit #I') = false := by
      have hw_lt : weight (applySubst σ (botBit #I')) < m := by
        have hsub : onesSet (applySubst σ (botBit #I')) ⊆ E'.image (hyperedgeEquiv n k) := by
          intro idx hidx
          have ht : applySubst σ (botBit #I') idx = true := (mem_filter.1 hidx).2
          set e := (hyperedgeEquiv n k).symm idx
          by_cases he' : e ∈ E'
          · exact mem_image.2 ⟨e, he', (hyperedgeEquiv n k).apply_symm_apply idx⟩
          · by_cases hex : ∃ u ∈ I', ∃ S ∈ L_v, e.1 = insert u S
            · obtain ⟨u, hu, S, hS, heq⟩ := hex
              rw [happ_cat2 _ idx u hu S hS heq] at ht
              exact Bool.noConfusion ht
            · rw [happ_cat3 _ idx he' hex] at ht
              exact Bool.noConfusion ht
        have hE'_lt : #E' < #E₀ := by
          refine card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨filter_subset _ _, fun heq => ?_⟩
          have : e₀ ∈ E' := heq.symm ▸ he₀
          exact (mem_filter.1 this).2 hv_e₀
        calc weight (applySubst σ (botBit #I'))
            = #(onesSet (applySubst σ (botBit #I'))) := rfl
          _ ≤ #(E'.image (hyperedgeEquiv n k)) := card_le_card hsub
          _ = #E' := card_image_of_injective _ (hyperedgeEquiv n k).injective
          _ < #E₀ := hE'_lt
          _ = m := hE₀_card
      cases hp : g (botBit #I') with
      | false => rfl
      | true => have := hmin _ hp; omega
    -- `g (1_{v}) = P x₀ = true`.
    let yv : BitString #I' := fun j => decide ((eI' j).1 = v)
    have hg_yv : g yv = true := by
      have happ_yv : applySubst σ yv = x₀ := by
        funext idx
        set e := (hyperedgeEquiv n k).symm idx
        have hidx_e : hyperedgeEquiv n k e = idx := (hyperedgeEquiv n k).apply_symm_apply idx
        by_cases he' : e ∈ E'
        · have he0 : e ∈ E₀ := (mem_filter.1 he').1
          have hx_t : x₀ idx = true := by
            have := (mem_filter.1 he0).2; rwa [hidx_e] at this
          rw [happ_cat1 yv idx he', hx_t]
        · by_cases hex : ∃ u ∈ I', ∃ S ∈ L_v, e.1 = insert u S
          · obtain ⟨u, hu, S, hS, heq⟩ := hex
            rw [happ_cat2 yv idx u hu S hS heq]
            have hval : (eI' (eI'.symm ⟨u, hu⟩)).1 = u :=
              congrArg Subtype.val (eI'.apply_symm_apply ⟨u, hu⟩)
            simp only [yv, hval]
            by_cases huv : u = v
            · subst huv
              simp only [decide_true]
              obtain ⟨e₁, he₁, hS_eq⟩ := mem_image.1 hS
              have he₁_0 : e₁ ∈ E₀ := (mem_filter.1 he₁).1
              have hv_e₁ : u ∈ e₁.1 := (mem_filter.1 he₁).2
              have he_eq : e = e₁ := Subtype.ext (by
                rw [heq, ← hS_eq, Finset.insert_erase hv_e₁])
              have hx_t : x₀ idx = true := by
                have := (mem_filter.1 he₁_0).2
                rw [← he_eq, hidx_e] at this
                exact this
              exact hx_t.symm
            · simp only [huv, decide_false]
              have hu_I : u ∈ I := by
                rcases mem_insert.1 hu with heq_uv | huI
                · exact absurd heq_uv huv
                · exact huI
              have hu_not_act : u ∉ V_act := (mem_sdiff.1 hu_I).2
              cases hx' : x₀ idx with
              | false => rfl
              | true =>
                have he0 : e ∈ E₀ := mem_filter.2 ⟨mem_univ e, by rwa [hidx_e]⟩
                have hu_e : u ∈ e.1 := heq.symm ▸ mem_insert_self u S
                exact absurd (mem_biUnion.2 ⟨e, he0, hu_e⟩) hu_not_act
          · rw [happ_cat3 yv idx he' hex]
            cases hx' : x₀ idx with
            | false => rfl
            | true =>
              have he0 : e ∈ E₀ := mem_filter.2 ⟨mem_univ e, by rwa [hidx_e]⟩
              by_cases hve : v ∈ e.1
              · have hev : e ∈ E_v := mem_filter.2 ⟨he0, hve⟩
                have hS : e.1.erase v ∈ L_v := mem_image.2 ⟨e, hev, rfl⟩
                exact absurd ⟨v, mem_insert_self v I, e.1.erase v, hS,
                  (Finset.insert_erase hve).symm⟩ hex
              · exact absurd (mem_filter.2 ⟨he0, hve⟩) he'
      simp only [g, happ_yv, hx₀]
    have hg_nc : ¬ Function.IsConst g := fun hc => by
      have := hc (botBit #I') yv
      rw [hg_bot, hg_yv] at this
      exact Bool.noConfusion this
    -- `g` is symmetric on `#I'` bits.
    have hg_sym : g.IsSymmetric := by
      intro y₁ y₂ hwy
      let A₁ : Finset (Fin n) :=
        (univ.filter fun j : Fin #I' => y₁ j = true).image (fun j => (eI' j).1)
      let A₂ : Finset (Fin n) :=
        (univ.filter fun j : Fin #I' => y₂ j = true).image (fun j => (eI' j).1)
      have hA₁_sub : A₁ ⊆ I' := by
        intro u hu
        obtain ⟨j, _, rfl⟩ := mem_image.1 hu
        exact (eI' j).2
      have hA₂_sub : A₂ ⊆ I' := by
        intro u hu
        obtain ⟨j, _, rfl⟩ := mem_image.1 hu
        exact (eI' j).2
      have hinj : Function.Injective (fun j : Fin #I' => (eI' j).1) :=
        fun j₁ j₂ h => eI'.injective (Subtype.ext h)
      have hA_card : #A₁ = #A₂ := by
        rw [card_image_of_injective _ hinj, card_image_of_injective _ hinj]
        exact hwy
      have hA₁_iff : ∀ (u : Fin n) (hu : u ∈ I'), u ∈ A₁ ↔ y₁ (eI'.symm ⟨u, hu⟩) = true := by
        intro u hu
        simp only [A₁, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hsymm : eI'.symm ⟨(eI' j).1, hu⟩ = j := by
            change eI'.symm (eI' j) = j; exact eI'.symm_apply_apply j
          rwa [hsymm]
        · intro hy
          exact ⟨eI'.symm ⟨u, hu⟩, hy, congrArg Subtype.val (eI'.apply_symm_apply ⟨u, hu⟩)⟩
      have hA₂_iff : ∀ (u : Fin n) (hu : u ∈ I'), u ∈ A₂ ↔ y₂ (eI'.symm ⟨u, hu⟩) = true := by
        intro u hu
        simp only [A₂, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hsymm : eI'.symm ⟨(eI' j).1, hu⟩ = j := by
            change eI'.symm (eI' j) = j; exact eI'.symm_apply_apply j
          rwa [hsymm]
        · intro hy
          exact ⟨eI'.symm ⟨u, hu⟩, hy, congrArg Subtype.val (eI'.apply_symm_apply ⟨u, hu⟩)⟩
      obtain ⟨π, hπ_out, hπ_I', hπ_A⟩ := exists_perm_fixing_outside hA₁_sub hA₂_sub hA_card
      have hπ_inv : ∀ w, π (π⁻¹ w) = w := fun w => π.apply_symm_apply w
      have hπinv_out : ∀ w, w ∉ I' → π⁻¹ w = w := fun w hw => by
        apply π.injective
        rw [hπ_inv w, hπ_out w hw]
      have hπinv_I' : ∀ w, π⁻¹ w ∈ I' ↔ w ∈ I' := fun w => by
        have := hπ_I' (π⁻¹ w)
        rw [hπ_inv w] at this
        exact this.symm
      have hπinv_A : ∀ w, π⁻¹ w ∈ A₁ ↔ w ∈ A₂ := fun w => by
        have := hπ_A (π⁻¹ w)
        rw [hπ_inv w] at this
        exact this.symm
      have hmap_disj : ∀ T : Finset (Fin n), Disjoint T I' → T.map π⁻¹.toEmbedding = T := by
        intro T hT
        ext w
        simp only [mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨a, ha, rfl⟩
          rwa [hπinv_out a (Finset.disjoint_left.1 hT ha)]
        · intro hw
          exact ⟨w, hw, hπinv_out w (Finset.disjoint_left.1 hT hw)⟩
      have hperm_eq : applySubst σ y₂ = permuteBits n k π (applySubst σ y₁) := by
        funext idx
        set e := (hyperedgeEquiv n k).symm idx
        set e' := permuteHyperedge π⁻¹ e
        set idx' := hyperedgeEquiv n k e'
        have hidx'_symm : (hyperedgeEquiv n k).symm idx' = e' :=
          (hyperedgeEquiv n k).symm_apply_apply e'
        change applySubst σ y₂ idx = applySubst σ y₁ idx'
        by_cases he' : e ∈ E'
        · have he'_eq : e' = e := Subtype.ext (hmap_disj e.1 (hE'_disj e he'))
          have he'_mem : (hyperedgeEquiv n k).symm idx' ∈ E' := by
            rw [hidx'_symm, he'_eq]; exact he'
          rw [happ_cat1 y₂ idx he', happ_cat1 y₁ idx' he'_mem]
        · by_cases hex : ∃ u ∈ I', ∃ S ∈ L_v, e.1 = insert u S
          · obtain ⟨u, hu, S, hS, heq⟩ := hex
            have hπu_I' : π⁻¹ u ∈ I' := (hπinv_I' u).2 hu
            have he'_eq : e'.1 = insert (π⁻¹ u) S := by
              change e.1.map π⁻¹.toEmbedding = insert (π⁻¹ u) S
              rw [heq, Finset.map_insert, hmap_disj S (hLv_disj S hS)]
              rfl
            rw [happ_cat2 y₂ idx u hu S hS heq,
              happ_cat2 y₁ idx' (π⁻¹ u) hπu_I' S hS (by rw [hidx'_symm, he'_eq])]
            have hiff : y₂ (eI'.symm ⟨u, hu⟩) = true ↔ y₁ (eI'.symm ⟨π⁻¹ u, hπu_I'⟩) = true := by
              rw [← hA₂_iff u hu, ← hA₁_iff (π⁻¹ u) hπu_I', hπinv_A u]
            cases h1 : y₂ (eI'.symm ⟨u, hu⟩) <;> cases h2 : y₁ (eI'.symm ⟨π⁻¹ u, hπu_I'⟩) <;>
              simp_all
          · have hback : e'.1.map π.toEmbedding = e.1 := by
              ext w
              simp only [e', permuteHyperedge, mem_map, Equiv.coe_toEmbedding]
              constructor
              · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
                rwa [hπ_inv a]
              · intro hw
                exact ⟨π⁻¹ w, ⟨w, hw, rfl⟩, hπ_inv w⟩
            have he'_not_E' : (hyperedgeEquiv n k).symm idx' ∉ E' := fun hm => by
              rw [hidx'_symm] at hm
              have hfix : e'.1.map π.toEmbedding = e'.1 := by
                ext w
                simp only [mem_map, Equiv.coe_toEmbedding]
                constructor
                · rintro ⟨a, ha, rfl⟩
                  rwa [hπ_out a (Finset.disjoint_left.1 (hE'_disj e' hm) ha)]
                · intro hw
                  exact ⟨w, hw, hπ_out w (Finset.disjoint_left.1 (hE'_disj e' hm) hw)⟩
              have heeq : e = e' := Subtype.ext (hback.symm.trans hfix)
              exact he' (heeq.symm ▸ hm)
            have hex' : ¬ ∃ u ∈ I', ∃ S ∈ L_v,
                ((hyperedgeEquiv n k).symm idx').1 = insert u S := by
              rw [hidx'_symm]
              rintro ⟨u', hu', S, hS, heq'⟩
              have hπu_I' : π u' ∈ I' := (hπ_I' u').2 hu'
              have he_eq : e.1 = insert (π u') S := by
                have hfixS : S.map π.toEmbedding = S := by
                  ext w
                  simp only [mem_map, Equiv.coe_toEmbedding]
                  constructor
                  · rintro ⟨a, ha, rfl⟩
                    rwa [hπ_out a (Finset.disjoint_left.1 (hLv_disj S hS) ha)]
                  · intro hw
                    exact ⟨w, hw, hπ_out w (Finset.disjoint_left.1 (hLv_disj S hS) hw)⟩
                rw [← hback, heq', Finset.map_insert, hfixS]
                rfl
              exact hex ⟨π u', hπu_I', S, hS, he_eq⟩
            rw [happ_cat3 y₂ idx he' hex, happ_cat3 y₁ idx' he'_not_E' hex']
      simp only [g, hperm_eq, hP π _]
    have hMg : maxApproxNdegThird g ≤ M := maxApproxNdeg_comp_subst_le (by norm_num) P σ
    have hlin := (linear_lower_bound_of_isSymmetric_not_isConst hg_sym hg_nc).2.2
    have hpow : maxApproxNdegThird g ^ 6 ≤ M ^ 6 := Nat.pow_le_pow_left hMg 6
    have hn_le : n ≤ 1024 * M ^ 6 := by omega
    exact hn_le.trans (le_max_right _ _)

/-- **Theorem `thm:hypergraph`** (sharp integer form): for every `k ≥ 1` and every non-constant
`k`-uniform hypergraph property `P : BooleanFunction (n.choose k)`,
`n ≤ max (16 * k * M(P)²) (1024 * M(P)⁶)` and hence `n ≤ 1024 * k * M(P)⁶`. -/
theorem hypergraph_property_lower_bound {n k : ℕ} (hk : 1 ≤ k)
    {P : BooleanFunction (n.choose k)} (hP : IsHypergraphProperty n k P)
    (hnc : ¬ Function.IsConst P) :
    n ≤ max (16 * k * maxApproxNdegThird P ^ 2) (1024 * maxApproxNdegThird P ^ 6) ∧
      n ≤ 1024 * k * maxApproxNdegThird P ^ 6 := by
  have hM1 : 1 ≤ maxApproxNdegThird P :=
    (one_le_approxNdeg_of_not_isConst (by norm_num) (by norm_num) hnc).trans (le_max_left _ _)
  have hsharp : n ≤ max (16 * k * maxApproxNdegThird P ^ 2) (1024 * maxApproxNdegThird P ^ 6) := by
    by_cases hk1 : k = 1
    · subst hk1
      have hsym := isSymmetric_of_isHypergraphProperty_one hP
      have hlin := (linear_lower_bound_of_isSymmetric_not_isConst hsym hnc).2.2
      have hch1 : n.choose 1 = n := Nat.choose_one_right n
      exact (show n ≤ 1024 * maxApproxNdegThird P ^ 6 by omega).trans (le_max_right _ _)
    · have hk2 : 2 ≤ k := by omega
      cases hbot : P (botBit (n.choose k)) with
      | false => exact hypergraph_property_lower_bound_false_empty hk2 hP hbot hnc
      | true =>
        have hP' : IsHypergraphProperty n k (negBool P) := isHypergraphProperty_negBool hP
        have hbot' : negBool P (botBit (n.choose k)) = false := by simp [negBool_apply, hbot]
        have hnc' : ¬ Function.IsConst (negBool P) := fun hc => hnc fun x y => by
          have := hc x y
          simp only [negBool_apply] at this
          cases hx : P x <;> cases hy : P y <;> simp_all
        have hres := hypergraph_property_lower_bound_false_empty hk2 hP' hbot' hnc'
        have hMeq : maxApproxNdegThird (negBool P) = maxApproxNdegThird P :=
          maxApproxNdeg_not (1 / 3) P
        rwa [hMeq] at hres
  refine ⟨hsharp, ?_⟩
  have hM2_le_M6 : maxApproxNdegThird P ^ 2 ≤ maxApproxNdegThird P ^ 6 :=
    Nat.pow_le_pow_right hM1 (by omega)
  have h1 : 16 * k * maxApproxNdegThird P ^ 2 ≤ 1024 * k * maxApproxNdegThird P ^ 6 := by
    have : 16 * k ≤ 1024 * k := by omega
    exact Nat.mul_le_mul this hM2_le_M6
  have h2 : 1024 * maxApproxNdegThird P ^ 6 ≤ 1024 * k * maxApproxNdegThird P ^ 6 := by
    calc 1024 * maxApproxNdegThird P ^ 6 = 1024 * 1 * maxApproxNdegThird P ^ 6 := by ring
      _ ≤ 1024 * k * maxApproxNdegThird P ^ 6 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1024 hk)
  exact hsharp.trans (max_le h1 h2)

/-- **Theorem `thm:hypergraph`** (real-exponent form):
`M(P) ≥ (n / (1024 * k))^(1 / 6)` for every non-constant `k`-uniform hypergraph property `P`. -/
theorem hypergraph_property_rpow_lower_bound {n k : ℕ} (hk : 1 ≤ k)
    {P : BooleanFunction (n.choose k)} (hP : IsHypergraphProperty n k P)
    (hnc : ¬ Function.IsConst P) :
    ((n : ℝ) / (1024 * (k : ℝ))) ^ ((1 : ℝ) / 6) ≤ (maxApproxNdegThird P : ℝ) := by
  have hnat := (hypergraph_property_lower_bound hk hP hnc).2
  have hkpos : (0 : ℝ) < 1024 * (k : ℝ) := by positivity
  have hdiv : (n : ℝ) / (1024 * (k : ℝ)) ≤ (maxApproxNdegThird P : ℝ) ^ (6 : ℕ) := by
    rw [div_le_iff₀ hkpos]
    have hR : (n : ℝ) ≤ 1024 * (k : ℝ) * (maxApproxNdegThird P : ℝ) ^ (6 : ℕ) := by
      exact_mod_cast hnat
    linarith
  have hpow := Real.rpow_le_rpow (by positivity) hdiv (show (0 : ℝ) ≤ 1 / 6 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
  norm_num at hpow
  exact hpow

/-- **Theorem `thm:hypergraph`** (decision-tree complexity corollary): for every fixed `k ≥ 1` and
every non-constant `k`-uniform hypergraph property `P`,
`D(P) ≤ (1024 * k)^k * M(P)^(6 * k)` (Conjecture `approx_ndeg_conjecture` for fixed `k`). -/
theorem hypergraph_property_complexity_bound {n k : ℕ} (hk : 1 ≤ k)
    {P : BooleanFunction (n.choose k)} (hP : IsHypergraphProperty n k P)
    (hnc : ¬ Function.IsConst P) :
    complexity P ≤ (1024 * k) ^ k * maxApproxNdegThird P ^ (6 * k) := by
  have hn := (hypergraph_property_lower_bound hk hP hnc).2
  have hD : complexity P ≤ n.choose k := by
    simpa [Fintype.card_fin] using complexity_le_card P
  calc complexity P ≤ n.choose k := hD
    _ ≤ n ^ k := choose_le_pow n k
    _ ≤ (1024 * k * maxApproxNdegThird P ^ 6) ^ k := Nat.pow_le_pow_left hn k
    _ = (1024 * k) ^ k * maxApproxNdegThird P ^ (6 * k) := by rw [mul_pow, ← pow_mul]

/-- General error parameter `ε ∈ (0, 1)` version of Theorem `thm:hypergraph`. -/
theorem hypergraph_property_lower_bound_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n k : ℕ}, 1 ≤ k → ∀ (P : BooleanFunction (n.choose k)),
      IsHypergraphProperty n k P → ¬ Function.IsConst P →
        n ≤ C * k * maxApproxNdeg ε P ^ 6 := by
  obtain ⟨c, hcpos, _, hcamp⟩ := exists_amp_const hε0 hε1
  refine ⟨1024 * c ^ 6, by positivity, fun {n k} hk P hP hnc => ?_⟩
  have h3 := (hypergraph_property_lower_bound hk hP hnc).2
  calc n ≤ 1024 * k * maxApproxNdegThird P ^ 6 := h3
    _ ≤ 1024 * k * (c * maxApproxNdeg ε P) ^ 6 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hcamp P) 6)
    _ = 1024 * c ^ 6 * k * maxApproxNdeg ε P ^ 6 := by ring

/-! ### Graph properties on `SimpleGraph (Fin n)` (Corollary `graph_property_result`) -/

/-- A graph property on `n` vertices is a Boolean predicate on `SimpleGraph (Fin n)` invariant
under graph isomorphism (`≃g`). -/
@[expose] def IsGraphProperty (n : ℕ) (P : SimpleGraph (Fin n) → Bool) : Prop :=
  ∀ G₁ G₂ : SimpleGraph (Fin n), Nonempty (G₁ ≃g G₂) → P G₁ = P G₂

/-- Decode a bitstring indexed by `Fin (n.choose 2)` into a `SimpleGraph (Fin n)` whose edges
correspond to the `true` entries under `hyperedgeEquiv n 2`. -/
@[expose] noncomputable def graphOfBits {n : ℕ} (x : BitString (n.choose 2)) :
    SimpleGraph (Fin n) where
  Adj u v := ∃ hne : u ≠ v, x (hyperedgeEquiv n 2 ⟨{u, v}, card_pair hne⟩) = true
  symm := ⟨by
    rintro u v ⟨hne, hx⟩
    refine ⟨hne.symm, ?_⟩
    have hpair : (⟨{v, u}, card_pair hne.symm⟩ : Hyperedge n 2) = ⟨{u, v}, card_pair hne⟩ :=
      Subtype.ext (Finset.pair_comm v u)
    rwa [hpair]⟩
  loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩

/-- Boolean function `BitString (n.choose 2) → Bool` representing a graph property `P`. -/
@[expose] noncomputable def graphBoolFunc {n : ℕ} (P : SimpleGraph (Fin n) → Bool) :
    BooleanFunction (n.choose 2) :=
  fun x => P (graphOfBits x)

/-- `graphOfBits` is surjective onto `SimpleGraph (Fin n)`. -/
theorem graphOfBits_surjective (n : ℕ) : Function.Surjective (@graphOfBits n) := by
  classical
  intro G
  let x : BitString (n.choose 2) := fun idx =>
    decide (∃ u v : Fin n, u ≠ v ∧
      ((hyperedgeEquiv n 2).symm idx).1 = {u, v} ∧ G.Adj u v)
  refine ⟨x, ?_⟩
  ext u v
  simp only [graphOfBits, x, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, u', v', _, heq, hadj⟩
    have hsymm : ((hyperedgeEquiv n 2).symm
        (hyperedgeEquiv n 2 ⟨{u, v}, card_pair hne⟩)).1 = {u, v} :=
      congrArg Subtype.val ((hyperedgeEquiv n 2).symm_apply_apply _)
    rw [hsymm] at heq
    have hu_mem : u ∈ ({u', v'} : Finset (Fin n)) := heq ▸ mem_insert_self u {v}
    have hv_mem : v ∈ ({u', v'} : Finset (Fin n)) :=
      heq ▸ mem_insert_of_mem (mem_singleton_self v)
    simp only [mem_insert, mem_singleton] at hu_mem hv_mem
    rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
    · exact absurd rfl hne
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl hne
  · intro hadj
    refine ⟨hadj.ne, u, v, hadj.ne, ?_, hadj⟩
    exact congrArg Subtype.val ((hyperedgeEquiv n 2).symm_apply_apply _)

/-- Every graph property induces a `2`-uniform hypergraph property on `BitString (n.choose 2)`. -/
theorem isHypergraphProperty_graphBoolFunc {n : ℕ} {P : SimpleGraph (Fin n) → Bool}
    (hP : IsGraphProperty n P) : IsHypergraphProperty n 2 (graphBoolFunc P) := by
  intro π x
  apply hP (graphOfBits (permuteBits n 2 π x)) (graphOfBits x)
  refine ⟨⟨π⁻¹, ?_⟩⟩
  intro u v
  simp only [graphOfBits, permuteBits]
  constructor
  · rintro ⟨hne', hx⟩
    have hne : u ≠ v := fun h => hne' (congrArg (⇑π⁻¹) h)
    refine ⟨hne, ?_⟩
    have hsymm : (hyperedgeEquiv n 2).symm (hyperedgeEquiv n 2 ⟨{u, v}, card_pair hne⟩) =
        ⟨{u, v}, card_pair hne⟩ := (hyperedgeEquiv n 2).symm_apply_apply _
    have hpe : permuteHyperedge π⁻¹ ⟨{u, v}, card_pair hne⟩ = ⟨{π⁻¹ u, π⁻¹ v}, card_pair hne'⟩ :=
      Subtype.ext (by ext w; simp [permuteHyperedge])
    rwa [hsymm, hpe]
  · rintro ⟨hne, hx⟩
    have hne' : π⁻¹ u ≠ π⁻¹ v := fun h => hne (π⁻¹.injective h)
    refine ⟨hne', ?_⟩
    have hsymm : (hyperedgeEquiv n 2).symm (hyperedgeEquiv n 2 ⟨{u, v}, card_pair hne⟩) =
        ⟨{u, v}, card_pair hne⟩ := (hyperedgeEquiv n 2).symm_apply_apply _
    have hpe : permuteHyperedge π⁻¹ ⟨{u, v}, card_pair hne⟩ = ⟨{π⁻¹ u, π⁻¹ v}, card_pair hne'⟩ :=
      Subtype.ext (by ext w; simp [permuteHyperedge])
    rwa [hsymm, hpe] at hx

/-- **Corollary `graph_property_result`**: for every non-constant graph property
`P : SimpleGraph (Fin n) → Bool`,
- `n ≤ 1024 * M(P)⁶`,
- `(n / 1024)^(1 / 6) ≤ M(P)`, and
- `D(P) ≤ 1024² * M(P)¹²`. -/
theorem graph_property_lower_bound {n : ℕ} {P : SimpleGraph (Fin n) → Bool}
    (hP : IsGraphProperty n P) (hnc : ∃ G₁ G₂ : SimpleGraph (Fin n), P G₁ ≠ P G₂) :
    n ≤ 1024 * maxApproxNdegThird (graphBoolFunc P) ^ 6 ∧
      ((n : ℝ) / 1024) ^ ((1 : ℝ) / 6) ≤ (maxApproxNdegThird (graphBoolFunc P) : ℝ) ∧
      complexity (graphBoolFunc P) ≤ 1024 ^ 2 * maxApproxNdegThird (graphBoolFunc P) ^ 12 := by
  have hnc_f : ¬ Function.IsConst (graphBoolFunc P) := by
    obtain ⟨G₁, G₂, hne⟩ := hnc
    obtain ⟨x₁, rfl⟩ := graphOfBits_surjective n G₁
    obtain ⟨x₂, rfl⟩ := graphOfBits_surjective n G₂
    exact fun hc => hne (hc x₁ x₂)
  have hhyp : IsHypergraphProperty n 2 (graphBoolFunc P) := isHypergraphProperty_graphBoolFunc hP
  have hsharp := (hypergraph_property_lower_bound (by norm_num : 1 ≤ 2) hhyp hnc_f).1
  have hM1 : 1 ≤ maxApproxNdegThird (graphBoolFunc P) :=
    (one_le_approxNdeg_of_not_isConst (by norm_num) (by norm_num) hnc_f).trans (le_max_left _ _)
  have hM2_le : maxApproxNdegThird (graphBoolFunc P) ^ 2 ≤
      maxApproxNdegThird (graphBoolFunc P) ^ 6 :=
    Nat.pow_le_pow_right hM1 (by omega)
  have hn_le : n ≤ 1024 * maxApproxNdegThird (graphBoolFunc P) ^ 6 := by
    have h1 : 16 * 2 * maxApproxNdegThird (graphBoolFunc P) ^ 2 ≤
        1024 * maxApproxNdegThird (graphBoolFunc P) ^ 6 := by
      calc 16 * 2 * maxApproxNdegThird (graphBoolFunc P) ^ 2
          ≤ 1024 * maxApproxNdegThird (graphBoolFunc P) ^ 2 := by omega
        _ ≤ 1024 * maxApproxNdegThird (graphBoolFunc P) ^ 6 := Nat.mul_le_mul_left 1024 hM2_le
    exact hsharp.trans (max_le h1 le_rfl)
  refine ⟨hn_le, ?_, ?_⟩
  · have hdiv : (n : ℝ) / 1024 ≤ (maxApproxNdegThird (graphBoolFunc P) : ℝ) ^ (6 : ℕ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1024)]
      have hR : (n : ℝ) ≤ 1024 * (maxApproxNdegThird (graphBoolFunc P) : ℝ) ^ (6 : ℕ) := by
        exact_mod_cast hn_le
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hdiv (show (0 : ℝ) ≤ 1 / 6 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
    norm_num at hpow
    exact hpow
  · have hD : complexity (graphBoolFunc P) ≤ n.choose 2 := by
      simpa [Fintype.card_fin] using complexity_le_card (graphBoolFunc P)
    calc complexity (graphBoolFunc P) ≤ n.choose 2 := hD
      _ ≤ n ^ 2 := choose_le_pow n 2
      _ ≤ (1024 * maxApproxNdegThird (graphBoolFunc P) ^ 6) ^ 2 := Nat.pow_le_pow_left hn_le 2
      _ = 1024 ^ 2 * maxApproxNdegThird (graphBoolFunc P) ^ 12 := by ring

/-! ### Unconditional non-degenerate joint non-vacuity witnesses -/

/-- Non-vacuity witness for `IsMonotoneBool` and `IsUnateBool`: the 3-bit majority function
`MAJ₃` is monotone, unate, non-constant, and has positive approximate non-deterministic degree. -/
theorem nonvacuity_monotone_and_unate :
    ∃ f : BooleanFunction 3,
      IsMonotoneBool f ∧ IsUnateBool f ∧ ¬ Function.IsConst f ∧ 1 ≤ approxNdegThird f := by
  let maj3 : BooleanFunction 3 := fun x => decide (2 ≤ weight x)
  have hmono : IsMonotoneBool maj3 := Or.inl fun x y hxy => by
    simp only [maj3]
    have hw : weight x ≤ weight y := by
      apply card_le_card
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      have := hxy i
      rw [hi] at this
      cases hy' : y i with
      | true => rfl
      | false => rw [hy'] at this; exact absurd this (by decide : ¬ (true ≤ false))
    by_cases hx : 2 ≤ weight x
    · simp [hx, show 2 ≤ weight y by omega]
    · simp [hx]
  have hunate : IsUnateBool maj3 :=
    ⟨fun _ => false, maj3, hmono, fun x => by simp⟩
  have hnc : ¬ Function.IsConst maj3 := fun hc => by
    have h0 : maj3 (botBit 3) = false := by decide
    have h1 : maj3 (topBit 3) = true := by decide
    have := hc (botBit 3) (topBit 3)
    rw [h0, h1] at this
    exact Bool.noConfusion this
  exact ⟨maj3, hmono, hunate, hnc,
    one_le_approxNdeg_of_not_isConst (by norm_num) (by norm_num) hnc⟩

/-- Non-vacuity witness for `IsZebra` and `alt`: `NOR₃` is a non-constant zebra function
with alternation number `1`. -/
theorem nonvacuity_zebra :
    ∃ f : BooleanFunction 3, IsZebra f ∧ alt f = 1 ∧ ¬ Function.IsConst f := by
  have hiff : ∀ z : BitString 3, norFunc 3 z = true ↔ weight z = 0 := fun z => by
    rw [norFunc_eq_true_iff, weight, Finset.card_eq_zero]
    constructor
    · intro h
      ext i; simp [congrFun h i]
    · intro h
      funext i
      by_contra hne
      have ht : z i = true := Bool.eq_true_of_not_eq_false hne
      have : i ∈ univ.filter fun j => z j = true := mem_filter.2 ⟨mem_univ i, ht⟩
      rw [h] at this
      exact notMem_empty i this
  have hsym : (norFunc 3).IsSymmetric := by
    intro x y hxy
    cases hx : norFunc 3 x <;> cases hy : norFunc 3 y
    · rfl
    · have := (hiff y).1 hy
      rw [← hxy] at this; rw [(hiff x).2 this] at hx; exact Bool.noConfusion hx
    · have := (hiff x).1 hx
      rw [hxy] at this; rw [(hiff y).2 this] at hy; exact Bool.noConfusion hy
    · rfl
  have hz : IsZebra (norFunc 3) := isZebra_of_isSymmetric hsym
  have hnc : ¬ Function.IsConst (norFunc 3) := fun hc => by
    have h0 : norFunc 3 (botBit 3) = true := norFunc_botBit 3
    have h1 : norFunc 3 (topBit 3) = false := by
      cases h : norFunc 3 (topBit 3) with
      | false => rfl
      | true =>
        have := congrFun ((norFunc_eq_true_iff (topBit 3)).1 h) ⟨0, by omega⟩
        exact Bool.noConfusion this
    have := hc (botBit 3) (topBit 3)
    rw [h0, h1] at this
    exact Bool.noConfusion this
  have halt : alt (norFunc 3) = 1 := by
    let D : ℕ → Bool := fun k => decide (k = 0)
    have hD : ∀ x : BitString 3, D (weight x) = norFunc 3 x := by
      intro x
      simp only [D]
      cases h : norFunc 3 x with
      | true => simp [(hiff x).1 h]
      | false =>
        have hne : weight x ≠ 0 := fun hw => by
          rw [(hiff x).2 hw] at h; exact Bool.noConfusion h
        simp [hne]
    rw [alt_eq_card_transitions_of_isSymmetric fun x => (hD x).symm]
    decide
  exact ⟨norFunc 3, hz, halt, hnc⟩

/-- Non-vacuity witness for `IsMinimalDNF`, `IsReadK`, `dnfSize`, and `dnfMaxWidth`: the 3-bit
read-once DNF `x₀ ∨ (x₁ ∧ x₂)` is minimal, read-1, has size 2, width 2, and is non-constant. -/
theorem nonvacuity_readK_dnf :
    ∃ φ : DNF (Fin 3),
      IsMinimalDNF φ ∧ IsReadK 1 φ ∧ dnfSize φ = 2 ∧ dnfMaxWidth φ = 2 ∧
        ¬ Function.IsConst (fun x => φ.eval x) := by
  let φ : DNF (Fin 3) := [[(⟨0, by omega⟩, true)], [(⟨1, by omega⟩, true), (⟨2, by omega⟩, true)]]
  refine ⟨φ, ?_, ?_, rfl, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> decide
    · intro idx
      fin_cases idx
      · refine ⟨fun i => decide (i.1 = 0), by decide, fun j hj => ?_⟩
        fin_cases j
        · exact absurd rfl hj
        · decide
      · refine ⟨fun i => decide (i.1 ≠ 0), by decide, fun j hj => ?_⟩
        fin_cases j
        · decide
        · exact absurd rfl hj
    · intro idx l hl
      fin_cases idx
      · have hl' : l = (⟨0, by omega⟩, true) := by simpa [φ] using hl
        rw [hl']
        exact ⟨botBit 3, by decide, by decide⟩
      · have hl' : l = (⟨1, by omega⟩, true) ∨ l = (⟨2, by omega⟩, true) := by simpa [φ] using hl
        rcases hl' with rfl | rfl
        · exact ⟨fun i => decide (i.1 = 2), by decide, by decide⟩
        · exact ⟨fun i => decide (i.1 = 1), by decide, by decide⟩
  · intro i
    fin_cases i
    · have h : (univ.filter fun idx : Fin φ.length => (⟨0, by omega⟩ : Fin 3) ∈ termVars φ[idx]) =
          {⟨0, by simp [φ]⟩} := by
        ext idx; fin_cases idx <;> decide
      rw [h, card_singleton]
    · have h : (univ.filter fun idx : Fin φ.length => (⟨1, by omega⟩ : Fin 3) ∈ termVars φ[idx]) =
          {⟨1, by simp [φ]⟩} := by
        ext idx; fin_cases idx <;> decide
      rw [h, card_singleton]
    · have h : (univ.filter fun idx : Fin φ.length => (⟨2, by omega⟩ : Fin 3) ∈ termVars φ[idx]) =
          {⟨1, by simp [φ]⟩} := by
        ext idx; fin_cases idx <;> decide
      rw [h, card_singleton]
  · simp [φ, dnfMaxWidth_cons, dnfMaxWidth_nil, termVars_cons, termVars_nil]
  · intro hc
    have h0 : φ.eval (botBit 3) = false := by decide
    have h1 : φ.eval (topBit 3) = true := by decide
    have heq : φ.eval (botBit 3) = φ.eval (topBit 3) := hc (botBit 3) (topBit 3)
    rw [h0, h1] at heq
    exact Bool.noConfusion heq

/-- Non-vacuity witness for `SymFormula` and `SymFormula.IsReadOnce`: the depth-2 read-once
formula `OR₂(AND₂(x₀, x₁), AND₂(x₂, x₃))` on `Fin 4` is read-once, has depth `2`, and is
non-constant. -/
theorem nonvacuity_symReadOnce :
    ∃ t : SymFormula 4, t.IsReadOnce ∧ t.depth = 2 ∧ ¬ Function.IsConst t.eval := by
  have hor_sym : (orFunc 2).IsSymmetric := by
    intro x y hxy
    have hiff : ∀ z : BitString 2, orFunc 2 z = true ↔ 0 < weight z := fun z => by
      rw [orFunc_eq_true_iff, weight, Finset.card_pos]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
      · rintro ⟨i, hi⟩; exact ⟨i, (mem_filter.1 hi).2⟩
    cases hx : orFunc 2 x <;> cases hy : orFunc 2 y
    · rfl
    · have := (hiff y).1 hy
      rw [← hxy] at this; rw [(hiff x).2 this] at hx; exact Bool.noConfusion hx
    · have := (hiff x).1 hx
      rw [hxy] at this; rw [(hiff y).2 this] at hy; exact Bool.noConfusion hy
    · rfl
  have hand_sym : (andFunc 2).IsSymmetric := by
    intro x y hxy
    have hiff : ∀ z : BitString 2, andFunc 2 z = true ↔ weight z = 2 := fun z => by
      rw [andFunc_eq_true_iff, weight]
      constructor
      · intro h
        have : (univ.filter fun j : Fin 2 => z j = true) = univ := by ext i; simp [h i]
        rw [this, card_fin]
      · intro h i
        have : (univ.filter fun j : Fin 2 => z j = true) = univ :=
          Finset.eq_univ_of_card _ (by simpa [card_fin] using h)
        have : i ∈ univ.filter fun j : Fin 2 => z j = true := by rw [this]; exact mem_univ i
        exact (mem_filter.1 this).2
    cases hx : andFunc 2 x <;> cases hy : andFunc 2 y
    · rfl
    · have := (hiff y).1 hy
      rw [← hxy] at this; rw [(hiff x).2 this] at hx; exact Bool.noConfusion hx
    · have := (hiff x).1 hx
      rw [hxy] at this; rw [(hiff y).2 this] at hy; exact Bool.noConfusion hy
    · rfl
  let c0 : SymFormula 4 := SymFormula.gate (andFunc 2) hand_sym
    (fun j => if j.1 = 0 then SymFormula.var ⟨0, by omega⟩ false
      else SymFormula.var ⟨1, by omega⟩ false)
  let c1 : SymFormula 4 := SymFormula.gate (andFunc 2) hand_sym
    (fun j => if j.1 = 0 then SymFormula.var ⟨2, by omega⟩ false
      else SymFormula.var ⟨3, by omega⟩ false)
  let t : SymFormula 4 := SymFormula.gate (orFunc 2) hor_sym (fun j => if j.1 = 0 then c0 else c1)
  have hc0_vars : c0.vars = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i
    simp only [c0, SymFormula.vars_gate, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨j, hj⟩
      fin_cases j <;> simp_all [SymFormula.vars_var]
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, by simp [SymFormula.vars_var]⟩
      · exact ⟨⟨1, by omega⟩, by simp [SymFormula.vars_var]⟩
  have hc1_vars : c1.vars = {⟨2, by omega⟩, ⟨3, by omega⟩} := by
    ext i
    simp only [c1, SymFormula.vars_gate, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨j, hj⟩
      fin_cases j <;> simp_all [SymFormula.vars_var]
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, by simp [SymFormula.vars_var]⟩
      · exact ⟨⟨1, by omega⟩, by simp [SymFormula.vars_var]⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · refine SymFormula.isReadOnce_gate (fun j => ?_) (fun i j hij => ?_)
    · fin_cases j
      · refine SymFormula.isReadOnce_gate
          (fun a => by fin_cases a <;> exact SymFormula.isReadOnce_var _ _) (fun a b hab => ?_)
        fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · simp [SymFormula.vars_var]
        · simp [SymFormula.vars_var]
        · exact absurd rfl hab
      · refine SymFormula.isReadOnce_gate
          (fun a => by fin_cases a <;> exact SymFormula.isReadOnce_var _ _) (fun a b hab => ?_)
        fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · simp [SymFormula.vars_var]
        · simp [SymFormula.vars_var]
        · exact absurd rfl hab
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change Disjoint c0.vars c1.vars
        rw [hc0_vars, hc1_vars]; decide
      · change Disjoint c1.vars c0.vars
        rw [hc0_vars, hc1_vars]; decide
      · exact absurd rfl hij
  · have hc0d : c0.depth = 1 := by
      have : (univ : Finset (Fin 2)).sup (fun j =>
          (if j.1 = 0 then SymFormula.var (n := 4) ⟨0, by omega⟩ false
           else SymFormula.var ⟨1, by omega⟩ false).depth) = 0 := by
        apply Nat.le_zero.1
        refine Finset.sup_le fun j _ => ?_
        fin_cases j <;> simp [SymFormula.depth_var]
      rw [show c0.depth = 1 + _ from SymFormula.depth_gate _ _ _, this]
    have hc1d : c1.depth = 1 := by
      have : (univ : Finset (Fin 2)).sup (fun j =>
          (if j.1 = 0 then SymFormula.var (n := 4) ⟨2, by omega⟩ false
           else SymFormula.var ⟨3, by omega⟩ false).depth) = 0 := by
        apply Nat.le_zero.1
        refine Finset.sup_le fun j _ => ?_
        fin_cases j <;> simp [SymFormula.depth_var]
      rw [show c1.depth = 1 + _ from SymFormula.depth_gate _ _ _, this]
    have hsup : (univ : Finset (Fin 2)).sup (fun j => (if j.1 = 0 then c0 else c1).depth) = 1 := by
      apply le_antisymm
      · refine Finset.sup_le fun j _ => ?_
        fin_cases j <;> simp [hc0d, hc1d]
      · exact (by simp [hc0d] : 1 ≤ (if (⟨0, by omega⟩ : Fin 2).1 = 0 then c0 else c1).depth).trans
          (Finset.le_sup (f := fun j : Fin 2 => (if j.1 = 0 then c0 else c1).depth) (mem_univ _))
    rw [show t.depth = 1 + _ from SymFormula.depth_gate _ _ _, hsup]
  · intro hc
    have h0 : t.eval (botBit 4) = false := by
      cases h : t.eval (botBit 4) with
      | false => rfl
      | true =>
        simp only [t, SymFormula.eval_gate, orFunc_eq_true_iff] at h
        obtain ⟨j, hj⟩ := h
        fin_cases j
        · simp only [↓reduceIte, c0, SymFormula.eval_gate, andFunc_eq_true_iff] at hj
          have := hj ⟨0, by omega⟩
          simp [SymFormula.eval_var] at this
        · simp only [one_ne_zero, ↓reduceIte, c1, SymFormula.eval_gate,
            andFunc_eq_true_iff] at hj
          have := hj ⟨0, by omega⟩
          simp [SymFormula.eval_var] at this
    have h1 : t.eval (topBit 4) = true := by
      simp only [t, SymFormula.eval_gate, orFunc_eq_true_iff]
      refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [↓reduceIte, c0, SymFormula.eval_gate, andFunc_eq_true_iff]
      intro j
      fin_cases j <;> simp [SymFormula.eval_var]
    have := hc (botBit 4) (topBit 4)
    rw [h0, h1] at this
    exact Bool.noConfusion this

/-- Non-vacuity witness for `IsGraphProperty` and `IsHypergraphProperty`: the non-empty-graph
property on `3` vertices is a non-constant graph property (and `2`-uniform hypergraph property). -/
theorem nonvacuity_graph_property :
    ∃ P : SimpleGraph (Fin 3) → Bool,
      IsGraphProperty 3 P ∧
      (∃ G₁ G₂ : SimpleGraph (Fin 3), P G₁ ≠ P G₂) ∧
      IsHypergraphProperty 3 2 (graphBoolFunc P) := by
  classical
  let P : SimpleGraph (Fin 3) → Bool := fun G => decide (∃ u v : Fin 3, G.Adj u v)
  have hP : IsGraphProperty 3 P := by
    intro G₁ G₂ ⟨e⟩
    simp only [P]
    have hiff : (∃ u v : Fin 3, G₁.Adj u v) ↔ (∃ u v : Fin 3, G₂.Adj u v) :=
      ⟨fun ⟨u, v, h⟩ => ⟨e u, e v, e.map_rel_iff.2 h⟩,
       fun ⟨u, v, h⟩ => ⟨e.symm u, e.symm v, e.symm.map_rel_iff.2 h⟩⟩
    by_cases h1 : ∃ u v : Fin 3, G₁.Adj u v
    · simp [h1, hiff.1 h1]
    · have h2 : ¬ ∃ u v : Fin 3, G₂.Adj u v := fun h => h1 (hiff.2 h)
      simp [h1, h2]
  have hnc : ∃ G₁ G₂ : SimpleGraph (Fin 3), P G₁ ≠ P G₂ := by
    refine ⟨⊥, ⊤, ?_⟩
    have h0 : P ⊥ = false := by simp [P]
    have h1 : P ⊤ = true := by
      simp only [P, decide_eq_true_eq]
      exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide⟩
    rw [h0, h1]
    decide
  exact ⟨P, hP, hnc, isHypergraphProperty_graphBoolFunc hP⟩

end Papers.arxiv_2605_23336

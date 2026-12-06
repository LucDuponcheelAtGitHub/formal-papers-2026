module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Hanfeng Li, Ruiwen Li, "On the
   denseness of distal points", arXiv:2607.26446v1, https://arxiv.org/abs/2607.26446v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2607_26446.IPStarRecurrence

import PaperLib.Dynamics.Minimal.Equicontinuous.Coalescence
import PaperLib.Topology.Algebra.Group.BohrTopology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.Completion
import TauCeti.RepresentationTheory.Compact.RepresentativeDensity
import TauCeti.RepresentationTheory.Compact.UnitaryModel

/-!
# Section 3: Denseness of Almost Automorphic Points and Maximally Almost Periodic Groups

This module formalizes Section 3 and Theorem 1.3 of Su Gao, Hanfeng Li, and Ruiwen Li, *On the
denseness of distal points* (`arXiv:2607.26446v1`), under standard Lean axioms:

- **Difference sets, $\Delta^*$-sets, and T$\Delta^*$-sets**: containment of a $\Delta$-set inside
  every IP-set (`IsIPSet.exists_isDeltaSet_subset`), $\Delta^* \Rightarrow \mathrm{IP}^*$
  (`IsDeltaStarSet.isIPStarSet`), Ramsey property of $\Delta$-sets (`IsDeltaSet.ramsey`), filter
  structure of $\Delta^*$-sets (`deltaStarFilter`), and Boolean algebra closure of
  `IsTDeltaStarSet`.
- **Characterizations of almost automorphic points**: equivalence between $\Delta^*$-recurrence
  and almost automorphy on compact metrizable systems
  (`isDeltaStarRecurrentPt_iff_isAlmostAutomorphicPt`), distality of almost automorphic points
  (`IsAlmostAutomorphicPt.isDistalPoint`), and characterization in the Bernoulli shift via
  `IsTDeltaStarSet` (`bernoulliShift_isDeltaStarRecurrentPt_iff_isTDeltaStarSet`,
  `bernoulliShift_isAlmostAutomorphicPt_iff_isTDeltaStarSet`).
- **Maximally almost periodic (MAP) groups and left-invariant metrics**: MAP property of discrete
  abelian groups (`isMAP_of_commGroup_discrete`) and discrete residually finite groups
  (`isMAP_of_residuallyFinite`), T$\Delta^*$-property of $\tau_d$-clopen sets under a totally
  bounded left-invariant metric (`isTDeltaStarSet_of_isClopen_leftInvariantMetric`), Flor's
  equicontinuous factor separation for almost automorphic points, and the equivalence between
  `IsMAP G`, existence of a totally bounded left-invariant metric on $G$, and denseness of almost
  automorphic points in $(2^G, G)$ (`thm_sec3_map_tfae`, `dense_isAlmostAutomorphicPt_iff_isMAP`).
-/

public section

open Filter Topology
open scoped Cardinal Uniformity

namespace Papers.arxiv_2607_26446

universe u v

/-! ### Section 3.1: $\Delta$-Sets, $\Delta^*$-Sets, Ramsey Property, and T$\Delta^*$-Sets -/

private theorem exists_finNonemptyProd_eq_inv_mul {G : Type u} [Group G] (f : ℕ → G) :
    let h : ℕ → G := fun n ↦ Nat.rec 1 (fun k acc ↦ acc * f k) n
    ∀ (d n : ℕ),
      ∃ α : FinNonemptyNat,
        (∀ j ∈ α.1, n ≤ j) ∧ finNonemptyProd f α = (h n)⁻¹ * h (n + d + 1) := by
  intro h d
  induction d with
  | zero =>
    intro n
    refine ⟨finSingleton n, fun j hj ↦ by simp at hj; omega, ?_⟩
    have hsucc : h (n + 1) = h n * f n := rfl
    rw [finNonemptyProd_finSingleton, Nat.add_zero, hsucc, inv_mul_cancel_left]
  | succ d ih =>
    intro n
    obtain ⟨α, hle, hprod⟩ := ih (n + 1)
    let α' : FinNonemptyNat := ⟨insert n α.1, Finset.insert_nonempty n α.1⟩
    have hn_not : n ∉ α.1 := fun hn ↦ by have := hle n hn; omega
    have hsort : α'.1.sort (· ≤ ·) = n :: α.1.sort (· ≤ ·) :=
      Finset.sort_insert (· ≤ ·) (fun j hj ↦ by have := hle j hj; omega) hn_not
    have hne : α.1.sort (· ≤ ·) ≠ [] := finNonempty_sort_ne_nil α
    cases hl : α.1.sort (· ≤ ·) with
    | nil => exact absurd hl hne
    | cons i is =>
      have hsort' : α'.1.sort (· ≤ ·) = n :: i :: is := hsort.trans (congrArg (n :: ·) hl)
      refine ⟨α', fun j hj ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hj with rfl | hjα
        · exact le_rfl
        · exact Nat.le_of_succ_le (hle j hjα)
      · rw [finNonemptyProd_eq_of_sort_eq_cons f hsort', List.map_cons, semigroupConsProd_cons,
          ← finNonemptyProd_eq_of_sort_eq_cons f hl, hprod]
        have hidx : n + 1 + d + 1 = n + (d + 1) + 1 := by omega
        have hcancel : f n * (h (n + 1))⁻¹ = (h n)⁻¹ := by
          change f n * (h n * f n)⁻¹ = (h n)⁻¹
          rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
        rw [hidx, ← mul_assoc, hcancel]

/-- **Every IP-set contains a $\Delta$-set**: for any IP-set $S$ on a group $G$, there exists a
$\Delta$-set $A \subseteq S$. -/
theorem IsIPSet.exists_isDeltaSet_subset {G : Type u} [Group G] {S : Set G} (hS : IsIPSet S) :
    ∃ A : Set G, IsDeltaSet A ∧ A ⊆ S := by
  obtain ⟨x, hx, rfl⟩ := isIPSet_iff.mp hS
  rw [isIPSystem_iff] at hx
  let f : ℕ → G := fun n ↦ x (finSingleton n)
  let h : ℕ → G := fun n ↦ Nat.rec 1 (fun k acc ↦ acc * f k) n
  refine ⟨{y : G | ∃ n m : ℕ, n < m ∧ y = (h n)⁻¹ * h m}, isDeltaSet_iff.mpr ⟨h, rfl⟩, ?_⟩
  rintro _ ⟨n, m, hnm, rfl⟩
  obtain ⟨α, -, hprod⟩ := exists_finNonemptyProd_eq_inv_mul f (m - n - 1) n
  have hm : n + (m - n - 1) + 1 = m := by omega
  rw [hm] at hprod
  exact ⟨α, (hx α).trans hprod⟩

/-- **Every $\Delta^*$-set is an IP\*-set**. -/
theorem IsDeltaStarSet.isIPStarSet {G : Type u} [Group G] {S : Set G} (hS : IsDeltaStarSet S) :
    IsIPStarSet S := by
  refine isIPStarSet_iff.mpr fun A hA ↦ ?_
  obtain ⟨D, hD, hDA⟩ := hA.exists_isDeltaSet_subset
  obtain ⟨g, hgS, hgD⟩ := isDeltaStarSet_iff.mp hS D hD
  exact ⟨g, hgS, hDA hgD⟩

/-- Every $\Delta^*$-set in a group $G$ contains the identity element $1$. -/
theorem IsDeltaStarSet.one_mem {G : Type u} [Group G] {S : Set G} (hS : IsDeltaStarSet S) :
    (1 : G) ∈ S :=
  hS.isIPStarSet.one_mem

/-- Every $\Delta^*$-set in a group $G$ is nonempty. -/
theorem IsDeltaStarSet.nonempty {G : Type u} [Group G] {S : Set G} (hS : IsDeltaStarSet S) :
    S.Nonempty :=
  ⟨1, hS.one_mem⟩

/-- The empty set is not a $\Delta^*$-set in any group $G$. -/
theorem not_isDeltaStarSet_empty {G : Type u} [Group G] : ¬ IsDeltaStarSet (∅ : Set G) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- Every T$\Delta^*$-set in a group $G$ is a TIP*-set. -/
theorem IsTDeltaStarSet.isTIPStarSet {G : Type u} [Group G] {S : Set G}
    (hS : IsTDeltaStarSet S) : IsTIPStarSet S := by
  rw [isTDeltaStarSet_iff] at hS
  exact isTIPStarSet_iff.mpr fun g ↦
    (hS g).imp IsDeltaStarSet.isIPStarSet IsDeltaStarSet.isIPStarSet

/-- Every $\Delta^*$-recurrent point is IP*-recurrent. -/
theorem IsDeltaStarRecurrentPt.isIPStarRecurrentPt {G : Type u} {X : Type v} [Group G]
    [TopologicalSpace X] [SMul G X] {x : X} (hx : IsDeltaStarRecurrentPt G x) :
    IsIPStarRecurrentPt G x :=
  isIPStarRecurrentPt_iff.mpr fun U hUo hxU ↦
    (isDeltaStarRecurrentPt_iff.mp hx U hUo hxU).isIPStarSet

/-- Infinite 2-coloring Ramsey theorem on pairs of $\mathbb{N}$: for any $c : \mathbb{N} \to
\mathbb{N} \to \mathrm{Bool}$, there exist a color $b$ and a strictly increasing sequence $k$
such that $c(k_i, k_j) = b$ for all $i < j$. -/
private theorem ramsey_pairs_bool (c : ℕ → ℕ → Bool) :
    ∃ (b : Bool) (k : ℕ → ℕ), StrictMono k ∧ ∀ i j : ℕ, i < j → c (k i) (k j) = b := by
  classical
  obtain ⟨𝒰, h𝒰_cof⟩ := Ultrafilter.exists_le (Filter.cofinite : Filter ℕ)
  have hgt_mem (N : ℕ) : {m : ℕ | N < m} ∈ (𝒰 : Filter ℕ) := by
    refine h𝒰_cof ?_
    change {m : ℕ | N < m}ᶜ.Finite
    have heq : {m : ℕ | N < m}ᶜ = Set.Iic N := by ext m; simp
    rw [heq]
    exact Set.finite_Iic N
  let rowCol : ℕ → Bool := fun n ↦ decide ({m : ℕ | c n m = true} ∈ (𝒰 : Filter ℕ))
  have hrow_mem (n : ℕ) : {m : ℕ | c n m = rowCol n} ∈ (𝒰 : Filter ℕ) := by
    by_cases h : {m : ℕ | c n m = true} ∈ (𝒰 : Filter ℕ)
    · have hb : rowCol n = true := decide_eq_true h
      rwa [hb]
    · have hb : rowCol n = false := decide_eq_false h
      rw [hb]
      have hc : {m : ℕ | c n m = true}ᶜ ∈ (𝒰 : Filter ℕ) :=
        Ultrafilter.compl_mem_iff_notMem.mpr h
      have hset : ({m : ℕ | c n m = false} : Set ℕ) = {m : ℕ | c n m = true}ᶜ := by
        ext m; simp
      rwa [hset]
  let b : Bool := decide ({n : ℕ | rowCol n = true} ∈ (𝒰 : Filter ℕ))
  have hb_mem : {n : ℕ | rowCol n = b} ∈ (𝒰 : Filter ℕ) := by
    by_cases h : {n : ℕ | rowCol n = true} ∈ (𝒰 : Filter ℕ)
    · have hb : b = true := decide_eq_true h
      rwa [hb]
    · have hb : b = false := decide_eq_false h
      rw [hb]
      have hc : {n : ℕ | rowCol n = true}ᶜ ∈ (𝒰 : Filter ℕ) :=
        Ultrafilter.compl_mem_iff_notMem.mpr h
      have hset : ({n : ℕ | rowCol n = false} : Set ℕ) = {n : ℕ | rowCol n = true}ᶜ := by
        ext n; simp
      rwa [hset]
  let GoodL (l : List ℕ) : Prop := ∀ x ∈ l, rowCol x = b
  have hstep (l : List ℕ) : ∃ m : ℕ,
      (GoodL l → ∀ x ∈ l, c x m = b) ∧ (∀ x ∈ l, x < m) ∧ rowCol m = b := by
    by_cases hgood : GoodL l
    · let S₁ : Set ℕ := ⋂ x ∈ l.toFinset, {m : ℕ | x < m}
      let S₂ : Set ℕ := ⋂ x ∈ l.toFinset, {m : ℕ | c x m = b}
      have hS₁ : S₁ ∈ (𝒰 : Filter ℕ) :=
        (Filter.biInter_finset_mem l.toFinset).mpr fun x _ ↦ hgt_mem x
      have hS₂ : S₂ ∈ (𝒰 : Filter ℕ) := by
        refine (Filter.biInter_finset_mem l.toFinset).mpr fun x hx ↦ ?_
        have hxb : rowCol x = b := hgood x (List.mem_toFinset.mp hx)
        simpa [hxb] using hrow_mem x
      obtain ⟨m, ⟨hm₁, hm₂⟩, hmb⟩ :=
        Ultrafilter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem hS₁ hS₂) hb_mem)
      exact ⟨m, fun _ x hx ↦ Set.mem_iInter₂.mp hm₂ x (List.mem_toFinset.mpr hx),
        fun x hx ↦ Set.mem_iInter₂.mp hm₁ x (List.mem_toFinset.mpr hx), hmb⟩
    · let S₁ : Set ℕ := ⋂ x ∈ l.toFinset, {m : ℕ | x < m}
      have hS₁ : S₁ ∈ (𝒰 : Filter ℕ) :=
        (Filter.biInter_finset_mem l.toFinset).mpr fun x _ ↦ hgt_mem x
      obtain ⟨m, hm₁, hmb⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hS₁ hb_mem)
      exact ⟨m, fun hg ↦ absurd hg hgood,
        fun x hx ↦ Set.mem_iInter₂.mp hm₁ x (List.mem_toFinset.mpr hx), hmb⟩
  let pick (l : List ℕ) : ℕ := Classical.choose (hstep l)
  have hpick (l : List ℕ) := Classical.choose_spec (hstep l)
  let nextL (l : List ℕ) : List ℕ := l ++ [pick l]
  let chains : ℕ → List ℕ := fun r ↦ nextL^[r] []
  have hchains_succ (r : ℕ) : chains (r + 1) = chains r ++ [pick (chains r)] :=
    Function.iterate_succ_apply' nextL r []
  have hgood_chains : ∀ r : ℕ, GoodL (chains r) := by
    intro r
    induction r with
    | zero => intro x hx; simp [chains] at hx
    | succ r ih =>
      rw [hchains_succ]
      intro x hx
      rcases List.mem_append.mp hx with hxl | hxm
      · exact ih x hxl
      · rw [List.mem_singleton] at hxm
        subst hxm
        exact (hpick (chains r)).2.2
  have hpref : ∀ {i j : ℕ}, i ≤ j → chains i <+: chains j := by
    intro i j hij
    induction hij with
    | refl => exact List.prefix_rfl
    | @step r _ ih =>
      refine ih.trans ?_
      rw [hchains_succ]
      exact ⟨[_], rfl⟩
  let k : ℕ → ℕ := fun i ↦ pick (chains i)
  have hk_mem {i j : ℕ} (hij : i < j) : k i ∈ chains j := by
    obtain ⟨t, ht⟩ := hpref (Nat.succ_le_of_lt hij)
    rw [← ht, hchains_succ]
    simp [k]
  refine ⟨b, k, ?_, ?_⟩
  · intro i j hij
    exact (hpick (chains j)).2.1 (k i) (hk_mem hij)
  · intro i j hij
    exact (hpick (chains j)).1 (hgood_chains j) (k i) (hk_mem hij)

/-- **Ramsey property of $\Delta$-sets** (binary cover form): if a $\Delta$-set $A$ on a group $G$
is contained in $A_1 \cup A_2$, then either $A \cap A_1$ or $A \cap A_2$ contains a
$\Delta$-set. -/
theorem IsDeltaSet.exists_subset_of_subset_union {G : Type u} [Group G] {A A₁ A₂ : Set G}
    (hA : IsDeltaSet A) (hsub : A ⊆ A₁ ∪ A₂) :
    (∃ B : Set G, IsDeltaSet B ∧ B ⊆ A ∩ A₁) ∨ (∃ B : Set G, IsDeltaSet B ∧ B ⊆ A ∩ A₂) := by
  classical
  obtain ⟨g, rfl⟩ := isDeltaSet_iff.mp hA
  obtain ⟨b, k, hk_mono, hk_col⟩ :=
    ramsey_pairs_bool (fun n m ↦ decide ((g n)⁻¹ * g m ∈ A₁))
  let B : Set G := {x : G | ∃ i j : ℕ, i < j ∧ x = (g (k i))⁻¹ * g (k j)}
  have hB : IsDeltaSet B := isDeltaSet_iff.mpr ⟨g ∘ k, rfl⟩
  cases b with
  | true =>
    left
    refine ⟨B, hB, ?_⟩
    rintro _ ⟨i, j, hij, rfl⟩
    exact ⟨⟨k i, k j, hk_mono hij, rfl⟩, of_decide_eq_true (hk_col i j hij)⟩
  | false =>
    right
    refine ⟨B, hB, ?_⟩
    rintro _ ⟨i, j, hij, rfl⟩
    have hmemA : (g (k i))⁻¹ * g (k j) ∈ {x : G | ∃ n m : ℕ, n < m ∧ x = (g n)⁻¹ * g m} :=
      ⟨k i, k j, hk_mono hij, rfl⟩
    have hnot₁ : (g (k i))⁻¹ * g (k j) ∉ A₁ := of_decide_eq_false (hk_col i j hij)
    rcases hsub hmemA with h₁ | h₂
    · exact absurd h₁ hnot₁
    · exact ⟨hmemA, h₂⟩

/-- **Ramsey property of $\Delta$-sets**: if $A_1 \cup A_2$ is a $\Delta$-set on a group $G$, then
either $A_1$ or $A_2$ contains a $\Delta$-set. -/
theorem IsDeltaSet.ramsey {G : Type u} [Group G] {A₁ A₂ : Set G}
    (h : IsDeltaSet (A₁ ∪ A₂)) :
    (∃ B : Set G, IsDeltaSet B ∧ B ⊆ A₁) ∨ (∃ B : Set G, IsDeltaSet B ∧ B ⊆ A₂) := by
  rcases h.exists_subset_of_subset_union Set.Subset.rfl with ⟨B, hB, hB₁⟩ | ⟨B, hB, hB₂⟩
  · exact Or.inl ⟨B, hB, hB₁.trans Set.inter_subset_right⟩
  · exact Or.inr ⟨B, hB, hB₂.trans Set.inter_subset_right⟩

/-- Subsequence extraction for $\Delta^*$-sets: for any $\Delta^*$-set $S \subseteq G$ and any
sequence $g : \mathbb{N} \to G$, there exists a strictly increasing $k : \mathbb{N} \to \mathbb{N}$
such that $(g_{k_i})^{-1} g_{k_j} \in S$ for all $i < j$. -/
theorem IsDeltaStarSet.exists_strictMono_subseq {G : Type u} [Group G] {S : Set G}
    (hS : IsDeltaStarSet S) (g : ℕ → G) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i j : ℕ, i < j → (g (k i))⁻¹ * g (k j) ∈ S := by
  classical
  obtain ⟨b, k, hk_mono, hk_col⟩ :=
    ramsey_pairs_bool (fun n m ↦ decide ((g n)⁻¹ * g m ∈ S))
  cases b with
  | true =>
    exact ⟨k, hk_mono, fun i j hij ↦ of_decide_eq_true (hk_col i j hij)⟩
  | false =>
    exfalso
    let B : Set G := {x : G | ∃ i j : ℕ, i < j ∧ x = (g (k i))⁻¹ * g (k j)}
    obtain ⟨x, hxS, i, j, hij, rfl⟩ := isDeltaStarSet_iff.mp hS B (isDeltaSet_iff.mpr ⟨g ∘ k, rfl⟩)
    exact of_decide_eq_false (hk_col i j hij) hxS

/-- **Intersection of a $\Delta^*$-set and a $\Delta$-set**: if $S$ is a $\Delta^*$-set and $A$ is
a $\Delta$-set on a group $G$, then $S \cap A$ contains a $\Delta$-set. -/
theorem IsDeltaStarSet.inter_isDeltaSet_contains_isDeltaSet {G : Type u} [Group G]
    {S A : Set G} (hS : IsDeltaStarSet S) (hA : IsDeltaSet A) :
    ∃ B : Set G, IsDeltaSet B ∧ B ⊆ S ∩ A := by
  obtain ⟨g, rfl⟩ := isDeltaSet_iff.mp hA
  obtain ⟨k, hk_mono, hk_mem⟩ := hS.exists_strictMono_subseq g
  refine ⟨{x : G | ∃ i j : ℕ, i < j ∧ x = (g (k i))⁻¹ * g (k j)},
    isDeltaSet_iff.mpr ⟨g ∘ k, rfl⟩, ?_⟩
  rintro _ ⟨i, j, hij, rfl⟩
  exact ⟨hk_mem i j hij, k i, k j, hk_mono hij, rfl⟩

/-- Superset closure of $\Delta^*$-sets on a group $G$. -/
theorem IsDeltaStarSet.mono {G : Type u} [Group G] {S T : Set G} (hS : IsDeltaStarSet S)
    (hST : S ⊆ T) : IsDeltaStarSet T :=
  isDeltaStarSet_iff.mpr fun A hA ↦
    (isDeltaStarSet_iff.mp hS A hA).mono (Set.inter_subset_inter_left A hST)

/-- The whole group `Set.univ` is a $\Delta^*$-set. -/
theorem isDeltaStarSet_univ (G : Type u) [Group G] : IsDeltaStarSet (Set.univ : Set G) :=
  isDeltaStarSet_iff.mpr fun _ hA ↦ by
    obtain ⟨g, rfl⟩ := isDeltaSet_iff.mp hA
    exact ⟨(g 0)⁻¹ * g 1, trivial, 0, 1, Nat.zero_lt_one, rfl⟩

/-- **Intersection closure of $\Delta^*$-sets**: if $S_1$ and $S_2$ are $\Delta^*$-sets on a group
$G$, then $S_1 \cap S_2$ is a $\Delta^*$-set. -/
theorem IsDeltaStarSet.inter {G : Type u} [Group G] {S₁ S₂ : Set G}
    (hS₁ : IsDeltaStarSet S₁) (hS₂ : IsDeltaStarSet S₂) : IsDeltaStarSet (S₁ ∩ S₂) := by
  refine isDeltaStarSet_iff.mpr fun A hA ↦ ?_
  obtain ⟨B, hB, hBS₁A⟩ := hS₁.inter_isDeltaSet_contains_isDeltaSet hA
  obtain ⟨x, hxS₂, hxB⟩ := isDeltaStarSet_iff.mp hS₂ B hB
  exact ⟨x, ⟨(hBS₁A hxB).1, hxS₂⟩, (hBS₁A hxB).2⟩

/-- The filter of $\Delta^*$-sets on a group $G$. -/
def deltaStarFilter (G : Type u) [Group G] : Filter G where
  sets := {S : Set G | IsDeltaStarSet S}
  univ_sets := isDeltaStarSet_univ G
  sets_of_superset hS hST := hS.mono hST
  inter_sets hS₁ hS₂ := hS₁.inter hS₂

/-- Definitional unfolding of `deltaStarFilter` membership. -/
theorem mem_deltaStarFilter_def {G : Type u} [Group G] (S : Set G) :
    (S ∈ deltaStarFilter G) = IsDeltaStarSet S := by rfl

/-- Membership characterization for `deltaStarFilter G`. -/
@[simp, grind =]
theorem mem_deltaStarFilter_iff {G : Type u} [Group G] {S : Set G} :
    S ∈ deltaStarFilter G ↔ IsDeltaStarSet S := by rfl

/-- On any group $G$, `deltaStarFilter G` is a proper (`NeBot`) filter. -/
instance instNeBotDeltaStarFilter {G : Type u} [Group G] : (deltaStarFilter G).NeBot := by
  rw [Filter.neBot_iff]
  intro hempty
  have : (∅ : Set G) ∈ deltaStarFilter G := hempty ▸ Filter.mem_bot
  exact not_isDeltaStarSet_empty (mem_deltaStarFilter_iff.mp this)

/-- Finite indexed intersections of $\Delta^*$-sets on a group $G$ are $\Delta^*$-sets. -/
theorem isDeltaStarSet_biInter {G : Type u} [Group G] {ι : Type*} (F : Finset ι)
    {S : ι → Set G} (hS : ∀ i ∈ F, IsDeltaStarSet (S i)) :
    IsDeltaStarSet (⋂ i ∈ F, S i) := by
  rw [← mem_deltaStarFilter_iff, Filter.biInter_finset_mem]
  intro i hi
  exact mem_deltaStarFilter_iff.mpr (hS i hi)

/-- Homomorphic image of a $\Delta$-set under a group homomorphism $\varphi : G \to^* H$ is a
$\Delta$-set. -/
theorem IsDeltaSet.image_monoidHom {G H : Type*} [Group G] [Group H] (φ : G →* H)
    {A : Set G} (hA : IsDeltaSet A) : IsDeltaSet (φ '' A) := by
  obtain ⟨g, rfl⟩ := isDeltaSet_iff.mp hA
  refine isDeltaSet_iff.mpr ⟨φ ∘ g, ?_⟩
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨n, m, hnm, rfl⟩, rfl⟩
    exact ⟨n, m, hnm, by simp⟩
  · rintro ⟨n, m, hnm, rfl⟩
    exact ⟨(g n)⁻¹ * g m, ⟨n, m, hnm, rfl⟩, by simp⟩

/-- Conjugation invariance $A \mapsto h^{-1} A h$ of $\Delta$-sets in a group $G$. -/
theorem IsDeltaSet.conj {G : Type u} [Group G] {A : Set G} (hA : IsDeltaSet A) (h : G) :
    IsDeltaSet ((fun g : G ↦ h⁻¹ * g * h) '' A) := by
  have heq : (fun g : G ↦ h⁻¹ * g * h) = ⇑(MulAut.conj h⁻¹).toMonoidHom := by ext g; simp
  rw [heq]
  exact hA.image_monoidHom (MulAut.conj h⁻¹).toMonoidHom

/-- Preimage of a $\Delta^*$-set under a group homomorphism $\varphi : G \to^* H$ is a
$\Delta^*$-set. -/
theorem IsDeltaStarSet.preimage_monoidHom {G H : Type*} [Group G] [Group H] (φ : G →* H)
    {S : Set H} (hS : IsDeltaStarSet S) : IsDeltaStarSet (φ ⁻¹' S) := by
  refine isDeltaStarSet_iff.mpr fun A hA ↦ ?_
  obtain ⟨_, hyS, a, haA, rfl⟩ := isDeltaStarSet_iff.mp hS (φ '' A) (hA.image_monoidHom φ)
  exact ⟨a, hyS, haA⟩

/-- Conjugation invariance $S \mapsto h^{-1} S h$ of $\Delta^*$-sets in a group $G$. -/
theorem IsDeltaStarSet.conj {G : Type u} [Group G] {S : Set G} (hS : IsDeltaStarSet S) (h : G) :
    IsDeltaStarSet ((fun g : G ↦ h⁻¹ * g * h) '' S) := by
  have heq : (fun g : G ↦ h⁻¹ * g * h) '' S = (MulAut.conj h).toMonoidHom ⁻¹' S := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      simpa [mul_assoc] using ha
    · intro hx
      exact ⟨h * x * h⁻¹, hx, by simp [mul_assoc]⟩
  rw [heq]
  exact hS.preimage_monoidHom (MulAut.conj h).toMonoidHom

/-- Left-translate and right-translate $\Delta^*$-properties coincide via conjugation
$Sg = g^{-1}(gS)g$. -/
theorem isDeltaStarSet_leftMul_iff_rightMul {G : Type u} [Group G] (S : Set G) (g : G) :
    IsDeltaStarSet ((g * ·) '' S) ↔ IsDeltaStarSet ((· * g) '' S) := by
  constructor
  · intro h
    have hconj := h.conj g
    have heq : (fun x : G ↦ g⁻¹ * x * g) '' ((g * ·) '' S) = (· * g) '' S := by
      ext x
      simp only [Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by simp⟩,
        by rintro ⟨a, ha, rfl⟩; exact ⟨g * a, ⟨a, ha, rfl⟩, by simp⟩⟩
    rwa [heq] at hconj
  · intro h
    have hconj := h.conj g⁻¹
    have heq : (fun x : G ↦ g⁻¹⁻¹ * x * g⁻¹) '' ((· * g) '' S) = (g * ·) '' S := by
      ext x
      simp only [Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by simp [mul_assoc]⟩,
        by rintro ⟨a, ha, rfl⟩; exact ⟨a * g, ⟨a, ha, rfl⟩, by simp [mul_assoc]⟩⟩
    rwa [heq] at hconj

/-- Complemented left/right translate $\Delta^*$-equivalence. -/
theorem isDeltaStarSet_compl_leftMul_iff_compl_rightMul {G : Type u} [Group G] (S : Set G)
    (g : G) :
    IsDeltaStarSet (((g * ·) '' S)ᶜ) ↔ IsDeltaStarSet (((· * g) '' S)ᶜ) := by
  have hl : ((g * ·) '' S)ᶜ = (g * ·) '' (Sᶜ) := by ext x; simp
  have hr : ((· * g) '' S)ᶜ = (· * g) '' (Sᶜ) := by ext x; simp
  rw [hl, hr]
  exact isDeltaStarSet_leftMul_iff_rightMul Sᶜ g

/-- Left-multiplication characterization of `IsTDeltaStarSet`: $S$ is a T$\Delta^*$-set if and only
if for every $g \in G$, either $gS$ or $G \setminus gS$ is a $\Delta^*$-set. -/
theorem isTDeltaStarSet_iff_leftMul {G : Type u} [Group G] {S : Set G} :
    IsTDeltaStarSet S ↔
      ∀ g : G, IsDeltaStarSet ((g * ·) '' S) ∨ IsDeltaStarSet (((g * ·) '' S)ᶜ) := by
  rw [isTDeltaStarSet_iff]
  refine forall_congr' fun g ↦ ?_
  rw [isDeltaStarSet_leftMul_iff_rightMul, isDeltaStarSet_compl_leftMul_iff_compl_rightMul]

/-- For a T$\Delta^*$-set $S \subseteq G$ and $g \in G$, $gS$ is a $\Delta^*$-set if and only if
$g^{-1} \in S$. -/
theorem IsTDeltaStarSet.isDeltaStarSet_leftMul_iff {G : Type u} [Group G] {S : Set G}
    (hS : IsTDeltaStarSet S) (g : G) :
    IsDeltaStarSet ((g * ·) '' S) ↔ g⁻¹ ∈ S := by
  refine ⟨fun h ↦ ?_, fun hmem ↦ ?_⟩
  · have h1 : (1 : G) ∈ (g * ·) '' S := h.one_mem
    rw [image_mul_left_eq_setOf, Set.mem_ofPred_eq, mul_one] at h1
    exact h1
  · rcases isTDeltaStarSet_iff_leftMul.mp hS g with h | hcompl
    · exact h
    · exfalso
      exact hcompl.one_mem ⟨g⁻¹, hmem, mul_inv_cancel g⟩

/-- For a T$\Delta^*$-set $S \subseteq G$ and $g \in G$, $G \setminus gS$ is a $\Delta^*$-set if
and only if $g^{-1} \notin S$. -/
theorem IsTDeltaStarSet.isDeltaStarSet_compl_leftMul_iff {G : Type u} [Group G] {S : Set G}
    (hS : IsTDeltaStarSet S) (g : G) :
    IsDeltaStarSet (((g * ·) '' S)ᶜ) ↔ g⁻¹ ∉ S := by
  refine ⟨fun h hmem ↦ h.one_mem ⟨g⁻¹, hmem, mul_inv_cancel g⟩, fun hnot ↦ ?_⟩
  rcases isTDeltaStarSet_iff_leftMul.mp hS g with h | hcompl
  · exact absurd ((hS.isDeltaStarSet_leftMul_iff g).mp h) hnot
  · exact hcompl

/-- Preimage of a T$\Delta^*$-set under a group homomorphism $\varphi : H \to^* G$ is a
T$\Delta^*$-set. -/
theorem IsTDeltaStarSet.preimage_monoidHom {G H : Type*} [Group G] [Group H] (φ : H →* G)
    {S : Set G} (hS : IsTDeltaStarSet S) : IsTDeltaStarSet (φ ⁻¹' S) := by
  rw [isTDeltaStarSet_iff_setOf] at hS ⊢
  intro h
  rcases hS (φ h) with hd | hcomp
  · left
    convert hd.preimage_monoidHom φ using 1
    ext x; simp
  · right
    convert hcomp.preimage_monoidHom φ using 1
    ext x; simp

/-- `Set.univ` is a T$\Delta^*$-set in any group $G$. -/
theorem isTDeltaStarSet_univ (G : Type u) [Group G] : IsTDeltaStarSet (Set.univ : Set G) := by
  rw [isTDeltaStarSet_iff_setOf]
  exact fun _ ↦ Or.inl (isDeltaStarSet_univ G)

/-- The empty set `∅` is a T$\Delta^*$-set in any group $G$. -/
theorem isTDeltaStarSet_empty (G : Type u) [Group G] : IsTDeltaStarSet (∅ : Set G) := by
  rw [isTDeltaStarSet_iff_setOf]
  intro _
  right
  simpa using isDeltaStarSet_univ G

/-- **Boolean algebra closure of T$\Delta^*$-sets (complementation)**: the complement of a
T$\Delta^*$-set is a T$\Delta^*$-set. -/
theorem IsTDeltaStarSet.compl {G : Type u} [Group G] {S : Set G} (hS : IsTDeltaStarSet S) :
    IsTDeltaStarSet Sᶜ := by
  rw [isTDeltaStarSet_iff_setOf] at hS ⊢
  intro g
  have hc : ({x : G | x * g⁻¹ ∈ Sᶜ} : Set G) = ({x : G | x * g⁻¹ ∈ S}ᶜ) := rfl
  rw [hc, compl_compl]
  exact (hS g).symm

/-- **Boolean algebra closure of T$\Delta^*$-sets (intersection)**: the intersection of two
T$\Delta^*$-sets is a T$\Delta^*$-set. -/
theorem IsTDeltaStarSet.inter {G : Type u} [Group G] {S₁ S₂ : Set G}
    (hS₁ : IsTDeltaStarSet S₁) (hS₂ : IsTDeltaStarSet S₂) : IsTDeltaStarSet (S₁ ∩ S₂) := by
  rw [isTDeltaStarSet_iff_setOf] at hS₁ hS₂ ⊢
  intro g
  have heq : {x : G | x * g⁻¹ ∈ S₁ ∩ S₂} =
      {x : G | x * g⁻¹ ∈ S₁} ∩ {x : G | x * g⁻¹ ∈ S₂} := rfl
  rw [heq]
  rcases hS₁ g with h₁ | h₁c
  · rcases hS₂ g with h₂ | h₂c
    · exact Or.inl (h₁.inter h₂)
    · exact Or.inr (h₂c.mono fun x hx h ↦ hx h.2)
  · exact Or.inr (h₁c.mono fun x hx h ↦ hx h.1)

/-- **Boolean algebra closure of T$\Delta^*$-sets (union)**: the union of two T$\Delta^*$-sets is
a T$\Delta^*$-set. -/
theorem IsTDeltaStarSet.union {G : Type u} [Group G] {S₁ S₂ : Set G}
    (hS₁ : IsTDeltaStarSet S₁) (hS₂ : IsTDeltaStarSet S₂) : IsTDeltaStarSet (S₁ ∪ S₂) := by
  have heq : S₁ ∪ S₂ = (S₁ᶜ ∩ S₂ᶜ)ᶜ := by ext x; simp
  rw [heq]
  exact (hS₁.compl.inter hS₂.compl).compl

/-- **Boolean algebra closure of T$\Delta^*$-sets (set difference)**: the difference of two
T$\Delta^*$-sets is a T$\Delta^*$-set. -/
theorem IsTDeltaStarSet.sdiff {G : Type u} [Group G] {S₁ S₂ : Set G}
    (hS₁ : IsTDeltaStarSet S₁) (hS₂ : IsTDeltaStarSet S₂) : IsTDeltaStarSet (S₁ \ S₂) :=
  hS₁.inter hS₂.compl

/-! ### Section 3.1 (cont.): Almost Automorphic Points and $\Delta^*$-Recurrence -/

/-- Group-translation invariance of `IsDeltaStarRecurrentPt` under continuous group actions. -/
theorem IsDeltaStarRecurrentPt.smul {G : Type u} {X : Type v} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (g₀ : G) {x : X}
    (hx : IsDeltaStarRecurrentPt G x) : IsDeltaStarRecurrentPt G (g₀ • x) := by
  refine isDeltaStarRecurrentPt_iff.mpr fun U hUo hg₀U ↦ ?_
  let V : Set X := (g₀ • ·) ⁻¹' U
  have hVo : IsOpen V := hUo.preimage (continuous_const_smul g₀)
  have hret : IsDeltaStarSet {h : G | h • x ∈ V} := isDeltaStarRecurrentPt_iff.mp hx V hVo hg₀U
  have hconj := hret.conj g₀⁻¹
  refine hconj.mono ?_
  rintro _ ⟨h, hhV, rfl⟩
  change (g₀⁻¹⁻¹ * h * g₀⁻¹) • (g₀ • x) ∈ U
  have heq : (g₀⁻¹⁻¹ * h * g₀⁻¹) • (g₀ • x) = g₀ • (h • x) := by
    simp [mul_smul]
  rw [heq]
  exact hhV

/-- Every $\Delta^*$-recurrent point in a compact metrizable $G$-system is almost automorphic. -/
theorem IsDeltaStarRecurrentPt.isAlmostAutomorphicPt {G : Type u} {X : Type v} [Group G]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {x : X}
    (hx : IsDeltaStarRecurrentPt G x) : IsAlmostAutomorphicPt G x := by
  rw [isAlmostAutomorphicPt_iff]
  intro g y hgy
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨z, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ (X := X)).isSeqCompact
      (fun k ↦ Set.mem_univ ((g (ns k))⁻¹ • y))
  suffices hzx : z = x by
    subst hzx
    exact ⟨φ, hφ_lim⟩
  by_contra hne
  obtain ⟨Ux, Uz, hUxo, hUzo, hxUx, hzUz, hdisj⟩ := t2_separation (Ne.symm hne)
  let g' : ℕ → G := fun k ↦ g (ns (φ k))
  have hg'_y : Tendsto (fun k ↦ g' k • x) atTop (𝓝 y) :=
    hgy.comp (hns.comp hφ_mono.tendsto_atTop)
  have hret : IsDeltaStarSet {h : G | h • x ∈ Ux} :=
    isDeltaStarRecurrentPt_iff.mp hx Ux hUxo hxUx
  obtain ⟨ψ, hψ_mono, hψ_Ux⟩ := hret.exists_strictMono_subseq g'
  have hψ_z : Tendsto (fun i ↦ (g' (ψ i))⁻¹ • y) atTop (𝓝 z) :=
    hφ_lim.comp hψ_mono.tendsto_atTop
  have hψ_y : Tendsto (fun i ↦ g' (ψ i) • x) atTop (𝓝 y) :=
    hg'_y.comp hψ_mono.tendsto_atTop
  obtain ⟨i, hi⟩ := (hψ_z.eventually (hUzo.mem_nhds hzUz)).exists
  let Uy : Set X := ((g' (ψ i))⁻¹ • ·) ⁻¹' Uz
  have hUyo : IsOpen Uy := hUzo.preimage (continuous_const_smul (g' (ψ i))⁻¹)
  have hyUy : y ∈ Uy := hi
  obtain ⟨j, hij, hjUy⟩ :=
    ((Filter.eventually_gt_atTop i).and (hψ_y.eventually (hUyo.mem_nhds hyUy))).exists
  have hinUz : ((g' (ψ i))⁻¹ * g' (ψ j)) • x ∈ Uz := by
    rw [mul_smul]
    exact hjUy
  exact Set.disjoint_left.mp hdisj (hψ_Ux i j hij) hinUz

/-- Every almost automorphic point in a compact metrizable $G$-system is $\Delta^*$-recurrent. -/
theorem IsAlmostAutomorphicPt.isDeltaStarRecurrentPt {G : Type u} {X : Type v} [Group G]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {x : X}
    (hx : IsAlmostAutomorphicPt G x) : IsDeltaStarRecurrentPt G x := by
  refine isDeltaStarRecurrentPt_iff.mpr fun U hUo hxU ↦ isDeltaStarSet_iff.mpr fun A hA ↦ ?_
  obtain ⟨g, rfl⟩ := isDeltaSet_iff.mp hA
  obtain ⟨y, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ (X := X)).isSeqCompact (fun n ↦ Set.mem_univ (g n • x))
  have hinv_lim : Tendsto (fun k ↦ (g (φ k))⁻¹ • y) atTop (𝓝 x) :=
    isAlmostAutomorphicPt_iff.mp hx (g ∘ φ) y hφ_lim
  obtain ⟨j, hj⟩ := (hinv_lim.eventually (hUo.mem_nhds hxU)).exists
  let Uy : Set X := ((g (φ j))⁻¹ • ·) ⁻¹' U
  have hUyo : IsOpen Uy := hUo.preimage (continuous_const_smul (g (φ j))⁻¹)
  obtain ⟨k, hjk, hkUy⟩ :=
    ((Filter.eventually_gt_atTop j).and (hφ_lim.eventually (hUyo.mem_nhds hj))).exists
  refine ⟨(g (φ j))⁻¹ * g (φ k), ?_, φ j, φ k, hφ_mono hjk, rfl⟩
  change ((g (φ j))⁻¹ * g (φ k)) • x ∈ U
  rw [mul_smul]
  exact hkUy

/-- **Equivalence between $\Delta^*$-recurrence and almost automorphy**: in a compact metrizable
dynamical system $(X, G)$, a point $x \in X$ is $\Delta^*$-recurrent if and only if $x$ is almost
automorphic. -/
theorem isDeltaStarRecurrentPt_iff_isAlmostAutomorphicPt {G : Type u} {X : Type v} [Group G]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {x : X} :
    IsDeltaStarRecurrentPt G x ↔ IsAlmostAutomorphicPt G x :=
  ⟨IsDeltaStarRecurrentPt.isAlmostAutomorphicPt, IsAlmostAutomorphicPt.isDeltaStarRecurrentPt⟩

/-- Every $\Delta^*$-recurrent point in a compact Hausdorff uniform dynamical system is distal. -/
theorem IsDeltaStarRecurrentPt.isDistalPoint {G : Type u} {X : Type v} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]
    {x : X} (hx : IsDeltaStarRecurrentPt G x) : IsDistalPoint G x :=
  hx.isIPStarRecurrentPt.isDistalPoint

/-- **Every almost automorphic point is distal** in a compact metrizable uniform dynamical
system. -/
theorem IsAlmostAutomorphicPt.isDistalPoint {G : Type u} {X : Type v} [Group G]
    [UniformSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {x : X}
    (hx : IsAlmostAutomorphicPt G x) : IsDistalPoint G x :=
  hx.isDeltaStarRecurrentPt.isDistalPoint

/-- If almost automorphic points are dense in $(2^G, G)$ for a countable group $G$, then distal
points are dense in $(2^G, G)$. -/
theorem dense_isDistalPoint_of_dense_isAlmostAutomorphicPt {G : Type u} [Group G] [Countable G]
    (hdense : Dense {x : BernoulliShift G | IsAlmostAutomorphicPt G x}) :
    Dense {x : BernoulliShift G | IsDistalPoint G x} :=
  hdense.mono fun _ hx ↦ IsAlmostAutomorphicPt.isDistalPoint hx

/-- For any group $G$, the constant configuration $\overline{0} \in 2^G$ is almost automorphic. -/
theorem isAlmostAutomorphicPt_constZero {G : Type u} [Group G] :
    IsAlmostAutomorphicPt G (constZero G) := by
  rw [isAlmostAutomorphicPt_iff]
  intro g y hlim
  have hc : Tendsto (fun _ : ℕ ↦ constZero G) atTop (𝓝 y) := by simpa using hlim
  have hy : y = constZero G := tendsto_nhds_unique hc tendsto_const_nhds
  subst hy
  simp only [smul_constZero]
  exact tendsto_const_nhds

/-- For any group $G$, the constant configuration $\overline{1} \in 2^G$ is almost automorphic. -/
theorem isAlmostAutomorphicPt_constOne {G : Type u} [Group G] :
    IsAlmostAutomorphicPt G (constOne G) := by
  rw [isAlmostAutomorphicPt_iff]
  intro g y hlim
  have hc : Tendsto (fun _ : ℕ ↦ constOne G) atTop (𝓝 y) := by simpa using hlim
  have hy : y = constOne G := tendsto_nhds_unique hc tendsto_const_nhds
  subst hy
  simp only [smul_constOne]
  exact tendsto_const_nhds

/-- **Characterization of $\Delta^*$-recurrent points in the Bernoulli shift**: $x \in 2^G$ is
$\Delta^*$-recurrent if and only if $\{g \in G : x(g) = x(e_G)\}$ is a T$\Delta^*$-set. -/
theorem bernoulliShift_isDeltaStarRecurrentPt_iff_isTDeltaStarSet {G : Type u} [Group G]
    {x : BernoulliShift G} :
    IsDeltaStarRecurrentPt G x ↔ IsTDeltaStarSet {g : G | x g = x 1} := by
  let A : Set G := {g : G | x g = x 1}
  constructor
  · intro hx
    rw [isTDeltaStarSet_iff_setOf]
    intro g
    let g₀ : G := g⁻¹
    have hg₀ : IsDeltaStarRecurrentPt G (g₀ • x) := hx.smul g₀
    let U₀ : Set (BernoulliShift G) := {y | y 1 = x 1}
    let U₁ : Set (BernoulliShift G) := {y | y 1 ≠ x 1}
    have hU₀o : IsOpen U₀ :=
      (isOpen_discrete ({x 1} : Set Bool)).preimage (ShiftSpace.continuous_eval 1)
    have hU₁o : IsOpen U₁ :=
      (isOpen_discrete ({x 1}ᶜ : Set Bool)).preimage (ShiftSpace.continuous_eval 1)
    by_cases heq : x g₀ = x 1
    · left
      have hmem : g₀ • x ∈ U₀ := by simp [U₀, heq]
      convert isDeltaStarRecurrentPt_iff.mp hg₀ U₀ hU₀o hmem using 1
      ext h; simp [U₀, g₀]
    · right
      have hmem : g₀ • x ∈ U₁ := by simp [U₁, heq]
      convert isDeltaStarRecurrentPt_iff.mp hg₀ U₁ hU₁o hmem using 1
      ext h; simp [U₁, g₀]
  · intro hA
    refine isDeltaStarRecurrentPt_iff.mpr fun U hUo hxU ↦ ?_
    obtain ⟨F, hFU⟩ := ShiftSpace.exists_cylinder_subset_of_isOpen hUo hxU
    let B : G → Set G := fun g₀ ↦ {g : G | x (g₀ * g) = x g₀}
    have hB : ∀ g₀ ∈ F, IsDeltaStarSet (B g₀) := by
      intro g₀ _
      by_cases heq : x g₀ = x 1
      · have hmem : (g₀⁻¹)⁻¹ ∈ A := by simpa [A] using heq
        convert (hA.isDeltaStarSet_leftMul_iff g₀⁻¹).mpr hmem using 1
        ext g; simp [B, heq]
      · have hnot : (g₀⁻¹)⁻¹ ∉ A := by simpa [A] using heq
        have hbool : ∀ b : Bool, (b = x g₀ ↔ b ≠ x 1) := by
          revert heq; cases x g₀ <;> cases x 1 <;> decide
        convert (hA.isDeltaStarSet_compl_leftMul_iff g₀⁻¹).mpr hnot using 1
        ext g; simp [B, hbool (x (g₀ * g))]
    refine (isDeltaStarSet_biInter F hB).mono fun g hg ↦ hFU ?_
    rw [ShiftSpace.mem_cylinder_iff]
    rintro ⟨g₀, hg₀F⟩
    exact Set.mem_iInter₂.mp hg g₀ hg₀F

/-- For a countable group $G$, $x \in 2^G$ is almost automorphic if and only if
$\{g \in G : x(g) = x(e_G)\}$ is a T$\Delta^*$-set. -/
theorem bernoulliShift_isAlmostAutomorphicPt_iff_isTDeltaStarSet {G : Type u} [Group G]
    [Countable G] {x : BernoulliShift G} :
    IsAlmostAutomorphicPt G x ↔ IsTDeltaStarSet {g : G | x g = x 1} :=
  isDeltaStarRecurrentPt_iff_isAlmostAutomorphicPt.symm.trans
    bernoulliShift_isDeltaStarRecurrentPt_iff_isTDeltaStarSet

/-! ### Section 3.2: MAP Groups, Left-Invariant Metrics, and Theorem 3.11 / Theorem 1.3 -/

/-- Every discrete abelian group is maximally almost periodic (`IsMAP`). -/
theorem isMAP_of_commGroup_discrete (G : Type u) [CommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] : IsMAP G := by
  rw [isMAP_iff_forall_ne_one]
  intro g hg
  let K : Type u := (Additive G →+ UnitAddCircle) → Multiplicative UnitAddCircle
  let φ : G →* K :=
    { toFun x χ := Multiplicative.ofAdd (χ (Additive.ofMul x))
      map_one' := funext fun χ ↦ by
        change Multiplicative.ofAdd (χ 0) = 1
        rw [map_zero]; rfl
      map_mul' x y := funext fun χ ↦ by
        change Multiplicative.ofAdd (χ (Additive.ofMul x + Additive.ofMul y)) =
          Multiplicative.ofAdd (χ (Additive.ofMul x)) *
            Multiplicative.ofAdd (χ (Additive.ofMul y))
        rw [map_add, ofAdd_add] }
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, φ,
    continuous_of_discreteTopology, ?_⟩
  intro hφ1
  have hne_zero : Additive.ofMul g ≠ (0 : Additive G) := fun h0 ↦
    hg (Additive.ofMul.injective h0)
  obtain ⟨χ, hχ⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_apply_ne (x := Additive.ofMul g)
    (y := 0) hne_zero
  rw [map_zero] at hχ
  have heval := congrFun hφ1 χ
  exact hχ (Multiplicative.ofAdd.injective heval)

private structure QuotCopy {G : Type u} [Group G] (N : Subgroup G) : Type u where
  val : G ⧸ N

/-- Every discrete residually finite group is maximally almost periodic (`IsMAP`). -/
theorem isMAP_of_residuallyFinite (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Group.ResiduallyFinite G] : IsMAP G := by
  rw [isMAP_iff_forall_ne_one]
  intro g hg
  obtain ⟨H, hHne⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite g 1 hg
  let N : Subgroup G := H.toSubgroup
  have hfinQ : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  let K : Type u := QuotCopy N
  let grpK : Group K :=
    { mul a b := ⟨a.val * b.val⟩
      one := ⟨1⟩
      inv a := ⟨a.val⁻¹⟩
      mul_assoc a b c := congrArg QuotCopy.mk (mul_assoc a.val b.val c.val)
      one_mul a := congrArg QuotCopy.mk (one_mul a.val)
      mul_one a := congrArg QuotCopy.mk (mul_one a.val)
      inv_mul_cancel a := congrArg QuotCopy.mk (inv_mul_cancel a.val) }
  let topK : TopologicalSpace K := ⊥
  let _ := grpK; let _ := topK
  have _ : DiscreteTopology K := ⟨rfl⟩
  have _ : Finite K :=
    Finite.of_equiv (G ⧸ N) ⟨QuotCopy.mk, QuotCopy.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have htgK : IsTopologicalGroup K := {}
  have hcptK : CompactSpace K := Finite.compactSpace
  have ht2K : T2Space K := DiscreteTopology.toT2Space
  let φ : G →* K :=
    { toFun x := ⟨(x : G ⧸ N)⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  refine ⟨K, grpK, topK, htgK, hcptK, ht2K, φ, continuous_of_discreteTopology, ?_⟩
  intro hφ
  have hq : (g : G ⧸ N) = ((1 : G) : G ⧸ N) := congrArg QuotCopy.val hφ
  exact hHne hq

/-- Under any totally bounded left-invariant metric $d$ on a group $G$, every $\tau_d$-open
neighborhood of $1 \in G$ is a $\Delta^*$-set. -/
theorem isDeltaStarSet_of_isOpen_one_leftInvariantMetric {G : Type u} [Group G]
    (m : MetricSpace G)
    (htb : @TotallyBounded G m.toUniformSpace (Set.univ : Set G))
    (hleft : ∀ g x y : G, @dist G m.toDist (g * x) (g * y) = @dist G m.toDist x y)
    {A : Set G} (hAo : @IsOpen G m.toUniformSpace.toTopologicalSpace A) (h1A : (1 : G) ∈ A) :
    IsDeltaStarSet A := by
  let _ : MetricSpace G := m
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hAo 1 h1A
  obtain ⟨B, hBfin, hBcov⟩ := Metric.totallyBounded_iff.mp htb (ε / 2) (half_pos hε)
  refine isDeltaStarSet_iff.mpr fun D hD ↦ ?_
  obtain ⟨g, rfl⟩ := isDeltaSet_iff.mp hD
  have hchoose (n : ℕ) : ∃ b : hBfin.toFinset, dist (g n) b.1 < ε / 2 := by
    obtain ⟨b, hbB, hdist⟩ := Set.mem_iUnion₂.mp (hBcov (Set.mem_univ (g n)))
    exact ⟨⟨b, hBfin.mem_toFinset.mpr hbB⟩, hdist⟩
  let f : ℕ → hBfin.toFinset := fun n ↦ Classical.choose (hchoose n)
  have hf (n : ℕ) : dist (g n) (f n).1 < ε / 2 := Classical.choose_spec (hchoose n)
  obtain ⟨i, j, hij_ne, hfij⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hfij.symm (Nat.lt_of_le_of_ne (Nat.not_lt.mp hij) hij_ne.symm)
  have hd_ij : dist (g i) (g j) < ε := by
    calc dist (g i) (g j) ≤ dist (g i) (f i).1 + dist (f i).1 (g j) := dist_triangle _ _ _
      _ = dist (g i) (f i).1 + dist (g j) (f j).1 := by rw [hfij, dist_comm _ (g j)]
      _ < ε / 2 + ε / 2 := add_lt_add (hf i) (hf j)
      _ = ε := add_halves ε
  have hd_inv : dist ((g i)⁻¹ * g j) 1 < ε := by
    have hmul := hleft (g i)⁻¹ (g j) (g i)
    rw [inv_mul_cancel, dist_comm (g j) (g i)] at hmul
    rwa [hmul]
  exact ⟨(g i)⁻¹ * g j, hball hd_inv, i, j, hij, rfl⟩

/-- **Clopen neighborhoods under a totally bounded left-invariant metric are T$\Delta^*$-sets**: if
$G$ admits a totally bounded left-invariant metric $d$, then every $\tau_d$-clopen subset $S
\subseteq G$ (in particular every $\tau_d$-clopen neighborhood of $1$) is a T$\Delta^*$-set. -/
theorem isTDeltaStarSet_of_isClopen_leftInvariantMetric {G : Type u} [Group G]
    (m : MetricSpace G)
    (htb : @TotallyBounded G m.toUniformSpace (Set.univ : Set G))
    (hleft : ∀ g x y : G, @dist G m.toDist (g * x) (g * y) = @dist G m.toDist x y)
    {S : Set G} (hS : @IsClopen G m.toUniformSpace.toTopologicalSpace S) :
    IsTDeltaStarSet S := by
  let _ : MetricSpace G := m
  rw [isTDeltaStarSet_iff_leftMul]
  intro g
  have hcont_inv : Continuous (g⁻¹ * · : G → G) :=
    (Isometry.of_dist_eq (hleft g⁻¹)).continuous
  have hpre : (g * ·) '' S = (g⁻¹ * ·) ⁻¹' S := by ext x; simp
  have hclop_gS : IsClopen ((g * ·) '' S) := by
    rw [hpre]
    exact hS.preimage hcont_inv
  by_cases h1 : (1 : G) ∈ (g * ·) '' S
  · exact Or.inl (isDeltaStarSet_of_isOpen_one_leftInvariantMetric m htb hleft hclop_gS.isOpen h1)
  · exact Or.inr
      (isDeltaStarSet_of_isOpen_one_leftInvariantMetric m htb hleft hclop_gS.compl.isOpen h1)

/-! #### Peter–Weyl Construction of Left-Invariant Metrics for Countable MAP Groups -/

private theorem exists_unitary_hom_ne_one_of_compactGroup {G : Type u} {K : Type u}
    [Group G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    (φ : G →* K) {g : G} (hg : φ g ≠ 1) :
    ∃ (d : ℕ) (ψ : G →* unitary (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))),
      ψ g ≠ 1 := by
  obtain ⟨f, hf_rep, hf_ne⟩ := TauCeti.exists_isRepresentative_apply_ne (𝕜 := ℂ) (φ g) 1 hg
  obtain ⟨d, π, hπ, hunit, v, w, rfl⟩ := TauCeti.isRepresentative_iff_exists_isUnitary.mp hf_rep
  let ψ : G →* unitary (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :=
    { toFun x := ⟨π (φ x), hunit.mem_unitary (φ x)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' x y := Subtype.ext (by simp) }
  refine ⟨d, ψ, fun hψ1 ↦ hf_ne ?_⟩
  have hπeq : π (φ g) = π 1 := (congrArg Subtype.val hψ1).trans (map_one π).symm
  rw [ContRepresentation.matrixCoeff_apply, ContRepresentation.matrixCoeff_apply, hπeq]

private theorem compactSpace_unitary_euclidean (d : ℕ) :
    CompactSpace (unitary (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))) := by
  let E := EuclideanSpace ℂ (Fin d)
  have _ : ProperSpace (E →L[ℂ] E) := FiniteDimensional.proper ℂ (E →L[ℂ] E)
  have hcl : IsClosed (unitary (E →L[ℂ] E) : Set (E →L[ℂ] E)) := isClosed_unitary
  have hbdd : Bornology.IsBounded (unitary (E →L[ℂ] E) : Set (E →L[ℂ] E)) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun U hU ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound U zero_le_one fun v ↦ ?_
    have hiso : ‖U v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← @RCLike.ofReal_inj ℂ, RCLike.ofReal_pow, RCLike.ofReal_pow,
        ← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
        ← ContinuousLinearMap.adjoint_inner_left]
      have hU1 : ContinuousLinearMap.adjoint U * U = 1 := (Unitary.mem_iff.mp hU).1
      have hcomp : ContinuousLinearMap.adjoint U (U v) = (ContinuousLinearMap.adjoint U * U) v :=
        rfl
      rw [hcomp, hU1, one_apply_eq_self]
    have hsq : ‖U v‖ = ‖v‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hiso
    rw [one_mul, hsq]
  exact isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded hcl hbdd)

private theorem dist_unitary_mul_left (d : ℕ)
    (W A B : unitary (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))) :
    dist (W * A) (W * B) = dist A B := by
  let E := EuclideanSpace ℂ (Fin d)
  rw [Subtype.dist_eq, Subtype.dist_eq, Submonoid.coe_mul, Submonoid.coe_mul, dist_eq_norm,
    dist_eq_norm, ← mul_sub]
  have hiso_norm : ∀ v : E, ‖W.1 v‖ = ‖v‖ := fun v ↦ by
    have hiso : ‖W.1 v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← @RCLike.ofReal_inj ℂ, RCLike.ofReal_pow, RCLike.ofReal_pow,
        ← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
        ← ContinuousLinearMap.adjoint_inner_left]
      have hW1 : ContinuousLinearMap.adjoint W.1 * W.1 = 1 := (Unitary.mem_iff.mp W.2).1
      have hcomp : ContinuousLinearMap.adjoint W.1 (W.1 v) =
          (ContinuousLinearMap.adjoint W.1 * W.1) v := rfl
      rw [hcomp, hW1, one_apply_eq_self]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hiso
  let T : E →L[ℂ] E := A.1 - B.1
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ by
      change ‖W.1 (T v)‖ ≤ ‖T‖ * ‖v‖
      rw [hiso_norm]
      exact T.le_opNorm v)
    (ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) fun v ↦ by
      rw [← hiso_norm (T v)]
      exact (W.1 * T).le_opNorm v)

/-- Every countable discrete MAP group admits a totally bounded left-invariant metric. -/
theorem exists_totallyBounded_leftInvariantMetric_of_isMAP {G : Type u} [Group G] [Countable G]
    [TopologicalSpace G] (hMAP : IsMAP G) :
    ∃ m : MetricSpace G,
      @TotallyBounded G m.toUniformSpace (Set.univ : Set G) ∧
      ∀ g x y : G, @dist G m.toDist (g * x) (g * y) = @dist G m.toDist x y := by
  classical
  let ι : Type u := {g : G // g ≠ 1}
  have _ : Countable ι := Subtype.countable
  let _ : Encodable ι := Encodable.ofCountable ι
  have hex (i : ι) :
      ∃ (d : ℕ) (ψ : G →* unitary (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))),
        ψ i.1 ≠ 1 := by
    obtain ⟨K, iG, iT, iTG, iC, iT2, φ, -, hφne⟩ := isMAP_iff_forall_ne_one.mp hMAP i.1 i.2
    let _ := iG; let _ := iT; let _ := iTG; let _ := iC; let _ := iT2
    exact exists_unitary_hom_ne_one_of_compactGroup φ hφne
  let dFn : ι → ℕ := fun i ↦ Classical.choose (hex i)
  let ψFn : ∀ i : ι,
      G →* unitary (EuclideanSpace ℂ (Fin (dFn i)) →L[ℂ] EuclideanSpace ℂ (Fin (dFn i))) :=
    fun i ↦ Classical.choose (Classical.choose_spec (hex i))
  have hψ_ne (i : ι) : ψFn i i.1 ≠ 1 :=
    Classical.choose_spec (Classical.choose_spec (hex i))
  let F : ι → Type := fun i ↦
    unitary (EuclideanSpace ℂ (Fin (dFn i)) →L[ℂ] EuclideanSpace ℂ (Fin (dFn i)))
  have _ : ∀ i : ι, CompactSpace (F i) := fun i ↦ compactSpace_unitary_euclidean (dFn i)
  let mProd : MetricSpace (∀ i : ι, F i) := PiCountable.metricSpace
  let Φ : G →* ∀ i : ι, F i := MonoidHom.pi ψFn
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    by_contra hne
    exact hψ_ne ⟨g, hne⟩ (congrFun hg ⟨g, hne⟩)
  let mG : MetricSpace G := @MetricSpace.induced G (∀ i : ι, F i) Φ hΦ_inj mProd
  refine ⟨mG, ?_, ?_⟩
  · have hui : @IsUniformInducing G (∀ i : ι, F i) mG.toUniformSpace (Pi.uniformSpace F) Φ :=
      ⟨rfl⟩
    rw [← Set.preimage_univ]
    exact totallyBounded_preimage hui isCompact_univ.totallyBounded
  · intro g x y
    let _ : MetricSpace (∀ i : ι, F i) := mProd
    change dist (Φ (g * x)) (Φ (g * y)) = dist (Φ x) (Φ y)
    rw [map_mul, map_mul, PiCountable.dist_eq_tsum, PiCountable.dist_eq_tsum]
    congr 1; ext i
    congr 1
    exact dist_unitary_mul_left (dFn i) (ψFn i g) (ψFn i x) (ψFn i y)

/-- If a countable group $G$ admits a totally bounded left-invariant metric, then the set of almost
automorphic points is dense in $(2^G, G)$. -/
theorem dense_isAlmostAutomorphicPt_of_totallyBounded_leftInvariantMetric {G : Type u} [Group G]
    [Countable G] (m : MetricSpace G)
    (htb : @TotallyBounded G m.toUniformSpace (Set.univ : Set G))
    (hleft : ∀ g x y : G, @dist G m.toDist (g * x) (g * y) = @dist G m.toDist x y) :
    Dense {x : BernoulliShift G | IsAlmostAutomorphicPt G x} := by
  classical
  rw [ShiftSpace.dense_iff_forall_cylinder_nonempty]
  intro F p
  let b₀ : Bool := if h1 : (1 : G) ∈ F then p ⟨1, h1⟩ else true
  let p' : G → Bool := fun g ↦ if hg : g ∈ F then p ⟨g, hg⟩ else b₀
  have hp'1 : p' 1 = b₀ := by
    dsimp [p', b₀]
    split_ifs <;> rfl
  let F' : Finset G := insert 1 F
  let P : Finset G := F'.filter (fun g ↦ p' g = b₀)
  let N : Finset G := F'.filter (fun g ↦ p' g ≠ b₀)
  have h1P : (1 : G) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_insert_self 1 F, hp'1⟩
  rcases N.eq_empty_or_nonempty with hNemp | hNne
  · let x : BernoulliShift G := if b₀ then constOne G else constZero G
    have hxAA : IsAlmostAutomorphicPt G x := by
      dsimp [x]
      split_ifs
      · exact isAlmostAutomorphicPt_constOne
      · exact isAlmostAutomorphicPt_constZero
    refine ⟨x, hxAA, ?_⟩
    rw [ShiftSpace.mem_cylinder_iff]
    rintro ⟨g, hgF⟩
    have hg_not_N : g ∉ N := by simp [hNemp]
    have hg_eq : p' g = b₀ := by
      by_contra hne
      exact hg_not_N (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hgF, hne⟩)
    have hpg : p ⟨g, hgF⟩ = b₀ := by simpa [p', hgF] using hg_eq
    rw [hpg]
    dsimp [x]
    split_ifs with hb <;> simp [hb]
  · let _ : MetricSpace G := m
    let D : Finset ℝ := (P ×ˢ N).image (fun q ↦ dist q.1 q.2)
    have hDne : D.Nonempty := (Finset.Nonempty.product ⟨1, h1P⟩ hNne).image _
    let r : ℝ := D.min' hDne
    have hr_pos : 0 < r := by
      have hcD : r ∈ D := Finset.min'_mem D hDne
      obtain ⟨⟨u, v⟩, huv, hdist_r⟩ := Finset.mem_image.mp hcD
      rw [← hdist_r]
      rw [Finset.mem_product] at huv
      have hne_uv : u ≠ v := fun heq ↦ by
        subst heq
        exact (Finset.mem_filter.mp huv.2).2 (Finset.mem_filter.mp huv.1).2
      exact dist_pos.mpr hne_uv
    let Q : Set ℝ := Set.range (fun q : G × G ↦ dist q.1 q.2)
    have hQ_count : Q.Countable := Set.countable_range _
    have hIoo_uncount : ¬ (Set.Ioo (0 : ℝ) r).Countable := by
      intro hcnt
      have hle : #(Set.Ioo (0 : ℝ) r) ≤ ℵ₀ := hcnt.le_aleph0
      rw [Cardinal.mk_Ioo_real hr_pos] at hle
      exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
    have hex_ε : ∃ ε ∈ Set.Ioo (0 : ℝ) r, ε ∉ Q := by
      by_contra hsub
      push Not at hsub
      exact hIoo_uncount (hQ_count.mono hsub)
    obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hε_not_Q⟩ := hex_ε
    have hball_clopen (g : G) : IsClopen (Metric.ball g ε) := by
      refine ⟨?_, Metric.isOpen_ball⟩
      have heq_ball : Metric.ball g ε = Metric.closedBall g ε := by
        ext h
        simp only [Metric.mem_ball, Metric.mem_closedBall]
        refine ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ hε_not_Q ⟨(h, g), heq⟩⟩
      rw [heq_ball]
      exact Metric.isClosed_closedBall
    let S : Set G := ⋃ g ∈ P, Metric.ball g ε
    have hS_clopen : IsClopen S :=
      isClopen_biUnion_finset fun g _ ↦ hball_clopen g
    have h1S : (1 : G) ∈ S :=
      Set.mem_iUnion₂.mpr ⟨1, h1P, Metric.mem_ball_self hε_pos⟩
    have hS_td : IsTDeltaStarSet S :=
      isTDeltaStarSet_of_isClopen_leftInvariantMetric m htb hleft hS_clopen
    let x : BernoulliShift G := ⟨fun h ↦ if h ∈ S then b₀ else !b₀⟩
    have hx1 : x 1 = b₀ := by simp [x, h1S]
    have hset_eq : {h : G | x h = x 1} = S := by
      ext h
      rw [Set.mem_ofPred_eq, hx1]
      change (if h ∈ S then b₀ else !b₀) = b₀ ↔ h ∈ S
      split_ifs with hhS <;> simp [hhS]
    have hxAA : IsAlmostAutomorphicPt G x :=
      bernoulliShift_isAlmostAutomorphicPt_iff_isTDeltaStarSet.mpr (hset_eq ▸ hS_td)
    refine ⟨x, hxAA, ?_⟩
    rw [ShiftSpace.mem_cylinder_iff]
    rintro ⟨g, hgF⟩
    have hpg : p' g = p ⟨g, hgF⟩ := by simp [p', hgF]
    by_cases hgb : p' g = b₀
    · have hgP : g ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hgF, hgb⟩
      have hgS : g ∈ S := Set.mem_iUnion₂.mpr ⟨g, hgP, Metric.mem_ball_self hε_pos⟩
      simp [x, hgS, ← hgb, hpg]
    · have hgN : g ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hgF, hgb⟩
      have hg_not_S : g ∉ S := by
        rintro hhS
        obtain ⟨u, huP, hdist_ug⟩ := Set.mem_iUnion₂.mp hhS
        rw [Metric.mem_ball, dist_comm] at hdist_ug
        have hr_le : r ≤ dist u g :=
          D.min'_le _ (Finset.mem_image.mpr ⟨(u, g), Finset.mem_product.mpr ⟨huP, hgN⟩, rfl⟩)
        linarith
      have hnot_b : (!b₀) = p' g := by
        revert hgb; cases p' g <;> cases b₀ <;> decide
      change (if g ∈ S then b₀ else !b₀) = p ⟨g, hgF⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg_not_S, hnot_b, hpg]

/-! #### Flor's Equicontinuous Factor Separation for Almost Automorphic Points -/

private structure OrbitUniform (G : Type u) : Type u where
  val : G

private theorem aa_symm_delta {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [MulAction G X] {x₀ : X} (hx₀ : IsAlmostAutomorphicPt G x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a : G, dist (a • x₀) x₀ < δ → dist (a⁻¹ • x₀) x₀ < ε := by
  by_contra hcon
  push Not at hcon
  have hex (n : ℕ) : ∃ a : G, dist (a • x₀) x₀ < 1 / (n + 1 : ℝ) ∧ ε ≤ dist (a⁻¹ • x₀) x₀ :=
    hcon (1 / (n + 1 : ℝ)) (by positivity)
  let a : ℕ → G := fun n ↦ Classical.choose (hex n)
  have ha (n : ℕ) := Classical.choose_spec (hex n)
  have hlim : Tendsto (fun n ↦ a n • x₀) atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun n hn ↦ (ha n).1.trans (lt_of_le_of_lt ?_ hN)⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  have hinv := isAlmostAutomorphicPt_iff.mp hx₀ a x₀ hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinv ε hε
  linarith [hN N le_rfl, (ha N).2]

private theorem aa_pointwise_bound {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [MulAction G X] {x₀ : X} (hx₀ : IsAlmostAutomorphicPt G x₀) (z : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ k : G, dist (k • x₀) z < 1 / (m + 1 : ℝ) → dist (k⁻¹ • z) x₀ ≤ ε / 2 := by
  by_contra hcon
  push Not at hcon
  let k : ℕ → G := fun m ↦ Classical.choose (hcon m)
  have hk (m : ℕ) := Classical.choose_spec (hcon m)
  have hlim : Tendsto (fun m ↦ k m • x₀) atTop (𝓝 z) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun m hm ↦ (hk m).1.trans (lt_of_le_of_lt ?_ hN)⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  have hinv := isAlmostAutomorphicPt_iff.mp hx₀ k z hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinv (ε / 2) (half_pos hε)
  linarith [hN N le_rfl, (hk N).2]

private theorem aa_joint_delta {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {x₀ : X} (hx₀ : IsAlmostAutomorphicPt G x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : G,
      dist (a • x₀) x₀ < δ → dist (b • x₀) x₀ < δ → dist ((a⁻¹ * b) • x₀) x₀ < ε := by
  let K : Set X := closure (MulAction.orbit G x₀)
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have _ : Nonempty K := ⟨⟨x₀, subset_closure (MulAction.mem_orbit_self x₀)⟩⟩
  let F : ℕ → Set K := fun m ↦
    {z : K | ∀ k : G, dist (k • x₀) z.1 < 1 / (m + 1 : ℝ) → dist (k⁻¹ • z.1) x₀ ≤ ε / 2}
  have hF_cl (m : ℕ) : IsClosed (F m) := by
    have heq : F m = ⋂ k : G,
        {z : K | 1 / (m + 1 : ℝ) ≤ dist (k • x₀) z.1} ∪
        {z : K | dist (k⁻¹ • z.1) x₀ ≤ ε / 2} := by
      ext z
      simp only [F, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, imp_iff_not_or, not_lt]
    rw [heq]
    refine isClosed_iInter fun k ↦
      (isClosed_le continuous_const
        (continuous_const.dist continuous_subtype_val)).union
      (isClosed_le
        (((continuous_const_smul k⁻¹).comp continuous_subtype_val).dist continuous_const)
        continuous_const)
  have hF_cov : (⋃ m : ℕ, F m) = Set.univ := by
    refine Set.eq_univ_of_forall fun z ↦ ?_
    obtain ⟨m, hm⟩ := aa_pointwise_bound hx₀ z.1 hε
    exact Set.mem_iUnion.mpr ⟨m, hm⟩
  obtain ⟨m₀, w₀, hw₀⟩ := nonempty_interior_of_iUnion_of_closed hF_cl hF_cov
  obtain ⟨r₀, hr₀_pos, hball₀⟩ := Metric.isOpen_iff.mp isOpen_interior w₀ hw₀
  let r : ℝ := min (r₀ / 2) (1 / (2 * (m₀ + 1 : ℝ)))
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (by positivity)
  obtain ⟨y_orb, hy_orb, hy_dist⟩ :=
    Metric.mem_closure_iff.mp w₀.2 (r / 2) (half_pos hr_pos)
  obtain ⟨s, rfl⟩ := hy_orb
  have hs_cont : ContinuousAt (s • · : X → X) x₀ := (continuous_const_smul s).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hs_cont (r / 2) (half_pos hr_pos)
  refine ⟨δ, hδ_pos, fun a b ha hb ↦ ?_⟩
  have hsa : dist ((s * a) • x₀) w₀.1 < r := by
    rw [mul_smul]
    calc dist (s • (a • x₀)) w₀.1
        ≤ dist (s • (a • x₀)) (s • x₀) + dist (s • x₀) w₀.1 := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add (hδ ha) (by rwa [dist_comm])
      _ = r := add_halves r
  have hsb : dist ((s * b) • x₀) w₀.1 < r := by
    rw [mul_smul]
    calc dist (s • (b • x₀)) w₀.1
        ≤ dist (s • (b • x₀)) (s • x₀) + dist (s • x₀) w₀.1 := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add (hδ hb) (by rwa [dist_comm])
      _ = r := add_halves r
  have hsb_K : (⟨(s * b) • x₀, subset_closure ⟨s * b, rfl⟩⟩ : K) ∈ F m₀ := by
    refine interior_subset (hball₀ ?_)
    change dist ((s * b) • x₀) w₀.1 < r₀
    have hr_lt : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
    exact hsb.trans hr_lt
  have htwo_div : 2 * (1 / (2 * (m₀ + 1 : ℝ))) = 1 / (m₀ + 1 : ℝ) := by
    have hm_ne : (m₀ + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have hd_ab : dist ((s * a) • x₀) ((s * b) • x₀) < 1 / (m₀ + 1 : ℝ) := by
    calc dist ((s * a) • x₀) ((s * b) • x₀)
        ≤ dist ((s * a) • x₀) w₀.1 + dist w₀.1 ((s * b) • x₀) := dist_triangle _ _ _
      _ = dist ((s * a) • x₀) w₀.1 + dist ((s * b) • x₀) w₀.1 := by rw [dist_comm w₀.1]
      _ < r + r := add_lt_add hsa hsb
      _ = 2 * r := (two_mul r).symm
      _ ≤ 2 * (1 / (2 * (m₀ + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
      _ = 1 / (m₀ + 1 : ℝ) := htwo_div
  have hle_half : dist (((s * a)⁻¹ * (s * b)) • x₀) x₀ ≤ ε / 2 := by
    rw [mul_smul]
    exact hsb_K (s * a) hd_ab
  have hsimp : (s * a)⁻¹ * (s * b) = a⁻¹ * b := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rw [hsimp] at hle_half
  linarith

/-- **Flor's equicontinuous factor separation theorem**: if $x_0$ is an almost automorphic point in
a compact metrizable dynamical system $(X, G)$ with $g_0 \cdot x_0 \neq x_0$, then there exist a
compact Hausdorff topological group $H$ and a group homomorphism $\varphi : G \to^* H$ with
$\varphi(g_0) \neq 1$. -/
theorem exists_compactGroup_hom_ne_one_of_isAlmostAutomorphicPt {G : Type u} {X : Type v}
    [Group G] [UniformSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {x₀ : X} (hx₀ : IsAlmostAutomorphicPt G x₀)
    {g₀ : G} (hg₀ : g₀ • x₀ ≠ x₀) :
    ∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
      (_ : CompactSpace H) (_ : T2Space H) (φ : G →* H), φ g₀ ≠ 1 := by
  let ms : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let d : X → X → ℝ := @dist X ms.toDist
  let W : ℝ → Set (OrbitUniform G × OrbitUniform G) := fun ε ↦
    {p | d ((p.1.val⁻¹ * p.2.val) • x₀) x₀ < ε}
  let fB : FilterBasis (OrbitUniform G × OrbitUniform G) :=
    { sets := Set.range fun ε : {r : ℝ // 0 < r} ↦ W ε.1
      nonempty := ⟨W 1, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩
      inter_sets := by
        rintro _ _ ⟨⟨ε₁, hε₁⟩, rfl⟩ ⟨⟨ε₂, hε₂⟩, rfl⟩
        refine ⟨W (min ε₁ ε₂), ⟨⟨min ε₁ ε₂, lt_min hε₁ hε₂⟩, rfl⟩, fun p hp ↦ ?_⟩
        have hp' : d ((p.1.val⁻¹ * p.2.val) • x₀) x₀ < min ε₁ ε₂ := hp
        change d ((p.1.val⁻¹ * p.2.val) • x₀) x₀ < ε₁ ∧
          d ((p.1.val⁻¹ * p.2.val) • x₀) x₀ < ε₂
        exact ⟨lt_of_lt_of_le hp' (min_le_left _ _), lt_of_lt_of_le hp' (min_le_right _ _)⟩ }
  let uCore : UniformSpace.Core (OrbitUniform G) :=
    UniformSpace.Core.mkOfBasis fB
      (by
        rintro _ ⟨⟨ε, hε⟩, rfl⟩ ⟨a⟩
        change d ((a⁻¹ * a) • x₀) x₀ < ε
        rw [inv_mul_cancel, one_smul]
        simpa [d] using hε)
      (by
        rintro _ ⟨⟨ε, hε⟩, rfl⟩
        obtain ⟨δ, hδ, hsym⟩ := @aa_symm_delta G X _ ms _ x₀ hx₀ ε hε
        refine ⟨W δ, ⟨⟨δ, hδ⟩, rfl⟩, fun p hp ↦ ?_⟩
        change d ((p.2.val⁻¹ * p.1.val) • x₀) x₀ < ε
        have hinv : p.2.val⁻¹ * p.1.val = (p.1.val⁻¹ * p.2.val)⁻¹ := by simp
        rw [hinv]
        exact hsym _ hp)
      (by
        rintro _ ⟨⟨ε, hε⟩, rfl⟩
        obtain ⟨δ, hδ, hjoint⟩ := @aa_joint_delta G X _ ms _ _ _ x₀ hx₀ ε hε
        obtain ⟨δ₁, hδ₁, hsym⟩ := @aa_symm_delta G X _ ms _ x₀ hx₀ δ hδ
        refine ⟨W (min δ δ₁), ⟨⟨min δ δ₁, lt_min hδ hδ₁⟩, rfl⟩, ?_⟩
        rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
        have hab₁ : d ((a.val⁻¹ * b.val) • x₀) x₀ < δ₁ :=
          lt_of_lt_of_le hab (min_le_right _ _)
        have hba : d ((b.val⁻¹ * a.val) • x₀) x₀ < δ := by
          have hinv : b.val⁻¹ * a.val = (a.val⁻¹ * b.val)⁻¹ := by simp
          rw [hinv]; exact hsym _ hab₁
        have hbc' : d ((b.val⁻¹ * c.val) • x₀) x₀ < δ :=
          lt_of_lt_of_le hbc (min_le_left _ _)
        have hprod : (b.val⁻¹ * a.val)⁻¹ * (b.val⁻¹ * c.val) = a.val⁻¹ * c.val := by
          rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
        change d ((a.val⁻¹ * c.val) • x₀) x₀ < ε
        rw [← hprod]
        exact hjoint _ _ hba hbc')
  let uOrb : UniformSpace (OrbitUniform G) := UniformSpace.ofCore uCore
  let _ : UniformSpace (OrbitUniform G) := uOrb
  have hbasis_uOrb : (𝓤 (OrbitUniform G)).HasBasis (fun ε : ℝ ↦ 0 < ε) W := by
    refine ⟨fun s ↦ ?_⟩
    change s ∈ fB.filter ↔ _
    rw [fB.mem_filter_iff]
    constructor
    · rintro ⟨_, ⟨⟨ε, hε⟩, rfl⟩, hsub⟩
      exact ⟨ε, hε, hsub⟩
    · rintro ⟨ε, hε, hsub⟩
      exact ⟨W ε, ⟨⟨ε, hε⟩, rfl⟩, hsub⟩
  have htb_orb : TotallyBounded (Set.univ : Set (OrbitUniform G)) := by
    rw [hbasis_uOrb.totallyBounded_iff]
    intro ε hε
    obtain ⟨δ, hδ, hsym⟩ := @aa_symm_delta G X _ ms _ x₀ hx₀ ε hε
    by_contra hnot
    push Not at hnot
    have hstep (l : List G) : ∃ y : G, ∀ a ∈ l, ¬ d ((a⁻¹ * y) • x₀) x₀ < δ := by
      classical
      have hcov := hnot ((l.map OrbitUniform.mk).toFinset : Set (OrbitUniform G))
        (List.toFinset _).finite_toSet
      obtain ⟨⟨y⟩, -, hy⟩ := Set.not_subset.mp hcov
      refine ⟨y, fun a ha hlt ↦ hy ?_⟩
      have hya : d ((y⁻¹ * a) • x₀) x₀ < ε := by
        have hinv : y⁻¹ * a = (a⁻¹ * y)⁻¹ := by simp
        rw [hinv]; exact hsym _ hlt
      exact Set.mem_iUnion₂.mpr ⟨⟨a⟩, List.mem_toFinset.mpr (List.mem_map_of_mem ha), hya⟩
    let nextL : List G → List G := fun l ↦ l ++ [Classical.choose (hstep l)]
    let chains : ℕ → List G := fun n ↦ nextL^[n] []
    have hchains_succ (n : ℕ) :
        chains (n + 1) = chains n ++ [Classical.choose (hstep (chains n))] :=
      Function.iterate_succ_apply' nextL n []
    have hpref : ∀ {i j : ℕ}, i ≤ j → chains i <+: chains j := by
      intro i j hij
      induction hij with
      | refl => exact List.prefix_rfl
      | @step k _ ih =>
        refine ih.trans ?_
        rw [hchains_succ]
        exact ⟨[_], rfl⟩
    let seq : ℕ → G := fun n ↦ Classical.choose (hstep (chains n))
    have hseq_eq {i j : ℕ} (hij : i < j) : seq i ∈ chains j := by
      obtain ⟨t, ht⟩ := hpref (Nat.succ_le_of_lt hij)
      rw [← ht, hchains_succ]
      simp [seq]
    have hsep {i j : ℕ} (hij : i < j) : ¬ d (((seq i)⁻¹ * seq j) • x₀) x₀ < δ :=
      Classical.choose_spec (hstep (chains j)) (seq i) (hseq_eq hij)
    have hUo : IsOpen {z : X | d z x₀ < δ} :=
      @Metric.isOpen_ball X ms.toPseudoMetricSpace x₀ δ
    have hx₀U : x₀ ∈ {z : X | d z x₀ < δ} := by
      change @dist X ms.toDist x₀ x₀ < δ
      simpa using hδ
    have hret : IsDeltaStarSet {g : G | g • x₀ ∈ {z : X | d z x₀ < δ}} :=
      isDeltaStarRecurrentPt_iff.mp hx₀.isDeltaStarRecurrentPt _ hUo hx₀U
    obtain ⟨_, hgU, i, j, hij, rfl⟩ :=
      isDeltaStarSet_iff.mp hret _ (isDeltaSet_iff.mpr ⟨seq, rfl⟩)
    exact hsep hij hgU
  let Y : Type u := UniformSpace.Completion (OrbitUniform G)
  have hcptY : CompactSpace Y := by
    rw [← isCompact_univ_iff, isCompact_iff_totallyBounded_isComplete]
    refine ⟨?_, isComplete_univ⟩
    have hdense := UniformSpace.Completion.denseRange_coe (α := OrbitUniform G)
    rw [← hdense.closure_eq, ← Set.image_univ]
    exact (htb_orb.image (UniformSpace.Completion.uniformContinuous_coe (OrbitUniform G))).closure
  let L : G → OrbitUniform G → OrbitUniform G := fun g a ↦ ⟨g * a.val⟩
  have hL_ueq : UniformEquicontinuous L := by
    rw [hbasis_uOrb.uniformEquicontinuous_iff hbasis_uOrb]
    refine fun ε hε ↦ ⟨ε, hε, fun a b hab g ↦ ?_⟩
    change d (((g * a.val)⁻¹ * (g * b.val)) • x₀) x₀ < ε
    have hmul : (g * a.val)⁻¹ * (g * b.val) = a.val⁻¹ * b.val := by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [hmul]
    exact hab
  have hL_uc (g : G) : UniformContinuous (L g) := hL_ueq.uniformContinuous g
  let actY : MulAction G Y :=
    { smul g y := UniformSpace.Completion.map (L g) y
      one_smul y := by
        have hid : L 1 = id := by ext ⟨a⟩; simp [L]
        change UniformSpace.Completion.map (L 1) y = y
        rw [hid, UniformSpace.Completion.map_id]; rfl
      mul_smul g₁ g₂ y := by
        have hcomp : L (g₁ * g₂) = L g₁ ∘ L g₂ := by ext ⟨a⟩; simp [L, mul_assoc]
        change UniformSpace.Completion.map (L (g₁ * g₂)) y =
          (UniformSpace.Completion.map (L g₁) ∘ UniformSpace.Completion.map (L g₂)) y
        rw [hcomp, UniformSpace.Completion.map_comp (hL_uc g₁) (hL_uc g₂)] }
  let _ : MulAction G Y := actY
  have hueq_coe : UniformEquicontinuous (fun g : G ↦ ((↑) : OrbitUniform G → Y) ∘ L g) :=
    (UniformSpace.Completion.isUniformInducing_coe (OrbitUniform G)).uniformEquicontinuous_iff.mp
      hL_ueq
  let Φ₀ : OrbitUniform G → UniformFun G Y :=
    UniformFun.ofFun ∘ Function.swap (fun g : G ↦ ((↑) : OrbitUniform G → Y) ∘ L g)
  have hΦ₀_uc : UniformContinuous Φ₀ := uniformEquicontinuous_iff_uniformContinuous.mp hueq_coe
  let Φ : Y → UniformFun G Y := UniformSpace.Completion.extension Φ₀
  have hΦ_uc : UniformContinuous Φ := UniformSpace.Completion.uniformContinuous_extension
  have hΦ_ueq : UniformEquicontinuous (fun g : G ↦ fun y : Y ↦ UniformFun.toFun (Φ y) g) :=
    uniformEquicontinuous_iff_uniformContinuous.mpr hΦ_uc
  have hsmul_eq_Φ : (fun g : G ↦ (g • · : Y → Y)) =
      fun g y ↦ UniformFun.toFun (Φ y) g := by
    funext g
    refine UniformSpace.Completion.denseRange_coe.equalizer
      UniformSpace.Completion.continuous_map (hΦ_ueq.equicontinuous.continuous g) ?_
    funext a
    change UniformSpace.Completion.map (L g) a =
      UniformFun.toFun (UniformSpace.Completion.extension Φ₀ a) g
    rw [UniformSpace.Completion.map_coe (hL_uc g) a,
      UniformSpace.Completion.extension_coe hΦ₀_uc a]
    rfl
  have _ : MulAction.IsUniformEquicontinuous G Y :=
    MulAction.isUniformEquicontinuous_iff.mpr (hsmul_eq_Φ.symm ▸ hΦ_ueq)
  let y₀ : Y := ((⟨1⟩ : OrbitUniform G) : Y)
  have horb_dense : Dense (MulAction.orbit G y₀) := by
    have hrng : MulAction.orbit G y₀ = Set.range ((↑) : OrbitUniform G → Y) := by
      ext y
      simp only [MulAction.mem_orbit_iff, Set.mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨g, rfl⟩
        refine ⟨⟨g⟩, ?_⟩
        change ((⟨g⟩ : OrbitUniform G) : Y) = UniformSpace.Completion.map (L g) y₀
        rw [UniformSpace.Completion.map_coe (hL_uc g)]
        simp [L]
      · rintro ⟨⟨g⟩, rfl⟩
        refine ⟨g, ?_⟩
        change UniformSpace.Completion.map (L g) y₀ = ((⟨g⟩ : OrbitUniform G) : Y)
        rw [UniformSpace.Completion.map_coe (hL_uc g)]
        simp [L]
    rw [hrng]
    exact UniformSpace.Completion.denseRange_coe
  have _ : MulAction.IsMinimal G Y := by
    have hmin_set := MulAction.isMinimalSet_closure_orbit_of_isUniformEquicontinuous (G := G) y₀
    rw [horb_dense.closure_eq] at hmin_set
    exact (MulAction.isMinimalSet_univ_iff.mp hmin_set).2
  have hg₀_ne_y₀ : g₀ • y₀ ≠ y₀ := by
    intro heq
    have hcoe_eq : ((⟨g₀⟩ : OrbitUniform G) : Y) = ((⟨1⟩ : OrbitUniform G) : Y) := by
      have hmap : g₀ • y₀ = ((⟨g₀⟩ : OrbitUniform G) : Y) := by
        change UniformSpace.Completion.map (L g₀) y₀ = _
        rw [UniformSpace.Completion.map_coe (hL_uc g₀)]
        simp [L]
      rwa [← hmap]
    let r₀ : ℝ := d (g₀ • x₀) x₀
    have hr₀ : 0 < r₀ := (@dist_pos X ms (g₀ • x₀) x₀).mpr hg₀
    have hW_mem : W r₀ ∈ 𝓤 (OrbitUniform G) := hbasis_uOrb.mem_of_mem hr₀
    rw [← UniformSpace.Completion.comap_coe_eq_uniformity (OrbitUniform G),
      Filter.mem_comap] at hW_mem
    obtain ⟨U, hU, hUW⟩ := hW_mem
    have hinU : (((⟨1⟩ : OrbitUniform G) : Y), ((⟨g₀⟩ : OrbitUniform G) : Y)) ∈ U := by
      rw [hcoe_eq]
      exact refl_mem_uniformity hU
    have hinW : (⟨1⟩, ⟨g₀⟩) ∈ W r₀ := hUW hinU
    change d ((1⁻¹ * g₀) • x₀) x₀ < r₀ at hinW
    rw [inv_one, one_mul] at hinW
    exact lt_irrefl r₀ hinW
  let H : Type u := MulAction.EllisSemigroup G Y
  let φ : G →* H := MulAction.EllisSemigroup.toEllisSemigroupMonoidHom
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, φ, ?_⟩
  intro hφ1
  have heval := congrArg (fun p : H ↦ p y₀) hφ1
  exact hg₀_ne_y₀ heval

/-- If almost automorphic points are dense in $(2^G, G)$ for a countable discrete group $G$, then
$G$ is maximally almost periodic (`IsMAP G`). -/
theorem isMAP_of_dense_isAlmostAutomorphicPt {G : Type u} [Group G] [Countable G]
    [TopologicalSpace G] [DiscreteTopology G]
    (hdense : Dense {x : BernoulliShift G | IsAlmostAutomorphicPt G x}) : IsMAP G := by
  classical
  rw [isMAP_iff_forall_ne_one]
  intro g₀ hg₀
  let F : Finset G := {1, g₀}
  let p : F → Bool := fun h ↦ decide (h.1 = 1)
  obtain ⟨x₀, hx₀AA, hx₀cyl⟩ :=
    (ShiftSpace.dense_iff_forall_cylinder_nonempty.mp hdense) F p
  rw [ShiftSpace.mem_cylinder_iff] at hx₀cyl
  have hx1 : x₀ 1 = true := by
    simpa [p] using hx₀cyl ⟨1, by simp [F]⟩
  have hxg₀ : x₀ g₀ = false := by
    have := hx₀cyl ⟨g₀, by simp [F]⟩
    simpa [p, hg₀] using this
  have hne : g₀ • x₀ ≠ x₀ := by
    intro heq
    have := congrArg (fun z : BernoulliShift G ↦ z 1) heq
    simp [hx1, hxg₀] at this
  obtain ⟨H, iG, iT, iTG, iC, iT2, φ, hφne⟩ :=
    exists_compactGroup_hom_ne_one_of_isAlmostAutomorphicPt hx₀AA hne
  exact ⟨H, iG, iT, iTG, iC, iT2, φ, continuous_of_discreteTopology, hφne⟩

/-- **Equivalence of MAP, totally bounded left-invariant metrizability, and dense almost
automorphic points**: for a countable discrete group $G$, the following are equivalent:
1. $G$ is maximally almost periodic (`IsMAP G`);
2. $G$ admits a totally bounded left-invariant metric;
3. the set of almost automorphic points in $(2^G, G)$ is dense. -/
theorem thm_sec3_map_tfae (G : Type u) [Group G] [Countable G] [TopologicalSpace G]
    [DiscreteTopology G] :
    List.TFAE
      [IsMAP G,
       ∃ m : MetricSpace G,
         @TotallyBounded G m.toUniformSpace (Set.univ : Set G) ∧
         ∀ g x y : G, @dist G m.toDist (g * x) (g * y) = @dist G m.toDist x y,
       Dense {x : BernoulliShift G | IsAlmostAutomorphicPt G x}] := by
  tfae_have 1 → 2 := exists_totallyBounded_leftInvariantMetric_of_isMAP
  tfae_have 2 → 3
  | ⟨m, htb, hleft⟩ => dense_isAlmostAutomorphicPt_of_totallyBounded_leftInvariantMetric m htb hleft
  tfae_have 3 → 1 := isMAP_of_dense_isAlmostAutomorphicPt
  tfae_finish

/-- **Characterization of maximally almost periodic groups via almost automorphic points**: for any
countable (in particular any countably infinite) discrete group $G$, the set of all almost
automorphic points is dense in $(2^G, G)$ if and only if $G$ is maximally almost periodic
(`IsMAP G`). -/
theorem dense_isAlmostAutomorphicPt_iff_isMAP (G : Type u) [Group G] [Countable G]
    [TopologicalSpace G] [DiscreteTopology G] :
    Dense {x : BernoulliShift G | IsAlmostAutomorphicPt G x} ↔ IsMAP G :=
  (thm_sec3_map_tfae G).out 3 1

/-- For every countable discrete MAP group $G$, the set of all distal points is dense in
$(2^G, G)$. -/
theorem IsMAP.dense_isDistalPoint {G : Type u} [Group G] [Countable G] [TopologicalSpace G]
    [DiscreteTopology G] (hMAP : IsMAP G) :
    Dense {x : BernoulliShift G | IsDistalPoint G x} :=
  dense_isDistalPoint_of_dense_isAlmostAutomorphicPt
    ((dense_isAlmostAutomorphicPt_iff_isMAP G).mpr hMAP)

end Papers.arxiv_2607_26446

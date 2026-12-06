module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kowalski, Katarzyna Słomczyńska,
   "A generic construction of free algebras in varieties of Hilbert algebras and Brouwerian
   semilattices", arXiv:2607.18852v1, https://arxiv.org/abs/2607.18852. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18852.Defs
public import Papers.arxiv_2607_18852.SubtractiveOrderable
public import Papers.arxiv_2607_18852.MastingAndPure
public import Papers.arxiv_2607_18852.AntichainRepresentation
public import Papers.arxiv_2607_18852.LayerPoset
public import Papers.arxiv_2607_18852.FreeExtension
public import Papers.arxiv_2607_18852.SubvarietyLattice
public import Papers.arxiv_2607_18852.LayerPosetZero
public import Papers.arxiv_2607_18852.ZeroQuotientAndInterlacing
public import Papers.arxiv_2607_18852.FreeHilbertAlgebras
public import Papers.arxiv_2607_18852.FreeBrouwerianAndBounds

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

/-!
# Appendix: Poset Construction Algorithms (`arXiv:2607.18852v1`)

Computable formalization of Algorithms 1 (`alg:build-P`) and 2 (`alg:build-P0`), the antichain
selection formula `S(x)`, `S(0)` = layer `1`, Brouwerian correspondences, and the downset removal
characterization from Section 11 (`\label{sec:append}`) of Kowalski and Słomczyńska, *A generic
construction of free algebras in varieties of Hilbert algebras and Brouwerian semilattices*
(`arXiv:2607.18852v1`), over canonical `Mathlib` and `PaperLib` carriers under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `RawAlgPrev`, `AlgPosetHi`, `AlgPosetHo`, `algSHi`, `algSHo`: computable layer-by-layer posets
  indexed by pairs `(L, G)` at layer `≥ 2`.
- `algPosetHiOrderIsoCm`, `mem_algSHi_iff_mem_cmMapSSet`, `algPosetHi_nonempty_orderIso_cmBr`:
  correctness of Algorithm 1 for `FreeHi varHi n` and `FreeBr varBr n`.
- `algPosetHoOrderIsoCm`, `mem_algSHo_iff_mem_cmMapSSet`,
  `algPosetHo_layer_one_iff_mem_cmMapSSet_zero`, `algPosetHo_nonempty_orderIso_cmBo`:
  correctness of Algorithm 2 for `FreeHo varHo n` and `FreeBo varBo n`.

## Source correspondence

Companion to `free-hilbert-algebras-final.tex`
(`arXiv:2607.18852v1`), Section 11 (`sec:append`, `alg:build-P`, `alg:build-P0`).
-/

public section

universe u v w

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language
open scoped FirstOrder

namespace Papers.arxiv_2607_18852

/-! ### 1. Computable Poset Constructions (`AlgPosetHi` and `AlgPosetHo`) -/

section ComputablePoset

/-- Raw nodes across depths `< m` on `n` generators, built by structural recursion on `m`:
depth `0` (`m = 1`) stores `L ⊆ Fin n`, and depth `d + 1` (`m = d + 2`) adjoins pairs `(L, G)`
whose upper-set `G` lives in `RawAlgPrev n (d + 1)`. -/
@[expose, reducible] def RawAlgPrev (n : ℕ) : ℕ → Type
  | 0 => Empty
  | 1 => Finset (Fin n)
  | d + 2 => RawAlgPrev n (d + 1) ⊕ (Finset (Fin n) × Finset (RawAlgPrev n (d + 1)))

instance instDecidableEqRawAlgPrev (n : ℕ) : ∀ m : ℕ, DecidableEq (RawAlgPrev n m)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | 1 => inferInstanceAs (DecidableEq (Finset (Fin n)))
  | d + 2 =>
    let _ : DecidableEq (RawAlgPrev n (d + 1)) := instDecidableEqRawAlgPrev n (d + 1)
    inferInstanceAs (DecidableEq
      (RawAlgPrev n (d + 1) ⊕ (Finset (Fin n) × Finset (RawAlgPrev n (d + 1)))))

/-- Depth index `0, 1, ...` (`layer - 1`) of a node in `RawAlgPrev n m`. -/
@[expose] def rawPrevDepth {n : ℕ} : {m : ℕ} → RawAlgPrev n m → ℕ
  | 0, x => Empty.elim x
  | 1, _ => 0
  | _ + 2, .inl x => rawPrevDepth x
  | d + 2, .inr _ => d + 1

/-- Label `L : Finset (Fin n)` carried by a node in `RawAlgPrev n m`. -/
@[expose] def rawPrevLabel {n : ℕ} : {m : ℕ} → RawAlgPrev n m → Finset (Fin n)
  | 0, x => Empty.elim x
  | 1, L => L
  | _ + 2, .inl x => rawPrevLabel x
  | _ + 2, .inr (L, _) => L

/-- Strict upper-set `G` of a node embedded in `RawAlgPrev n m`. -/
@[expose] def rawPrevAbove {n : ℕ} : {m : ℕ} → RawAlgPrev n m → Finset (RawAlgPrev n m)
  | 0, x => Empty.elim x
  | 1, _ => ∅
  | _ + 2, .inl x => (rawPrevAbove x).map ⟨Sum.inl, Sum.inl_injective⟩
  | _ + 2, .inr (_, G) => G.map ⟨Sum.inl, Sum.inl_injective⟩

/-- Intersection `⋂_{q ∈ G} q.label` computed over `Fin n`. -/
@[expose] def rawPrevInterLabel {n m : ℕ} (G : Finset (RawAlgPrev n m)) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ ∀ q ∈ G, i ∈ rawPrevLabel q)

theorem mem_rawPrevInterLabel_iff {n m : ℕ} (G : Finset (RawAlgPrev n m)) (i : Fin n) :
    i ∈ rawPrevInterLabel G ↔ ∀ q ∈ G, i ∈ rawPrevLabel q := by
  simp [rawPrevInterLabel]

/-- Algorithmic order relation `p ≤ q` on `RawAlgPrev n m`. -/
@[expose] def rawPrevLe {n m : ℕ} (p q : RawAlgPrev n m) : Prop :=
  p = q ∨ q ∈ rawPrevAbove p

@[simp] theorem rawPrevLe_def {n m : ℕ} (p q : RawAlgPrev n m) :
    rawPrevLe p q ↔ p = q ∨ q ∈ rawPrevAbove p := Iff.rfl

instance instDecidableRelRawPrevLe (n m : ℕ) :
    DecidableRel (rawPrevLe (n := n) (m := m)) := fun p q ↦
  inferInstanceAs (Decidable (p = q ∨ q ∈ rawPrevAbove p))

/-- Structural validity predicate for `RawAlgPrev n m` (`allowUniv = false` for `Hi`,
`true` for `Ho`). -/
@[expose] def ValidRawPrev (allowUniv : Bool) (n : ℕ) : ∀ m : ℕ, RawAlgPrev n m → Prop
  | 0, x => Empty.elim x
  | 1, L => allowUniv = true ∨ L ≠ Finset.univ
  | d + 2, .inl x => ValidRawPrev allowUniv n (d + 1) x
  | d + 2, .inr (L, G) =>
    (∀ q ∈ G, ValidRawPrev allowUniv n (d + 1) q) ∧
    (∀ q ∈ G, rawPrevAbove q ⊆ G) ∧
    (∃ q ∈ G, rawPrevDepth q = d) ∧
    (L ⊆ rawPrevInterLabel G ∧ L ≠ rawPrevInterLabel G)

instance instDecidablePredValidRawPrev (allowUniv : Bool) (n : ℕ) :
    ∀ m : ℕ, DecidablePred (ValidRawPrev allowUniv n m)
  | 0 => fun x ↦ Empty.elim x
  | 1 => fun L ↦ inferInstanceAs (Decidable (allowUniv = true ∨ L ≠ Finset.univ))
  | d + 2 => fun x ↦ match x with
    | .inl x => instDecidablePredValidRawPrev allowUniv n (d + 1) x
    | .inr (L, G) =>
      let _ : DecidablePred (ValidRawPrev allowUniv n (d + 1)) :=
        instDecidablePredValidRawPrev allowUniv n (d + 1)
      inferInstanceAs (Decidable ((∀ q ∈ G, ValidRawPrev allowUniv n (d + 1) q) ∧
        (∀ q ∈ G, rawPrevAbove q ⊆ G) ∧ (∃ q ∈ G, rawPrevDepth q = d) ∧
        (L ⊆ rawPrevInterLabel G ∧ L ≠ rawPrevInterLabel G)))

/-- One step of the constructive upper-set enumeration. -/
@[expose] def upperSubsetsStep {α : Type*} [DecidableEq α] (req : α → Finset α)
    (acc : List (Finset α)) (x : α) : List (Finset α) :=
  acc ++ (acc.filter (fun U ↦ decide (req x ⊆ U))).map (insert x)

/-- Constructive enumeration of all `req`-closed subsets of `xs` when `xs` is topologically
ordered with respect to `req`. -/
@[expose] def upperSubsets {α : Type*} [DecidableEq α] (req : α → Finset α)
    (xs : List α) : List (Finset α) :=
  xs.foldl (upperSubsetsStep req) [∅]

/-- Constructive `Nodup` list of all subsets of a `List`. -/
@[expose] def sublistsFinset {α : Type*} [DecidableEq α] (xs : List α) : List (Finset α) :=
  upperSubsets (fun _ ↦ ∅) xs

/-- Constructive `Nodup` list of all strict subsets `L ⊂ I` in `Finset (Fin n)`. -/
@[expose] def properSubsetsList {n : ℕ} (I : Finset (Fin n)) : List (Finset (Fin n)) :=
  (sublistsFinset ((List.finRange n).filter (· ∈ I))).filter (· ≠ I)

/-- Constructive next-layer generator for depth `d + 1` given valid nodes in
`RawAlgPrev n (d + 1)`. Each `G` is emitted once at the minimum generator in
`rawPrevInterLabel G`. -/
@[expose] def validPrevNextLayer (n d : ℕ) (prev : List (RawAlgPrev n (d + 1))) :
    List (RawAlgPrev n (d + 2)) :=
  (List.finRange n).flatMap fun i ↦
    let si := prev.filter (fun q ↦ i ∈ rawPrevLabel q)
    let gs := (upperSubsets rawPrevAbove si).filter fun G ↦
      (∃ q ∈ G, rawPrevDepth q = d) ∧
      (∀ j : Fin n, j < i → ∃ q ∈ G, j ∉ rawPrevLabel q)
    gs.flatMap fun G ↦
      (properSubsetsList (rawPrevInterLabel G)).map fun L ↦
        (Sum.inr (L, G) : RawAlgPrev n (d + 2))

/-- Constructive layer-by-layer list of all valid nodes in `RawAlgPrev n m`. -/
@[expose] def validPrevList (allowUniv : Bool) (n : ℕ) : (m : ℕ) → List (RawAlgPrev n m)
  | 0 => []
  | 1 =>
    let ls := sublistsFinset (List.finRange n)
    if allowUniv then ls else ls.filter (· ≠ Finset.univ)
  | d + 2 =>
    let prev := validPrevList allowUniv n (d + 1)
    prev.map Sum.inl ++ validPrevNextLayer n d prev

theorem rawPrevDepth_lt {n : ℕ} : ∀ {m : ℕ} (p : RawAlgPrev n m), rawPrevDepth p < m
  | 0, p => p.elim | 1, _ => Nat.zero_lt_one
  | _ + 2, .inl x => Nat.lt_succ_of_lt (rawPrevDepth_lt x)
  | d + 2, .inr _ => Nat.lt_succ_self (d + 1)

theorem mem_rawPrevAbove_lt_depth {n : ℕ} :
    ∀ {m : ℕ} {p q : RawAlgPrev n m}, q ∈ rawPrevAbove p → rawPrevDepth q < rawPrevDepth p
  | 0, p, _, _ => p.elim | 1, _, _, hq => (Finset.notMem_empty _ hq).elim
  | m + 2, .inl _, _, hq => by
    rcases Finset.mem_map.mp hq with ⟨_, hq', rfl⟩
    exact mem_rawPrevAbove_lt_depth (m := m + 1) hq'
  | _ + 2, .inr (_, _), _, hq => by
    rcases Finset.mem_map.mp hq with ⟨q', _, rfl⟩; exact rawPrevDepth_lt q'

theorem validRawPrev_of_mem_rawPrevAbove {allowUniv : Bool} {n : ℕ} :
    ∀ {m : ℕ} {p q : RawAlgPrev n m},
      ValidRawPrev allowUniv n m p → q ∈ rawPrevAbove p → ValidRawPrev allowUniv n m q
  | 0, p, _, _, _ => p.elim | 1, _, _, _, hq => (Finset.notMem_empty _ hq).elim
  | m + 2, .inl _, _, hp, hq => by
    rcases Finset.mem_map.mp hq with ⟨_, hq', rfl⟩
    exact validRawPrev_of_mem_rawPrevAbove (m := m + 1) hp hq'
  | _ + 2, .inr (_, _), _, hp, hq => by
    rcases Finset.mem_map.mp hq with ⟨q', hq', rfl⟩; exact hp.1 q' hq'

theorem rawPrevAbove_subset_of_mem_rawPrevAbove {allowUniv : Bool} {n : ℕ} :
    ∀ {m : ℕ} {p q : RawAlgPrev n m},
      ValidRawPrev allowUniv n m p → q ∈ rawPrevAbove p → rawPrevAbove q ⊆ rawPrevAbove p
  | 0, p, _, _, _ => p.elim | 1, _, _, _, hq => (Finset.notMem_empty _ hq).elim
  | m + 2, .inl _, _, hp, hq => by
    rcases Finset.mem_map.mp hq with ⟨_, hq', rfl⟩
    exact Finset.map_subset_map.mpr (rawPrevAbove_subset_of_mem_rawPrevAbove (m := m + 1) hp hq')
  | _ + 2, .inr (_, _), _, hp, hq => by
    rcases Finset.mem_map.mp hq with ⟨q', hq', rfl⟩; exact Finset.map_subset_map.mpr (hp.2.1 q' hq')

theorem rawPrevLabel_subset_of_mem_rawPrevAbove {allowUniv : Bool} {n : ℕ} :
    ∀ {m : ℕ} {p q : RawAlgPrev n m},
      ValidRawPrev allowUniv n m p → q ∈ rawPrevAbove p → rawPrevLabel p ⊆ rawPrevLabel q
  | 0, p, _, _, _ => p.elim | 1, _, _, _, hq => (Finset.notMem_empty _ hq).elim
  | m + 2, .inl _, _, hp, hq => by
    rcases Finset.mem_map.mp hq with ⟨_, hq', rfl⟩
    exact rawPrevLabel_subset_of_mem_rawPrevAbove (m := m + 1) hp hq'
  | _ + 2, .inr (_, _), _, hp, hq => by
    rcases Finset.mem_map.mp hq with ⟨q', hq', rfl⟩
    exact fun i hi ↦ (mem_rawPrevInterLabel_iff _ i).mp (hp.2.2.2.1 hi) q' hq'

private lemma upperSubsets_foldl_props {α : Type*} [DecidableEq α] (req : α → Finset α)
    (key : α → ℕ) :
    ∀ (xs : List α) (seen : Finset α) (acc : List (Finset α)),
      xs.Nodup → (∀ x ∈ xs, x ∉ seen) → (∀ y ∈ seen, req y ⊆ seen) →
      xs.Pairwise (fun a b ↦ key a ≤ key b) →
      (∀ x ∈ xs, ∀ y ∈ req x, (y ∈ seen ∨ y ∈ xs) ∧ key y < key x) →
      acc.Nodup → (∀ U : Finset α, U ∈ acc ↔ U ⊆ seen ∧ ∀ y ∈ U, req y ⊆ U) →
      (xs.foldl (upperSubsetsStep req) acc).Nodup ∧
        (∀ U : Finset α, U ∈ xs.foldl (upperSubsetsStep req) acc ↔
          U ⊆ seen ∪ xs.toFinset ∧ ∀ y ∈ U, req y ⊆ U)
  | [], _, acc, _, _, _, _, _, hnd, hmem => by simpa using ⟨hnd, hmem⟩
  | x :: xs, seen, acc, hnd, hdisj, hcl, hpw, hsub, hacc_nd, hacc_mem => by
    obtain ⟨hx_xs, hxs_nd⟩ := List.nodup_cons.mp hnd
    obtain ⟨hx_pw, hxs_pw⟩ := List.pairwise_cons.mp hpw
    have hx_seen : x ∉ seen := hdisj x List.mem_cons_self
    have hreq_x : req x ⊆ seen := fun y hy ↦ by
      obtain ⟨hy_s | hy_xs, hlt⟩ := hsub x List.mem_cons_self y hy
      · exact hy_s
      · rcases List.mem_cons.mp hy_xs with rfl | htl
        exacts [absurd hlt (lt_irrefl _), absurd hlt (Nat.not_lt_of_ge (hx_pw y htl))]
    let step := upperSubsetsStep req acc x
    have hstep_nd : step.Nodup := List.nodup_append.mpr ⟨hacc_nd, (hacc_nd.filter _).map_on
      fun U₁ h₁ U₂ h₂ heq ↦ by
        have he := congrArg (Finset.erase · x) heq
        rwa [Finset.erase_insert fun h ↦ hx_seen ((hacc_mem U₁).mp
            (List.mem_of_mem_filter h₁) |>.1 h),
          Finset.erase_insert fun h ↦ hx_seen ((hacc_mem U₂).mp
            (List.mem_of_mem_filter h₂) |>.1 h)] at he,
      fun U hU₁ U' hU₂ heq ↦ by
        obtain ⟨V, _, rfl⟩ := List.mem_map.mp hU₂
        exact hx_seen ((hacc_mem U).mp hU₁ |>.1 (heq ▸ Finset.mem_insert_self x V))⟩
    have hstep_mem (U : Finset α) : U ∈ step ↔ U ⊆ insert x seen ∧ ∀ y ∈ U, req y ⊆ U := by
      simp only [step, upperSubsetsStep, List.mem_append, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      refine ⟨?_, fun ⟨hUs, hUc⟩ ↦ ?_⟩
      · rintro (hU | ⟨V, ⟨hV, hreq⟩, rfl⟩)
        · obtain ⟨hVs, hVc⟩ := (hacc_mem U).mp hU
          exact ⟨hVs.trans (Finset.subset_insert _ _), hVc⟩
        · obtain ⟨hVs, hVc⟩ := (hacc_mem V).mp hV
          exact ⟨Finset.insert_subset_insert x hVs, fun y hy ↦ (Finset.mem_insert.mp hy).elim
            (fun h ↦ by subst h; exact hreq.trans (Finset.subset_insert _ _))
            (fun h ↦ (hVc y h).trans (Finset.subset_insert _ _))⟩
      · by_cases hxU : x ∈ U
        · have hsubU : U.erase x ⊆ seen := fun y hy ↦ (Finset.mem_insert.mp
            (hUs (Finset.mem_erase.mp hy).2)).resolve_left (Finset.mem_erase.mp hy).1
          exact Or.inr ⟨U.erase x, ⟨(hacc_mem _).mpr ⟨hsubU, fun y hy ↦ Finset.subset_erase.mpr
            ⟨hUc y (Finset.mem_erase.mp hy).2, fun hxy ↦ hx_seen (hcl y (hsubU hy) hxy)⟩⟩,
            Finset.subset_erase.mpr ⟨hUc x hxU, fun h ↦ hx_seen (hreq_x h)⟩⟩,
            Finset.insert_erase hxU⟩
        · exact Or.inl ((hacc_mem U).mpr ⟨fun y hy ↦
            (Finset.mem_insert.mp (hUs hy)).resolve_left fun h ↦ hxU (h ▸ hy), hUc⟩)
    have hres := upperSubsets_foldl_props req key xs (insert x seen) step hxs_nd
      (fun y hy hm ↦ (Finset.mem_insert.mp hm).elim (fun h ↦ hx_xs (h ▸ hy))
        (hdisj y (List.mem_cons_of_mem x hy)))
      (fun y hy ↦ (Finset.mem_insert.mp hy).elim
        (fun h ↦ by subst h; exact hreq_x.trans (Finset.subset_insert _ _))
        (fun h ↦ (hcl y h).trans (Finset.subset_insert _ _)))
      hxs_pw (fun a ha b hb ↦ by
        obtain ⟨hb_s | hb_xs, hlt⟩ := hsub a (List.mem_cons_of_mem x ha) b hb
        · exact ⟨Or.inl (Finset.mem_insert_of_mem hb_s), hlt⟩
        · rcases List.mem_cons.mp hb_xs with rfl | htl
          exacts [⟨Or.inl (Finset.mem_insert_self _ seen), hlt⟩, ⟨Or.inr htl, hlt⟩])
      hstep_nd hstep_mem
    exact ⟨hres.1, fun U ↦ (hres.2 U).trans (by
      rw [List.toFinset_cons, Finset.union_insert, Finset.insert_union])⟩

private lemma upperSubsets_props {α : Type*} [DecidableEq α] (req : α → Finset α) (key : α → ℕ)
    (xs : List α) (hnd : xs.Nodup) (hpw : xs.Pairwise (fun a b ↦ key a ≤ key b))
    (hsub : ∀ x ∈ xs, ∀ y ∈ req x, y ∈ xs ∧ key y < key x) :
    (upperSubsets req xs).Nodup ∧
      ∀ U : Finset α, U ∈ upperSubsets req xs ↔ U ⊆ xs.toFinset ∧ ∀ y ∈ U, req y ⊆ U :=
  upperSubsets_foldl_props req key xs ∅ [∅] hnd (fun _ _ ↦ Finset.notMem_empty _)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) hpw
    (fun x hx y hy ↦ let ⟨hm, hlt⟩ := hsub x hx y hy; ⟨Or.inr hm, hlt⟩)
    (List.nodup_singleton ∅) fun U ↦ ⟨fun h ↦ by rcases List.mem_singleton.mp h with rfl; simp,
      fun h ↦ List.mem_singleton.mpr (Finset.subset_empty.mp h.1)⟩

private lemma sublistsFinset_props {α : Type*} [DecidableEq α] (xs : List α) (hnd : xs.Nodup) :
    (sublistsFinset xs).Nodup ∧ ∀ S : Finset α, S ∈ sublistsFinset xs ↔ S ⊆ xs.toFinset :=
  let h := upperSubsets_props (fun _ ↦ ∅) (fun _ ↦ 0) xs hnd
    (List.pairwise_of_forall fun _ _ ↦ le_rfl) fun _ _ _ hy ↦ (Finset.notMem_empty _ hy).elim
  ⟨h.1, fun S ↦ (h.2 S).trans (by simp)⟩

private lemma mem_properSubsetsList_iff {n : ℕ} (I L : Finset (Fin n)) :
    L ∈ properSubsetsList I ↔ L ⊂ I := by
  have h := (sublistsFinset_props ((List.finRange n).filter (· ∈ I))
    ((List.nodup_finRange n).filter _)).2 L
  simp only [properSubsetsList, List.mem_filter, decide_eq_true_eq, h, List.toFinset_filter,
    List.toFinset_finRange, Finset.filter_univ_mem]
  exact Finset.ssubset_iff_subset_ne.symm

private lemma properSubsetsList_nodup {n : ℕ} (I : Finset (Fin n)) :
    (properSubsetsList I).Nodup :=
  ((sublistsFinset_props _ ((List.nodup_finRange n).filter _)).1).filter _

private lemma validPrevList_props (allowUniv : Bool) (n : ℕ) : ∀ m : ℕ,
    (validPrevList allowUniv n m).Nodup ∧
    (validPrevList allowUniv n m).Pairwise (fun a b ↦ rawPrevDepth a ≤ rawPrevDepth b) ∧
    (∀ x : RawAlgPrev n m, x ∈ validPrevList allowUniv n m ↔ ValidRawPrev allowUniv n m x)
  | 0 => ⟨List.nodup_nil, List.Pairwise.nil, fun x ↦ x.elim⟩
  | 1 => let h := sublistsFinset_props (List.finRange n) (List.nodup_finRange n)
    ⟨by cases allowUniv <;> [exact h.1.filter _; exact h.1],
      List.pairwise_of_forall fun _ _ ↦ le_rfl,
      fun L ↦ by cases allowUniv <;> simp [validPrevList, ValidRawPrev, h.2 L]⟩
  | d + 2 => by
    obtain ⟨hnd_p, hpw_p, hmem_p⟩ := validPrevList_props allowUniv n (d + 1)
    let prev := validPrevList allowUniv n (d + 1)
    let si (i : Fin n) := prev.filter (fun q ↦ i ∈ rawPrevLabel q)
    have hsi (i : Fin n) : (upperSubsets rawPrevAbove (si i)).Nodup ∧
        ∀ G : Finset (RawAlgPrev n (d + 1)), G ∈ upperSubsets rawPrevAbove (si i) ↔
          (∀ q ∈ G, ValidRawPrev allowUniv n (d + 1) q ∧ i ∈ rawPrevLabel q) ∧
          (∀ q ∈ G, rawPrevAbove q ⊆ G) := by
      have hres := upperSubsets_props rawPrevAbove rawPrevDepth (si i) (hnd_p.filter _)
        (hpw_p.filter _) fun q hq r hr ↦ by
          obtain ⟨hq1, hq2⟩ := List.mem_filter.mp hq; have hqv := (hmem_p q).mp hq1
          exact ⟨List.mem_filter.mpr ⟨(hmem_p r).mpr (validRawPrev_of_mem_rawPrevAbove hqv hr),
            decide_eq_true_iff.mpr (rawPrevLabel_subset_of_mem_rawPrevAbove hqv hr
              (decide_eq_true_iff.mp hq2))⟩, mem_rawPrevAbove_lt_depth hr⟩
      refine ⟨hres.1, fun G ↦ (hres.2 G).trans (and_congr ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
        Iff.rfl)⟩
      · have hqs := List.mem_filter.mp (List.mem_toFinset.mp (h hq))
        exact ⟨(hmem_p q).mp hqs.1, decide_eq_true_iff.mp hqs.2⟩
      · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(hmem_p q).mpr (h q hq).1,
          decide_eq_true_iff.mpr (h q hq).2⟩)
    have hnext_nd : (validPrevNextLayer n d prev).Nodup := by
      rw [validPrevNextLayer, List.nodup_flatMap]
      refine ⟨fun i _ ↦ List.nodup_flatMap.mpr ⟨fun G _ ↦ (properSubsetsList_nodup _).map
          fun _ _ h ↦ by cases h; rfl,
        ((hsi i).1.filter _).pairwise_of_forall_ne fun G₁ _ G₂ _ hne x hx₁ hx₂ ↦ by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
          obtain ⟨_, _, heq⟩ := List.mem_map.mp hx₂; exact hne (by cases heq; rfl)⟩,
        (List.nodup_finRange n).pairwise_of_forall_ne fun i₁ _ i₂ _ hne x hx₁ hx₂ ↦ by
          obtain ⟨G₁, hG₁, hx₁'⟩ := List.mem_flatMap.mp hx₁
          obtain ⟨G₂, hG₂, hx₂'⟩ := List.mem_flatMap.mp hx₂
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁'; obtain ⟨_, _, heq⟩ := List.mem_map.mp hx₂'
          obtain rfl : G₁ = G₂ := by cases heq; rfl
          rcases lt_trichotomy i₁ i₂ with hlt | rfl | hlt
          · obtain ⟨q, hq, hnq⟩ := (decide_eq_true_iff.mp (List.mem_filter.mp hG₂).2).2 i₁ hlt
            exact hnq ((((hsi i₁).2 G₁).mp (List.mem_filter.mp hG₁).1).1 q hq).2
          · exact hne rfl
          · obtain ⟨q, hq, hnq⟩ := (decide_eq_true_iff.mp (List.mem_filter.mp hG₁).2).2 i₂ hlt
            exact hnq ((((hsi i₂).2 G₁).mp (List.mem_filter.mp hG₂).1).1 q hq).2⟩
    have hnext_mem (x : RawAlgPrev n (d + 2)) :
        x ∈ validPrevNextLayer n d prev ↔
          ∃ L G, x = .inr (L, G) ∧ ValidRawPrev allowUniv n (d + 2) (.inr (L, G)) := by
      refine ⟨fun hx ↦ ?_, fun ⟨L, G, heq, hval, hcl, hdep, hLsub, hLne⟩ ↦ ?_⟩
      · obtain ⟨i, _, hx'⟩ := List.mem_flatMap.mp hx
        obtain ⟨G, hG, hx''⟩ := List.mem_flatMap.mp hx'
        obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hx''
        have hG' := ((hsi i).2 G).mp (List.mem_filter.mp hG).1
        exact ⟨L, G, rfl, fun q hq ↦ (hG'.1 q hq).1, hG'.2,
          (decide_eq_true_iff.mp (List.mem_filter.mp hG).2).1,
          Finset.ssubset_iff_subset_ne.mp ((mem_properSubsetsList_iff _ L).mp hL)⟩
      · subst heq
        have hLss : L ⊂ rawPrevInterLabel G := Finset.ssubset_iff_subset_ne.mpr ⟨hLsub, hLne⟩
        have hne : (rawPrevInterLabel G).Nonempty := by_contra fun hem ↦
          Finset.not_ssubset_empty L ((Finset.not_nonempty_iff_eq_empty.mp hem) ▸ hLss)
        let i := (rawPrevInterLabel G).min' hne
        refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_flatMap.mpr ⟨G,
          List.mem_filter.mpr ⟨((hsi i).2 G).mpr ⟨fun q hq ↦ ⟨hval q hq,
            (mem_rawPrevInterLabel_iff G i).mp (Finset.min'_mem _ hne) q hq⟩, hcl⟩,
            decide_eq_true_iff.mpr ⟨hdep, fun j hj ↦ by
              have hnj : j ∉ rawPrevInterLabel G :=
                fun hm ↦ Nat.not_lt_of_ge (Finset.min'_le _ j hm) hj
              rw [mem_rawPrevInterLabel_iff] at hnj; push Not at hnj; exact hnj⟩⟩,
          List.mem_map.mpr ⟨L, (mem_properSubsetsList_iff _ L).mpr hLss, rfl⟩⟩⟩
    refine ⟨List.nodup_append.mpr ⟨hnd_p.map Sum.inl_injective, hnext_nd, fun x hx₁ y hx₂ heq ↦ by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
        obtain ⟨_, _, heq', _⟩ := (hnext_mem y).mp hx₂; rw [← heq] at heq'; cases heq'⟩,
      List.pairwise_append.mpr ⟨List.pairwise_map.mpr (hpw_p.imp fun h ↦ h),
        List.pairwise_of_forall_mem_list fun a ha b hb ↦ by
          obtain ⟨_, _, rfl, _⟩ := (hnext_mem a).mp ha
          obtain ⟨_, _, rfl, _⟩ := (hnext_mem b).mp hb; exact le_rfl,
        fun a ha b hb ↦ by
          obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
          obtain ⟨_, _, rfl, _⟩ := (hnext_mem b).mp hb; exact (rawPrevDepth_lt a').le⟩,
      fun x ↦ ?_⟩
    simp only [validPrevList, List.mem_append, List.mem_map]
    cases x with
    | inl y =>
      refine ⟨fun h ↦ h.elim (fun ⟨_, hy', heq⟩ ↦ ?_) fun h ↦ ?_,
        fun h ↦ Or.inl ⟨y, (hmem_p y).mpr h, rfl⟩⟩
      · cases heq; exact (hmem_p _).mp hy'
      · obtain ⟨_, _, heq, _⟩ := (hnext_mem (.inl y)).mp h; cases heq
    | inr p =>
      rcases p with ⟨L, G⟩
      refine ⟨fun h ↦ h.elim (fun ⟨_, _, heq⟩ ↦ by cases heq) fun h ↦ ?_,
        fun h ↦ Or.inr ((hnext_mem (.inr (L, G))).mpr ⟨L, G, rfl, h⟩)⟩
      obtain ⟨_, _, heq, hv⟩ := (hnext_mem (.inr (L, G))).mp h; cases heq; exact hv

theorem validPrevList_nodup (allowUniv : Bool) (n m : ℕ) :
    (validPrevList allowUniv n m).Nodup := (validPrevList_props allowUniv n m).1

theorem mem_validPrevList_iff (allowUniv : Bool) (n m : ℕ) (x : RawAlgPrev n m) :
    x ∈ validPrevList allowUniv n m ↔ ValidRawPrev allowUniv n m x :=
  (validPrevList_props allowUniv n m).2.2 x

/-- Constructive `Finset` of all valid nodes in `RawAlgPrev n m`. -/
@[expose] def validPrevFinset (allowUniv : Bool) (n m : ℕ) : Finset (RawAlgPrev n m) :=
  ⟨Multiset.ofList (validPrevList allowUniv n m), validPrevList_nodup allowUniv n m⟩

theorem mem_validPrevFinset_iff (allowUniv : Bool) (n m : ℕ) (x : RawAlgPrev n m) :
    x ∈ validPrevFinset allowUniv n m ↔ ValidRawPrev allowUniv n m x :=
  mem_validPrevList_iff allowUniv n m x

theorem card_validPrevFinset (allowUniv : Bool) (n m : ℕ) :
    (validPrevFinset allowUniv n m).card = (validPrevList allowUniv n m).length := rfl

private lemma rawPrevInterLabel_map_inl {n m : ℕ} (G : Finset (RawAlgPrev n (m + 1))) :
    rawPrevInterLabel (m := m + 2) (G.map (⟨Sum.inl, Sum.inl_injective⟩ :
      RawAlgPrev n (m + 1) ↪ RawAlgPrev n (m + 2))) = rawPrevInterLabel G := by
  ext i; simp only [mem_rawPrevInterLabel_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; rfl

private lemma rawPrev_desc_core {allowUniv : Bool} {n : ℕ} :
    ∀ (m : ℕ) (p : RawAlgPrev n m), ValidRawPrev allowUniv n m p → 1 ≤ rawPrevDepth p →
      (∃ q ∈ rawPrevAbove p, rawPrevDepth q = rawPrevDepth p - 1) ∧
      rawPrevLabel p ⊆ rawPrevInterLabel (rawPrevAbove p) ∧
      rawPrevLabel p ≠ rawPrevInterLabel (rawPrevAbove p)
  | 0, p, _, _ => p.elim | 1, _, _, h => absurd h (by simp [rawPrevDepth])
  | m + 2, .inl x, hp, h =>
    let ⟨⟨q, hq, hqd⟩, hsub, hne⟩ := rawPrev_desc_core (m + 1) x hp h
    ⟨⟨.inl q, Finset.mem_map.mpr ⟨q, hq, rfl⟩, hqd⟩,
      by change rawPrevLabel x ⊆ rawPrevInterLabel ((rawPrevAbove x).map _);
         rwa [rawPrevInterLabel_map_inl],
      by change rawPrevLabel x ≠ rawPrevInterLabel ((rawPrevAbove x).map _);
         rwa [rawPrevInterLabel_map_inl]⟩
  | _ + 2, .inr (_, G), hp, _ =>
    let ⟨q, hq, hqd⟩ := hp.2.2.1
    ⟨⟨.inl q, Finset.mem_map.mpr ⟨q, hq, rfl⟩, hqd⟩,
      by change _ ⊆ rawPrevInterLabel (G.map _); rw [rawPrevInterLabel_map_inl]; exact hp.2.2.2.1,
      by change _ ≠ rawPrevInterLabel (G.map _); rw [rawPrevInterLabel_map_inl]; exact hp.2.2.2.2⟩

private lemma rawPrev_mk_zero {allowUniv : Bool} {n : ℕ} :
    ∀ (m : ℕ), 1 ≤ m → ∀ L : Finset (Fin n), (allowUniv = true ∨ L ≠ Finset.univ) →
      ∃ p : RawAlgPrev n m, ValidRawPrev allowUniv n m p ∧ rawPrevDepth p = 0 ∧
        rawPrevLabel p = L ∧ rawPrevAbove p = ∅
  | 0, hm, _, _ => absurd hm (by omega) | 1, _, L, hL => ⟨L, hL, rfl, rfl, rfl⟩
  | d + 2, _, L, hL => let ⟨p', hp', hpd, hpl, hpa⟩ := rawPrev_mk_zero (d + 1) (Nat.succ_pos _) L hL
    ⟨.inl p', hp', hpd, hpl, by simp [rawPrevAbove, hpa]⟩

private lemma rawPrev_depth_zero_uniq {n : ℕ} :
    ∀ {m : ℕ} {p₁ p₂ : RawAlgPrev n m},
      rawPrevDepth p₁ = 0 → rawPrevDepth p₂ = 0 → rawPrevLabel p₁ = rawPrevLabel p₂ → p₁ = p₂
  | 0, p₁, _, _, _, _ => p₁.elim | 1, _, _, _, _, hl => hl
  | _ + 2, .inr _, _, h1, _, _ => absurd h1 (by simp [rawPrevDepth])
  | _ + 2, .inl _, .inr _, _, h2, _ => absurd h2 (by simp [rawPrevDepth])
  | m + 2, .inl _, .inl _, h1, h2, hl =>
    congrArg Sum.inl (rawPrev_depth_zero_uniq (m := m + 1) h1 h2 hl)

private lemma rawPrev_mk_core {allowUniv : Bool} {n : ℕ} :
    ∀ {m d : ℕ}, d + 2 ≤ m → ∀ (L : Finset (Fin n)) (G : Finset (RawAlgPrev n m)),
      (∀ q ∈ G, ValidRawPrev allowUniv n m q) → (∀ q ∈ G, rawPrevDepth q ≤ d) →
      (∀ q ∈ G, rawPrevAbove q ⊆ G) → (∃ q ∈ G, rawPrevDepth q = d) →
      L ⊆ rawPrevInterLabel G → L ≠ rawPrevInterLabel G →
      ∃ p : RawAlgPrev n m, ValidRawPrev allowUniv n m p ∧ rawPrevDepth p = d + 1 ∧
        rawPrevLabel p = L ∧ rawPrevAbove p = G
  | 0, _, hm, _, _, _, _, _, _, _, _ | 1, _, hm, _, _, _, _, _, _, _, _ => absurd hm (by omega)
  | m' + 2, d, hm, L, G, hval, hdep, hcl, hne_d, hLsub, hLne => by
    have hinl (q : RawAlgPrev n (m' + 2)) (hq : q ∈ G) :
        ∃ q' : RawAlgPrev n (m' + 1), Sum.inl q' = q := match q with
      | .inl q' => ⟨q', rfl⟩
      | .inr _ => absurd (hdep _ hq) (by change ¬ m' + 1 ≤ d; omega)
    let emb : RawAlgPrev n (m' + 1) ↪ RawAlgPrev n (m' + 2) := ⟨Sum.inl, Sum.inl_injective⟩
    let G' : Finset (RawAlgPrev n (m' + 1)) := G.preimage Sum.inl Sum.inl_injective.injOn
    have hG'_map : G'.map emb = G := by
      ext q; simp only [G', emb, Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨q', hq', h⟩ ↦ h ▸ hq', fun hq ↦ let ⟨q', h⟩ := hinl q hq; ⟨q', h.symm ▸ hq, h⟩⟩
    have hI_eq : rawPrevInterLabel G = rawPrevInterLabel G' :=
      hG'_map ▸ rawPrevInterLabel_map_inl G'
    have hG'_d : ∃ q' ∈ G', rawPrevDepth q' = d :=
      let ⟨q, hq, hqd⟩ := hne_d; let ⟨q', h⟩ := hinl q hq
      ⟨q', Finset.mem_preimage.mpr (h.symm ▸ hq), by rw [← h] at hqd; exact hqd⟩
    have hG'_val q' (hq' : q' ∈ G') := hval (.inl q') (Finset.mem_preimage.mp hq')
    have hG'_cl q' (hq' : q' ∈ G') : rawPrevAbove q' ⊆ G' := fun r hr ↦ Finset.mem_preimage.mpr
      (hcl (.inl q') (Finset.mem_preimage.mp hq') (Finset.mem_map.mpr ⟨r, hr, rfl⟩))
    by_cases hdm : d = m'
    · subst hdm
      exact ⟨.inr (L, G'), ⟨hG'_val, hG'_cl, hG'_d, hI_eq ▸ hLsub, hI_eq ▸ hLne⟩, rfl, rfl, hG'_map⟩
    · obtain ⟨p', hp'v, hp'd, hp'l, hp'a⟩ := rawPrev_mk_core (by omega : d + 2 ≤ m' + 1) L G'
        hG'_val (fun q' hq' ↦ hdep (.inl q') (Finset.mem_preimage.mp hq')) hG'_cl hG'_d
        (hI_eq ▸ hLsub) (hI_eq ▸ hLne)
      exact ⟨.inl p', hp'v, hp'd, hp'l, by change (rawPrevAbove p').map emb = G; rw [hp'a, hG'_map]⟩

private lemma rawPrev_uniq_core {n : ℕ} :
    ∀ {m : ℕ} {p₁ p₂ : RawAlgPrev n m},
      1 ≤ rawPrevDepth p₁ → rawPrevDepth p₁ = rawPrevDepth p₂ →
      rawPrevLabel p₁ = rawPrevLabel p₂ → rawPrevAbove p₁ = rawPrevAbove p₂ → p₁ = p₂
  | 0, p₁, _, _, _, _, _ => p₁.elim | 1, _, _, h1, _, _, _ => absurd h1 (by simp [rawPrevDepth])
  | m + 2, .inl _, .inl _, h1, hd, hl, ha => congrArg Sum.inl
    (rawPrev_uniq_core (m := m + 1) h1 hd hl (Finset.map_injective ⟨Sum.inl, Sum.inl_injective⟩ ha))
  | m' + 2, .inl x₁, .inr _, _, hd, _, _ =>
    absurd hd (by have := rawPrevDepth_lt x₁; change rawPrevDepth x₁ ≠ m' + 1; omega)
  | m' + 2, .inr _, .inl x₂, _, hd, _, _ =>
    absurd hd (by have := rawPrevDepth_lt x₂; change m' + 1 ≠ rawPrevDepth x₂; omega)
  | _ + 2, .inr (L₁, G₁), .inr (L₂, G₂), _, _, hl, ha => by
    have hG : G₁ = G₂ := Finset.map_injective ⟨Sum.inl, Sum.inl_injective⟩ ha
    change L₁ = L₂ at hl; cases hl; cases hG; rfl

theorem rawPrevLe_trans {allowUniv : Bool} {n m : ℕ} {p q r : RawAlgPrev n m}
    (hp : ValidRawPrev allowUniv n m p) (hpq : rawPrevLe p q) (hqr : rawPrevLe q r) :
    rawPrevLe p r :=
  hpq.elim (fun h ↦ h ▸ hqr) fun hpq ↦ hqr.elim (fun h ↦ h ▸ Or.inr hpq)
    fun hqr ↦ Or.inr (rawPrevAbove_subset_of_mem_rawPrevAbove hp hpq hqr)

theorem rawPrev_lt_iff_le_not_ge {n m : ℕ} {p q : RawAlgPrev n m} :
    q ∈ rawPrevAbove p ↔ rawPrevLe p q ∧ ¬ rawPrevLe q p :=
  ⟨fun hpq ↦ ⟨Or.inr hpq, fun hqp ↦ hqp.elim
    (fun h ↦ lt_irrefl _ (h ▸ mem_rawPrevAbove_lt_depth hpq))
    fun hqp ↦ lt_asymm (mem_rawPrevAbove_lt_depth hpq) (mem_rawPrevAbove_lt_depth hqp)⟩,
   fun ⟨hpq, hqp⟩ ↦ hpq.elim (fun h ↦ (hqp (Or.inl h.symm)).elim) id⟩

theorem rawPrevLe_antisymm {n m : ℕ} {p q : RawAlgPrev n m}
    (hpq : rawPrevLe p q) (hqp : rawPrevLe q p) : p = q :=
  hpq.elim id fun hpq ↦ hqp.elim Eq.symm fun hqp ↦
    (lt_asymm (mem_rawPrevAbove_lt_depth hpq) (mem_rawPrevAbove_lt_depth hqp)).elim

/-- Computable layer-by-layer node poset shared by Algorithm 1 (`allowUniv = false`, `m = n`)
and Algorithm 2 (`allowUniv = true`, `m = n + 1`). -/
@[expose] def AlgPosetCore (allowUniv : Bool) (n m : ℕ) : Type :=
  {x : RawAlgPrev n m // ValidRawPrev allowUniv n m x}

/-- Poset `P(n)` produced by Algorithm 1 (`alg:build-P`) for `FreeHi varHi n`. -/
abbrev AlgPosetHi (n : ℕ) : Type := AlgPosetCore false n n

/-- Poset `P_0(n)` produced by Algorithm 2 (`alg:build-P0`) for `FreeHo varHo n`. -/
abbrev AlgPosetHo (n : ℕ) : Type := AlgPosetCore true n (n + 1)

namespace AlgPosetCore

/-- Label `L : Finset (Fin n)` of a node in `AlgPosetCore`. -/
@[expose] def label {allowUniv : Bool} {n m : ℕ} (p : AlgPosetCore allowUniv n m) :
    Finset (Fin n) :=
  rawPrevLabel p.1

/-- Layer `k ≥ 1` (`= depth + 1`) of a node in `AlgPosetCore`. -/
@[expose] def layer {allowUniv : Bool} {n m : ℕ} (p : AlgPosetCore allowUniv n m) : ℕ :=
  rawPrevDepth p.1 + 1

/-- Strict upper-set `G` of `p` inside `AlgPosetCore`. -/
@[expose] def above {allowUniv : Bool} {n m : ℕ} (p : AlgPosetCore allowUniv n m) :
    Finset (AlgPosetCore allowUniv n m) :=
  (rawPrevAbove p.1).attach.map
    ⟨fun ⟨q, hq⟩ ↦ ⟨q, validRawPrev_of_mem_rawPrevAbove p.2 hq⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩

instance instPartialOrder (allowUniv : Bool) (n m : ℕ) :
    PartialOrder (AlgPosetCore allowUniv n m) where
  le p q := rawPrevLe p.1 q.1
  lt p q := q.1 ∈ rawPrevAbove p.1
  le_refl _ := Or.inl rfl
  le_trans p _ _ := rawPrevLe_trans p.2
  lt_iff_le_not_ge _ _ := rawPrev_lt_iff_le_not_ge
  le_antisymm _ _ hpq hqp := Subtype.ext (rawPrevLe_antisymm hpq hqp)

instance instDecidableEq (allowUniv : Bool) (n m : ℕ) :
    DecidableEq (AlgPosetCore allowUniv n m) := Subtype.instDecidableEq

instance instDecidableLE (allowUniv : Bool) (n m : ℕ) :
    DecidableLE (AlgPosetCore allowUniv n m) := fun p q ↦
  if h : rawPrevLe p.1 q.1 then isTrue h else isFalse h

instance instDecidableLT (allowUniv : Bool) (n m : ℕ) :
    DecidableLT (AlgPosetCore allowUniv n m) := fun p q ↦
  if h : q.1 ∈ rawPrevAbove p.1 then isTrue h else isFalse h

instance instFintype (allowUniv : Bool) (n m : ℕ) :
    Fintype (AlgPosetCore allowUniv n m) :=
  Fintype.subtype (validPrevFinset allowUniv n m) (mem_validPrevFinset_iff allowUniv n m)

@[simp] theorem le_iff {a : Bool} {n m : ℕ} {p q : AlgPosetCore a n m} :
    p ≤ q ↔ rawPrevLe p.1 q.1 := Iff.rfl

@[simp] theorem lt_iff {a : Bool} {n m : ℕ} {p q : AlgPosetCore a n m} :
    p < q ↔ q.1 ∈ rawPrevAbove p.1 := Iff.rfl

@[simp] theorem mem_above_iff {a : Bool} {n m : ℕ} {p q : AlgPosetCore a n m} :
    q ∈ p.above ↔ p < q := by
  simp only [above, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, lt_iff]
  exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ hr, fun h ↦ ⟨q.1, h, rfl⟩⟩

theorem layer_pos {a : Bool} {n m : ℕ} (p : AlgPosetCore a n m) : 1 ≤ p.layer :=
  Nat.succ_le_succ (Nat.zero_le _)

theorem layer_le {a : Bool} {n m : ℕ} (p : AlgPosetCore a n m) : p.layer ≤ m :=
  rawPrevDepth_lt p.1

theorem card_eq {a : Bool} {n m : ℕ} :
    Fintype.card (AlgPosetCore a n m) = (validPrevList a n m).length :=
  (@Fintype.card_of_subtype _ _ (validPrevFinset a n m)
    (mem_validPrevFinset_iff a n m) (instFintype a n m)).trans (card_validPrevFinset a n m)

theorem label_subset_of_lt {a : Bool} {n m : ℕ} {p q : AlgPosetCore a n m} (h : p < q) :
    p.label ⊆ q.label :=
  rawPrevLabel_subset_of_mem_rawPrevAbove p.2 h

theorem layer_strict_anti {a : Bool} {n m : ℕ} {p q : AlgPosetCore a n m} (h : p < q) :
    q.layer < p.layer :=
  Nat.succ_lt_succ (mem_rawPrevAbove_lt_depth h)

theorem label_ne_univ_of_layer_one {n m : ℕ} {p : AlgPosetCore false n m} (hp : p.layer = 1) :
    p.label ≠ Finset.univ := by
  have hval : ∀ {k : ℕ} (x : RawAlgPrev n k), ValidRawPrev false n k x → rawPrevDepth x = 0 →
      rawPrevLabel x ≠ Finset.univ := fun {k} ↦ by
    induction k with
    | zero => exact fun x ↦ x.elim
    | succ k ih => cases k with
      | zero => exact fun _ h _ ↦ h.resolve_left Bool.false_ne_true
      | succ _ => exact fun x hx hxd ↦ match x with
        | .inl y => ih y hx hxd | .inr _ => absurd hxd (by simp [rawPrevDepth])
  exact hval p.1 p.2 (Nat.succ.inj hp)

theorem posetPointDepth_eq_layer {a : Bool} {n m : ℕ} (p : AlgPosetCore a n m) :
    Order.posetPointDepth p = p.layer := by
  suffices h : ∀ k : ℕ, ∀ p : AlgPosetCore a n m, p.layer = k → Order.posetPointDepth p = k from
    h _ p rfl
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    intro p hpk; rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · exact absurd hpk (by have := p.layer_pos; omega)
    · exact posetPointDepth_eq_one_iff_isMax.mpr fun q hle ↦ by_contra fun hne ↦ by
        have hlt := layer_strict_anti (lt_of_le_not_ge hle hne)
        simp only [layer] at hpk hlt; omega
    · refine posetPointDepth_eq_of_lt_iff_mem hk2 (G := {q : AlgPosetCore a n m | p < q})
        (fun q hq ↦ Set.mem_iUnion₂.mpr ⟨q.layer, Finset.mem_Icc.mpr ⟨q.layer_pos,
          by have := layer_strict_anti hq; omega⟩,
          Order.mem_depthLayer_iff.mpr (ih _ (by have := layer_strict_anti hq; omega) q rfl)⟩)
        ?_ (fun _ ↦ Iff.rfl)
      obtain ⟨⟨q, hq, hqd⟩, _⟩ := rawPrev_desc_core m p.1 p.2 (by simp only [layer] at hpk; omega)
      let q' : AlgPosetCore a n m := ⟨q, validRawPrev_of_mem_rawPrevAbove p.2 hq⟩
      exact ⟨q', hq, Order.mem_depthLayer_iff.mpr ((ih _ (by simp only [q', layer] at hpk ⊢; omega)
        q' rfl).trans (by simp only [q', layer] at hpk ⊢; omega))⟩

theorem desc_layer_ge_two {a : Bool} {n m : ℕ} {p : AlgPosetCore a n m} (hp : 2 ≤ p.layer) :
    (∀ q : AlgPosetCore a n m, p < q → q.layer ≤ p.layer - 1) ∧
    (∃ q : AlgPosetCore a n m, p < q ∧ q.layer = p.layer - 1) ∧
    (p.label : Set (Fin n)) ⊆ ⋂ q ∈ {q : AlgPosetCore a n m | p < q}, (q.label : Set (Fin n)) ∧
    (p.label : Set (Fin n)) ≠
      ⋂ q ∈ {q : AlgPosetCore a n m | p < q}, (q.label : Set (Fin n)) := by
  obtain ⟨⟨q₀, hq₀, hq₀d⟩, hsub, hne⟩ :=
    rawPrev_desc_core m p.1 p.2 (by simp only [layer] at hp; omega)
  have hinter : (⋂ q ∈ {q : AlgPosetCore a n m | p < q}, (q.label : Set (Fin n))) =
      (rawPrevInterLabel (rawPrevAbove p.1) : Set (Fin n)) := by
    ext i; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_coe, mem_rawPrevInterLabel_iff]
    exact ⟨fun h q hq ↦ h ⟨q, validRawPrev_of_mem_rawPrevAbove p.2 hq⟩ hq, fun h q hq ↦ h q.1 hq⟩
  refine ⟨fun q hq ↦ by have := layer_strict_anti hq; omega,
    ⟨⟨q₀, validRawPrev_of_mem_rawPrevAbove p.2 hq₀⟩, hq₀,
      by simp only [layer] at hp ⊢; rw [hq₀d]; omega⟩,
    hinter ▸ fun _ hi ↦ hsub hi, fun heq ↦ hne (Finset.coe_injective (hinter ▸ heq))⟩

theorem mk_layer_one {a : Bool} {n m : ℕ} (hm : 1 ≤ m) (L : Finset (Fin n))
    (hL : a = true ∨ L ≠ Finset.univ) :
    ∃ p : AlgPosetCore a n m, p.layer = 1 ∧ p.label = L :=
  let ⟨p, hpv, hpd, hpl, _⟩ := rawPrev_mk_zero m hm L hL; ⟨⟨p, hpv⟩, by simp [layer, hpd], hpl⟩

theorem mk_layer_succ {a : Bool} {n m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m)
    (G : UpperSet (AlgPosetCore a n m))
    (hG : (G : Set (AlgPosetCore a n m)) ⊆
      ⋃ r ∈ Finset.Icc 1 (k - 1), Order.depthLayer (AlgPosetCore a n m) r)
    (hGne : ((G : Set (AlgPosetCore a n m)) ∩
      Order.depthLayer (AlgPosetCore a n m) (k - 1)).Nonempty)
    (L : Finset (Fin n))
    (hLsub : (L : Set (Fin n)) ⊆ ⋂ q ∈ (G : Set (AlgPosetCore a n m)), (q.label : Set (Fin n)))
    (hLne : (L : Set (Fin n)) ≠ ⋂ q ∈ (G : Set (AlgPosetCore a n m)), (q.label : Set (Fin n))) :
    ∃ p : AlgPosetCore a n m, p.layer = k ∧ p.label = L ∧
      ∀ q : AlgPosetCore a n m, p < q ↔ q ∈ G := by
  classical
  let G' : Finset (RawAlgPrev n m) := (G : Set (AlgPosetCore a n m)).toFinite.toFinset.map
    ⟨(Subtype.val : AlgPosetCore a n m → RawAlgPrev n m), Subtype.val_injective⟩
  have hG'_mem (q : AlgPosetCore a n m) : q.1 ∈ G' ↔ q ∈ G :=
    ⟨fun h ↦ let ⟨q', hq', hqq⟩ := Finset.mem_map.mp h
      (Subtype.ext hqq) ▸ (Set.Finite.mem_toFinset _).mp hq',
     fun h ↦ Finset.mem_map.mpr ⟨q, (Set.Finite.mem_toFinset _).mpr h, rfl⟩⟩
  have hG'_ex {q} (hq : q ∈ G') : ∃ q' : AlgPosetCore a n m, q' ∈ G ∧ q'.1 = q :=
    let ⟨q', hq', hqq⟩ := Finset.mem_map.mp hq; ⟨q', (Set.Finite.mem_toFinset _).mp hq', hqq⟩
  have hinter : (⋂ q ∈ (G : Set (AlgPosetCore a n m)), (q.label : Set (Fin n))) =
      (rawPrevInterLabel G' : Set (Fin n)) := by
    ext i; simp only [Set.mem_iInter, Finset.mem_coe, mem_rawPrevInterLabel_iff]
    exact ⟨fun h q hq ↦ let ⟨q', hqG, hqq⟩ := hG'_ex hq; hqq ▸ h q' hqG,
      fun h q hqG ↦ h q.1 ((hG'_mem q).mpr hqG)⟩
  obtain ⟨p, hpv, hpd, hpl, hpa⟩ := rawPrev_mk_core (by omega : (k - 2) + 2 ≤ m) L G'
    (fun _ hq ↦ let ⟨q', _, hqq⟩ := hG'_ex hq; hqq ▸ q'.2)
    (fun _ hq ↦ by
      obtain ⟨q', hqG, rfl⟩ := hG'_ex hq
      obtain ⟨r, hr, hrl⟩ := Set.mem_iUnion₂.mp (hG hqG)
      rw [Order.mem_depthLayer_iff, posetPointDepth_eq_layer] at hrl
      have hle := (Finset.mem_Icc.mp hr).2; simp only [layer] at hrl; omega)
    (fun _ hq r hr ↦ let ⟨q', hqG, hqq⟩ := hG'_ex hq
      (hG'_mem ⟨r, validRawPrev_of_mem_rawPrevAbove q'.2 (hqq ▸ hr)⟩).mpr
        (G.upper (lt_iff.mpr (hqq ▸ hr)).le hqG))
    (let ⟨q, hqG, hql⟩ := hGne
     have hql' : q.layer = k - 1 := by simpa [Order.mem_depthLayer_iff, posetPointDepth_eq_layer]
       using hql
     ⟨q.1, (hG'_mem q).mpr hqG, by simp only [layer] at hql'; omega⟩)
    (fun i hi ↦ by rw [← Finset.mem_coe, ← hinter]; exact hLsub hi)
    (fun heq ↦ hLne (by rw [hinter, heq]))
  exact ⟨⟨p, hpv⟩, by simp only [layer]; omega, hpl,
    fun q ↦ by change q.1 ∈ rawPrevAbove p ↔ q ∈ G; rw [hpa]; exact hG'_mem q⟩

theorem uniq_layer_one {a : Bool} {n m : ℕ} {p₁ p₂ : AlgPosetCore a n m}
    (h1 : p₁.layer = 1) (h2 : p₂.layer = 1) (hl : p₁.label = p₂.label) : p₁ = p₂ :=
  Subtype.ext (rawPrev_depth_zero_uniq (Nat.succ.inj h1) (Nat.succ.inj h2) hl)

theorem uniq_layer_ge_two {a : Bool} {n m : ℕ} {p₁ p₂ : AlgPosetCore a n m}
    (h1 : 2 ≤ p₁.layer) (hl : p₁.layer = p₂.layer)
    (hrel : ∀ q : AlgPosetCore a n m, p₁ < q ↔ p₂ < q) (hlab : p₁.label = p₂.label) : p₁ = p₂ :=
  Subtype.ext (rawPrev_uniq_core (Nat.le_of_lt_succ h1) (Nat.succ.inj hl) hlab <| by
    ext q; exact ⟨fun hq ↦ (hrel ⟨q, validRawPrev_of_mem_rawPrevAbove p₁.2 hq⟩).mp hq,
      fun hq ↦ (hrel ⟨q, validRawPrev_of_mem_rawPrevAbove p₂.2 hq⟩).mpr hq⟩)

end AlgPosetCore

namespace AlgPosetHi
/-- Generator label set of an element of `AlgPosetHi n`. -/
abbrev label {n : ℕ} (p : AlgPosetHi n) : Finset (Fin n) := AlgPosetCore.label p
/-- Depth layer index of an element of `AlgPosetHi n`. -/
abbrev layer {n : ℕ} (p : AlgPosetHi n) : ℕ := AlgPosetCore.layer p
/-- Strictly greater elements of `p` in `AlgPosetHi n`. -/
abbrev above {n : ℕ} (p : AlgPosetHi n) : Finset (AlgPosetHi n) := AlgPosetCore.above p
theorem card_eq {n : ℕ} : Fintype.card (AlgPosetHi n) = (validPrevList false n n).length :=
  AlgPosetCore.card_eq
theorem posetPointDepth_eq_layer {n : ℕ} (p : AlgPosetHi n) :
    Order.posetPointDepth p = p.layer := AlgPosetCore.posetPointDepth_eq_layer p
end AlgPosetHi

namespace AlgPosetHo
/-- Generator label set of an element of `AlgPosetHo n`. -/
abbrev label {n : ℕ} (p : AlgPosetHo n) : Finset (Fin n) := AlgPosetCore.label p
/-- Depth layer index of an element of `AlgPosetHo n`. -/
abbrev layer {n : ℕ} (p : AlgPosetHo n) : ℕ := AlgPosetCore.layer p
/-- Strictly greater elements of `p` in `AlgPosetHo n`. -/
abbrev above {n : ℕ} (p : AlgPosetHo n) : Finset (AlgPosetHo n) := AlgPosetCore.above p
theorem card_eq {n : ℕ} : Fintype.card (AlgPosetHo n) = (validPrevList true n (n + 1)).length :=
  AlgPosetCore.card_eq
theorem posetPointDepth_eq_layer {n : ℕ} (p : AlgPosetHo n) :
    Order.posetPointDepth p = p.layer := AlgPosetCore.posetPointDepth_eq_layer p
end AlgPosetHo

/-- Algorithmic antichain selection subset `S(x_i)` in `AlgPosetHi n`. -/
@[expose] def algSHi {n : ℕ} (i : Fin n) : Set (AlgPosetHi n) :=
  {p : AlgPosetHi n | i ∉ p.label ∧ ∀ q : AlgPosetHi n, p < q → i ∈ q.label}

/-- Algorithmic antichain selection subset `S(x_i)` in `AlgPosetHo n`. -/
@[expose] def algSHo {n : ℕ} (i : Fin n) : Set (AlgPosetHo n) :=
  {p : AlgPosetHo n | i ∉ p.label ∧ ∀ q : AlgPosetHo n, p < q → i ∈ q.label}

/-- Computable `Finset` form of `algSHi i`. -/
@[expose] def algSHiFinset {n : ℕ} (i : Fin n) : Finset (AlgPosetHi n) :=
  Finset.univ.filter (fun p ↦ i ∉ p.label ∧ ∀ q ∈ p.above, i ∈ q.label)

/-- Computable `Finset` form of `algSHo i`. -/
@[expose] def algSHoFinset {n : ℕ} (i : Fin n) : Finset (AlgPosetHo n) :=
  Finset.univ.filter (fun p ↦ i ∉ p.label ∧ ∀ q ∈ p.above, i ∈ q.label)

@[simp] theorem mem_algSHi_iff {n : ℕ} {i : Fin n} {p : AlgPosetHi n} :
    p ∈ algSHi i ↔ i ∉ p.label ∧ ∀ q : AlgPosetHi n, p < q → i ∈ q.label := Iff.rfl

@[simp] theorem mem_algSHo_iff {n : ℕ} {i : Fin n} {p : AlgPosetHo n} :
    p ∈ algSHo i ↔ i ∉ p.label ∧ ∀ q : AlgPosetHo n, p < q → i ∈ q.label := Iff.rfl

@[simp] theorem coe_algSHiFinset {n : ℕ} (i : Fin n) :
    (algSHiFinset i : Set (AlgPosetHi n)) = algSHi i := by ext p; simp [algSHiFinset]

@[simp] theorem coe_algSHoFinset {n : ℕ} (i : Fin n) :
    (algSHoFinset i : Set (AlgPosetHo n)) = algSHo i := by ext p; simp [algSHoFinset]

end ComputablePoset

/-! ### 2. Generic Layer-Induction Machinery and Correctness of Algorithms 1 and 2 -/

section LayerInduction

private lemma mem_cmMapSSet_iff_not_rel_and_forall_gt {L : Language.{u, v}} (one : L.Term Empty)
    {M : Type w} [L.Structure M] (a : M) (μ : CmPoset L M) :
    μ ∈ cmMapSSet L one a ↔
      ¬ μ.1 (oneVal one M) a ∧ ∀ ν : CmPoset L M, μ < ν → ν.1 (oneVal one M) a := by
  rw [mem_cmMapSSet_iff]
  refine ⟨fun heq ↦ ⟨fun hrel ↦ ?_, fun ν hμν ↦ ?_⟩, fun ⟨hnot, hall⟩ ↦ ?_⟩
  · rw [sup_of_le_left (Congruence.principal_le_iff.mpr hrel)] at heq
    exact (cmCover_def μ.1 ▸ isCompletelyMeetIrred_iff_lt_sInf.mp μ.2).ne heq
  · exact Congruence.principal_le_iff.mp <| (le_sup_right : Congruence.principal (L := L)
      (oneVal one M) a ≤ _).trans (heq ▸ cmCover_def μ.1 ▸ sInf_le hμν)
  · have hlt : μ.1 < μ.1 ⊔ Congruence.principal (L := L) (oneVal one M) a := lt_of_le_of_ne
      le_sup_left fun heq ↦ hnot ((heq ▸ le_sup_right) (Congruence.self_principal (oneVal one M) a))
    refine le_antisymm (sup_le (cmCover_def μ.1 ▸ isCompletelyMeetIrred_iff_lt_sInf.mp μ.2).le ?_)
      (cmCover_def μ.1 ▸ sInf_le hlt)
    rw [cmCover_eq_sInf_cmPoset μ]
    exact le_iInf fun ν ↦ Congruence.principal_le_iff.mpr (hall ν.1 ν.2)

private lemma lt_iff_mem_of_cmCover_eq_iInf {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hd : IsDistribLattice (L.Congruence M)) [Finite (CmPoset L M)]
    {G : UpperSet (CmPoset L M)} (hGne : (G : Set (CmPoset L M)).Nonempty)
    {μ : CmPoset L M} (hcov : cmCover μ.1 = ⨅ ν ∈ (G : Set (CmPoset L M)), ν.1)
    (ν : CmPoset L M) : μ < ν ↔ ν ∈ G := by
  classical
  have := Fintype.ofFinite (CmPoset L M); let _ := hd.toDistribLattice
  refine ⟨fun hlt ↦ ?_, fun hνG ↦
    Subtype.mk_lt_mk.mpr (lt_of_lt_of_le (hcov ▸ lt_cmCover μ) (iInf₂_le ν hνG))⟩
  have hfin : ∀ t : Finset (CmPoset L M), (ht : t.Nonempty) →
      t.inf' ht (fun ρ ↦ ρ.1) ≤ ν.1 → ∃ ρ ∈ t, ρ.1 ≤ ν.1 := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => exact fun ht _ ↦ (Finset.not_nonempty_empty ht).elim
    | @insert a t' _ ih =>
      intro _ hle'; by_cases ht' : t'.Nonempty
      · rw [Finset.inf'_insert ht'] at hle'
        rcases ν.2.infIrred.2 (by rw [← sup_inf_right, sup_eq_right.mpr hle']) with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a t', le_sup_left.trans h1.le⟩
        · obtain ⟨ρ, hρ, hρν⟩ := ih ht' (le_sup_left.trans h2.le)
          exact ⟨ρ, Finset.mem_insert_of_mem hρ, hρν⟩
      · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp ht'
        exact ⟨a, Finset.mem_singleton_self a, by simpa using hle'⟩
  obtain ⟨ρ, hρG, hρν⟩ := hfin (G : Set (CmPoset L M)).toFinite.toFinset
    ⟨_, (Set.Finite.mem_toFinset _).mpr hGne.some_mem⟩
    (le_trans (le_iInf₂ fun b hb ↦ Finset.inf'_le (fun ρ : CmPoset L M ↦ ρ.1)
      ((Set.Finite.mem_toFinset _).mpr hb)) (hcov ▸ cmCover_def μ.1 ▸ sInf_le hlt))
  exact G.upper hρν ((Set.Finite.mem_toFinset _).mp hρG)

private lemma exists_cm_ge_mem_cmMapSSet {L : Language.{u, v}} (one : L.Term Empty)
    {M : Type w} [L.Structure M] {c₀ : L.Congruence M} {a : M} (hnot : ¬ c₀ (oneVal one M) a) :
    ∃ ν : CmPoset L M, c₀ ≤ ν.1 ∧ ν ∈ cmMapSSet L one a := by
  obtain ⟨ν, hν⟩ := Congruence.exists_maximal_ge_not_rel (c₀ := c₀) hnot
  refine ⟨⟨ν, Congruence.isCompletelyMeetIrred_of_maximal_ge_not_rel hν⟩, hν.prop.1, ?_⟩
  rw [mem_cmMapSSet_iff]
  exact le_antisymm (sup_le (lt_cmCover ⟨ν, _⟩).le (le_sup_right.trans
      (Congruence.sup_principal_le_of_maximal_not_rel
        (Congruence.maximal_not_rel_of_maximal_ge_not_rel hν) (lt_cmCover ⟨ν, _⟩))))
    (cmCover_le_of_lt (Congruence.lt_sup_principal_of_not_rel hν.prop.2))

private structure LayerSpec (n dBound : ℕ) (C : Type u) [PartialOrder C] [Fintype C] where
  lab : C → Set (Fin n)
  depth_le : ∀ x : C, Order.posetPointDepth x ≤ dBound
  desc : ∀ x : C, 2 ≤ Order.posetPointDepth x →
    let G : UpperSet C := ⟨{y | x < y}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩
    (G : Set C) ⊆ ⋃ r ∈ Finset.Icc 1 (Order.posetPointDepth x - 1), Order.depthLayer C r ∧
    ((G : Set C) ∩ Order.depthLayer C (Order.posetPointDepth x - 1)).Nonempty ∧
    lab x ⊆ (⋂ y ∈ (G : Set C), lab y) ∧ lab x ≠ (⋂ y ∈ (G : Set C), lab y)
  mkNext : ∀ (k : ℕ), 2 ≤ k → k ≤ dBound → ∀ (G : UpperSet C) (L : Set (Fin n)),
    (G : Set C) ⊆ ⋃ r ∈ Finset.Icc 1 (k - 1), Order.depthLayer C r →
    ((G : Set C) ∩ Order.depthLayer C (k - 1)).Nonempty →
    L ⊆ (⋂ y ∈ (G : Set C), lab y) → L ≠ (⋂ y ∈ (G : Set C), lab y) →
    ∃ x : C, Order.posetPointDepth x = k ∧ lab x = L ∧ (∀ y : C, x < y ↔ y ∈ G)
  uniq : ∀ x₁ x₂ : C, 2 ≤ Order.posetPointDepth x₁ →
    Order.posetPointDepth x₁ = Order.posetPointDepth x₂ →
    (∀ y : C, x₁ < y ↔ x₂ < y) → lab x₁ = lab x₂ → x₁ = x₂

private structure LayerIso {n : ℕ} {C₁ : Type u} {C₂ : Type v}
    [PartialOrder C₁] [PartialOrder C₂] (lab₁ : C₁ → Set (Fin n)) (lab₂ : C₂ → Set (Fin n)) where
  iso : C₁ ≃o C₂
  lab_eq : ∀ x : C₁, lab₂ (iso x) = lab₁ x

private lemma depth_eq_one_le_iff {C : Type*} [PartialOrder C] [Fintype C] {x y : C}
    (hx : Order.posetPointDepth x = 1) : x ≤ y ↔ x = y :=
  ⟨fun h ↦ by_contra fun hne ↦ by
    have := Order.posetPointDepth_strict_anti (lt_of_le_of_ne h hne)
    have := Order.one_le_posetPointDepth y; omega, le_of_eq⟩

private structure LayerStepRes {n k : ℕ} {C₁ : Type u} {C₂ : Type v}
    [PartialOrder C₁] [PartialOrder C₂] [Fintype C₁] [Fintype C₂]
    (lab₁ : C₁ → Set (Fin n)) (lab₂ : C₂ → Set (Fin n))
    (ek : {x : C₁ // Order.posetPointDepth x ≤ k} ≃o
      {y : C₂ // Order.posetPointDepth y ≤ k}) where
  fn : {x : C₁ // Order.posetPointDepth x ≤ k + 1} → {y : C₂ // Order.posetPointDepth y ≤ k + 1}
  pos : ∀ x (hx : Order.posetPointDepth x.1 ≤ k), (fn x).1 = (ek ⟨x.1, hx⟩).1
  depth : ∀ x, Order.posetPointDepth (fn x).1 = Order.posetPointDepth x.1
  lab : ∀ x, lab₂ (fn x).1 = lab₁ x.1
  rel : ∀ x, ¬ Order.posetPointDepth x.1 ≤ k →
    ∀ ρ : {z : C₁ // Order.posetPointDepth z ≤ k}, x.1 < ρ.1 ↔ (fn x).1 < (ek ρ).1
  mono : Monotone fn

private noncomputable def layerStepFun {n dBound k : ℕ} (hk1 : 1 ≤ k) (hkd : k + 1 ≤ dBound)
    {C₁ : Type u} {C₂ : Type v} [PartialOrder C₁] [PartialOrder C₂] [Fintype C₁] [Fintype C₂]
    (S₁ : LayerSpec n dBound C₁) (S₂ : LayerSpec n dBound C₂)
    (ek : {x : C₁ // Order.posetPointDepth x ≤ k} ≃o {y : C₂ // Order.posetPointDepth y ≤ k})
    (hek_d : ∀ x, Order.posetPointDepth (ek x).1 = Order.posetPointDepth x.1)
    (hek_f : ∀ x, S₂.lab (ek x).1 = S₁.lab x.1) :
    LayerStepRes S₁.lab S₂.lab ek := by
  classical
  let A₁ := {x : C₁ // Order.posetPointDepth x ≤ k + 1}
  let B₁ := {y : C₂ // Order.posetPointDepth y ≤ k + 1}
  have hstep (x : A₁) (hgt : ¬ Order.posetPointDepth x.1 ≤ k) :
      ∃ y : B₁, Order.posetPointDepth y.1 = k + 1 ∧ S₂.lab y.1 = S₁.lab x.1 ∧
        ∀ ρ : {z : C₁ // Order.posetPointDepth z ≤ k}, x.1 < ρ.1 ↔ y.1 < (ek ρ).1 := by
    have hxd : Order.posetPointDepth x.1 = k + 1 :=
      le_antisymm x.2 (Nat.succ_le_of_lt (Nat.lt_of_not_le hgt))
    obtain ⟨hG₁, hG₁ne, hL₁sub, hL₁ne⟩ := S₁.desc x.1 (by omega)
    rw [hxd] at hG₁ hG₁ne
    let G' : UpperSet C₂ := ⟨{y | ∃ ρ : {z : C₁ // Order.posetPointDepth z ≤ k},
        x.1 < ρ.1 ∧ (ek ρ).1 = y}, fun _ y₂ hle ⟨ρ, hxρ, hy₁⟩ ↦ by
      have hy₂d : Order.posetPointDepth y₂ ≤ k :=
        (Order.posetPointDepth_antitone hle).trans (hy₁ ▸ (ek ρ).2)
      exact ⟨ek.symm ⟨y₂, hy₂d⟩, lt_of_lt_of_le hxρ (ek.le_iff_le.mp
          (by rw [ek.apply_symm_apply]; exact Subtype.mk_le_mk.mpr (hy₁ ▸ hle))),
        congrArg Subtype.val (ek.apply_symm_apply ⟨y₂, hy₂d⟩)⟩⟩
    have hG'sub : (G' : Set C₂) ⊆ ⋃ r ∈ Finset.Icc 1 k, Order.depthLayer C₂ r := by
      rintro _ ⟨ρ, hxρ, rfl⟩; obtain ⟨r, hr, hρr⟩ := Set.mem_iUnion₂.mp (hG₁ hxρ)
      exact Set.mem_iUnion₂.mpr ⟨r, hr, Order.mem_depthLayer_iff.mpr
        ((hek_d ρ).trans (Order.mem_depthLayer_iff.mp hρr))⟩
    have hG'ne : ((G' : Set C₂) ∩ Order.depthLayer C₂ k).Nonempty :=
      let ⟨ρ, hxρ, hρd⟩ := hG₁ne
      have hρle : Order.posetPointDepth ρ ≤ k := (Order.mem_depthLayer_iff.mp hρd).le
      ⟨(ek ⟨ρ, hρle⟩).1, ⟨⟨ρ, hρle⟩, hxρ, rfl⟩,
        Order.mem_depthLayer_iff.mpr ((hek_d _).trans (Order.mem_depthLayer_iff.mp hρd))⟩
    have hγ_eq : (⋂ y ∈ (G' : Set C₂), S₂.lab y) = ⋂ ρ ∈ {z : C₁ | x.1 < z}, S₁.lab ρ := by
      ext i; simp only [Set.mem_iInter]
      refine ⟨fun h ρ hxρ ↦ ?_, fun h y ⟨ρ, hxρ, hy⟩ ↦ hy ▸ hek_f ρ ▸ h ρ.1 hxρ⟩
      have hρle : Order.posetPointDepth ρ ≤ k := by
        have := Order.posetPointDepth_strict_anti hxρ; omega
      exact hek_f ⟨ρ, hρle⟩ ▸ h _ ⟨⟨ρ, hρle⟩, hxρ, rfl⟩
    obtain ⟨y, hyd, hyf, hup⟩ := S₂.mkNext (k + 1) (by omega) hkd G' (S₁.lab x.1)
      (by simpa using hG'sub) (by simpa using hG'ne) (hγ_eq ▸ hL₁sub) (hγ_eq ▸ hL₁ne)
    exact ⟨⟨y, hyd.le⟩, hyd, hyf, fun ρ ↦ ⟨fun hxρ ↦ (hup (ek ρ).1).mpr ⟨ρ, hxρ, rfl⟩,
      fun hyρ ↦ let ⟨_, hxρ', heq⟩ := (hup (ek ρ).1).mp hyρ
        (congrArg Subtype.val (ek.injective (Subtype.ext heq))).symm ▸ hxρ'⟩⟩
  let f : A₁ → B₁ := fun x ↦ if h : Order.posetPointDepth x.1 ≤ k then
      ⟨(ek ⟨x.1, h⟩).1, (ek ⟨x.1, h⟩).2.trans (Nat.le_succ k)⟩ else (hstep x h).choose
  have hf_pos x (h : Order.posetPointDepth x.1 ≤ k) : (f x).1 = (ek ⟨x.1, h⟩).1 :=
    congrArg Subtype.val (dite_eq_left h)
  have hf_neg x (h : ¬ Order.posetPointDepth x.1 ≤ k) : f x = (hstep x h).choose := dite_eq_right h
  exact ⟨f, hf_pos,
    fun x ↦ if h : Order.posetPointDepth x.1 ≤ k then (congrArg _ (hf_pos x h)).trans (hek_d _)
      else (hf_neg x h ▸ (hstep x h).choose_spec.1).trans
        (le_antisymm x.2 (Nat.succ_le_of_lt (Nat.lt_of_not_le h))).symm,
    fun x ↦ if h : Order.posetPointDepth x.1 ≤ k then
        (congrArg S₂.lab (hf_pos x h)).trans (hek_f _)
      else hf_neg x h ▸ (hstep x h).choose_spec.2.1,
    fun x h ρ ↦ hf_neg x h ▸ (hstep x h).choose_spec.2.2 ρ,
    fun x₁ x₂ hle ↦ by
      by_cases h2 : Order.posetPointDepth x₂.1 ≤ k
      · by_cases h1 : Order.posetPointDepth x₁.1 ≤ k
        · change (f x₁).1 ≤ (f x₂).1; rw [hf_pos x₁ h1, hf_pos x₂ h2]; exact ek.monotone hle
        · exact Subtype.mk_le_mk.mpr (((hf_neg x₁ h1 ▸ (hstep x₁ h1).choose_spec.2.2 ⟨x₂.1, h2⟩).mp
            (lt_of_le_of_ne hle fun heq ↦ h1 (heq ▸ h2))).le.trans_eq (hf_pos x₂ h2).symm)
      · have h1d : Order.posetPointDepth x₁.1 = k + 1 := le_antisymm x₁.2 (Nat.succ_le_of_lt
          (Nat.lt_of_not_le fun h ↦ h2 ((Order.posetPointDepth_antitone
            (Subtype.coe_le_coe.mpr hle)).trans h)))
        have h2d : Order.posetPointDepth x₂.1 = k + 1 :=
          le_antisymm x₂.2 (Nat.succ_le_of_lt (Nat.lt_of_not_le h2))
        obtain rfl : x₁ = x₂ := by_contra fun hne ↦ absurd (Order.posetPointDepth_strict_anti
          (lt_of_le_of_ne (Subtype.coe_le_coe.mpr hle) fun heq ↦ hne (Subtype.ext heq)))
          (by rw [h1d, h2d]; omega)
        exact le_rfl⟩

private lemma step_left_inv {C₁ : Type u} {C₂ : Type v} [PartialOrder C₁] [PartialOrder C₂]
    [Fintype C₁] [Fintype C₂] {n k : ℕ} (hk1 : 1 ≤ k)
    {lab₁ : C₁ → Set (Fin n)} {lab₂ : C₂ → Set (Fin n)}
    (ek : {x : C₁ // Order.posetPointDepth x ≤ k} ≃o {y : C₂ // Order.posetPointDepth y ≤ k})
    (F : LayerStepRes lab₁ lab₂ ek) (G : LayerStepRes lab₂ lab₁ ek.symm)
    (uniq₁ : ∀ x₁ x₂ : C₁, 2 ≤ Order.posetPointDepth x₁ →
      Order.posetPointDepth x₁ = Order.posetPointDepth x₂ →
      (∀ ρ, x₁ < ρ ↔ x₂ < ρ) → lab₁ x₁ = lab₁ x₂ → x₁ = x₂) :
    Function.LeftInverse G.fn F.fn := fun x ↦ by
  by_cases h : Order.posetPointDepth x.1 ≤ k
  · have h' : Order.posetPointDepth (F.fn x).1 ≤ k := (F.depth x).le.trans h
    have h1 : (⟨(F.fn x).1, h'⟩ : {y : C₂ // Order.posetPointDepth y ≤ k}) = ek ⟨x.1, h⟩ :=
      Subtype.ext (F.pos x h)
    exact Subtype.ext ((G.pos (F.fn x) h').trans
      (by rw [h1]; exact congrArg Subtype.val (ek.symm_apply_apply ⟨x.1, h⟩)))
  · have hxd : Order.posetPointDepth x.1 = k + 1 :=
      le_antisymm x.2 (Nat.succ_le_of_lt (Nat.lt_of_not_le h))
    have h' : ¬ Order.posetPointDepth (F.fn x).1 ≤ k := by rw [F.depth]; exact h
    have hgd : Order.posetPointDepth (G.fn (F.fn x)).1 = k + 1 :=
      (G.depth (F.fn x)).trans ((F.depth x).trans hxd)
    refine Subtype.ext (uniq₁ (G.fn (F.fn x)).1 x.1 (by omega)
      (hgd.trans hxd.symm) (fun ρ ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩)
      ((G.lab (F.fn x)).trans (F.lab x)))
    · have hρle : Order.posetPointDepth ρ ≤ k := by
        have := Order.posetPointDepth_strict_anti h1; omega
      exact (F.rel x h ⟨ρ, hρle⟩).mpr ((G.rel (F.fn x) h' (ek ⟨ρ, hρle⟩)).mpr
        (by rwa [ek.symm_apply_apply]))
    · have hρle : Order.posetPointDepth ρ ≤ k := by
        have := Order.posetPointDepth_strict_anti h1; omega
      have h2 := (G.rel (F.fn x) h' (ek ⟨ρ, hρle⟩)).mp ((F.rel x h ⟨ρ, hρle⟩).mp h1)
      rwa [ek.symm_apply_apply] at h2

private noncomputable def layerInductionOrderIso {n dBound : ℕ} {C₁ : Type u} {C₂ : Type v}
    [PartialOrder C₁] [PartialOrder C₂] [Fintype C₁] [Fintype C₂]
    (S₁ : LayerSpec n dBound C₁) (S₂ : LayerSpec n dBound C₂)
    (base : {x : C₁ // Order.posetPointDepth x = 1} ≃ {y : C₂ // Order.posetPointDepth y = 1})
    (hbase : ∀ x, S₂.lab (base x).1 = S₁.lab x.1) : LayerIso S₁.lab S₂.lab := by
  have hind : ∀ k : ℕ, k ≤ dBound →
      ∃ e : {x : C₁ // Order.posetPointDepth x ≤ k} ≃o {y : C₂ // Order.posetPointDepth y ≤ k},
        (∀ x, Order.posetPointDepth (e x).1 = Order.posetPointDepth x.1) ∧
        (∀ x, S₂.lab (e x).1 = S₁.lab x.1) := fun k ↦ by
    induction k with
    | zero =>
      intro _; have : IsEmpty {x : C₁ // Order.posetPointDepth x ≤ 0} :=
        ⟨fun x ↦ by have := Order.one_le_posetPointDepth x.1; omega⟩
      have : IsEmpty {y : C₂ // Order.posetPointDepth y ≤ 0} :=
        ⟨fun y ↦ by have := Order.one_le_posetPointDepth y.1; omega⟩
      exact ⟨⟨⟨isEmptyElim, isEmptyElim, fun x ↦ isEmptyElim x, fun y ↦ isEmptyElim y⟩,
        fun {x} ↦ isEmptyElim x⟩, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
    | succ k ih =>
      intro hkd; rcases Nat.eq_zero_or_pos k with rfl | hk1
      · have hd1 (x : {x : C₁ // Order.posetPointDepth x ≤ 1}) : Order.posetPointDepth x.1 = 1 :=
          le_antisymm x.2 (Order.one_le_posetPointDepth x.1)
        have hd2 (y : {y : C₂ // Order.posetPointDepth y ≤ 1}) : Order.posetPointDepth y.1 = 1 :=
          le_antisymm y.2 (Order.one_le_posetPointDepth y.1)
        let toFun : {x : C₁ // Order.posetPointDepth x ≤ 1} →
            {y : C₂ // Order.posetPointDepth y ≤ 1} :=
          fun x ↦ ⟨(base ⟨x.1, hd1 x⟩).1, (base ⟨x.1, hd1 x⟩).2.le⟩
        let invFun : {y : C₂ // Order.posetPointDepth y ≤ 1} →
            {x : C₁ // Order.posetPointDepth x ≤ 1} :=
          fun y ↦ ⟨(base.symm ⟨y.1, hd2 y⟩).1, (base.symm ⟨y.1, hd2 y⟩).2.le⟩
        let e1 : {x : C₁ // Order.posetPointDepth x ≤ 1} ≃
            {y : C₂ // Order.posetPointDepth y ≤ 1} :=
          ⟨toFun, invFun,
            fun x ↦ Subtype.ext (by
              change (base.symm (base ⟨x.1, hd1 x⟩)).1 = x.1
              rw [base.symm_apply_apply]),
            fun y ↦ Subtype.ext (by
              change (base (base.symm ⟨y.1, hd2 y⟩)).1 = y.1
              rw [base.apply_symm_apply])⟩
        refine ⟨⟨e1, fun {x₁ x₂} ↦ by
            change (e1 x₁).1 ≤ (e1 x₂).1 ↔ x₁.1 ≤ x₂.1
            rw [depth_eq_one_le_iff (hd2 (e1 x₁)), depth_eq_one_le_iff (hd1 x₁)]
            exact ⟨fun h ↦ Subtype.ext_iff.mp (e1.injective (Subtype.ext h)),
              fun h ↦ congrArg Subtype.val (congrArg e1 (Subtype.ext h))⟩⟩,
          fun x ↦ (hd2 (e1 x)).trans (hd1 x).symm, fun x ↦ hbase ⟨x.1, hd1 x⟩⟩
      · obtain ⟨ek, hek_d, hek_f⟩ := ih (by omega)
        let F := layerStepFun hk1 hkd S₁ S₂ ek hek_d hek_f
        let G := layerStepFun hk1 hkd S₂ S₁ ek.symm
          (fun y ↦ (hek_d (ek.symm y)).symm.trans (congrArg
            (fun z : {y : C₂ // _} ↦ Order.posetPointDepth z.1) (ek.apply_symm_apply y)))
          (fun y ↦ (hek_f (ek.symm y)).symm.trans (congrArg
            (fun z : {y : C₂ // _} ↦ S₂.lab z.1) (ek.apply_symm_apply y)))
        have hleft := step_left_inv hk1 ek F G S₁.uniq
        have hright := step_left_inv hk1 ek.symm G F S₂.uniq
        exact ⟨⟨⟨F.fn, G.fn, hleft, hright⟩, fun {x₁ x₂} ↦ ⟨fun h ↦ by
            have hle : G.fn (F.fn x₁) ≤ G.fn (F.fn x₂) := G.mono h
            rwa [hleft x₁, hleft x₂] at hle, fun h ↦ F.mono h⟩⟩, F.depth, F.lab⟩
  classical
  let e := (hind dBound le_rfl).choose
  exact ⟨{ toFun := fun x ↦ (e ⟨x, S₁.depth_le x⟩).1
           invFun := fun y ↦ (e.symm ⟨y, S₂.depth_le y⟩).1
           left_inv := fun x ↦ congrArg Subtype.val (e.symm_apply_apply ⟨x, S₁.depth_le x⟩)
           right_inv := fun y ↦ congrArg Subtype.val (e.apply_symm_apply ⟨y, S₂.depth_le y⟩)
           map_rel_iff' := fun {x₁ x₂} ↦ e.le_iff_le (x := ⟨x₁, S₁.depth_le x₁⟩)
             (y := ⟨x₂, S₁.depth_le x₂⟩) },
    fun x ↦ (hind dBound le_rfl).choose_spec.2 ⟨x, S₁.depth_le x⟩⟩

private def algPosetCoreLayerSpec (a : Bool) (n m : ℕ) : LayerSpec n m (AlgPosetCore a n m) where
  lab p := (p.label : Set (Fin n))
  depth_le p := (AlgPosetCore.posetPointDepth_eq_layer p).symm ▸ p.layer_le
  desc p hp := by
    rw [AlgPosetCore.posetPointDepth_eq_layer] at hp ⊢
    obtain ⟨h1, ⟨q, hq, hqd⟩, hsub, hne⟩ := AlgPosetCore.desc_layer_ge_two hp
    refine ⟨fun r hr ↦ Set.mem_iUnion₂.mpr ⟨r.layer, Finset.mem_Icc.mpr ⟨r.layer_pos, h1 r hr⟩,
        Order.mem_depthLayer_iff.mpr (AlgPosetCore.posetPointDepth_eq_layer r)⟩,
      ⟨q, hq, Order.mem_depthLayer_iff.mpr ((AlgPosetCore.posetPointDepth_eq_layer q).trans hqd)⟩,
      hsub, hne⟩
  mkNext k hk hkm G L hG hGne hLsub hLne := by
    classical
    obtain ⟨p, hpl, hlab, hrel⟩ := AlgPosetCore.mk_layer_succ hk hkm G hG hGne L.toFinset
      (by simpa [Set.coe_toFinset] using hLsub) (by simpa [Set.coe_toFinset] using hLne)
    exact ⟨p, (AlgPosetCore.posetPointDepth_eq_layer p).trans hpl, by simp [hlab], hrel⟩
  uniq p₁ p₂ h1 hd hrel hlab := by
    simp only [AlgPosetCore.posetPointDepth_eq_layer] at h1 hd
    exact AlgPosetCore.uniq_layer_ge_two h1 hd hrel (Finset.coe_injective hlab)

private noncomputable def freeHiLayerSpec (n : ℕ)
    [Fintype (CmPoset hilbertLanguage (FreeHi varHi.{w} n))] :
    LayerSpec n n (CmPoset hilbertLanguage (FreeHi varHi.{w} n)) :=
  let C := CmPoset hilbertLanguage (FreeHi varHi.{w} n)
  let hF := freeAlgebra_mem_varHi isEquationalVariety_varHi.{w} Set.Subset.rfl n
  let hd : IsDistribLattice (hilbertLanguage.Congruence (FreeHi varHi.{w} n)) :=
    isCongruenceDistributive_iff.mp (isCongruenceDistributiveClass_varHi _ hF)
  have hinf (G : UpperSet C) :
      freeOneSetHi (⨅ ρ ∈ (G : Set C), ρ.1) = ⋂ ρ ∈ (G : Set C), freeOneSetHi ρ.1 := by
    ext i; simp only [mem_freeOneSetHi_iff, Congruence.iInf_rel, Set.mem_iInter]
  { lab := fun μ ↦ freeOneSetHi μ.1
    depth_le := fun μ ↦ (Order.posetPointDepth_le_posetDepth μ).trans (lem_layers_hi n).2.1.le
    desc := fun μ hμ ↦ let ⟨hG, hGne, hLs, hLn, _, _⟩ :=
        ((lem_layers_gen_hi isEquationalVariety_varHi.{w} Set.Subset.rfl n).1
          (Order.posetPointDepth μ) hμ).2 μ (Order.mem_depthLayer_iff.mpr rfl)
      ⟨hG, hGne, hinf _ ▸ hLs, hinf _ ▸ hLn⟩
    mkNext := fun k hk _ G L hG hGne hLs hLn ↦
      let ⟨hμ, hdp, hcov, hf⟩ := (lem_layers_hi n).1 k hk |>.1 G L hG hGne
        (hinf _ ▸ hLs) (hinf _ ▸ hLn)
      ⟨⟨_, hμ⟩, hdp, hf, lt_iff_mem_of_cmCover_eq_iInf hd ⟨_, hGne.some_mem.1⟩ hcov⟩
    uniq := fun μ₁ μ₂ h1 hd_eq hrel hlab ↦ by
      have hgen := (lem_layers_hi n).1 (Order.posetPointDepth μ₁) h1 |>.2
      have hGeq : (⟨{ρ | μ₁ < ρ}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩ : UpperSet C) =
          ⟨{ρ | μ₂ < ρ}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩ :=
        SetLike.coe_injective (Set.ext hrel)
      have hmu_eq : ∀ {G₁ G₂ : UpperSet C} (_ : G₁ = G₂) {L₁ L₂ : Set (Fin n)} (_ : L₁ = L₂)
          hM₁ hM₂, muNextHi hF G₁ L₁ hM₁ = muNextHi hF G₂ L₂ hM₂ := by
        rintro _ _ rfl _ _ rfl _ _; rfl
      exact Subtype.ext ((hgen μ₁ (Order.mem_depthLayer_iff.mpr rfl)).trans
        ((hmu_eq hGeq hlab _ _).trans
          (hgen μ₂ (Order.mem_depthLayer_iff.mpr hd_eq.symm)).symm)) }

private noncomputable def freeHoLayerSpec (n : ℕ)
    [Fintype (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n))] :
    LayerSpec n (n + 1) (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n)) :=
  let C := CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n)
  let hF := freeAlgebra_mem_varHo isEquationalVariety_varHo.{w} Set.Subset.rfl n
  let hd : IsDistribLattice (hilbertZeroLanguage.Congruence (FreeHo varHo.{w} n)) :=
    isCongruenceDistributive_iff.mp (isCongruenceDistributiveClass_varHo _ hF)
  have hinf (G : UpperSet C) :
      freeOneSetHo (⨅ ρ ∈ (G : Set C), ρ.1) = ⋂ ρ ∈ (G : Set C), freeOneSetHo ρ.1 := by
    ext i; simp only [mem_freeOneSetHo_iff, Congruence.iInf_rel, Set.mem_iInter]
  { lab := fun μ ↦ freeOneSetHo μ.1
    depth_le := fun μ ↦ (Order.posetPointDepth_le_posetDepth μ).trans (lem_layers_ho n).2.1.le
    desc := fun μ hμ ↦ let ⟨hG, hGne, hLs, hLn, _, _⟩ :=
        ((lem_layers_gen_ho isEquationalVariety_varHo.{w} Set.Subset.rfl n).1
          (Order.posetPointDepth μ) hμ).2 μ (Order.mem_depthLayer_iff.mpr rfl)
      ⟨hG, hGne, hinf _ ▸ hLs, hinf _ ▸ hLn⟩
    mkNext := fun k hk _ G L hG hGne hLs hLn ↦
      let ⟨hμ, hdp, hcov, hf⟩ := (lem_layers_ho n).1 k hk |>.1 G L hG hGne
        (hinf _ ▸ hLs) (hinf _ ▸ hLn)
      ⟨⟨_, hμ⟩, hdp, hf, lt_iff_mem_of_cmCover_eq_iInf hd ⟨_, hGne.some_mem.1⟩ hcov⟩
    uniq := fun μ₁ μ₂ h1 hd_eq hrel hlab ↦ by
      have hgen := (lem_layers_ho n).1 (Order.posetPointDepth μ₁) h1 |>.2
      have hGeq : (⟨{ρ | μ₁ < ρ}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩ : UpperSet C) =
          ⟨{ρ | μ₂ < ρ}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩ :=
        SetLike.coe_injective (Set.ext hrel)
      have hmu_eq : ∀ {G₁ G₂ : UpperSet C} (_ : G₁ = G₂) {L₁ L₂ : Set (Fin n)} (_ : L₁ = L₂)
          hM₁ hM₂, muNextHo hF G₁ L₁ hM₁ = muNextHo hF G₂ L₂ hM₂ := by
        rintro _ _ rfl _ _ rfl _ _; rfl
      exact Subtype.ext ((hgen μ₁ (Order.mem_depthLayer_iff.mpr rfl)).trans
        ((hmu_eq hGeq hlab _ _).trans
          (hgen μ₂ (Order.mem_depthLayer_iff.mpr hd_eq.symm)).symm)) }

private noncomputable def pickAlgLayer1 {a : Bool} {n m : ℕ} (hm : 1 ≤ m) (L : Finset (Fin n))
    (hL : a = true ∨ L ≠ Finset.univ) :
    {p : {x : AlgPosetCore a n m // Order.posetPointDepth x = 1} // p.1.label = L} :=
  let h := AlgPosetCore.mk_layer_one (a := a) hm L hL
  ⟨⟨h.choose, (AlgPosetCore.posetPointDepth_eq_layer _).trans h.choose_spec.1⟩, h.choose_spec.2⟩

private noncomputable def algLayer1OrderIso {a : Bool} {n m : ℕ}
    {C₂ : Type v} [PartialOrder C₂] [Fintype C₂] (S₂ : LayerSpec n m C₂)
    (toFun : {p : AlgPosetCore a n m // Order.posetPointDepth p = 1} →
      {y : C₂ // Order.posetPointDepth y = 1})
    (invFun : {y : C₂ // Order.posetPointDepth y = 1} →
      {p : AlgPosetCore a n m // Order.posetPointDepth p = 1})
    (htofun_lab : ∀ p, S₂.lab (toFun p).1 = (p.1.label : Set (Fin n)))
    (hinv_lab : ∀ y, ((invFun y).1.label : Set (Fin n)) = S₂.lab y.1)
    (huniq₂ : ∀ y₁ y₂ : {y : C₂ // Order.posetPointDepth y = 1},
      S₂.lab y₁.1 = S₂.lab y₂.1 → y₁ = y₂) :
    LayerIso (algPosetCoreLayerSpec a n m).lab S₂.lab :=
  layerInductionOrderIso (algPosetCoreLayerSpec a n m) S₂
    ⟨toFun, invFun,
      fun p ↦ Subtype.ext (AlgPosetCore.uniq_layer_one
        ((AlgPosetCore.posetPointDepth_eq_layer _).symm.trans (invFun (toFun p)).2)
        ((AlgPosetCore.posetPointDepth_eq_layer p.1).symm.trans p.2)
        (Finset.coe_injective ((hinv_lab (toFun p)).trans (htofun_lab p)))),
      fun y ↦ huniq₂ _ y ((htofun_lab (invFun y)).trans (hinv_lab y))⟩
    htofun_lab

private noncomputable def algPosetHiLayerIso (n : ℕ) :
    let _ := finite_freeAlgebra_hi isEquationalVariety_varHi.{w} Set.Subset.rfl n
    let _ := fintypeCmPoset (L := hilbertLanguage) (M := FreeHi varHi.{w} n)
    LayerIso (algPosetCoreLayerSpec false n n).lab (freeHiLayerSpec.{w} n).lab := by
  classical
  let _ := finite_freeAlgebra_hi isEquationalVariety_varHi.{w} Set.Subset.rfl n
  let _ := fintypeCmPoset (L := hilbertLanguage) (M := FreeHi varHi.{w} n)
  let hnt : ∃ A ∈ varHi.{w}, Nontrivial A := ⟨Bundled.of TwoHi.{w},
    (@mem_varHi_iff (Bundled.of TwoHi.{w})).mpr
      (instIsHilbertStructureOfHilbertStructure TwoHi.{w}), TwoHi.instNontrivial⟩
  let hF := freeAlgebra_mem_varHi isEquationalVariety_varHi.{w} Set.Subset.rfl n
  have hbase (p : {p : AlgPosetHi n // Order.posetPointDepth p = 1}) :
      (p.1.label : Set (Fin n)) ≠ Set.univ := fun heq ↦ AlgPosetCore.label_ne_univ_of_layer_one
    ((AlgPosetCore.posetPointDepth_eq_layer p.1).symm.trans p.2) (Finset.coe_eq_univ.mp heq)
  let invSpec (μ : {μ : CmPoset hilbertLanguage (FreeHi varHi.{w} n) //
      Order.posetPointDepth μ = 1}) :=
    have hfin : (freeOneSetHi μ.1.1).toFinset ≠ Finset.univ := fun hu ↦ μ.1.2.ne_top
      (hi_congruence_eq_top_of_one_iot hF μ.1.1 fun i ↦ by
        simpa [mem_freeOneSetHi_iff] using Finset.ext_iff.mp hu i)
    have hn : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      exacts [absurd (Finset.eq_univ_of_forall fun i ↦ i.elim0) hfin, hn]
    pickAlgLayer1 (a := false) hn (freeOneSetHi μ.1.1).toFinset (Or.inr hfin)
  refine algLayer1OrderIso (freeHiLayerSpec.{w} n)
    (fun p ↦ ⟨⟨muLayer1Hi varHi.{w} isEquationalVariety_varHi Set.Subset.rfl hnt n
        (p.1.label : Set (Fin n)), muLayer1Hi_isCompletelyMeetIrred _ Set.Subset.rfl hnt (hbase p)⟩,
      Order.mem_depthLayer_iff.mp (muLayer1Hi_mem_depthLayer_one _ Set.Subset.rfl hnt (hbase p))⟩)
    (fun μ ↦ (invSpec μ).1)
    (fun p ↦ Set.ext fun i ↦ by
      rw [show (freeHiLayerSpec.{w} n).lab _ = freeOneSetHi _ from rfl, mem_freeOneSetHi_iff]
      exact muLayer1Hi_one_iot_iff _ Set.Subset.rfl hnt _ i)
    (fun μ ↦ by rw [show (invSpec μ).1.1.label = _ from (invSpec μ).2, Set.coe_toFinset]; rfl)
    fun μ₁ μ₂ hlab ↦ ?_
  obtain ⟨J₁, _, h₁⟩ := ((lem_P1_hi isEquationalVariety_varHi Set.Subset.rfl hnt n).1 ▸
    Order.mem_depthLayer_iff.mpr μ₁.2 : μ₁.1 ∈ _)
  obtain ⟨J₂, _, h₂⟩ := ((lem_P1_hi isEquationalVariety_varHi Set.Subset.rfl hnt n).1 ▸
    Order.mem_depthLayer_iff.mpr μ₂.2 : μ₂.1 ∈ _)
  have hJ : J₁ = J₂ := Set.ext fun i ↦ by
    rw [← muLayer1Hi_one_iot_iff isEquationalVariety_varHi Set.Subset.rfl hnt J₁ i, ← h₁,
      ← muLayer1Hi_one_iot_iff isEquationalVariety_varHi Set.Subset.rfl hnt J₂ i, ← h₂,
      ← mem_freeOneSetHi_iff, ← mem_freeOneSetHi_iff]
    exact eq_iff_iff.mp (congrArg (i ∈ ·) hlab)
  exact Subtype.ext (Subtype.ext (h₁.trans ((congrArg _ hJ).trans h₂.symm)))

/-- **Correctness of Algorithm 1 (`alg:build-P`)**: `AlgPosetHi n` is order-isomorphic to
`CmPoset hilbertLanguage (FreeHi varHi n)`. -/
noncomputable def algPosetHiOrderIsoCm (n : ℕ) :
    AlgPosetHi n ≃o CmPoset hilbertLanguage (FreeHi varHi.{w} n) :=
  (algPosetHiLayerIso n).iso

theorem algPosetHiOrderIsoCm_label (n : ℕ) (p : AlgPosetHi n) :
    freeOneSetHi (algPosetHiOrderIsoCm.{w} n p).1 = (p.label : Set (Fin n)) :=
  (algPosetHiLayerIso n).lab_eq p

theorem algPosetHiOrderIsoCm_depth (n : ℕ)
    [Fintype (CmPoset hilbertLanguage (FreeHi varHi.{w} n))] (p : AlgPosetHi n) :
    Order.posetPointDepth (algPosetHiOrderIsoCm.{w} n p) = p.layer :=
  (orderIso_posetPointDepth (algPosetHiOrderIsoCm.{w} n) p).trans
    (AlgPosetHi.posetPointDepth_eq_layer p)

private lemma mem_algS_iff_mem_cmMapSSet_of {L : Language.{0, 0}} (one : L.Term Empty)
    {M : Type w} [L.Structure M] {a : M} {n : ℕ} {P : Type*} [PartialOrder P]
    {lab : P → Finset (Fin n)} (e : P ≃o CmPoset L M) {i : Fin n}
    (hlab : ∀ r : P, i ∈ lab r ↔ (e r).1 (oneVal one M) a) (p : P) :
    (i ∉ lab p ∧ ∀ q : P, p < q → i ∈ lab q) ↔ e p ∈ cmMapSSet L one a := by
  rw [mem_cmMapSSet_iff_not_rel_and_forall_gt]
  refine and_congr (not_congr (hlab p)) ⟨fun hall ν hlt ↦ ?_, fun hall q hpq ↦ ?_⟩
  · have hq := hall (e.symm ν) (by simpa only [e.symm_apply_apply] using e.symm.lt_iff_lt.mpr hlt)
    simpa only [e.apply_symm_apply] using (hlab (e.symm ν)).mp hq
  · exact (hlab q).mpr (hall (e q) (e.lt_iff_lt.mpr hpq))

/-- Characterization of `S(x_i)` in `AlgPosetHi n`. -/
theorem mem_algSHi_iff_mem_cmMapSSet {n : ℕ} (i : Fin n) (p : AlgPosetHi n) :
    p ∈ algSHi i ↔ algPosetHiOrderIsoCm.{w} n p ∈ cmMapSSet hilbertLanguage hilbertOneTerm
      (FreeAlgebra.iot varHi.{w} _ (ULift.up i)) :=
  mem_algS_iff_mem_cmMapSSet_of hilbertOneTerm (algPosetHiOrderIsoCm.{w} n) (fun r ↦ by
    rw [← mem_freeOneSetHi_iff, algPosetHiOrderIsoCm_label]; exact Finset.mem_coe.symm) p

private def cmPosetFreeCast {L : Language.{0, 0}}
    {V₁ V₂ : Set (Bundled.{w} L.Structure)} (h : V₁ = V₂) (n : ℕ) :
    CmPoset L (FreeAlgebra V₁ (ULift.{w} (Fin n))) ≃o
      CmPoset L (FreeAlgebra V₂ (ULift.{w} (Fin n))) := by subst h; exact OrderIso.refl _

/-- **Brouwerian consequence of Algorithm 1**: `AlgPosetHi n` is order-isomorphic to
`CmPoset brouwerianLanguage (FreeBr varBr n)`. -/
theorem algPosetHi_nonempty_orderIso_cmBr (n : ℕ) :
    Nonempty (AlgPosetHi n ≃o CmPoset brouwerianLanguage (FreeBr varBr.{w} n)) := by
  let Wtop : SubvarietyClass varBr.{w} := ⟨varBr.{w}, isEquationalVariety_varBr, Set.Subset.rfl⟩
  obtain ⟨_, _, ⟨eBr⟩⟩ := thm_same_con Wtop n
  let eCast := cmPosetFreeCast (L := hilbertLanguage) (subvarietyEmbedBrHi_top.{w}) n
  exact ⟨(algPosetHiOrderIsoCm n).trans (eCast.symm.trans eBr.symm)⟩

private noncomputable def algPosetHoLayerIso (n : ℕ) :
    let _ := finite_freeAlgebra_ho isEquationalVariety_varHo.{w} Set.Subset.rfl n
    let _ := fintypeCmPoset (L := hilbertZeroLanguage) (M := FreeHo varHo.{w} n)
    LayerIso (algPosetCoreLayerSpec true n (n + 1)).lab (freeHoLayerSpec.{w} n).lab := by
  classical
  let _ := finite_freeAlgebra_ho isEquationalVariety_varHo.{w} Set.Subset.rfl n
  let _ := fintypeCmPoset (L := hilbertZeroLanguage) (M := FreeHo varHo.{w} n)
  let hnt : ∃ A ∈ varHo.{w}, Nontrivial A := ⟨Bundled.of TwoHo.{w},
    (@mem_varHo_iff (Bundled.of TwoHo.{w})).mpr TwoHi.instIsHilbertZeroStructure,
    TwoHi.instNontrivial⟩
  let invSpec (μ : {μ : CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n) //
      Order.posetPointDepth μ = 1}) :=
    pickAlgLayer1 (a := true) (Nat.succ_pos n) (freeOneSetHo μ.1.1).toFinset (Or.inl rfl)
  refine algLayer1OrderIso (freeHoLayerSpec.{w} n)
    (fun p ↦ ⟨⟨muLayer1Ho varHo.{w} isEquationalVariety_varHo Set.Subset.rfl hnt n
        (p.1.label : Set (Fin n)), muLayer1Ho_isCompletelyMeetIrred _ Set.Subset.rfl hnt⟩,
      Order.mem_depthLayer_iff.mp (muLayer1Ho_mem_depthLayer_one _ Set.Subset.rfl hnt _)⟩)
    (fun μ ↦ (invSpec μ).1)
    (fun p ↦ Set.ext fun i ↦ by
      rw [show (freeHoLayerSpec.{w} n).lab _ = freeOneSetHo _ from rfl, mem_freeOneSetHo_iff]
      exact muLayer1Ho_one_iot_iff _ Set.Subset.rfl hnt _ i)
    (fun μ ↦ by rw [show (invSpec μ).1.1.label = _ from (invSpec μ).2, Set.coe_toFinset]; rfl)
    fun μ₁ μ₂ hlab ↦ ?_
  obtain ⟨J₁, h₁⟩ := ((lem_P1_ho isEquationalVariety_varHo Set.Subset.rfl hnt n).1 ▸
    Order.mem_depthLayer_iff.mpr μ₁.2 : μ₁.1 ∈ _)
  obtain ⟨J₂, h₂⟩ := ((lem_P1_ho isEquationalVariety_varHo Set.Subset.rfl hnt n).1 ▸
    Order.mem_depthLayer_iff.mpr μ₂.2 : μ₂.1 ∈ _)
  have hJ : J₁ = J₂ := Set.ext fun i ↦ by
    rw [← muLayer1Ho_one_iot_iff isEquationalVariety_varHo Set.Subset.rfl hnt J₁ i, ← h₁,
      ← muLayer1Ho_one_iot_iff isEquationalVariety_varHo Set.Subset.rfl hnt J₂ i, ← h₂,
      ← mem_freeOneSetHo_iff, ← mem_freeOneSetHo_iff]
    exact eq_iff_iff.mp (congrArg (i ∈ ·) hlab)
  exact Subtype.ext (Subtype.ext (h₁.trans ((congrArg _ hJ).trans h₂.symm)))

/-- **Correctness of Algorithm 2 (`alg:build-P0`)**: `AlgPosetHo n` is order-isomorphic to
`CmPoset hilbertZeroLanguage (FreeHo varHo n)`. -/
noncomputable def algPosetHoOrderIsoCm (n : ℕ) :
    AlgPosetHo n ≃o CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n) :=
  (algPosetHoLayerIso n).iso

theorem algPosetHoOrderIsoCm_label (n : ℕ) (p : AlgPosetHo n) :
    freeOneSetHo (algPosetHoOrderIsoCm.{w} n p).1 = (p.label : Set (Fin n)) :=
  (algPosetHoLayerIso n).lab_eq p

theorem algPosetHoOrderIsoCm_depth (n : ℕ)
    [Fintype (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n))] (p : AlgPosetHo n) :
    Order.posetPointDepth (algPosetHoOrderIsoCm.{w} n p) = p.layer :=
  (orderIso_posetPointDepth (algPosetHoOrderIsoCm.{w} n) p).trans
    (AlgPosetHo.posetPointDepth_eq_layer p)

/-- Characterization of `S(x_i)` in `AlgPosetHo n`. -/
theorem mem_algSHo_iff_mem_cmMapSSet {n : ℕ} (i : Fin n) (p : AlgPosetHo n) :
    p ∈ algSHo i ↔ algPosetHoOrderIsoCm.{w} n p ∈ cmMapSSet hilbertZeroLanguage
      hilbertZeroOneTerm (FreeAlgebra.iot varHo.{w} _ (ULift.up i)) :=
  mem_algS_iff_mem_cmMapSSet_of hilbertZeroOneTerm (algPosetHoOrderIsoCm.{w} n) (fun r ↦ by
    rw [← mem_freeOneSetHo_iff, algPosetHoOrderIsoCm_label]; exact Finset.mem_coe.symm) p

/-- Characterization of `S(0)` in `AlgPosetHo n`: `p.layer = 1 ↔ e p ∈ S(0)`. -/
theorem algPosetHo_layer_one_iff_mem_cmMapSSet_zero {n : ℕ} (p : AlgPosetHo n) :
    p.layer = 1 ↔ algPosetHoOrderIsoCm.{w} n p ∈
      cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm
        (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default) := by
  have _ := finite_freeAlgebra_ho isEquationalVariety_varHo.{w} Set.Subset.rfl n
  let _ := fintypeCmPoset (L := hilbertZeroLanguage) (M := FreeHo varHo.{w} n)
  rw [cmMapSSet_ho_zero isEquationalVariety_varHo.{w} Set.Subset.rfl n, Set.mem_ofPred_eq,
    ← posetPointDepth_eq_one_iff_isMax, algPosetHoOrderIsoCm_depth]

/-- **Bounded Brouwerian consequence of Algorithm 2**: `AlgPosetHo n` is order-isomorphic to
`CmPoset brouwerianZeroLanguage (FreeBo varBo n)`. -/
theorem algPosetHo_nonempty_orderIso_cmBo (n : ℕ) :
    Nonempty (AlgPosetHo n ≃o CmPoset brouwerianZeroLanguage (FreeBo varBo.{w} n)) := by
  let W₀top : SubvarietyClass varBo.{w} := ⟨varBo.{w}, isEquationalVariety_varBo, Set.Subset.rfl⟩
  obtain ⟨_, _, ⟨eBo⟩⟩ := thm_same_con_zero W₀top n
  let eCast := cmPosetFreeCast (L := hilbertZeroLanguage) (subvarietyEmbedBoHo_top.{w}) n
  exact ⟨(algPosetHoOrderIsoCm n).trans (eCast.symm.trans eBo.symm)⟩

end LayerInduction

end Papers.arxiv_2607_18852

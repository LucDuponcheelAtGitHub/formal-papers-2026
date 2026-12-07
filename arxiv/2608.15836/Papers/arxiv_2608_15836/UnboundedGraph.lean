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

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Combinatorics.Digraph.Layered
public import Mathlib.Algebra.Order.Floor.Semiring
public import Papers.arxiv_2608_15836.Defs
public import Papers.arxiv_2608_15836.Knapsack
public import Papers.arxiv_2608_15836.UnboundedLemma

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_15836.Reformulation

/-!
# Unbounded Group Subproblem and Layered Digraph `G_u^\beta` (Section 5, Part 2)

Formalizes the group-level continuous knapsack subproblem and reduced layered digraph of
Section 5 (`main.tex:564--570`) for the unbounded RR-RS problem (`Δ_{ij} = ∞`):

* `UGammaTag`: the three candidate allocation tags `{0, β, 1 - ⌊β⁻¹⌋₊ β}` from Lemma 4.
* `ugroupSubproblemCost`, `ugroupArcCost`, `ugroupArcItem`: exact group-level continuous knapsack
  arc costs and optimal item indices for the unbounded subproblem.
* `computeUGroupArcCostsTime`: `O(m^2)` per-group arc-cost table computation.
* `unboundedLayeredDigraph`: reduced layered digraph `G_u^\beta` (`Cslib.LayeredDigraph`) with
  `O(n^2)` vertices per layer, `O(n^3)` total vertices, out-degree `≤ 3`, and `O(n^3)` total arcs
  (`main.tex:567--568`).
* `ulsp_iff_exists_beta`: sharp global equivalence between unbounded MIP (Eqs. (43)–(49))
  and `s-t` paths across `β ∈ unboundedBetaCandidates`.
-/

public section

namespace Papers.arxiv_2608_15836

open Cslib.Algorithms.Lean

section UnboundedSubproblem

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The three candidate allocation tags for `y_{ij}` from Lemma 4:
`0`, `β`, or `1 - ⌊β⁻¹⌋₊ β`. -/
inductive UGammaTag : Type
  /-- `γ = 0`. -/
  | zero
  /-- `γ = β`. -/
  | beta
  /-- `γ = 1 - ⌊β⁻¹⌋₊ β`. -/
  | rem
  deriving DecidableEq

/-- Exhaustive list of all 3 `UGammaTag` constructors. -/
def allUGammaTags : List UGammaTag :=
  [UGammaTag.zero, UGammaTag.beta, UGammaTag.rem]

/-- Length of `allUGammaTags` is `3`. -/
@[simp]
theorem allUGammaTags_length : allUGammaTags.length = 3 := by
  unfold allUGammaTags; rfl

/-- Every `UGammaTag` belongs to `allUGammaTags`. -/
theorem mem_allUGammaTags (t : UGammaTag) : t ∈ allUGammaTags := by
  cases t <;> simp [allUGammaTags]

/-- Numeric allocation value `γ ∈ {0, β, 1 - ⌊β⁻¹⌋₊ β}` of a `UGammaTag`. -/
def ugammaVal [FloorSemiring K] (β : K) : UGammaTag → K
  | UGammaTag.zero => 0
  | UGammaTag.beta => β
  | UGammaTag.rem => 1 - ((Nat.floor β⁻¹ : ℕ) : K) * β

omit [IsStrictOrderedRing K] in
@[simp]
theorem ugammaVal_zero [FloorSemiring K] (β : K) : ugammaVal β UGammaTag.zero = 0 := by
  unfold ugammaVal; rfl

omit [IsStrictOrderedRing K] in
@[simp]
theorem ugammaVal_beta [FloorSemiring K] (β : K) : ugammaVal β UGammaTag.beta = β := by
  unfold ugammaVal; rfl

omit [IsStrictOrderedRing K] in
@[simp]
theorem ugammaVal_rem [FloorSemiring K] (β : K) :
    ugammaVal β UGammaTag.rem = 1 - ((Nat.floor β⁻¹ : ℕ) : K) * β := by
  unfold ugammaVal; rfl

/-- Increment to the `rem`-count `a` along a `UGammaTag`. -/
def ugammaAInc : UGammaTag → ℕ
  | UGammaTag.zero => 0
  | UGammaTag.beta => 0
  | UGammaTag.rem => 1

/-- Increment to the `beta`-count `b` along a `UGammaTag`. -/
def ugammaBInc : UGammaTag → ℕ
  | UGammaTag.zero => 0
  | UGammaTag.beta => 1
  | UGammaTag.rem => 0

@[simp] theorem ugammaAInc_zero : ugammaAInc UGammaTag.zero = 0 := by unfold ugammaAInc; rfl
@[simp] theorem ugammaAInc_beta : ugammaAInc UGammaTag.beta = 0 := by unfold ugammaAInc; rfl
@[simp] theorem ugammaAInc_rem : ugammaAInc UGammaTag.rem = 1 := by unfold ugammaAInc; rfl
@[simp] theorem ugammaBInc_zero : ugammaBInc UGammaTag.zero = 0 := by unfold ugammaBInc; rfl
@[simp] theorem ugammaBInc_beta : ugammaBInc UGammaTag.beta = 1 := by unfold ugammaBInc; rfl
@[simp] theorem ugammaBInc_rem : ugammaBInc UGammaTag.rem = 0 := by unfold ugammaBInc; rfl

/-- Feasibility predicate on a single group's overlap value `γ` in the unbounded MIP:
`0 ≤ γ ≤ β` and the remaining `m_i - 1` items have enough total capacity `(m_i - 1) β ≥ 1 - γ`. -/
def IsValidUGamma (inst : RRRSInstance K) (i : Fin inst.n) (β γ : K) : Prop :=
  0 ≤ γ ∧ γ ≤ β ∧ 1 - γ ≤ ((inst.m i - 1 : ℕ) : K) * β

omit [IsStrictOrderedRing K] in
/-- Unfolding `IsValidUGamma`. -/
theorem isValidUGamma_iff {inst : RRRSInstance K} {i : Fin inst.n} {β γ : K} :
    IsValidUGamma inst i β γ ↔ 0 ≤ γ ∧ γ ≤ β ∧ 1 - γ ≤ ((inst.m i - 1 : ℕ) : K) * β :=
  Iff.rfl

/-- `IsValidUGamma` is decidable over any linearly ordered field `K`. -/
instance instDecidableIsValidUGamma (inst : RRRSInstance K) (i : Fin inst.n) (β γ : K) :
    Decidable (IsValidUGamma inst i β γ) :=
  decidable_of_iff _ isValidUGamma_iff.symm

/-- Feasibility of the unbounded group-`i` subproblem for fixed `β`, selected item `p`, and
overlap allocation `y_p = γ`. -/
def USubproblemFeasible (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (p : Fin (inst.m i)) (γ : K) (y : Fin (inst.m i) → K) : Prop :=
  (∑ j : Fin (inst.m i), y j = 1) ∧
  (∀ j : Fin (inst.m i), 0 ≤ y j ∧ y j ≤ β) ∧
  y p = γ

/-- Second-stage nominal cost of a group-`i` allocation `y` in the unbounded model. -/
def usubproblemObj (inst : RRRSInstance K) (i : Fin inst.n) (y : Fin (inst.m i) → K) : K :=
  ∑ j : Fin (inst.m i), inst.cNom i j * y j

omit [IsStrictOrderedRing K] in
/-- Unfolding `USubproblemFeasible`. -/
theorem usubproblemFeasible_iff {inst : RRRSInstance K} {i : Fin inst.n} {β : K}
    {p : Fin (inst.m i)} {γ : K} {y : Fin (inst.m i) → K} :
    USubproblemFeasible inst i β p γ y ↔
      (∑ j : Fin (inst.m i), y j = 1) ∧
      (∀ j : Fin (inst.m i), 0 ≤ y j ∧ y j ≤ β) ∧
      y p = γ :=
  Iff.rfl

omit [IsStrictOrderedRing K] in
/-- Unfolding `usubproblemObj`. -/
theorem usubproblemObj_eq (inst : RRRSInstance K) (i : Fin inst.n) (y : Fin (inst.m i) → K) :
    usubproblemObj inst i y = ∑ j : Fin (inst.m i), inst.cNom i j * y j := by rfl

/-- Any feasible unbounded group subproblem implies `IsValidUGamma inst i β γ`. -/
theorem isValidUGamma_of_usubproblemFeasible {inst : RRRSInstance K} {i : Fin inst.n} {β : K}
    {p : Fin (inst.m i)} {γ : K} {y : Fin (inst.m i) → K}
    (hf : USubproblemFeasible inst i β p γ y) :
    IsValidUGamma inst i β γ := by
  obtain ⟨hsum, hbd, hyp⟩ := usubproblemFeasible_iff.mp hf
  refine ⟨hyp ▸ (hbd p).1, hyp ▸ (hbd p).2, ?_⟩
  have her : ∑ j ∈ Finset.univ.erase p, y j = 1 - γ := by
    have := Finset.add_sum_erase Finset.univ y (Finset.mem_univ p)
    linarith
  have hle : ∑ j ∈ Finset.univ.erase p, y j ≤ ((inst.m i - 1 : ℕ) : K) * β := by
    calc ∑ j ∈ Finset.univ.erase p, y j
        ≤ ∑ _j ∈ Finset.univ.erase p, β := Finset.sum_le_sum fun j _ ↦ (hbd j).2
      _ = ((Finset.univ.erase p).card : K) * β := by simp
      _ = ((inst.m i - 1 : ℕ) : K) * β := by simp
  linarith

/-- Raw list of `m_i` knapsack pieces `(cNom i j, β)` for group `i` in the unbounded model. -/
def ugroupRawPieces (inst : RRRSInstance K) (i : Fin inst.n) (β : K) :
    List (IndexedPiece K (inst.m i)) :=
  (List.finRange (inst.m i)).map fun j ↦ ⟨j, false, ⟨inst.cNom i j, β⟩⟩

omit [IsStrictOrderedRing K] in
private theorem ugroupRawPieces_length (inst : RRRSInstance K) (i : Fin inst.n) (β : K) :
    (ugroupRawPieces inst i β).length = inst.m i := by
  simp [ugroupRawPieces]

/-- Sorted list of `m_i` knapsack pieces for group `i`. -/
def ugroupSortedPieces (inst : RRRSInstance K) (i : Fin inst.n) (β : K) :
    List (IndexedPiece K (inst.m i)) :=
  (sortPiecesTime (ugroupRawPieces inst i β)).ret

/-- Sorted pieces for items `j ≠ p` in group `i`. -/
def ugroupOtherPieces (inst : RRRSInstance K) (i : Fin inst.n) (β : K) (p : Fin (inst.m i)) :
    List (IndexedPiece K (inst.m i)) :=
  (ugroupSortedPieces inst i β).filter (fun ip ↦ ip.idx ≠ p)

/-- Greedy optimal value of the unbounded group-`i` subproblem for fixed `p` and `γ`. -/
def ugroupSubproblemCost (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (p : Fin (inst.m i)) (γ : K) : K :=
  inst.cNom i p * γ + greedyCost ((ugroupOtherPieces inst i β p).map (·.piece)) (1 - γ)

omit [IsStrictOrderedRing K] in
/-- Unfolding `ugroupSubproblemCost`. -/
theorem ugroupSubproblemCost_eq (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (p : Fin (inst.m i)) (γ : K) :
    ugroupSubproblemCost inst i β p γ =
      inst.cNom i p * γ + greedyCost ((ugroupOtherPieces inst i β p).map (·.piece)) (1 - γ) := by
  unfold ugroupSubproblemCost; rfl

omit [IsStrictOrderedRing K] in
/-- Permutation between `ugroupOtherPieces` and mapping `⟨j, false, ⟨cNom i j, β⟩⟩` over
`(List.finRange (inst.m i)).filter (· ≠ p)`. -/
theorem ugroupOtherPieces_perm (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (p : Fin (inst.m i)) :
    (ugroupOtherPieces inst i β p).Perm
      (((List.finRange (inst.m i)).filter (fun j ↦ j ≠ p)).map
        fun j ↦ ⟨j, false, ⟨inst.cNom i j, β⟩⟩) := by
  have hperm := sortPiecesTime_perm (ugroupRawPieces inst i β)
  have hf := hperm.filter (fun ip : IndexedPiece K (inst.m i) ↦ decide (ip.idx ≠ p))
  refine hf.trans ?_
  unfold ugroupRawPieces
  rw [List.filter_map]
  exact List.Perm.refl _

omit [IsStrictOrderedRing K] in
/-- Sortedness of `(ugroupOtherPieces inst i β p).map (·.piece)` by cost. -/
theorem ugroupOtherPieces_sorted (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (p : Fin (inst.m i)) :
    ((ugroupOtherPieces inst i β p).map (·.piece)).Pairwise (fun a b ↦ a.cost ≤ b.cost) := by
  have hs := sortPiecesTime_sorted (ugroupRawPieces inst i β)
  exact List.pairwise_map.mpr (hs.filter _)

/-- Total capacity of `ugroupOtherPieces` equals `(m_i - 1) * β`. -/
private theorem ugroupOtherPieces_cap_sum (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (p : Fin (inst.m i)) :
    (((ugroupOtherPieces inst i β p).map (·.piece)).map (·.cap)).sum =
      ((inst.m i - 1 : ℕ) : K) * β := by
  have hperm := ((ugroupOtherPieces_perm inst i β p).map (·.piece)).map (·.cap)
  rw [hperm.sum_eq]
  have hmap : ((((List.finRange (inst.m i)).filter (fun j ↦ j ≠ p)).map
      (fun j ↦ (⟨j, false, ⟨inst.cNom i j, β⟩⟩ : IndexedPiece K (inst.m i)))).map
      (·.piece)).map (·.cap) =
      ((List.finRange (inst.m i)).filter (fun j ↦ j ≠ p)).map (fun _ ↦ β) := by
    simp [List.map_map, Function.comp_def]
  rw [hmap, List.map_const', List.sum_replicate, nsmul_eq_mul]
  congr 1
  have hnodup : ((List.finRange (inst.m i)).filter (fun j ↦ j ≠ p)).Nodup :=
    (List.nodup_finRange _).filter _
  have htoFin : ((List.finRange (inst.m i)).filter (fun j ↦ j ≠ p)).toFinset =
      Finset.univ.erase p := by
    ext j; simp [Finset.mem_erase]
  have hlen : ((List.finRange (inst.m i)).filter (fun j ↦ j ≠ p)).length = inst.m i - 1 := by
    rw [← List.toFinset_card_of_nodup hnodup, htoFin]
    simp
  exact_mod_cast hlen

/-- Exact optimality of `ugroupSubproblemCost` for the unbounded group-`i` subproblem. -/
theorem ugroupSubproblemCost_isLeast {inst : RRRSInstance K} {i : Fin inst.n} {β : K}
    (hβ : 0 ≤ β ∧ β ≤ 1) (p : Fin (inst.m i)) {γ : K} (hγ : IsValidUGamma inst i β γ) :
    IsLeast {w | ∃ y, USubproblemFeasible inst i β p γ y ∧ w = usubproblemObj inst i y}
      (ugroupSubproblemCost inst i β p γ) := by
  obtain ⟨hγ0, hγβ, hcap_ge⟩ := isValidUGamma_iff.mp hγ
  have hγ1 : γ ≤ 1 := hγβ.trans hβ.2
  let others := ugroupOtherPieces inst i β p
  let pcs := others.map (·.piece)
  have hperm := ugroupOtherPieces_perm inst i β p
  have hnodup_idx : (others.map (·.idx)).Nodup := by
    have hp := hperm.map (·.idx)
    rw [hp.nodup_iff]
    have hmap : ((((List.finRange (inst.m i)).filter (fun j ↦ j ≠ p)).map
        (fun j ↦ (⟨j, false, ⟨inst.cNom i j, β⟩⟩ : IndexedPiece K (inst.m i)))).map (·.idx)) =
        (List.finRange (inst.m i)).filter (fun j ↦ j ≠ p) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact (List.nodup_finRange _).filter _
  have hmem_other : ∀ j : Fin (inst.m i), j ≠ p →
      (⟨j, false, ⟨inst.cNom i j, β⟩⟩ : IndexedPiece K (inst.m i)) ∈ others := fun j hj ↦ by
    rw [hperm.mem_iff]
    exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hj]⟩, rfl⟩
  have hother_mem_spec : ∀ ip ∈ others, ip.idx ≠ p ∧ ip.isHigh = false ∧
      ip.piece = ⟨inst.cNom i ip.idx, β⟩ := by
    intro ip hip
    rw [hperm.mem_iff] at hip
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hip
    exact ⟨by simpa using (List.mem_filter.mp hj).2, rfl, rfl⟩
  have hcap : ∀ q ∈ pcs, 0 ≤ q.cap := by
    intro q hq
    obtain ⟨ip, hip, rfl⟩ := List.mem_map.mp hq
    rw [(hother_mem_spec ip hip).2.2]
    exact hβ.1
  have hcap_sum : (pcs.map (·.cap)).sum = ((inst.m i - 1 : ℕ) : K) * β :=
    ugroupOtherPieces_cap_sum inst i β p
  have hsort : pcs.Pairwise (fun a b ↦ a.cost ≤ b.cost) := by
    have hs := sortPiecesTime_sorted (ugroupRawPieces inst i β)
    have hf : others.Pairwise (fun a b ↦ a.piece.cost ≤ b.piece.cost) := hs.filter _
    exact List.pairwise_map.mpr hf
  constructor
  · let w := greedyAlloc pcs (1 - γ)
    obtain ⟨hw_bd, hw_sum, hw_cost⟩ :=
      greedyAlloc_feasible (rem := 1 - γ) hcap (by linarith) (by linarith)
    have hw_len : w.length = others.length := by
      simp [w, pcs, greedyAlloc_length]
    let y : Fin (inst.m i) → K := fun j ↦
      if j = p then γ else allocLookup others w j false
    have hnodup_pair : (others.map (fun e ↦ (e.idx, e.isHigh))).Nodup := by
      refine List.Nodup.of_map Prod.fst ?_
      simpa [List.map_map, Function.comp_def] using hnodup_idx
    have hlookup_eq : ∀ (k : ℕ) (hk : k < others.length),
        allocLookup others w (others[k].idx) false = w[k]'(by omega) := fun k hk ↦ by
      have hhigh : others[k].isHigh = false := (hother_mem_spec _ (List.getElem_mem hk)).2.1
      simpa [hhigh] using allocLookup_getElem hnodup_pair hw_len k hk
    have hy_other : ∀ (k : ℕ) (hk : k < others.length),
        y (others[k].idx) = w[k]'(by omega) := fun k hk ↦ by
      have hne : others[k].idx ≠ p := (hother_mem_spec _ (List.getElem_mem hk)).1
      simp only [y, hne, ↓reduceIte, hlookup_eq k hk]
    have hsum_er : ∑ j ∈ Finset.univ.erase p, y j = w.sum := by
      have hlist : (others.map (·.idx)).toFinset = Finset.univ.erase p := by
        ext j
        simp only [List.mem_toFinset, List.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨ip, hip, rfl⟩; exact (hother_mem_spec ip hip).1
        · intro hj; exact ⟨⟨j, false, ⟨inst.cNom i j, β⟩⟩, hmem_other j hj, rfl⟩
      rw [← hlist, List.sum_toFinset _ hnodup_idx]
      congr 1
      refine List.ext_getElem (by simp [hw_len]) fun k hk1 hk2 ↦ ?_
      simp only [List.getElem_map]
      exact hy_other k (by simpa using hk1)
    have hcost_er : ∑ j ∈ Finset.univ.erase p, inst.cNom i j * y j = pieceListCost pcs w := by
      have hlist : (others.map (·.idx)).toFinset = Finset.univ.erase p := by
        ext j
        simp only [List.mem_toFinset, List.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨ip, hip, rfl⟩; exact (hother_mem_spec ip hip).1
        · intro hj; exact ⟨⟨j, false, ⟨inst.cNom i j, β⟩⟩, hmem_other j hj, rfl⟩
      rw [← hlist, List.sum_toFinset _ hnodup_idx, ← pieceListCost_eq_zipWith_sum pcs w (by
        simp [pcs, hw_len])]
      have heq_list : (others.map (·.idx)).map (fun j ↦ inst.cNom i j * y j) =
          List.zipWith (fun q v ↦ q.cost * v) pcs w := by
        refine List.ext_getElem (by simp [pcs, hw_len]) fun k hk1 hk2 ↦ ?_
        have hk : k < others.length := by simpa using hk1
        simp only [List.getElem_map, List.getElem_zipWith, pcs, hy_other k hk]
        rw [(hother_mem_spec _ (List.getElem_mem hk)).2.2]
      rw [heq_list]
    refine ⟨y, ?_, ?_⟩
    · rw [usubproblemFeasible_iff]
      refine ⟨?_, ?_, by simp [y]⟩
      · rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ p), hsum_er, hw_sum]
        simp [y]
      · intro j
        by_cases hj : j = p
        · subst hj; simp [y, hγ0, hγβ]
        · have hmem := hmem_other j hj
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
          have hidx : others[k].idx = j := by rw [hget]
          have hyj : y j = w[k]'(by omega) := by rw [← hidx, hy_other k hk]
          have hbd_k := hw_bd k (by simpa [pcs] using hk)
          have hcap_k : pcs[k]'(by simpa [pcs] using hk) = ⟨inst.cNom i j, β⟩ := by
            simp [pcs, hget]
          rw [hyj]
          exact ⟨hbd_k.1, by simpa [hcap_k] using hbd_k.2⟩
    · rw [usubproblemObj_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), hcost_er,
        hw_cost]
      simp [y, ugroupSubproblemCost, pcs, others]
  · rintro _ ⟨y, hf, rfl⟩
    obtain ⟨hsum, hbd, hyp⟩ := usubproblemFeasible_iff.mp hf
    let ws : List K := others.map (fun ip ↦ y ip.idx)
    have hws_len : ws.length = pcs.length := by simp [ws, pcs]
    have hws_bd : ∀ (k : ℕ) (hk : k < pcs.length),
        0 ≤ ws[k]'(by omega) ∧ ws[k]'(by omega) ≤ pcs[k].cap := by
      intro k hk
      have hk' : k < others.length := by simpa [pcs] using hk
      simp only [ws, pcs, List.getElem_map]
      rw [(hother_mem_spec _ (List.getElem_mem hk')).2.2]
      exact hbd _
    have hlist : (others.map (·.idx)).toFinset = Finset.univ.erase p := by
      ext j
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨ip, hip, rfl⟩; exact (hother_mem_spec ip hip).1
      · intro hj; exact ⟨⟨j, false, ⟨inst.cNom i j, β⟩⟩, hmem_other j hj, rfl⟩
    have hws_sum : ws.sum = 1 - γ := by
      have her : ∑ j ∈ Finset.univ.erase p, y j = 1 - γ := by
        have := Finset.add_sum_erase Finset.univ y (Finset.mem_univ p)
        linarith
      rw [← her, ← hlist, List.sum_toFinset _ hnodup_idx]
      simp [ws, List.map_map, Function.comp_def]
    have hws_cost : pieceListCost pcs ws = ∑ j ∈ Finset.univ.erase p, inst.cNom i j * y j := by
      rw [← hlist, List.sum_toFinset _ hnodup_idx, ← pieceListCost_eq_zipWith_sum pcs ws hws_len]
      congr 1
      refine List.ext_getElem (by simp [pcs, ws]) fun k hk1 hk2 ↦ ?_
      have hk : k < others.length := by simpa [pcs] using hk2
      simp only [pcs, ws, List.getElem_zipWith, List.getElem_map]
      rw [(hother_mem_spec _ (List.getElem_mem hk)).2.2]
    have hle := greedyCost_le hsort hcap hws_len hws_bd
    rw [hws_sum] at hle
    rw [usubproblemObj_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
      hyp, ← hws_cost]
    unfold ugroupSubproblemCost
    linarith

/-- Optimal arc cost `f_i^\gamma = min_{p ∈ [m_i]} (C_{ip} + d_{ip}^\gamma)` in the unbounded
model. -/
def ugroupArcCost (inst : RRRSInstance K) (i : Fin inst.n) (β γ : K) : K :=
  let f : Fin (inst.m i) → K := fun p ↦ inst.C i p + ugroupSubproblemCost inst i β p γ
  let p0 : Fin (inst.m i) := ⟨0, inst.hm i⟩
  ((List.finRange (inst.m i)).foldl
    (fun (best : K × Fin (inst.m i)) (p : Fin (inst.m i)) ↦
      if f p < best.1 then (f p, p) else best) (f p0, p0)).1

/-- Optimal representative item `j_i^\gamma` achieving `ugroupArcCost`. -/
def ugroupArcItem (inst : RRRSInstance K) (i : Fin inst.n) (β γ : K) : Fin (inst.m i) :=
  let f : Fin (inst.m i) → K := fun p ↦ inst.C i p + ugroupSubproblemCost inst i β p γ
  let p0 : Fin (inst.m i) := ⟨0, inst.hm i⟩
  ((List.finRange (inst.m i)).foldl
    (fun (best : K × Fin (inst.m i)) (p : Fin (inst.m i)) ↦
      if f p < best.1 then (f p, p) else best) (f p0, p0)).2

/-- Specification of `ugroupArcCost` and `ugroupArcItem`: attainment and lower bound. -/
theorem ugroupArcCost_spec {inst : RRRSInstance K} {i : Fin inst.n} {β γ : K}
    (hβ : 0 ≤ β ∧ β ≤ 1) (hγ : IsValidUGamma inst i β γ) :
    (∃ y, USubproblemFeasible inst i β (ugroupArcItem inst i β γ) γ y ∧
      inst.C i (ugroupArcItem inst i β γ) + usubproblemObj inst i y =
        ugroupArcCost inst i β γ) ∧
    ∀ (p : Fin (inst.m i)) (y : Fin (inst.m i) → K),
      USubproblemFeasible inst i β p γ y →
      ugroupArcCost inst i β γ ≤ inst.C i p + usubproblemObj inst i y := by
  let f : Fin (inst.m i) → K := fun p ↦ inst.C i p + ugroupSubproblemCost inst i β p γ
  let p0 : Fin (inst.m i) := ⟨0, inst.hm i⟩
  have hfold := foldl_min_spec f (List.finRange (inst.m i)) p0
  have hfst : ugroupArcCost inst i β γ = f (ugroupArcItem inst i β γ) := by
    unfold ugroupArcCost ugroupArcItem
    exact hfold.1
  constructor
  · obtain ⟨⟨y, hf, heq⟩, _⟩ := ugroupSubproblemCost_isLeast hβ (ugroupArcItem inst i β γ) hγ
    refine ⟨y, hf, ?_⟩
    rw [hfst]; simp only [f, ← heq]
  · intro p y hf
    have hle1 : ugroupArcCost inst i β γ ≤ f p := by
      unfold ugroupArcCost
      exact hfold.2.2 p (List.mem_finRange p)
    have hle2 : ugroupSubproblemCost inst i β p γ ≤ usubproblemObj inst i y :=
      (ugroupSubproblemCost_isLeast hβ p hγ).2 ⟨y, hf, rfl⟩
    simp only [f] at hle1
    linarith

/-- Three-entry arc-cost table `(f_i^\gamma, j_i^\gamma)` for `γ ∈ {0, β, 1 - ⌊β⁻¹⌋₊ β}` in
group `i`. -/
structure UGroupArcTable (K : Type*) (m_i : ℕ) where
  /-- `(f_i^0, j_i^0)`. -/
  atZero : K × Fin m_i
  /-- `(f_i^β, j_i^β)`. -/
  atBeta : K × Fin m_i
  /-- `(f_i^{1 - ⌊β⁻¹⌋₊ β}, j_i^{1 - ⌊β⁻¹⌋₊ β})`. -/
  atRem : K × Fin m_i

/-- `O(1)` lookup in `UGroupArcTable`. -/
def UGroupArcTable.lookup {m_i : ℕ} (tab : UGroupArcTable K m_i) : UGammaTag → K × Fin m_i
  | UGammaTag.zero => tab.atZero
  | UGammaTag.beta => tab.atBeta
  | UGammaTag.rem => tab.atRem

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem UGroupArcTable.lookup_zero {m_i : ℕ} (tab : UGroupArcTable K m_i) :
    tab.lookup UGammaTag.zero = tab.atZero := by rfl

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem UGroupArcTable.lookup_beta {m_i : ℕ} (tab : UGroupArcTable K m_i) :
    tab.lookup UGammaTag.beta = tab.atBeta := by rfl

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem UGroupArcTable.lookup_rem {m_i : ℕ} (tab : UGroupArcTable K m_i) :
    tab.lookup UGammaTag.rem = tab.atRem := by rfl

/-- Evaluate `C_{ip} + d_{ip}^\gamma` for one item `p` across all 3 `UGammaTag` values in
`O(m_i)` time. -/
def uevalItemTime [FloorSemiring K] (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (sorted : List (IndexedPiece K (inst.m i))) (p : Fin (inst.m i)) : TimeM ℕ (K × K × K) :=
  do
    let other ← filterOtherPiecesTime p sorted
    let d0 ← greedyCostTime other 1
    let dβ ← greedyCostTime other (1 - β)
    let γr := ugammaVal β UGammaTag.rem
    let dr ← greedyCostTime other (1 - γr)
    ⟨(inst.C i p + inst.cNom i p * 0 + d0,
      inst.C i p + inst.cNom i p * β + dβ,
      inst.C i p + inst.cNom i p * γr + dr), 4⟩

/-- Fold over `Fin (inst.m i)` updating the 3-entry `UGroupArcTable`. -/
def ufoldGroupItemsTime [FloorSemiring K] (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (sorted : List (IndexedPiece K (inst.m i))) :
    List (Fin (inst.m i)) → UGroupArcTable K (inst.m i) → TimeM ℕ (UGroupArcTable K (inst.m i))
  | [], acc => ⟨acc, 1⟩
  | p :: ps, acc => do
    let (c0, cβ, cr) ← uevalItemTime inst i β sorted p
    let n0 := if c0 < acc.atZero.1 then (c0, p) else acc.atZero
    let nβ := if cβ < acc.atBeta.1 then (cβ, p) else acc.atBeta
    let nr := if cr < acc.atRem.1 then (cr, p) else acc.atRem
    ufoldGroupItemsTime inst i β sorted ps ⟨n0, nβ, nr⟩

/-- Compute the 3-entry `UGroupArcTable` for group `i` in `O(m_i^2)` time. -/
def computeUGroupArcCostsTime [FloorSemiring K] (inst : RRRSInstance K) (i : Fin inst.n) (β : K) :
    TimeM ℕ (UGroupArcTable K (inst.m i)) :=
  do
    let sorted ← sortPiecesTime (ugroupRawPieces inst i β)
    let p0 : Fin (inst.m i) := ⟨0, inst.hm i⟩
    let (c0, cβ, cr) ← uevalItemTime inst i β sorted p0
    ufoldGroupItemsTime inst i β sorted (List.finRange (inst.m i)) ⟨(c0, p0), (cβ, p0), (cr, p0)⟩

omit [IsStrictOrderedRing K] in
private theorem uevalItemTime_ret [FloorSemiring K] (inst : RRRSInstance K) (i : Fin inst.n)
    (β : K) (p : Fin (inst.m i)) :
    (uevalItemTime inst i β (ugroupSortedPieces inst i β) p).ret =
      (inst.C i p + ugroupSubproblemCost inst i β p (ugammaVal β UGammaTag.zero),
       inst.C i p + ugroupSubproblemCost inst i β p (ugammaVal β UGammaTag.beta),
       inst.C i p + ugroupSubproblemCost inst i β p (ugammaVal β UGammaTag.rem)) := by
  simp only [uevalItemTime, TimeM.ret_bind, filterOtherPiecesTime_ret, greedyCostTime_ret,
    ugroupSubproblemCost, ugroupOtherPieces, ugammaVal_zero, ugammaVal_beta, sub_zero]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

omit [IsStrictOrderedRing K] in
private theorem ufoldGroupItemsTime_eq [FloorSemiring K] (inst : RRRSInstance K) (i : Fin inst.n)
    (β : K) (ps : List (Fin (inst.m i))) (acc : UGroupArcTable K (inst.m i)) :
    let res := (ufoldGroupItemsTime inst i β (ugroupSortedPieces inst i β) ps acc).ret
    res.atZero = ps.foldl (fun b p ↦
      let v := inst.C i p + ugroupSubproblemCost inst i β p (ugammaVal β UGammaTag.zero)
      if v < b.1 then (v, p) else b) acc.atZero ∧
    res.atBeta = ps.foldl (fun b p ↦
      let v := inst.C i p + ugroupSubproblemCost inst i β p (ugammaVal β UGammaTag.beta)
      if v < b.1 then (v, p) else b) acc.atBeta ∧
    res.atRem = ps.foldl (fun b p ↦
      let v := inst.C i p + ugroupSubproblemCost inst i β p (ugammaVal β UGammaTag.rem)
      if v < b.1 then (v, p) else b) acc.atRem := by
  induction ps generalizing acc with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [ufoldGroupItemsTime, TimeM.ret_bind, uevalItemTime_ret]
    exact ih _

omit [IsStrictOrderedRing K] in
/-- Exact specification of `computeUGroupArcCostsTime`. -/
theorem computeUGroupArcCostsTime_spec [FloorSemiring K] (inst : RRRSInstance K) (i : Fin inst.n)
    (β : K) (tag : UGammaTag) :
    (computeUGroupArcCostsTime inst i β).ret.lookup tag =
      (ugroupArcCost inst i β (ugammaVal β tag), ugroupArcItem inst i β (ugammaVal β tag)) := by
  let p0 : Fin (inst.m i) := ⟨0, inst.hm i⟩
  have hret : (computeUGroupArcCostsTime inst i β).ret =
      (ufoldGroupItemsTime inst i β (ugroupSortedPieces inst i β) (List.finRange (inst.m i))
        ⟨(inst.C i p0 + ugroupSubproblemCost inst i β p0 (ugammaVal β UGammaTag.zero), p0),
         (inst.C i p0 + ugroupSubproblemCost inst i β p0 (ugammaVal β UGammaTag.beta), p0),
         (inst.C i p0 + ugroupSubproblemCost inst i β p0
           (ugammaVal β UGammaTag.rem), p0)⟩).ret := by
    simp only [computeUGroupArcCostsTime, TimeM.ret_bind]
    change (ufoldGroupItemsTime inst i β (ugroupSortedPieces inst i β)
      (List.finRange (inst.m i))
      ⟨((uevalItemTime inst i β (ugroupSortedPieces inst i β) p0).ret.1, p0),
       ((uevalItemTime inst i β (ugroupSortedPieces inst i β) p0).ret.2.1, p0),
       ((uevalItemTime inst i β (ugroupSortedPieces inst i β) p0).ret.2.2, p0)⟩).ret = _
    rw [uevalItemTime_ret inst i β p0]
  rw [hret]
  have hf := ufoldGroupItemsTime_eq inst i β (List.finRange (inst.m i))
    ⟨(inst.C i p0 + ugroupSubproblemCost inst i β p0 (ugammaVal β UGammaTag.zero), p0),
     (inst.C i p0 + ugroupSubproblemCost inst i β p0 (ugammaVal β UGammaTag.beta), p0),
     (inst.C i p0 + ugroupSubproblemCost inst i β p0 (ugammaVal β UGammaTag.rem), p0)⟩
  cases tag with
  | zero =>
    rw [UGroupArcTable.lookup_zero, hf.1]
    exact Prod.ext (by simp [ugroupArcCost, p0]) (by simp [ugroupArcItem, p0])
  | beta =>
    rw [UGroupArcTable.lookup_beta, hf.2.1]
    exact Prod.ext (by simp [ugroupArcCost, p0]) (by simp [ugroupArcItem, p0])
  | rem =>
    rw [UGroupArcTable.lookup_rem, hf.2.2]
    exact Prod.ext (by simp [ugroupArcCost, p0]) (by simp [ugroupArcItem, p0])

omit [IsStrictOrderedRing K] in
/-- Quadratic `O(m^2)` time bound for computing the 3-entry arc table of group `i`. -/
theorem computeUGroupArcCostsTime_time_le [FloorSemiring K] (inst : RRRSInstance K)
    (i : Fin inst.n) (β : K) :
    (computeUGroupArcCostsTime inst i β).time ≤ 12 * (inst.maxGroupSize + 1) ^ 2 := by
  have hev_le : ∀ (sorted : List (IndexedPiece K (inst.m i))), sorted.length = inst.m i →
      ∀ p : Fin (inst.m i), (uevalItemTime inst i β sorted p).time ≤ 4 * inst.m i + 8 := by
    intro sorted hlen p
    simp only [uevalItemTime, TimeM.time_bind]
    have h1 := filterOtherPiecesTime_time_le p sorted
    have hlen' : (filterOtherPiecesTime p sorted).ret.length ≤ inst.m i := by
      rw [filterOtherPiecesTime_ret, List.length_map]
      exact (List.length_filter_le _ _).trans (le_of_eq hlen)
    have h2 := greedyCostTime_time_le (filterOtherPiecesTime p sorted).ret 1
    have h3 := greedyCostTime_time_le (filterOtherPiecesTime p sorted).ret (1 - β)
    have h4 := greedyCostTime_time_le (filterOtherPiecesTime p sorted).ret
      (1 - ugammaVal β UGammaTag.rem)
    omega
  have hfold_le : ∀ (sorted : List (IndexedPiece K (inst.m i))), sorted.length = inst.m i →
      ∀ (ps : List (Fin (inst.m i))) (acc : UGroupArcTable K (inst.m i)),
        (ufoldGroupItemsTime inst i β sorted ps acc).time ≤ ps.length * (4 * inst.m i + 8) + 1 := by
    intro sorted hlen ps
    induction ps with
    | nil => intro acc; simp [ufoldGroupItemsTime]
    | cons p ps ih =>
      intro acc
      simp only [ufoldGroupItemsTime, TimeM.time_bind, List.length_cons]
      have h1 := hev_le sorted hlen p
      let r := (uevalItemTime inst i β sorted p).ret
      have h2 := ih
        ⟨if r.1 < acc.atZero.1 then (r.1, p) else acc.atZero,
         if r.2.1 < acc.atBeta.1 then (r.2.1, p) else acc.atBeta,
         if r.2.2 < acc.atRem.1 then (r.2.2, p) else acc.atRem⟩
      nlinarith
  simp only [computeUGroupArcCostsTime, TimeM.time_bind]
  set sorted := (sortPiecesTime (ugroupRawPieces inst i β)).ret
  have hsort := sortPiecesTime_time_le (ugroupRawPieces inst i β)
  rw [ugroupRawPieces_length] at hsort
  have hslen : sorted.length = inst.m i := by
    rw [(sortPiecesTime_perm _).length_eq, ugroupRawPieces_length]
  have h1 := hev_le sorted hslen ⟨0, inst.hm i⟩
  let r0 := (uevalItemTime inst i β sorted ⟨0, inst.hm i⟩).ret
  have h2 := hfold_le sorted hslen (List.finRange (inst.m i))
    { atZero := (r0.1, ⟨0, inst.hm i⟩)
      atBeta := (r0.2.1, ⟨0, inst.hm i⟩)
      atRem := (r0.2.2, ⟨0, inst.hm i⟩) }
  rw [List.length_finRange] at h2
  have hm := inst.le_maxGroupSize i
  nlinarith

omit [IsStrictOrderedRing K] in
private theorem ufoldGroupItemsTime_time_ge [FloorSemiring K] (inst : RRRSInstance K)
    (i : Fin inst.n) (β : K) (sorted : List (IndexedPiece K (inst.m i)))
    (ps : List (Fin (inst.m i))) (acc : UGroupArcTable K (inst.m i)) :
    ps.length ≤ (ufoldGroupItemsTime inst i β sorted ps acc).time := by
  induction ps generalizing acc with
  | nil => simp [ufoldGroupItemsTime]
  | cons p ps ih =>
    simp only [ufoldGroupItemsTime, TimeM.time_bind, List.length_cons]
    have hge1 : 1 ≤ (uevalItemTime inst i β sorted p).time := by
      simp only [uevalItemTime, TimeM.time_bind]
      omega
    rw [Nat.add_comm ps.length 1]
    exact Nat.add_le_add hge1 (ih _)

omit [IsStrictOrderedRing K] in
/-- Lower bound on the time of `computeUGroupArcCostsTime`: at least `m_i` operations. -/
theorem computeUGroupArcCostsTime_time_ge [FloorSemiring K] (inst : RRRSInstance K)
    (i : Fin inst.n) (β : K) : inst.m i ≤ (computeUGroupArcCostsTime inst i β).time := by
  simp only [computeUGroupArcCostsTime, TimeM.time_bind]
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  simpa only [List.length_finRange] using
    ufoldGroupItemsTime_time_ge inst i β _ (List.finRange (inst.m i)) _

end UnboundedSubproblem

section UnboundedLayeredGraph

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

/-- Vertex of the reduced unbounded layered digraph `G_u^\beta` (`main.tex:567--568`):
either a state `(i, a, b)` in layer `V_i` (`0 ≤ i ≤ n`, `a ≤ i`, `b ≤ i`) with accumulated label
`a * (1 - ⌊β⁻¹⌋₊ β) + b * β`, or the unique sink `t` in layer `V_{n+1}`. -/
inductive ULayeredVertex (n : ℕ) : Type
  /-- Node in layer `V_i` (`0 ≤ i ≤ n`) counting `rem`-steps `a ≤ i` and `beta`-steps `b ≤ i`. -/
  | state (i : Fin (n + 1)) (a : Fin (i.1 + 1)) (b : Fin (i.1 + 1))
  /-- Terminal sink node `t` in layer `V_{n+1}`. -/
  | sink
  deriving DecidableEq

/-- Equivalence between `ULayeredVertex n` and `(Σ i, Fin (i + 1) × Fin (i + 1)) ⊕ Unit`. -/
def ulayeredVertexEquiv (n : ℕ) :
    ULayeredVertex n ≃ (Σ i : Fin (n + 1), Fin (i.1 + 1) × Fin (i.1 + 1)) ⊕ Unit where
  toFun
    | ULayeredVertex.state i a b => Sum.inl ⟨i, (a, b)⟩
    | ULayeredVertex.sink => Sum.inr ()
  invFun
    | Sum.inl ⟨i, (a, b)⟩ => ULayeredVertex.state i a b
    | Sum.inr () => ULayeredVertex.sink
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨i, ⟨a, b⟩⟩ | ⟨⟩ <;> rfl

/-- `Fintype` instance on `ULayeredVertex n`. -/
instance instFintypeULayeredVertex (n : ℕ) : Fintype (ULayeredVertex n) :=
  Fintype.ofEquiv _ (ulayeredVertexEquiv n).symm

/-- Unique source node `s ∈ V_0`. -/
def ulayeredSource (n : ℕ) : ULayeredVertex n :=
  ULayeredVertex.state ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩

/-- Unique sink node `t ∈ V_{n+1}`. -/
def ulayeredSink (n : ℕ) : ULayeredVertex n := ULayeredVertex.sink

/-- Layer index `0, 1, ..., n, n + 1` of a vertex in `G_u^\beta`. -/
def ulayeredLayer {n : ℕ} : ULayeredVertex n → ℕ
  | ULayeredVertex.state i _ _ => i.1
  | ULayeredVertex.sink => n + 1

/-- Accumulated numeric label `a * (1 - ⌊β⁻¹⌋₊ β) + b * β` of a vertex in `G_u^\beta`. -/
def uvertexLabel {n : ℕ} (r : ℕ) (β : K) : ULayeredVertex n → K
  | ULayeredVertex.state _ a b =>
      (a.1 : K) * (1 - ((Nat.floor β⁻¹ : ℕ) : K) * β) + (b.1 : K) * β
  | ULayeredVertex.sink => (r : K)

omit [IsStrictOrderedRing K] in
@[simp]
theorem uvertexLabel_state {n : ℕ} (r : ℕ) (β : K) (i : Fin (n + 1))
    (a b : Fin (i.1 + 1)) :
    uvertexLabel (n := n) r β (ULayeredVertex.state i a b) =
      (a.1 : K) * (1 - ((Nat.floor β⁻¹ : ℕ) : K) * β) + (b.1 : K) * β := by
  unfold uvertexLabel; rfl

/-- Deterministic transition from `(i, a, b)` (`i < n`) along `tag : UGammaTag`. -/
def ustepState {n : ℕ} {i : Fin (n + 1)} (hi : i.1 < n) (a b : Fin (i.1 + 1))
    (tag : UGammaTag) : ULayeredVertex n :=
  let i' : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
  let a' : Fin (i'.1 + 1) := ⟨a.1 + ugammaAInc tag, by
    cases tag <;> (simp only [ugammaAInc_zero, ugammaAInc_beta, ugammaAInc_rem, i']; omega)⟩
  let b' : Fin (i'.1 + 1) := ⟨b.1 + ugammaBInc tag, by
    cases tag <;> (simp only [ugammaBInc_zero, ugammaBInc_beta, ugammaBInc_rem, i']; omega)⟩
  ULayeredVertex.state i' a' b'

/-- Formula for `ustepState` in terms of `ULayeredVertex.state`. -/
theorem ustepState_eq {n : ℕ} {i : Fin (n + 1)} (hi : i.1 < n)
    (a b : Fin (i.1 + 1)) (tag : UGammaTag)
    (ha' : a.1 + ugammaAInc tag < (i.1 + 1) + 1)
    (hb' : b.1 + ugammaBInc tag < (i.1 + 1) + 1) :
    ustepState hi a b tag =
      ULayeredVertex.state ⟨i.1 + 1, by omega⟩ ⟨a.1 + ugammaAInc tag, ha'⟩
        ⟨b.1 + ugammaBInc tag, hb'⟩ := by
  unfold ustepState; rfl

omit [IsStrictOrderedRing K] in
/-- `ustepState` adds `ugammaVal β tag` to `uvertexLabel`. -/
theorem ustepState_label {n : ℕ} (r : ℕ) (β : K) {i : Fin (n + 1)} (hi : i.1 < n)
    (a b : Fin (i.1 + 1)) (tag : UGammaTag) :
    uvertexLabel r β (ustepState hi a b tag) =
      uvertexLabel r β (ULayeredVertex.state i a b) + ugammaVal β tag := by
  cases tag <;>
    simp [ustepState, uvertexLabel_state, ugammaAInc_zero, ugammaAInc_beta, ugammaAInc_rem,
      ugammaBInc_zero, ugammaBInc_beta, ugammaBInc_rem] <;> ring

/-- Distinct tags produce distinct target states from any fixed `(i, a, b)`. -/
theorem ustepState_injective_tag {n : ℕ} {i : Fin (n + 1)} (hi : i.1 < n)
    (a b : Fin (i.1 + 1)) : Function.Injective (ustepState hi a b) := by
  intro t1 t2 h
  cases t1 <;> cases t2 <;>
    simp only [ustepState, ULayeredVertex.state.injEq, true_and, heq_eq_eq, Fin.ext_iff,
      ugammaAInc_zero, ugammaAInc_beta, ugammaAInc_rem,
      ugammaBInc_zero, ugammaBInc_beta, ugammaBInc_rem] at h <;>
    try rfl
  all_goals omega

/-- Directed adjacency relation of the reduced unbounded layered digraph `G_u^\beta`. -/
def ulayeredAdj (inst : RRRSInstance K) (β : K) :
    ULayeredVertex inst.n → ULayeredVertex inst.n → Prop
  | ULayeredVertex.state i a b, v =>
      if hi : i.1 < inst.n then
        ∃ tag : UGammaTag, IsValidUGamma inst ⟨i.1, hi⟩ β (ugammaVal β tag) ∧
          v = ustepState hi a b tag
      else
        v = ulayeredSink inst.n ∧ (inst.r : K) ≤ uvertexLabel inst.r β (ULayeredVertex.state i a b)
  | ULayeredVertex.sink, _ => False

/-- The reduced unbounded layered digraph `G_u^\beta` (`main.tex:567--568`) as a
`Cslib.LayeredDigraph`. -/
def unboundedLayeredDigraph (inst : RRRSInstance K) (β : K) :
    Cslib.LayeredDigraph (ULayeredVertex inst.n) where
  Adj := ulayeredAdj inst β
  layer := ulayeredLayer
  layer_adj := by
    intro u v hadj
    cases u with
    | sink => exact False.elim hadj
    | state i a b =>
      simp only [ulayeredAdj] at hadj
      split_ifs at hadj with hi
      · obtain ⟨tag, _, rfl⟩ := hadj
        simp [ulayeredLayer, ustepState]
      · obtain ⟨rfl, _⟩ := hadj
        simp only [ulayeredLayer, ulayeredSink]
        omega

/-- Each layer `V_k` (`0 ≤ k ≤ n`) of `G_u^\beta` has at most `(n + 1)^2 = O(n^2)` vertices
(`main.tex:567`). -/
theorem ulayer_card_le (n k : ℕ) :
    (Finset.univ.filter (fun v : ULayeredVertex n ↦ ulayeredLayer v = k)).card ≤ (n + 1) ^ 2 := by
  classical
  by_cases hk : k < n + 1
  · let kFin : Fin (n + 1) := ⟨k, hk⟩
    have hbij : (Finset.univ.filter (fun v : ULayeredVertex n ↦ ulayeredLayer v = k)).card =
        Fintype.card (Fin (k + 1) × Fin (k + 1)) := by
      refine Finset.card_bij (fun v hv ↦
        match v with
        | ULayeredVertex.state i a b =>
          if hi : i.1 = k then (⟨a.1, by omega⟩, ⟨b.1, by omega⟩)
          else (⟨0, Nat.zero_lt_succ k⟩, ⟨0, Nat.zero_lt_succ k⟩)
        | ULayeredVertex.sink => (⟨0, Nat.zero_lt_succ k⟩, ⟨0, Nat.zero_lt_succ k⟩))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro v1 hv1 v2 hv2 heq
        have h1 : ulayeredLayer v1 = k := (Finset.mem_filter.mp hv1).2
        have h2 : ulayeredLayer v2 = k := (Finset.mem_filter.mp hv2).2
        cases v1 with
        | sink => simp [ulayeredLayer] at h1; omega
        | state i1 a1 b1 =>
          cases v2 with
          | sink => simp [ulayeredLayer] at h2; omega
          | state i2 a2 b2 =>
            simp only [ulayeredLayer] at h1 h2
            simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at heq
            have hi : i1 = i2 := Fin.ext (h1.trans h2.symm)
            subst hi
            congr 1 <;> exact Fin.ext (by tauto)
      · intro p _
        refine ⟨ULayeredVertex.state kFin p.1 p.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
        simp [kFin]
    rw [hbij, Fintype.card_prod, Fintype.card_fin]
    have hle : k + 1 ≤ n + 1 := by omega
    nlinarith
  · by_cases hsink : k = n + 1
    · subst hsink
      have hsub : Finset.univ.filter (fun v : ULayeredVertex n ↦ ulayeredLayer v = n + 1) ⊆
          {ULayeredVertex.sink} := by
        intro v hv
        have h := (Finset.mem_filter.mp hv).2
        cases v with
        | sink => simp
        | state i _ _ => simp only [ulayeredLayer] at h; omega
      have hc : (Finset.univ.filter
          (fun v : ULayeredVertex n ↦ ulayeredLayer v = n + 1)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hpos : 1 ≤ (n + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos n)
      omega
    · have hemp : Finset.univ.filter (fun v : ULayeredVertex n ↦ ulayeredLayer v = k) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        cases v with
        | sink => simp only [ulayeredLayer]; omega
        | state i _ _ => simp only [ulayeredLayer]; omega
      rw [hemp]; simp

/-- Total vertex count of `G_u^\beta` is at most `(n + 1)^3 + 1 = O(n^3)` (`main.tex:567`). -/
theorem utotal_vertices_card_le (n : ℕ) :
    Fintype.card (ULayeredVertex n) ≤ (n + 1) ^ 3 + 1 := by
  rw [Fintype.card_congr (ulayeredVertexEquiv n), Fintype.card_sum, Fintype.card_unit,
    Fintype.card_sigma]
  refine Nat.add_le_add_right ?_ 1
  calc ∑ i : Fin (n + 1), Fintype.card (Fin (i.1 + 1) × Fin (i.1 + 1))
      = ∑ i : Fin (n + 1), (i.1 + 1) * (i.1 + 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fintype.card_prod, Fintype.card_fin]
    _ ≤ ∑ _i : Fin (n + 1), (n + 1) * (n + 1) :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul (by omega) (by omega)
    _ = (n + 1) ^ 3 := by simp [pow_succ]; ring

omit [IsStrictOrderedRing K] in
/-- Every vertex in `G_u^\beta` has out-degree at most `3` (`main.tex:568`). -/
theorem uout_degree_le (inst : RRRSInstance K) (β : K) (u : ULayeredVertex inst.n) :
    (by classical exact
      (Finset.univ.filter (fun v ↦ (unboundedLayeredDigraph inst β).Adj u v)).card) ≤ 3 := by
  classical
  cases u with
  | sink =>
    have hemp : Finset.univ.filter (fun v ↦ (unboundedLayeredDigraph inst β).Adj
        ULayeredVertex.sink v) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ (Finset.mem_filter.mp hv).2
    simp [hemp]
  | state i a b =>
    by_cases hi : i.1 < inst.n
    · have hsub : Finset.univ.filter (fun v ↦ (unboundedLayeredDigraph inst β).Adj
          (ULayeredVertex.state i a b) v) ⊆
          (allUGammaTags.map (ustepState hi a b)).toFinset := by
        intro v hv
        have hadj := (Finset.mem_filter.mp hv).2
        simp only [unboundedLayeredDigraph, ulayeredAdj, hi, ↓reduceDIte] at hadj
        obtain ⟨tag, _, rfl⟩ := hadj
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨tag, mem_allUGammaTags tag, rfl⟩)
      exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))
    · have hsub : Finset.univ.filter (fun v ↦ (unboundedLayeredDigraph inst β).Adj
          (ULayeredVertex.state i a b) v) ⊆ {ulayeredSink inst.n} := by
        intro v hv
        have hadj := (Finset.mem_filter.mp hv).2
        simp only [unboundedLayeredDigraph, ulayeredAdj, hi, ↓reduceDIte] at hadj
        simp [hadj.1]
      exact (Finset.card_le_card hsub).trans (by simp)

omit [IsStrictOrderedRing K] in
/-- Total arc count of `G_u^\beta` is at most `3 * ((n + 1)^3 + 1) = O(n^3)` (`main.tex:568`). -/
theorem utotal_arcs_card_le (inst : RRRSInstance K) (β : K) :
    (by classical exact
      (Finset.univ.filter (fun e : ULayeredVertex inst.n × ULayeredVertex inst.n ↦
        (unboundedLayeredDigraph inst β).Adj e.1 e.2)).card) ≤
      3 * ((inst.n + 1) ^ 3 + 1) := by
  classical
  have hsum : (Finset.univ.filter (fun e : ULayeredVertex inst.n × ULayeredVertex inst.n ↦
      (unboundedLayeredDigraph inst β).Adj e.1 e.2)).card =
      ∑ u : ULayeredVertex inst.n,
        (Finset.univ.filter (fun v ↦ (unboundedLayeredDigraph inst β).Adj u v)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_filter]
  rw [hsum]
  calc ∑ u : ULayeredVertex inst.n,
          (Finset.univ.filter (fun v ↦ (unboundedLayeredDigraph inst β).Adj u v)).card
      ≤ ∑ _u : ULayeredVertex inst.n, 3 := Finset.sum_le_sum fun u _ ↦ uout_degree_le inst β u
    _ = Fintype.card (ULayeredVertex inst.n) * 3 := by simp
    _ ≤ ((inst.n + 1) ^ 3 + 1) * 3 := Nat.mul_le_mul_right 3 (utotal_vertices_card_le inst.n)
    _ = 3 * ((inst.n + 1) ^ 3 + 1) := by ring

/-- Recover the unique `UGammaTag` labelling an arc between two state nodes in `G_u^\beta`. -/
def uedgeTag {n : ℕ} : ULayeredVertex n → ULayeredVertex n → UGammaTag
  | ULayeredVertex.state _ a b, ULayeredVertex.state _ a' b' =>
      if a'.1 = a.1 + 1 then UGammaTag.rem
      else if b'.1 = b.1 + 1 then UGammaTag.beta
      else UGammaTag.zero
  | _, _ => UGammaTag.zero

/-- `uedgeTag` recovers `tag` on every `ustepState` arc. -/
theorem uedgeTag_ustepState {n : ℕ} {i : Fin (n + 1)} (hi : i.1 < n)
    (a b : Fin (i.1 + 1)) (tag : UGammaTag) :
    uedgeTag (ULayeredVertex.state i a b) (ustepState hi a b tag) = tag := by
  cases tag <;> simp [uedgeTag, ustepState]

/-- Arc cost of `(u, v)` in `G_u^\beta`. -/
def uedgeCost (inst : RRRSInstance K) (β : K) : ULayeredVertex inst.n → ULayeredVertex inst.n → K
  | ULayeredVertex.state i a b, ULayeredVertex.state i' a' b' =>
      if hi : i.1 < inst.n then
        let tag := uedgeTag (ULayeredVertex.state i a b) (ULayeredVertex.state i' a' b')
        ugroupArcCost inst ⟨i.1, hi⟩ β (ugammaVal β tag)
      else 0
  | _, _ => 0

/-- Total cost of a directed path in `G_u^\beta`. -/
def upathCost (inst : RRRSInstance K) (β : K) {u v : ULayeredVertex inst.n}
    (p : (unboundedLayeredDigraph inst β).Path u v) : K :=
  @Quiver.Path.rec _ (unboundedLayeredDigraph inst β).toQuiver u (fun _ _ ↦ K) 0
    (fun {w v'} _ _ acc ↦ acc + uedgeCost inst β w v') v p

omit [IsStrictOrderedRing K] in
@[simp]
theorem upathCost_nil (inst : RRRSInstance K) (β : K) (u : ULayeredVertex inst.n) :
    upathCost inst β (@Quiver.Path.nil _ (unboundedLayeredDigraph inst β).toQuiver u) = 0 := by
  unfold upathCost; rfl

omit [IsStrictOrderedRing K] in
@[simp]
theorem upathCost_cons (inst : RRRSInstance K) (β : K) {u w v : ULayeredVertex inst.n}
    (p : (unboundedLayeredDigraph inst β).Path u w)
    (e : @Quiver.Hom _ (unboundedLayeredDigraph inst β).toQuiver w v) :
    upathCost inst β (@Quiver.Path.cons _ (unboundedLayeredDigraph inst β).toQuiver u w v p e) =
      upathCost inst β p + uedgeCost inst β w v := by
  unfold upathCost; rfl

omit [IsStrictOrderedRing K] in
private theorem uprefix_path_of_tags (inst : RRRSInstance K) (β : K)
    (tags : Fin inst.n → UGammaTag)
    (hvalid : ∀ i : Fin inst.n, IsValidUGamma inst i β (ugammaVal β (tags i))) :
    ∀ (k : ℕ) (hk : k ≤ inst.n),
      ∃ (a b : Fin (k + 1))
        (p : (unboundedLayeredDigraph inst β).Path (ulayeredSource inst.n)
          (ULayeredVertex.state ⟨k, Nat.lt_succ_of_le hk⟩ a b)),
        uvertexLabel inst.r β (ULayeredVertex.state ⟨k, Nat.lt_succ_of_le hk⟩ a b) =
          ∑ i : Fin k, ugammaVal β (tags ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ∧
        upathCost inst β p =
          ∑ i : Fin k, ugroupArcCost inst ⟨i.1, lt_of_lt_of_le i.2 hk⟩ β
            (ugammaVal β (tags ⟨i.1, lt_of_lt_of_le i.2 hk⟩)) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨⟨0, Nat.zero_lt_succ 0⟩, ⟨0, Nat.zero_lt_succ 0⟩,
      @Quiver.Path.nil _ (unboundedLayeredDigraph inst β).toQuiver _,
      by unfold uvertexLabel; simp, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact upathCost_nil inst β _
  | succ k ih =>
    obtain ⟨a, b, p, hlab, hcost⟩ := ih (Nat.le_of_succ_le hk)
    have hlt : k < inst.n := hk
    let iFin : Fin (inst.n + 1) := ⟨k, by omega⟩
    let tag := tags ⟨k, hlt⟩
    let a' : Fin (k + 2) := ⟨a.1 + ugammaAInc tag, by
      cases tag <;> (simp only [ugammaAInc_zero, ugammaAInc_beta, ugammaAInc_rem]; omega)⟩
    let b' : Fin (k + 2) := ⟨b.1 + ugammaBInc tag, by
      cases tag <;> (simp only [ugammaBInc_zero, ugammaBInc_beta, ugammaBInc_rem]; omega)⟩
    have hv_def : ustepState (i := iFin) hlt a b tag =
        ULayeredVertex.state ⟨k + 1, Nat.lt_succ_of_le hk⟩ a' b' := rfl
    have hadj : (unboundedLayeredDigraph inst β).Adj (ULayeredVertex.state iFin a b)
        (ULayeredVertex.state ⟨k + 1, Nat.lt_succ_of_le hk⟩ a' b') := by
      simp only [unboundedLayeredDigraph, ulayeredAdj, iFin, hlt, ↓reduceDIte]
      exact ⟨tag, hvalid ⟨k, hlt⟩, hv_def.symm⟩
    refine ⟨a', b', @Quiver.Path.cons _ (unboundedLayeredDigraph inst β).toQuiver _ _ _ p
      (PLift.up hadj), ?_, ?_⟩
    · rw [← hv_def, ustepState_label, hlab, Fin.sum_univ_castSucc]; rfl
    · have hec : uedgeCost inst β (ULayeredVertex.state iFin a b)
          (ustepState (i := iFin) hlt a b tag) =
          ugroupArcCost inst ⟨k, hlt⟩ β (ugammaVal β tag) := by
        have htg := uedgeTag_ustepState (i := iFin) hlt a b tag
        simp only [ustepState] at htg ⊢
        simp only [uedgeCost, iFin, hlt, ↓reduceDIte, htg]
      rw [upathCost_cons, hcost, ← hv_def, hec, Fin.sum_univ_castSucc]; rfl

omit [IsStrictOrderedRing K] in
/-- Construct an `s-t` path in `G_u^\beta` from any valid sequence of `n` `UGammaTag`s summing to
at least `r`. -/
theorem uexists_path_of_valid_tags (inst : RRRSInstance K) (β : K)
    (tags : Fin inst.n → UGammaTag)
    (hvalid : ∀ i : Fin inst.n, IsValidUGamma inst i β (ugammaVal β (tags i)))
    (hsum : (inst.r : K) ≤ ∑ i : Fin inst.n, ugammaVal β (tags i)) :
    ∃ p : (unboundedLayeredDigraph inst β).Path (ulayeredSource inst.n) (ulayeredSink inst.n),
      upathCost inst β p = ∑ i : Fin inst.n, ugroupArcCost inst i β (ugammaVal β (tags i)) := by
  obtain ⟨a, b, p, hlab, hcost⟩ := uprefix_path_of_tags inst β tags hvalid inst.n le_rfl
  have hadj : (unboundedLayeredDigraph inst β).Adj
      (ULayeredVertex.state ⟨inst.n, Nat.lt_succ_self inst.n⟩ a b) (ulayeredSink inst.n) := by
    simp only [unboundedLayeredDigraph, ulayeredAdj, lt_irrefl, ↓reduceDIte, ulayeredSink, true_and]
    rw [hlab]; exact hsum
  refine ⟨@Quiver.Path.cons _ (unboundedLayeredDigraph inst β).toQuiver _ _ _ p (PLift.up hadj),
    ?_⟩
  rw [upathCost_cons, hcost]
  simp [uedgeCost, ulayeredSink]

omit [IsStrictOrderedRing K] in
private theorem utags_of_prefix_path (inst : RRRSInstance K) (β : K) :
    ∀ {v : ULayeredVertex inst.n}
      (p : (unboundedLayeredDigraph inst β).Path (ulayeredSource inst.n) v),
      ∀ {k : Fin (inst.n + 1)} {a b : Fin (k.1 + 1)},
        v = ULayeredVertex.state k a b →
        ∃ tags : Fin k.1 → UGammaTag,
          (∀ j : Fin k.1, IsValidUGamma inst ⟨j.1, by omega⟩ β (ugammaVal β (tags j))) ∧
          uvertexLabel inst.r β (ULayeredVertex.state k a b) =
            ∑ j : Fin k.1, ugammaVal β (tags j) ∧
          upathCost inst β p =
            ∑ j : Fin k.1, ugroupArcCost inst ⟨j.1, by omega⟩ β (ugammaVal β (tags j)) := by
  intro v p
  induction p with
  | nil =>
    intro k a b hv
    simp only [ulayeredSource, ULayeredVertex.state.injEq] at hv
    obtain ⟨hk, ha, hb⟩ := hv
    have hk0 : k.1 = 0 := congrArg Fin.val hk.symm
    refine ⟨fun j ↦ absurd (show j.1 < 0 by omega) (Nat.not_lt_zero _), fun j ↦
      absurd (show j.1 < 0 by omega) (Nat.not_lt_zero _), ?_, ?_⟩
    · have hsrc : ULayeredVertex.state k a b = ulayeredSource inst.n :=
        (ULayeredVertex.state.injEq _ _ _ _ _ _).mpr ⟨hk.symm, ha.symm, hb.symm⟩
      rw [hsrc]; simp only [ulayeredSource, uvertexLabel_state, Nat.cast_zero, zero_mul, add_zero]
      exact (Finset.sum_eq_zero fun (j : Fin k.1) _ ↦
        absurd (show j.1 < 0 by omega) (Nat.not_lt_zero _)).symm
    · rw [upathCost_nil]
      exact (Finset.sum_eq_zero fun j _ ↦ absurd (show j.1 < 0 by omega) (Nat.not_lt_zero _)).symm
  | @cons u w p' e ih =>
    intro k a b hw
    have he : (unboundedLayeredDigraph inst β).Adj u w := e.down
    cases u with
    | sink => exact False.elim he
    | state i₀ a₀ b₀ =>
      simp only [unboundedLayeredDigraph, ulayeredAdj] at he
      split_ifs at he with hi₀
      · obtain ⟨tag, hvt, hw_step⟩ := he
        have hk_eq : k.1 = i₀.1 + 1 := by
          have := congrArg ulayeredLayer (hw.symm.trans hw_step)
          simpa [ulayeredLayer, ustepState] using this
        obtain ⟨tags₀, hval₀, hlab₀, hcost₀⟩ := ih rfl
        let tags : Fin k.1 → UGammaTag := fun j ↦
          if hj : j.1 < i₀.1 then tags₀ ⟨j.1, hj⟩ else tag
        refine ⟨tags, ?_, ?_, ?_⟩
        · intro j
          simp only [tags]
          split_ifs with hj
          · exact hval₀ ⟨j.1, hj⟩
          · have hj_lt : j.1 < k.1 := j.2
            have hfin : (⟨j.1, by omega⟩ : Fin inst.n) = ⟨i₀.1, hi₀⟩ :=
              Fin.ext (show j.1 = i₀.1 by omega)
            rw [hfin]; exact hvt
        · rw [← hw, hw_step, ustepState_label, hlab₀]
          let heqv : Fin k.1 ≃ Fin (i₀.1 + 1) := finCongr hk_eq
          symm
          rw [← Equiv.sum_comp heqv.symm, Fin.sum_univ_castSucc]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
          · have hjlt : (heqv.symm j.castSucc).1 < i₀.1 := by simp [heqv]
            simp only [tags, hjlt, ↓reduceDIte]; rfl
          · have hnotlt : ¬ (heqv.symm (Fin.last i₀.1)).1 < i₀.1 := by simp [heqv]
            simp [tags, hnotlt]
        · have hec : uedgeCost inst β (ULayeredVertex.state i₀ a₀ b₀) (ustepState hi₀ a₀ b₀ tag) =
              ugroupArcCost inst ⟨i₀.1, hi₀⟩ β (ugammaVal β tag) := by
            have htg := uedgeTag_ustepState hi₀ a₀ b₀ tag
            simp only [ustepState] at htg ⊢
            simp only [uedgeCost, hi₀, ↓reduceDIte, htg]
          rw [upathCost_cons, hcost₀, hw_step, hec]
          let heqv : Fin k.1 ≃ Fin (i₀.1 + 1) := finCongr hk_eq
          symm
          rw [← Equiv.sum_comp heqv.symm, Fin.sum_univ_castSucc]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
          · have hjlt : (heqv.symm j.castSucc).1 < i₀.1 := by simp [heqv]
            have hve : (heqv.symm j.castSucc).1 = j.1 := by simp [heqv]
            simp only [tags, hjlt, ↓reduceDIte]
            have hfin : (⟨(heqv.symm j.castSucc).1, by omega⟩ : Fin inst.n) = ⟨j.1, by omega⟩ :=
              Fin.ext hve
            have hfin2 : (⟨(heqv.symm j.castSucc).1, hjlt⟩ : Fin i₀.1) = j := Fin.ext hve
            rw [hfin, hfin2]
          · have hnotlt : ¬ (heqv.symm (Fin.last i₀.1)).1 < i₀.1 := by simp [heqv]
            have hve : (heqv.symm (Fin.last i₀.1)).1 = i₀.1 := by simp [heqv]
            simp only [tags, hnotlt, ↓reduceDIte]
            have hfin : (⟨(heqv.symm (Fin.last i₀.1)).1, by omega⟩ : Fin inst.n) = ⟨i₀.1, hi₀⟩ :=
              Fin.ext hve
            rw [hfin]
      · rcases he with ⟨hwsink, _⟩
        rw [hwsink] at hw
        cases hw

omit [IsStrictOrderedRing K] in
/-- Extract the valid `UGammaTag` sequence from any `s-t` path in `G_u^\beta`. -/
theorem uvalid_tags_of_path (inst : RRRSInstance K) (β : K)
    (p : (unboundedLayeredDigraph inst β).Path (ulayeredSource inst.n) (ulayeredSink inst.n)) :
    ∃ tags : Fin inst.n → UGammaTag,
      (∀ i : Fin inst.n, IsValidUGamma inst i β (ugammaVal β (tags i))) ∧
      (inst.r : K) ≤ ∑ i : Fin inst.n, ugammaVal β (tags i) ∧
      upathCost inst β p = ∑ i : Fin inst.n, ugroupArcCost inst i β (ugammaVal β (tags i)) := by
  cases p with
  | @cons u _ p' e =>
    have he : (unboundedLayeredDigraph inst β).Adj u (ulayeredSink inst.n) := e.down
    cases u with
    | sink => exact False.elim he
    | state i a b =>
      simp only [unboundedLayeredDigraph, ulayeredAdj] at he
      split_ifs at he with hi
      · obtain ⟨_, _, hsink⟩ := he; cases hsink
      · rcases he with ⟨_, hge_r⟩
        have hin : i.1 = inst.n := by omega
        obtain ⟨tags₀, hval₀, hlab₀, hcost₀⟩ := utags_of_prefix_path inst β p' rfl
        let tags : Fin inst.n → UGammaTag := fun j ↦ tags₀ ⟨j.1, hin.symm ▸ j.2⟩
        refine ⟨tags, fun j ↦ hval₀ ⟨j.1, hin.symm ▸ j.2⟩, ?_, ?_⟩
        · rw [hlab₀] at hge_r
          let heqv : Fin i.1 ≃ Fin inst.n := finCongr hin
          rw [← Equiv.sum_comp heqv.symm] at hge_r
          exact hge_r.trans_eq (Finset.sum_congr rfl fun j _ ↦ by
            have hfin2 : heqv.symm j = ⟨j.1, hin.symm ▸ j.2⟩ := Fin.ext (by simp [heqv])
            simp only [tags, hfin2])
        · rw [upathCost_cons, hcost₀]
          simp only [uedgeCost, ulayeredSink, add_zero]
          let heqv : Fin i.1 ≃ Fin inst.n := finCongr hin
          rw [← Equiv.sum_comp heqv.symm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hfin2 : heqv.symm j = ⟨j.1, hin.symm ▸ j.2⟩ := Fin.ext (by simp [heqv])
          simp only [tags, hfin2]

/-- **Sharp global equivalence for Section 5**: there exists a feasible unbounded MIP solution
with cost at most `c` iff there exists `β ∈ unboundedBetaCandidates` and an `s-t` path `p` in
`G_u^\beta` with `upathCost inst β p + β * inst.gamma ≤ c`. -/
theorem ulsp_iff_exists_beta (inst : RRRSInstance K) (c : K) :
    (∃ x y β, UnboundedMipFeasible inst x y β ∧ unboundedMipObj inst x y β ≤ c) ↔
      ∃ β ∈ unboundedBetaCandidates inst.n inst.minGroupSize inst.r,
        ∃ p : (unboundedLayeredDigraph inst β).Path (ulayeredSource inst.n) (ulayeredSink inst.n),
          upathCost inst β p + β * inst.gamma ≤ c := by
  constructor
  · rintro ⟨x, y, β, hfeas, hle⟩
    obtain ⟨hx, hz_mem⟩ := unboundedMipFeasible_iff_unboundedAdvPolyhedron.mp hfeas
    obtain ⟨vAdv, _, hLP, ⟨z_ext, hz_ext, hz_val⟩⟩ := unboundedAdversarial_eq_lp hx
    have hopt_le : unboundedAdvObj inst z_ext ≤ unboundedAdvObj inst (uadvPack y β) := by
      rw [hz_val]; exact hLP.2 ⟨uadvPack y β, hz_mem, rfl⟩
    have hβ_mem := unbounded_vertex_beta_mem_candidates hx hz_ext
    have hβ_bds := unbounded_vertex_beta_bounds hz_ext
    have hβ01 : 0 ≤ uadvBeta z_ext ∧ uadvBeta z_ext ≤ 1 :=
      ⟨(unbounded_vertex_beta_pos hz_ext).le, hβ_bds.2⟩
    obtain ⟨σ, hσ, _⟩ := existsUnique_choice_of_mem_firstStageSet hx
    have hlem4 := (lemma_unbounded_vertex_characterization hx hz_ext).1
    have htag_ex : ∀ i : Fin inst.n, ∃ tag : UGammaTag,
        ugammaVal (uadvBeta z_ext) tag = uadvY z_ext ⟨i, σ i⟩ := fun i ↦ by
      rcases isLemma4YVal_iff.mp (hlem4 ⟨i, σ i⟩) with h0 | hB | hR
      · exact ⟨UGammaTag.zero, by simpa using h0.symm⟩
      · exact ⟨UGammaTag.beta, by simpa using hB.symm⟩
      · exact ⟨UGammaTag.rem, by simpa using hR.symm⟩
    choose tags htags using htag_ex
    have hmem_ext := mem_unboundedAdvPolyhedron_iff.mp hz_ext.1
    obtain ⟨heq, hcard, hbd, hy0, _⟩ := hmem_ext
    have hloc_feas : ∀ i : Fin inst.n,
        USubproblemFeasible inst i (uadvBeta z_ext) (σ i) (ugammaVal (uadvBeta z_ext) (tags i))
          (fun j ↦ uadvY z_ext ⟨i, j⟩) := fun i ↦
      usubproblemFeasible_iff.mpr
        ⟨heq i, fun j ↦ ⟨hy0 ⟨i, j⟩, hbd ⟨i, j⟩⟩, (htags i).symm⟩
    have hvalid : ∀ i : Fin inst.n, IsValidUGamma inst i (uadvBeta z_ext)
        (ugammaVal (uadvBeta z_ext) (tags i)) :=
      fun i ↦ isValidUGamma_of_usubproblemFeasible (hloc_feas i)
    have hsum : (inst.r : K) ≤ ∑ i : Fin inst.n, ugammaVal (uadvBeta z_ext) (tags i) := by
      rw [hσ, overlap_choiceToVec] at hcard; simpa [htags] using hcard
    obtain ⟨p, hpcost⟩ := uexists_path_of_valid_tags inst (uadvBeta z_ext) tags hvalid hsum
    refine ⟨uadvBeta z_ext, hβ_mem, p, ?_⟩
    rw [hpcost]
    have h1 : itemDot inst (firstStageCostVec inst) x = ∑ i : Fin inst.n, inst.C i (σ i) := by
      simp only [itemDot_eq_sum, Fintype.sum_sigma, hσ, firstStageCostVec_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (σ i)]
      · simp [choiceToVec_apply]
      · intro j _ hne; simp [choiceToVec_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : itemDot inst (nomCostVec inst) (uadvY z_ext) =
        ∑ i : Fin inst.n, usubproblemObj inst i (fun j ↦ uadvY z_ext ⟨i, j⟩) := by
      simp only [itemDot_eq_sum, Fintype.sum_sigma, nomCostVec_apply, usubproblemObj_eq]
    have h3 : ∑ i : Fin inst.n,
          ugroupArcCost inst i (uadvBeta z_ext) (ugammaVal (uadvBeta z_ext) (tags i)) ≤
        ∑ i : Fin inst.n,
          (inst.C i (σ i) + usubproblemObj inst i (fun j ↦ uadvY z_ext ⟨i, j⟩)) :=
      Finset.sum_le_sum fun i _ ↦ (ugroupArcCost_spec hβ01 (hvalid i)).2 (σ i) _ (hloc_feas i)
    rw [Finset.sum_add_distrib] at h3
    have hm2 := unboundedMipObj_eq_add_unboundedAdvObj inst x y β
    have hm1 := unboundedAdvObj_eq inst z_ext
    linarith
  · rintro ⟨β, hβ_mem, p, hle⟩
    have hβ_bds := mem_unboundedBetaCandidates_bounds hβ_mem
    have hm_pos : (0 : K) < (inst.minGroupSize : K) := by exact_mod_cast inst.minGroupSize_pos
    have hβ01 : 0 ≤ β ∧ β ≤ 1 := ⟨(inv_pos.mpr hm_pos).le.trans hβ_bds.1, hβ_bds.2⟩
    obtain ⟨tags, hvalid, hsum, hpcost⟩ := uvalid_tags_of_path inst β p
    have hlocal : ∀ i : Fin inst.n, ∃ y_i,
        USubproblemFeasible inst i β (ugroupArcItem inst i β (ugammaVal β (tags i)))
          (ugammaVal β (tags i)) y_i ∧
        inst.C i (ugroupArcItem inst i β (ugammaVal β (tags i))) + usubproblemObj inst i y_i =
          ugroupArcCost inst i β (ugammaVal β (tags i)) :=
      fun i ↦ (ugroupArcCost_spec hβ01 (hvalid i)).1
    choose yLoc hfeasLoc hobjLoc using hlocal
    let σ : ∀ i : Fin inst.n, Fin (inst.m i) := fun i ↦
      ugroupArcItem inst i β (ugammaVal β (tags i))
    refine ⟨choiceToVec inst σ, fun q ↦ yLoc q.1 q.2, β, ?_, ?_⟩
    · rw [unboundedMipFeasible_iff]
      refine ⟨choiceToVec_mem_firstStageSet inst σ,
        fun i ↦ (usubproblemFeasible_iff.mp (hfeasLoc i)).1, ?_,
        fun ⟨i, j⟩ ↦ (usubproblemFeasible_iff.mp (hfeasLoc i)).2.1 j, hβ01.1⟩
      rw [overlap_choiceToVec]
      have hy_eq : ∀ i : Fin inst.n, yLoc i (σ i) = ugammaVal β (tags i) := fun i ↦
        (usubproblemFeasible_iff.mp (hfeasLoc i)).2.2
      have hsum_eq : ∑ i : Fin inst.n, yLoc i (σ i) = ∑ i : Fin inst.n, ugammaVal β (tags i) :=
        Finset.sum_congr rfl fun i _ ↦ hy_eq i
      simpa [hsum_eq] using hsum
    · rw [unboundedMipObj_eq]
      have h1 : itemDot inst (firstStageCostVec inst) (choiceToVec inst σ) =
          ∑ i : Fin inst.n, inst.C i (σ i) := by
        simp only [itemDot_eq_sum, Fintype.sum_sigma, firstStageCostVec_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single (σ i)]
        · simp [choiceToVec_apply]
        · intro j _ hne; simp [choiceToVec_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : itemDot inst (nomCostVec inst) (fun q ↦ yLoc q.1 q.2) =
          ∑ i : Fin inst.n, usubproblemObj inst i (yLoc i) := by
        simp only [itemDot_eq_sum, Fintype.sum_sigma, nomCostVec_apply, usubproblemObj_eq]
      have h3 : ∑ i : Fin inst.n, (inst.C i (σ i) + usubproblemObj inst i (yLoc i)) =
          ∑ i : Fin inst.n, ugroupArcCost inst i β (ugammaVal β (tags i)) :=
        Finset.sum_congr rfl fun i _ ↦ hobjLoc i
      rw [Finset.sum_add_distrib] at h3
      linarith

end UnboundedLayeredGraph

end Papers.arxiv_2608_15836

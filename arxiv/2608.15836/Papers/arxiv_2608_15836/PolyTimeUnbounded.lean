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


public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2608_15836.Defs
public import Papers.arxiv_2608_15836.PolyTimeEnc
public import Papers.arxiv_2608_15836.PolyTimeUnboundedBase
public import Papers.arxiv_2608_15836.Unbounded

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_15836.Knapsack
import Papers.arxiv_2608_15836.Reformulation
import Papers.arxiv_2608_15836.UnboundedGraph
import Papers.arxiv_2608_15836.UnboundedLemma

/-!
# Section 5 Binary Turing-Machine Strongly Polynomial-Time Certification (Part 2)

Connects `solveUnboundedRRRSFlat` (`PolyTimeUnboundedBase.lean`) to exact optimality for
`IsOptimalUnboundedRRRS` and `IsOptimalUnboundedRRRSWithNeighborhood` across all three recovery
neighborhoods (`inclusion`, `exclusion`, `symmDiff`) with binary-encoded parameter `k : ℕ`,
completing the Section 5 binary Turing-machine complexity certification.
-/

public section

namespace Papers.arxiv_2608_15836

open Turing.MultiTapeTM

private theorem natFloor_rat_eq_ratFloor {q : ℚ} (hq : 0 ≤ q) :
    ((Nat.floor q : ℕ) : ℤ) = q.floor := by
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hd : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
  have hq_eq : q = ((q.num.toNat : ℕ) : ℚ) / (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    have hc : (q.num : ℚ) = ((q.num.toNat : ℕ) : ℚ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnum).symm
    rw [hc]
  have hdiv_le : ((q.num.toNat / q.den : ℕ) : ℚ) ≤ q := by
    conv_rhs => rw [hq_eq]
    rw [le_div_iff₀ hd]
    have h1 : ((q.num.toNat / q.den * q.den : ℕ) : ℚ) ≤ ((q.num.toNat : ℕ) : ℚ) :=
      Nat.cast_le.mpr (Nat.div_mul_le_self q.num.toNat q.den)
    push_cast at h1
    exact h1
  have hlt_div : q < ((q.num.toNat / q.den : ℕ) : ℚ) + 1 := by
    conv_lhs => rw [hq_eq]
    rw [div_lt_iff₀ hd]
    have hnat : q.num.toNat < (q.num.toNat / q.den + 1) * q.den := by
      have hm := Nat.lt_div_mul_add q.den_pos (a := q.num.toNat)
      linarith
    have hq_nat : ((q.num.toNat : ℕ) : ℚ) <
        (((q.num.toNat / q.den + 1) * q.den : ℕ) : ℚ) := Nat.cast_lt.mpr hnat
    push_cast at hq_nat
    exact hq_nat
  have hnatf : Nat.floor q = q.num.toNat / q.den :=
    (Nat.floor_eq_iff hq).mpr ⟨hdiv_le, hlt_div⟩
  rw [hnatf, Rat.floor_def]
  conv_rhs => rw [← Int.toNat_of_nonneg hnum]
  rw [← Int.ofNat_ediv_ofNat]

private theorem utagCodeVal_two_eq_ugammaVal {β : ℚ} (hβ : 0 < β) :
    utagCodeVal β 2 = ugammaVal β UGammaTag.rem := by
  rw [utagCodeVal_two, ugammaVal_rem]
  have hfl : ((Nat.floor β⁻¹ : ℕ) : ℚ) = ((β⁻¹.floor : ℤ) : ℚ) := by
    exact_mod_cast natFloor_rat_eq_ratFloor (inv_nonneg.mpr hβ.le)
  rw [hfl]


section UnboundedOptimalityBridge

private theorem uperm_exists_equiv {α : Type*} : ∀ {A B : List α}, A.Perm B →
    ∃ e : Fin A.length ≃ Fin B.length, ∀ i : Fin A.length, B[(e i).1] = A[i.1]
  | _, _, .nil => ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | _, _, .cons x h => by
    obtain ⟨e, he⟩ := uperm_exists_equiv h
    let e' : Fin (x :: _).length ≃ Fin (x :: _).length :=
      { toFun := Fin.cases 0 (fun j ↦ (e j).succ)
        invFun := Fin.cases 0 (fun j ↦ (e.symm j).succ)
        left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
        right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i }
    refine ⟨e', fun i ↦ ?_⟩
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      simpa [e'] using he j
  | _, _, .swap x y l => by
    let p0 : Fin (l.length + 2) := ⟨0, by omega⟩
    let p1 : Fin (l.length + 2) := ⟨1, by omega⟩
    refine ⟨Equiv.swap p0 p1, fun i ↦ ?_⟩
    rcases i with ⟨idx, hidx⟩
    match idx with
    | 0 =>
      have h0 : (⟨0, hidx⟩ : Fin (l.length + 2)) = p0 := rfl
      have hsw : Equiv.swap p0 p1 ⟨0, hidx⟩ = p1 := by rw [h0]; exact Equiv.swap_apply_left p0 p1
      simp only [hsw, p1]; rfl
    | 1 =>
      have h1 : (⟨1, hidx⟩ : Fin (l.length + 2)) = p1 := rfl
      have hsw : Equiv.swap p0 p1 ⟨1, hidx⟩ = p0 := by rw [h1]; exact Equiv.swap_apply_right p0 p1
      simp only [hsw, p0]; rfl
    | n + 2 =>
      have hne0 : (⟨n + 2, hidx⟩ : Fin (l.length + 2)) ≠ p0 := by
        intro h; have := congrArg Fin.val h; simp [p0] at this
      have hne1 : (⟨n + 2, hidx⟩ : Fin (l.length + 2)) ≠ p1 := by
        intro h; have := congrArg Fin.val h; simp [p1] at this
      have hsw : Equiv.swap p0 p1 ⟨n + 2, hidx⟩ = ⟨n + 2, hidx⟩ :=
        Equiv.swap_apply_of_ne_of_ne hne0 hne1
      simp only [hsw]; rfl
  | _, _, .trans h₁ h₂ => by
    obtain ⟨e₁, he₁⟩ := uperm_exists_equiv h₁
    obtain ⟨e₂, he₂⟩ := uperm_exists_equiv h₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₂ (e₁ i)).trans (he₁ i)⟩

private theorem ugreedyCost_eq_of_perm_sorted {P₁ P₂ : List (KnapsackPiece ℚ)} {rem : ℚ}
    (hperm : P₁.Perm P₂) (hs₁ : P₁.Pairwise (fun a b ↦ a.cost ≤ b.cost))
    (hs₂ : P₂.Pairwise (fun a b ↦ a.cost ≤ b.cost))
    (hcap₁ : ∀ p ∈ P₁, 0 ≤ p.cap)
    (hrem0 : 0 ≤ rem) (hrem_le : rem ≤ (P₁.map (·.cap)).sum) :
    greedyCost P₁ rem = greedyCost P₂ rem := by
  have hle_dir : ∀ (A B : List (KnapsackPiece ℚ)), A.Perm B →
      B.Pairwise (fun a b ↦ a.cost ≤ b.cost) → (∀ p ∈ A, 0 ≤ p.cap) →
      rem ≤ (A.map (·.cap)).sum → greedyCost B rem ≤ greedyCost A rem := by
    intro A B hAB hsB hcapA hremA
    have hcapB : ∀ p ∈ B, 0 ≤ p.cap := fun p hp ↦ hcapA p (hAB.symm.subset hp)
    obtain ⟨hw_bnd, hw_sum, hw_cost⟩ := greedyAlloc_feasible (rem := rem) hcapA hrem0 hremA
    let wA := greedyAlloc A rem
    have hwA_len : wA.length = A.length := greedyAlloc_length A rem
    obtain ⟨e, he⟩ := uperm_exists_equiv hAB
    let wB : List ℚ := List.ofFn fun j : Fin B.length ↦ wA[(e.symm j).1]'(by omega)
    have hwB_len : wB.length = B.length := by simp [wB]
    have hwB_bnd : ∀ (k : ℕ) (hk : k < B.length),
        0 ≤ wB[k]'(by omega) ∧ wB[k]'(by omega) ≤ B[k].cap := by
      intro k hk
      simp only [wB, List.getElem_ofFn]
      have hBk : B[k] = A[(e.symm ⟨k, hk⟩).1] := by simpa using he (e.symm ⟨k, hk⟩)
      rw [hBk]
      exact hw_bnd (e.symm ⟨k, hk⟩).1 (e.symm ⟨k, hk⟩).2
    have hwB_sum : wB.sum = rem := by
      rw [← hw_sum]
      have h1 : wB.sum = ∑ j : Fin B.length, wA[(e.symm j).1]'(by omega) := by
        simp [wB, List.sum_ofFn]
      have h2 : wA.sum = ∑ i : Fin A.length, wA[i.1]'(by omega) := by
        have hof : List.ofFn (fun i : Fin A.length ↦ wA[i.1]'(by omega)) = wA :=
          List.ext_getElem (by simp [hwA_len]) fun k hk1 hk2 ↦ by simp
        conv_lhs => rw [← hof]
        exact List.sum_ofFn
      rw [h1, h2]
      exact Equiv.sum_comp e.symm (fun i : Fin A.length ↦ wA[i.1]'(by omega))
    have hwB_cost : pieceListCost B wB = pieceListCost A wA := by
      rw [← pieceListCost_eq_zipWith_sum B wB hwB_len, ← pieceListCost_eq_zipWith_sum A wA hwA_len]
      have h1 : (List.zipWith (fun q w ↦ q.cost * w) B wB).sum =
          ∑ j : Fin B.length, B[j.1].cost * wA[(e.symm j).1]'(by omega) := by
        have hof : List.zipWith (fun q w ↦ q.cost * w) B wB =
            List.ofFn fun j : Fin B.length ↦ B[j.1].cost * wA[(e.symm j).1]'(by omega) :=
          List.ext_getElem (by simp [hwB_len]) fun k hk1 hk2 ↦ by simp [wB]
        rw [hof, List.sum_ofFn]
      have h2 : (List.zipWith (fun q w ↦ q.cost * w) A wA).sum =
          ∑ i : Fin A.length, A[i.1].cost * wA[i.1]'(by omega) := by
        have hof : List.zipWith (fun q w ↦ q.cost * w) A wA =
            List.ofFn fun i : Fin A.length ↦ A[i.1].cost * wA[i.1]'(by omega) :=
          List.ext_getElem (by simp [hwA_len]) fun k hk1 hk2 ↦ by simp
        rw [hof, List.sum_ofFn]
      rw [h1, h2]
      have hcongr : ∑ j : Fin B.length, B[j.1].cost * wA[(e.symm j).1]'(by omega) =
          ∑ j : Fin B.length, A[(e.symm j).1].cost * wA[(e.symm j).1]'(by omega) :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hBj : B[j.1] = A[(e.symm j).1] := by simpa using he (e.symm j)
          rw [hBj]
      rw [hcongr]
      exact Equiv.sum_comp e.symm (fun i : Fin A.length ↦ A[i.1].cost * wA[i.1]'(by omega))
    have hgc := greedyCost_le hsB hcapB hwB_len hwB_bnd
    rw [hwB_sum, hwB_cost, hw_cost] at hgc
    exact hgc
  refine le_antisymm ?_ (hle_dir P₁ P₂ hperm hs₂ hcap₁ hrem_le)
  have hcap₂ : ∀ p ∈ P₂, 0 ≤ p.cap := fun p hp ↦ hcap₁ p (hperm.symm.subset hp)
  have hsum_eq : (P₁.map (·.cap)).sum = (P₂.map (·.cap)).sum := (hperm.map _).sum_eq
  exact hle_dir P₂ P₁ hperm.symm hs₁ hcap₂ (hsum_eq ▸ hrem_le)

private theorem minGroupSizeFlat_toFlatUnboundedRRRS (inst : RRRSInstance ℚ) :
    minGroupSizeFlat (toFlatUnboundedRRRS inst).1.1 = inst.minGroupSize := by
  have hmap_len : ((toFlatUnboundedRRRS inst).1.1).map List.length =
      (List.finRange inst.n).map inst.m := by
    refine List.ext_getElem (by simp [toFlatUnboundedRRRS_length]) fun k hk1 hk2 ↦ ?_
    have hk : k < inst.n := by simpa [toFlatUnboundedRRRS_length] using hk1
    have hget := toFlatUnboundedRRRS_getD inst ⟨k, hk⟩
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa [toFlatUnboundedRRRS_length] using hk),
      Option.getD_some] at hget
    simp only [List.getElem_map, hget, List.length_map, List.length_finRange, List.getElem_finRange]
    have hc : Fin.cast (List.length_finRange (n := inst.n)) ⟨k, by simp [hk]⟩ = ⟨k, hk⟩ :=
      Fin.ext rfl
    rw [hc]
  have hfold_eq : ∀ (l : List FlatUnboundedGroup) (acc : Option ℕ),
      l.foldl (fun (a : Option ℕ) g ↦ a.elim (some g.length) fun m ↦ some (min m g.length)) acc =
      (l.map List.length).foldl (fun (a : Option ℕ) len ↦
        a.elim (some len) fun m ↦ some (min m len)) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons g l ih => intro acc; simp [ih]
  rw [minGroupSizeFlat_eq, hfold_eq, hmap_len]
  let step : Option ℕ → ℕ → Option ℕ := fun a len ↦ a.elim (some len) fun m ↦ some (min m len)
  have hspec : ∀ (l : List ℕ) (hl : ∀ a ∈ l, inst.minGroupSize ≤ a) (acc : Option ℕ),
      (∀ m, acc = some m → inst.minGroupSize ≤ m) →
      ((∃ a ∈ l, a = inst.minGroupSize) ∨ (∃ m, acc = some m ∧ m ≤ inst.minGroupSize)) →
      l.foldl step acc = some inst.minGroupSize := by
    intro l
    induction l with
    | nil =>
      intro _ acc hge hor
      rcases hor with ⟨a, ha, _⟩ | ⟨m, hm, hle⟩
      · exact absurd ha List.not_mem_nil
      · rw [hm, le_antisymm hle (hge m hm)]; rfl
    | cons a l ih =>
      intro hl acc hge hor
      have ha_ge := hl a List.mem_cons_self
      have hge' : ∀ m, step acc a = some m → inst.minGroupSize ≤ m := by
        intro m hm
        cases acc with
        | none =>
          simp only [step, Option.elim_none, Option.some.injEq] at hm
          exact hm ▸ ha_ge
        | some m0 =>
          simp only [step, Option.elim_some, Option.some.injEq] at hm
          exact hm ▸ le_min (hge m0 rfl) ha_ge
      have hor' : (∃ b ∈ l, b = inst.minGroupSize) ∨
          (∃ m, step acc a = some m ∧ m ≤ inst.minGroupSize) := by
        rcases hor with ⟨b, hb, rfl⟩ | ⟨m0, hm0, hle⟩
        · rcases List.mem_cons.mp hb with rfl | hb'
          · cases acc with
            | none => exact Or.inr ⟨inst.minGroupSize, rfl, le_rfl⟩
            | some m0 =>
              exact Or.inr ⟨min m0 inst.minGroupSize, rfl, min_le_right m0 inst.minGroupSize⟩
          · exact Or.inl ⟨inst.minGroupSize, hb', rfl⟩
        · rw [hm0]
          exact Or.inr ⟨min m0 a, rfl, (min_le_left m0 a).trans hle⟩
      exact ih (fun b hb ↦ hl b (List.mem_cons_of_mem a hb)) (step acc a) hge' hor'
  obtain ⟨i, hi⟩ := inst.exists_eq_minGroupSize
  have hres := hspec ((List.finRange inst.n).map inst.m)
    (fun a ha ↦ by obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; exact inst.minGroupSize_le j)
    none (fun _ h ↦ by cases h)
    (Or.inl ⟨inst.m i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, hi⟩)
  rw [hres]
  rfl

private theorem unboundedBetaCandidates_subset_uflatBetaCandidates (inst : RRRSInstance ℚ) {β : ℚ}
    (hβ : β ∈ unboundedBetaCandidates inst.n inst.minGroupSize inst.r) :
    β ∈ uflatBetaCandidates (toFlatUnboundedRRRS inst) := by
  rw [mem_unboundedBetaCandidates_iff] at hβ
  have hmem := mem_uflatBetaCandidates_iff (toFlatUnboundedRRRS inst) β
  dsimp only at hmem
  rw [hmem, toFlatUnboundedRRRS_length, minGroupSizeFlat_toFlatUnboundedRRRS,
    toFlatUnboundedRRRS_r]
  rcases hβ with ⟨k, hk, rfl⟩ | ⟨l₂, hl₂, t, ht, hd0, rfl, hlow, h1⟩
  · exact Or.inl ⟨k, hk, rfl⟩
  · refine Or.inr ⟨l₂, hl₂, t, ht, ?_, inst.minGroupSize_pos, hlow, h1⟩
    split_ifs with h0
    · exact False.elim (hd0 h0)
    · rfl

private theorem uflatItemCost_eq_subproblem (inst : RRRSInstance ℚ) (i : Fin inst.n) {β γ : ℚ}
    (hβ : 0 < β ∧ β ≤ 1) (hγ : IsValidUGamma inst i β γ) (p : Fin (inst.m i)) :
    let g := (toFlatUnboundedRRRS inst).1.1.getD i.1 []
    uflatItemCost g β γ (inst.C i p, inst.cNom i p) p.1 =
      inst.C i p + ugroupSubproblemCost inst i β p γ := by
  intro g
  have hγ' := isValidUGamma_iff.mp hγ
  have hg_eq : g = (List.finRange (inst.m i)).map fun j ↦ (inst.C i j, inst.cNom i j) :=
    toFlatUnboundedRRRS_getD inst i
  let other : List (ℚ × ℚ) :=
    (g.zipIdx.filter fun q ↦ q.2 != p.1).map fun q ↦ (q.1.2, β)
  have hzip_eq : g.zipIdx = (List.finRange (inst.m i)).map
      fun j ↦ ((inst.C i j, inst.cNom i j), j.1) := by
    rw [hg_eq]
    refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
    have hk : k < inst.m i := by simpa using hk1
    simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_finRange, Nat.zero_add]
    have hc : Fin.cast (List.length_finRange (n := inst.m i)) ⟨k, by simp [hk]⟩ = ⟨k, hk⟩ :=
      Fin.ext rfl
    simp [hc]
  have hother_eq : other.map (fun q ↦ (⟨q.1, q.2⟩ : KnapsackPiece ℚ)) =
      ((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).map fun j ↦
        ⟨inst.cNom i j, β⟩ := by
    dsimp only [other]
    rw [hzip_eq, List.filter_map, List.map_map, List.map_map]
    have hfilt : (List.finRange (inst.m i)).filter
        ((fun q : FlatUnboundedItem × ℕ ↦ q.2 != p.1) ∘
          fun j ↦ ((inst.C i j, inst.cNom i j), j.1)) =
        (List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p)) := by
      refine congrArg (fun fn ↦ (List.finRange (inst.m i)).filter fn) ?_
      funext j
      by_cases hj : j.1 = p.1
      · simp [hj, Fin.ext_iff]
      · simp [hj, Fin.ext_iff]
    rw [hfilt]
    rfl
  let Pflat : List (KnapsackPiece ℚ) :=
    (sortFlatPieces other).map (fun q ↦ (⟨q.1, q.2⟩ : KnapsackPiece ℚ))
  let Psub : List (KnapsackPiece ℚ) := (ugroupOtherPieces inst i β p).map (·.piece)
  have hperm_raw : Psub.Perm (other.map fun q ↦ (⟨q.1, q.2⟩ : KnapsackPiece ℚ)) := by
    rw [hother_eq]
    have hp := (ugroupOtherPieces_perm inst i β p).map (·.piece)
    simpa [Psub, List.map_map, Function.comp_def] using hp
  have hperm : Pflat.Perm Psub := ((sortFlatPieces_perm other).map _).trans hperm_raw.symm
  have hs_flat : Pflat.Pairwise (fun a b ↦ a.cost ≤ b.cost) :=
    List.pairwise_map.mpr (sortFlatPieces_sorted other)
  have hs_sub : Psub.Pairwise (fun a b ↦ a.cost ≤ b.cost) :=
    ugroupOtherPieces_sorted inst i β p
  have hcap_flat : ∀ q ∈ Pflat, 0 ≤ q.cap := by
    intro q hq
    have hq' := ((sortFlatPieces_perm other).map _).subset hq
    rw [hother_eq] at hq'
    simp only [List.mem_map] at hq'
    obtain ⟨_, _, rfl⟩ := hq'
    exact hβ.1.le
  have hcap_sum : (Pflat.map (·.cap)).sum = ((inst.m i - 1 : ℕ) : ℚ) * β := by
    have hpm : (Pflat.map (·.cap)).Perm
        ((other.map fun q ↦ (⟨q.1, q.2⟩ : KnapsackPiece ℚ)).map (·.cap)) :=
      ((sortFlatPieces_perm other).map (fun q ↦ (⟨q.1, q.2⟩ : KnapsackPiece ℚ))).map (·.cap)
    rw [hpm.sum_eq, hother_eq, List.map_map]
    have hmap : (((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).map
        ((fun q : KnapsackPiece ℚ ↦ q.cap) ∘ fun j ↦ ⟨inst.cNom i j, β⟩)).sum =
        (((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).length : ℚ) * β := by
      have hgen : ∀ l : List (Fin (inst.m i)),
          (l.map ((fun q : KnapsackPiece ℚ ↦ q.cap) ∘ fun j ↦ ⟨inst.cNom i j, β⟩)).sum =
            (l.length : ℚ) * β := by
        intro l; induction l with
        | nil => simp
        | cons _ l ih => simp [ih]; ring
      exact hgen _
    have hlen : ((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).length =
        inst.m i - 1 := by
      have hnd := (List.nodup_finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))
      have hto : ((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).toFinset =
          Finset.univ.erase p := by ext j; simp
      rw [← List.toFinset_card_of_nodup hnd, hto, Finset.card_erase_of_mem (Finset.mem_univ p),
        Finset.card_fin]
    rw [hmap, hlen]
  have hrem_le : 1 - γ ≤ (Pflat.map (·.cap)).sum := by
    rw [hcap_sum]; exact hγ'.2.2
  have hgc := ugreedyCost_eq_of_perm_sorted hperm hs_flat hs_sub hcap_flat
    (sub_nonneg.mpr (hγ'.2.1.trans hβ.2)) hrem_le
  rw [uflatItemCost_eq]
  dsimp only
  rw [flatGreedyCost_eq_greedyCost, ugroupSubproblemCost_eq]
  change inst.C i p + inst.cNom i p * γ + greedyCost Pflat (1 - γ) =
    inst.C i p + (inst.cNom i p * γ + greedyCost Psub (1 - γ))
  rw [hgc]; ring

private theorem uflatGroupTable_spec (inst : RRRSInstance ℚ) (i : Fin inst.n) {β : ℚ}
    (hβ : 0 < β ∧ β ≤ 1) (tag : UGammaTag) :
    let t : ℕ := match tag with | .zero => 0 | .beta => 1 | .rem => 2
    let entry := ((uflatAllTables (toFlatUnboundedRRRS inst) β).getD i.1 []).getD t none
    (IsValidUGamma inst i β (ugammaVal β tag) →
      ∃ p : Fin (inst.m i), entry = some (ugroupArcCost inst i β (ugammaVal β tag), p.1) ∧
        inst.C i p + ugroupSubproblemCost inst i β p (ugammaVal β tag) =
          ugroupArcCost inst i β (ugammaVal β tag)) ∧
    (¬ IsValidUGamma inst i β (ugammaVal β tag) → entry = none) := by
  intro t entry
  have hn : (toFlatUnboundedRRRS inst).1.1.length = inst.n := toFlatUnboundedRRRS_length inst
  have ht_lt : t < 3 := by cases tag <;> decide
  have ht_val : utagCodeVal β t = ugammaVal β tag := by
    cases tag with
    | zero => simp [t]
    | beta => simp [t]
    | rem => simpa [t] using utagCodeVal_two_eq_ugammaVal hβ.1
  let g := (toFlatUnboundedRRRS inst).1.1.getD i.1 []
  have hentry_eq : entry = uflatGroupArcEntry g β (ugammaVal β tag) := by
    dsimp only [entry]
    rw [uflatAllTables_getD (toFlatUnboundedRRRS inst) β (by rw [hn]; exact i.2) ht_lt, ht_val]
  have hg_eq : g = (List.finRange (inst.m i)).map fun j ↦ (inst.C i j, inst.cNom i j) :=
    toFlatUnboundedRRRS_getD inst i
  have hg_len : g.length = inst.m i := by rw [hg_eq]; simp
  have hcond_iff : (decide (0 ≤ ugammaVal β tag) && decide (ugammaVal β tag ≤ β) &&
      decide (1 - ugammaVal β tag ≤ (((g.length - 1 : ℕ) : ℤ) : ℚ) * β)) = true ↔
      IsValidUGamma inst i β (ugammaVal β tag) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, hg_len, Int.cast_natCast, isValidUGamma_iff,
      and_assoc]
  rw [hentry_eq, uflatGroupArcEntry_eq]
  constructor
  · intro hvalid
    have hct := hcond_iff.mpr hvalid
    simp only [hct, ↓reduceIte]
    have hg_zip : g.zipIdx = (List.finRange (inst.m i)).map
        fun j ↦ ((inst.C i j, inst.cNom i j), j.1) := by
      rw [hg_eq]
      refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
      have hk : k < inst.m i := by simpa using hk1
      simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_finRange, Nat.zero_add]
      have hc : Fin.cast (List.length_finRange (n := inst.m i)) ⟨k, by simp [hk]⟩ = ⟨k, hk⟩ :=
        Fin.ext rfl
      simp [hc]
    let f : Fin (inst.m i) → ℚ :=
      fun p ↦ inst.C i p + ugroupSubproblemCost inst i β p (ugammaVal β tag)
    have hlist_eq : (g.zipIdx.map fun q ↦ some (uflatItemCost g β (ugammaVal β tag) q.1 q.2, q.2)) =
        (List.finRange (inst.m i)).map fun p ↦ some (f p, p.1) := by
      rw [hg_zip, List.map_map]
      refine List.map_congr_left fun p _ ↦ ?_
      have hfi := uflatItemCost_eq_subproblem inst i hβ hvalid p
      dsimp only at hfi
      simp only [Function.comp_apply, f, g, hfi]
    rw [hlist_eq]
    have hfold_spec : ∀ (l : List (Fin (inst.m i))) (acc : Option (ℚ × ℕ)),
        (∀ c idx, acc = some (c, idx) → ∃ p : Fin (inst.m i), idx = p.1 ∧ c = f p) →
        (∀ c0 idx0, acc = some (c0, idx0) →
          ∃ q, (l.map fun p ↦ some (f p, p.1)).foldl flatOptMin acc = some q ∧ q.1 ≤ c0) ∧
        (∀ p ∈ l, ∃ q, (l.map fun p ↦ some (f p, p.1)).foldl flatOptMin acc = some q ∧
          q.1 ≤ f p) ∧
        (∀ c idx, (l.map fun p ↦ some (f p, p.1)).foldl flatOptMin acc = some (c, idx) →
          ∃ p : Fin (inst.m i), idx = p.1 ∧ c = f p) := by
      intro l
      induction l with
      | nil =>
        intro acc hacc
        exact ⟨fun c0 idx0 h ↦ ⟨(c0, idx0), h, le_rfl⟩, fun _ h ↦ absurd h List.not_mem_nil, hacc⟩
      | cons p0 l ih =>
        intro acc hacc
        simp only [List.map_cons, List.foldl_cons]
        have hacc' : ∀ c idx, flatOptMin acc (some (f p0, p0.1)) = some (c, idx) →
            ∃ p : Fin (inst.m i), idx = p.1 ∧ c = f p := by
          intro c idx h
          rcases flatOptMin_eq_some_or h with h1 | h2
          · exact hacc c idx h1
          · simp only [Option.some.injEq, Prod.mk.injEq] at h2
            exact ⟨p0, h2.2.symm, h2.1.symm⟩
        have hih := ih _ hacc'
        refine ⟨fun c0 idx0 h0 ↦ ?_, fun p hp ↦ ?_, hih.2.2⟩
        · obtain ⟨q1, hq1, hq1le⟩ := flatOptMin_le_left (y := some (f p0, p0.1)) h0
          obtain ⟨q, hq, hqle⟩ := hih.1 q1.1 q1.2 hq1
          exact ⟨q, hq, hqle.trans hq1le⟩
        · rcases List.mem_cons.mp hp with rfl | hpl
          · obtain ⟨q1, hq1, hq1le⟩ := flatOptMin_le_right (x := acc) (rfl : some (f p, p.1) = _)
            obtain ⟨q, hq, hqle⟩ := hih.1 q1.1 q1.2 hq1
            exact ⟨q, hq, hqle.trans hq1le⟩
          · exact hih.2.1 p hpl
    have hfs := hfold_spec (List.finRange (inst.m i)) none (fun _ _ h ↦ by cases h)
    obtain ⟨q, hq_eq, hq_le⟩ :=
      hfs.2.1 (ugroupArcItem inst i β (ugammaVal β tag)) (List.mem_finRange _)
    obtain ⟨p, hp_idx, hp_val⟩ := hfs.2.2 q.1 q.2 hq_eq
    have hopt_spec := ugroupArcCost_spec ⟨hβ.1.le, hβ.2⟩ hvalid
    have hle_arc : ugroupArcCost inst i β (ugammaVal β tag) ≤ f p := by
      obtain ⟨⟨y, hfeas, hobj⟩, _⟩ := ugroupSubproblemCost_isLeast ⟨hβ.1.le, hβ.2⟩ p hvalid
      simpa [f, ← hobj] using hopt_spec.2 p y hfeas
    have hge_arc : f (ugroupArcItem inst i β (ugammaVal β tag)) =
        ugroupArcCost inst i β (ugammaVal β tag) := by
      obtain ⟨y, hfeas, hobj⟩ := hopt_spec.1
      have hmin := (ugroupSubproblemCost_isLeast ⟨hβ.1.le, hβ.2⟩
        (ugroupArcItem inst i β (ugammaVal β tag)) hvalid).2 ⟨y, hfeas, rfl⟩
      have hmax : ugroupArcCost inst i β (ugammaVal β tag) ≤
          f (ugroupArcItem inst i β (ugammaVal β tag)) := by
        obtain ⟨⟨y', hf', ho'⟩, _⟩ := ugroupSubproblemCost_isLeast ⟨hβ.1.le, hβ.2⟩
          (ugroupArcItem inst i β (ugammaVal β tag)) hvalid
        simpa [f, ← ho'] using hopt_spec.2 _ y' hf'
      dsimp only [f] at hmax ⊢
      linarith
    have hq_val : q.1 = ugroupArcCost inst i β (ugammaVal β tag) :=
      le_antisymm (hq_le.trans (le_of_eq hge_arc)) (hp_val ▸ hle_arc)
    refine ⟨p, ?_, hp_val.symm.trans hq_val⟩
    rw [hq_eq, show q = (ugroupArcCost inst i β (ugammaVal β tag), p.1) from
      Prod.ext hq_val hp_idx]
  · intro hnot
    have hcf : (decide (0 ≤ ugammaVal β tag) && decide (ugammaVal β tag ≤ β) &&
        decide (1 - ugammaVal β tag ≤ (((g.length - 1 : ℕ) : ℤ) : ℚ) * β)) = false := by
      cases hb : (decide (0 ≤ ugammaVal β tag) && decide (ugammaVal β tag ≤ β) &&
        decide (1 - ugammaVal β tag ≤ (((g.length - 1 : ℕ) : ℤ) : ℚ) * β))
      · rfl
      · exact absurd (hcond_iff.mp hb) hnot
    rw [hcf]
    rfl

private def IsOptimalUFlatDPLayer (inst : RRRSInstance ℚ) (β : ℚ) (k : ℕ) (hk : k ≤ inst.n)
    (layer : UFlatDPLayer) : Prop :=
  layer.length = (k + 1) * (k + 1) ∧
  ∀ (a : ℕ) (ha : a < k + 1) (b : ℕ) (hb : b < k + 1),
    let entry := layer.getD (a * (k + 1) + b) none
    (∀ c ch, entry = some (c, ch) →
      ∃ hch : ch.length = inst.n - k,
      ∃ tags : List UGammaTag,
        ∃ htags : tags.length = inst.n - k,
        (∀ t : Fin (inst.n - k), IsValidUGamma inst ⟨k + t.1, by omega⟩ β
          (ugammaVal β (tags[t.1]'(by omega)))) ∧
        (inst.r : ℚ) ≤ uvertexLabel inst.r β
            (ULayeredVertex.state ⟨k, Nat.lt_succ_of_le hk⟩ ⟨a, ha⟩ ⟨b, hb⟩) +
            ∑ t : Fin (inst.n - k), ugammaVal β (tags[t.1]'(by omega)) ∧
        (∀ t : Fin (inst.n - k),
          ∃ p : Fin (inst.m ⟨k + t.1, by omega⟩),
            ch[t.1]'(by omega) = p.1 ∧
            inst.C ⟨k + t.1, by omega⟩ p +
              ugroupSubproblemCost inst ⟨k + t.1, by omega⟩ β p
                (ugammaVal β (tags[t.1]'(by omega))) =
              ugroupArcCost inst ⟨k + t.1, by omega⟩ β (ugammaVal β (tags[t.1]'(by omega)))) ∧
        c = ∑ t : Fin (inst.n - k),
          ugroupArcCost inst ⟨k + t.1, by omega⟩ β (ugammaVal β (tags[t.1]'(by omega)))) ∧
    (∀ (tags : List UGammaTag) (htags : tags.length = inst.n - k),
      (∀ t : Fin (inst.n - k), IsValidUGamma inst ⟨k + t.1, by omega⟩ β
        (ugammaVal β (tags[t.1]'(by omega)))) →
      (inst.r : ℚ) ≤ uvertexLabel inst.r β
          (ULayeredVertex.state ⟨k, Nat.lt_succ_of_le hk⟩ ⟨a, ha⟩ ⟨b, hb⟩) +
          ∑ t : Fin (inst.n - k), ugammaVal β (tags[t.1]'(by omega)) →
      ∃ q, entry = some q ∧
        q.1 ≤ ∑ t : Fin (inst.n - k),
          ugroupArcCost inst ⟨k + t.1, by omega⟩ β (ugammaVal β (tags[t.1]'(by omega))))

private theorem uflatSolveForBeta_spec (inst : RRRSInstance ℚ) {β : ℚ} (hβ : 0 < β ∧ β ≤ 1) :
    let res := uflatSolveForBeta (toFlatUnboundedRRRS inst) β
    (∀ val ch, res = some (val, ch) →
      ∃ σ : ∀ i : Fin inst.n, Fin (inst.m i),
        ch = (List.finRange inst.n).map (fun i ↦ (σ i).1) ∧
        ∃ y, UnboundedMipFeasible inst (choiceToVec inst σ) y β ∧
          unboundedMipObj inst (choiceToVec inst σ) y β = val) ∧
    (∀ p : (unboundedLayeredDigraph inst β).Path (ulayeredSource inst.n) (ulayeredSink inst.n),
      ∃ q, res = some q ∧ q.1 ≤ upathCost inst β p + β * inst.gamma) := by
  have hn : (toFlatUnboundedRRRS inst).1.1.length = inst.n := toFlatUnboundedRRRS_length inst
  let par := (inst.n, uflatAllTables (toFlatUnboundedRRRS inst) β)
  have hdp : ∀ (d : ℕ) (hd : d ≤ inst.n),
      ((uflatDPStep par)^[d] (0, uflatDPBaseLayer (toFlatUnboundedRRRS inst) β)).1 = d ∧
      IsOptimalUFlatDPLayer inst β (inst.n - d) (Nat.sub_le inst.n d)
        ((uflatDPStep par)^[d] (0, uflatDPBaseLayer (toFlatUnboundedRRRS inst) β)).2 := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨rfl, ?_, fun a ha b hb ↦ ?_⟩
      · simp [uflatDPBaseLayer_length, hn]
      · have hget : (uflatDPBaseLayer (toFlatUnboundedRRRS inst) β).getD
            (a * ((inst.n - 0) + 1) + b) none =
            if decide ((inst.r : ℚ) ≤ uvertexLabel inst.r β
              (ULayeredVertex.state (n := inst.n) ⟨inst.n - 0, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
                ⟨a, ha⟩ ⟨b, hb⟩))
            then some (0, []) else none := by
          have hg := uflatDPBaseLayer_getD (toFlatUnboundedRRRS inst) β
            (by rw [hn]; simpa using ha) (by rw [hn]; simpa using hb)
          rw [hn, toFlatUnboundedRRRS_r, utagCodeVal_two_eq_ugammaVal hβ.1, ugammaVal_rem] at hg
          simpa [uvertexLabel_state] using hg
        dsimp only [Function.iterate_zero_apply]
        rw [hget]
        constructor
        · intro c ch hEq
          split_ifs at hEq with hle
          simp only [Option.some.injEq, Prod.mk.injEq] at hEq
          obtain ⟨rfl, rfl⟩ := hEq
          refine ⟨by simp, [], by simp, fun t ↦ Fin.elim0 (by simpa using t), ?_,
            fun t ↦ Fin.elim0 (by simpa using t), by simp⟩
          simpa using of_decide_eq_true hle
        · intro tags _ _ hsum
          have h0_sum : ∑ t : Fin (inst.n - (inst.n - 0)),
              ugammaVal β (tags[t.1]'(by omega)) = 0 :=
            Finset.sum_eq_zero fun t _ ↦ absurd t.2 (by omega)
          have h0_cost : ∑ t : Fin (inst.n - (inst.n - 0)),
              ugroupArcCost inst ⟨inst.n - 0 + t.1, by omega⟩ β
                (ugammaVal β (tags[t.1]'(by omega))) = 0 :=
            Finset.sum_eq_zero fun t _ ↦ absurd t.2 (by omega)
          rw [h0_sum, add_zero] at hsum
          rw [h0_cost]
          have hdec : decide ((inst.r : ℚ) ≤ uvertexLabel inst.r β
              (ULayeredVertex.state (n := inst.n) ⟨inst.n - 0, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
                ⟨a, ha⟩ ⟨b, hb⟩)) = true := decide_eq_true hsum
          simp only [hdec, ↓reduceIte]
          exact ⟨(0, []), rfl, le_rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨hd_eq, hprev⟩ := ih (Nat.le_of_succ_le hd)
      rw [Function.iterate_succ_apply']
      set st := (uflatDPStep par)^[d] (0, uflatDPBaseLayer (toFlatUnboundedRRRS inst) β)
      have hk : inst.n - (d + 1) < inst.n := by omega
      have hsucc : inst.n - (d + 1) + 1 = inst.n - d := by omega
      set k := inst.n - (d + 1)
      have hprev' : IsOptimalUFlatDPLayer inst β (k + 1) hk st.2 := by
        simpa [k, hsucc] using hprev
      refine ⟨by rw [uflatDPStep_fst, hd_eq], ?_, fun a ha b hb ↦ ?_⟩
      · simpa [par, hd_eq] using uflatDPStep_snd_length par st
      · have ha_k : a < k + 1 := ha
        have hb_k : b < k + 1 := hb
        have hget : (uflatDPStep par st).2.getD (a * (k + 1) + b) none =
            uflatRelaxTags k a b
              ((uflatAllTables (toFlatUnboundedRRRS inst) β).getD k []) st.2 := by
          simpa [par, hd_eq, k] using uflatDPStep_snd_getD par st
            (by simpa [par, hd_eq] using ha) (by simpa [par, hd_eq] using hb)
        change (∀ c ch, (uflatDPStep par st).2.getD (a * (k + 1) + b) none =
            some (c, ch) → _) ∧ _
        rw [hget, uflatRelaxTags_eq]
        let tagOfCode : ℕ → UGammaTag
          | 0 => .zero
          | 1 => .beta
          | _ => .rem
        have hcode_step : ∀ t < 3,
            utagCodeAInc t = ugammaAInc (tagOfCode t) ∧
            utagCodeBInc t = ugammaBInc (tagOfCode t) := by
          intro t ht
          match t with
          | 0 => simp [tagOfCode]
          | 1 => simp [tagOfCode]
          | 2 => simp [tagOfCode]
          | n + 3 => omega
        have hone_spec : ∀ (t : ℕ) (ht : t < 3) (c : ℚ) (ch : List ℕ),
            uflatRelaxOneTag k a b
              ((uflatAllTables (toFlatUnboundedRRRS inst) β).getD k []) st.2 t = some (c, ch) →
            ∃ hch : ch.length = inst.n - k,
            ∃ tags : List UGammaTag,
              ∃ htags : tags.length = inst.n - k,
              (∀ s : Fin (inst.n - k), IsValidUGamma inst ⟨k + s.1, by omega⟩ β
                (ugammaVal β (tags[s.1]'(by omega)))) ∧
              (inst.r : ℚ) ≤ uvertexLabel inst.r β
                  (ULayeredVertex.state (n := inst.n) ⟨k, Nat.lt_succ_of_le hk.le⟩ ⟨a, ha_k⟩
                    ⟨b, hb_k⟩) +
                  ∑ s : Fin (inst.n - k), ugammaVal β (tags[s.1]'(by omega)) ∧
              (∀ s : Fin (inst.n - k),
                ∃ p : Fin (inst.m ⟨k + s.1, by omega⟩),
                  ch[s.1]'(by omega) = p.1 ∧
                  inst.C ⟨k + s.1, by omega⟩ p +
                    ugroupSubproblemCost inst ⟨k + s.1, by omega⟩ β p
                      (ugammaVal β (tags[s.1]'(by omega))) =
                    ugroupArcCost inst ⟨k + s.1, by omega⟩ β
                      (ugammaVal β (tags[s.1]'(by omega)))) ∧
              c = ∑ s : Fin (inst.n - k),
                ugroupArcCost inst ⟨k + s.1, by omega⟩ β (ugammaVal β (tags[s.1]'(by omega))) := by
          intro t ht c ch hEq
          rw [uflatRelaxOneTag_eq] at hEq
          set tag := tagOfCode t
          have ht_match : (match tag with | .zero => 0 | .beta => 1 | .rem => 2) = t := by
            dsimp only [tag, tagOfCode]
            match t with
            | 0 => rfl
            | 1 => rfl
            | 2 => rfl
            | n + 3 => omega
          have htspec := uflatGroupTable_spec inst ⟨k, hk⟩ hβ tag
          dsimp only at htspec
          rw [ht_match] at htspec
          cases hfp : ((uflatAllTables (toFlatUnboundedRRRS inst) β).getD k []).getD t none with
          | none => rw [hfp] at hEq; cases hEq
          | some fp =>
            rw [hfp] at hEq; simp only [Option.elim_some] at hEq
            have hvalid_k : IsValidUGamma inst ⟨k, hk⟩ β (ugammaVal β tag) := by
              by_contra hnot
              rw [htspec.2 hnot] at hfp; cases hfp
            obtain ⟨pk, hpk_eq, hpk_cost⟩ := htspec.1 hvalid_k
            rw [hfp] at hpk_eq
            simp only [Option.some.injEq] at hpk_eq
            obtain ⟨ha_inc, hb_inc⟩ := hcode_step t ht
            have ha' : a + utagCodeAInc t < (k + 1) + 1 := by
              match t with
              | 0 => simp only [utagCodeAInc_zero]; omega
              | 1 => simp only [utagCodeAInc_one]; omega
              | 2 => simp only [utagCodeAInc_two]; omega
              | n + 3 => omega
            have hb' : b + utagCodeBInc t < (k + 1) + 1 := by
              match t with
              | 0 => simp only [utagCodeBInc_zero]; omega
              | 1 => simp only [utagCodeBInc_one]; omega
              | 2 => simp only [utagCodeBInc_two]; omega
              | n + 3 => omega
            cases hnp : st.2.getD ((a + utagCodeAInc t) * (k + 2) + (b + utagCodeBInc t)) none with
            | none => rw [hnp] at hEq; cases hEq
            | some np =>
              rw [hnp] at hEq
              simp only [Option.elim_some, Option.some.injEq, Prod.mk.injEq] at hEq
              obtain ⟨rfl, rfl⟩ := hEq
              obtain ⟨hch_len, rest, hrest_len, hrest_val, hrest_sum, hrest_ch, hrest_cost⟩ :=
                (hprev'.2 (a + utagCodeAInc t) ha' (b + utagCodeBInc t) hb').1
                  np.1 np.2 (by simpa [Nat.add_assoc] using hnp)
              refine ⟨by simp [hch_len]; omega, tag :: rest, by simp [hrest_len]; omega,
                ?_, ?_, ?_, ?_⟩
              · intro s
                rcases s with ⟨s, hs⟩
                cases s with
                | zero => simpa using hvalid_k
                | succ s' =>
                  have hfin : (⟨k + (s' + 1), by omega⟩ : Fin inst.n) = ⟨k + 1 + s', by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  simpa [hfin] using hrest_val ⟨s', by omega⟩
              · have hstep_lab := ustepState_label (K := ℚ) inst.r β
                  (i := ⟨k, Nat.lt_succ_of_le hk.le⟩) hk ⟨a, ha_k⟩ ⟨b, hb_k⟩ tag
                have hst_eq := ustepState_eq (i := ⟨k, Nat.lt_succ_of_le hk.le⟩) hk
                  ⟨a, ha_k⟩ ⟨b, hb_k⟩ tag (by simpa [ha_inc] using ha')
                  (by simpa [hb_inc] using hb')
                rw [hst_eq] at hstep_lab
                have hlab_cast : uvertexLabel inst.r β (ULayeredVertex.state (n := inst.n)
                    ⟨k + 1, Nat.lt_succ_of_le hk⟩ ⟨a + utagCodeAInc t, ha'⟩
                    ⟨b + utagCodeBInc t, hb'⟩) =
                    uvertexLabel inst.r β (ULayeredVertex.state (n := inst.n)
                      ⟨k, Nat.lt_succ_of_le hk.le⟩ ⟨a, ha_k⟩ ⟨b, hb_k⟩) +
                      ugammaVal β tag := by
                  simpa [ha_inc, hb_inc] using hstep_lab
                rw [hlab_cast] at hrest_sum
                have hsum_split : ∑ s : Fin (inst.n - k),
                    ugammaVal β ((tag :: rest)[s.1]'(by simp [hrest_len]; omega)) =
                    ugammaVal β tag + ∑ s : Fin (inst.n - (k + 1)),
                      ugammaVal β (rest[s.1]'(by omega)) := by
                  have hnk : inst.n - k = (inst.n - (k + 1)) + 1 := by omega
                  let e : Fin (inst.n - k) ≃ Fin ((inst.n - (k + 1)) + 1) := finCongr hnk
                  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
                  refine congrArg₂ (· + ·) (by simp [e]) (Finset.sum_congr rfl fun s _ ↦ ?_)
                  simp [e]
                linarith
              · intro s
                rcases s with ⟨s, hs⟩
                cases s with
                | zero =>
                  exact ⟨pk, by rw [List.getElem_cons_zero, hpk_eq], by simpa using hpk_cost⟩
                | succ s' =>
                  have hfin : (⟨k + (s' + 1), by omega⟩ : Fin inst.n) = ⟨k + 1 + s', by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  obtain ⟨ps, hps_idx, hps_cost⟩ := hrest_ch ⟨s', by omega⟩
                  refine ⟨hfin ▸ ps, ?_, ?_⟩
                  · simp only [List.getElem_cons_succ, hps_idx]
                    have hgen : ∀ (q : Fin inst.n) (hq : ⟨k + 1 + s', by omega⟩ = q)
                        (x : Fin (inst.m ⟨k + 1 + s', by omega⟩)), (hq ▸ x).1 = x.1 := by
                      intro q hq x; subst hq; rfl
                    exact (hgen _ hfin.symm ps).symm
                  · have hgen : ∀ (q : Fin inst.n) (hq : ⟨k + 1 + s', by omega⟩ = q)
                        (x : Fin (inst.m ⟨k + 1 + s', by omega⟩)) (v : ℚ),
                        inst.C ⟨k + 1 + s', by omega⟩ x +
                          ugroupSubproblemCost inst ⟨k + 1 + s', by omega⟩ β x v =
                          ugroupArcCost inst ⟨k + 1 + s', by omega⟩ β v →
                        inst.C q (hq ▸ x) + ugroupSubproblemCost inst q β (hq ▸ x) v =
                          ugroupArcCost inst q β v := by
                      intro q hq x v h; subst hq; exact h
                    simpa using hgen _ hfin.symm ps _ hps_cost
              · have hnk : inst.n - k = (inst.n - (k + 1)) + 1 := by omega
                let e : Fin (inst.n - k) ≃ Fin ((inst.n - (k + 1)) + 1) := finCongr hnk
                rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ, hrest_cost, hpk_eq]
                refine congrArg₂ (· + ·) (by simp [e]) (Finset.sum_congr rfl fun s _ ↦ ?_)
                have hidx : (e.symm s.succ).1 = s.1 + 1 := by simp [e]
                simp only [hidx, List.getElem_cons_succ]
                congr 1
                exact Fin.ext (by dsimp; omega)
        have hfold_spec : ∀ (l : List ℕ) (hl : ∀ t ∈ l, t < 3) (acc : Option (ℚ × List ℕ)),
            (∀ c ch, acc = some (c, ch) →
              ∃ hch : ch.length = inst.n - k,
              ∃ tags : List UGammaTag,
                ∃ htags : tags.length = inst.n - k,
                (∀ s : Fin (inst.n - k), IsValidUGamma inst ⟨k + s.1, by omega⟩ β
                  (ugammaVal β (tags[s.1]'(by omega)))) ∧
                (inst.r : ℚ) ≤ uvertexLabel inst.r β
                    (ULayeredVertex.state (n := inst.n) ⟨k, Nat.lt_succ_of_le hk.le⟩ ⟨a, ha_k⟩
                      ⟨b, hb_k⟩) +
                    ∑ s : Fin (inst.n - k), ugammaVal β (tags[s.1]'(by omega)) ∧
                (∀ s : Fin (inst.n - k),
                  ∃ p : Fin (inst.m ⟨k + s.1, by omega⟩),
                    ch[s.1]'(by omega) = p.1 ∧
                    inst.C ⟨k + s.1, by omega⟩ p +
                      ugroupSubproblemCost inst ⟨k + s.1, by omega⟩ β p
                        (ugammaVal β (tags[s.1]'(by omega))) =
                      ugroupArcCost inst ⟨k + s.1, by omega⟩ β
                        (ugammaVal β (tags[s.1]'(by omega)))) ∧
                c = ∑ s : Fin (inst.n - k),
                  ugroupArcCost inst ⟨k + s.1, by omega⟩ β
                    (ugammaVal β (tags[s.1]'(by omega)))) →
            let res := (l.map fun t ↦ uflatRelaxOneTag k a b
              ((uflatAllTables (toFlatUnboundedRRRS inst) β).getD k []) st.2 t).foldl
                flatOptMin acc
            (∀ c ch, res = some (c, ch) →
              ∃ hch : ch.length = inst.n - k,
              ∃ tags : List UGammaTag,
                ∃ htags : tags.length = inst.n - k,
                (∀ s : Fin (inst.n - k), IsValidUGamma inst ⟨k + s.1, by omega⟩ β
                  (ugammaVal β (tags[s.1]'(by omega)))) ∧
                (inst.r : ℚ) ≤ uvertexLabel inst.r β
                    (ULayeredVertex.state (n := inst.n) ⟨k, Nat.lt_succ_of_le hk.le⟩ ⟨a, ha_k⟩
                      ⟨b, hb_k⟩) +
                    ∑ s : Fin (inst.n - k), ugammaVal β (tags[s.1]'(by omega)) ∧
                (∀ s : Fin (inst.n - k),
                  ∃ p : Fin (inst.m ⟨k + s.1, by omega⟩),
                    ch[s.1]'(by omega) = p.1 ∧
                    inst.C ⟨k + s.1, by omega⟩ p +
                      ugroupSubproblemCost inst ⟨k + s.1, by omega⟩ β p
                        (ugammaVal β (tags[s.1]'(by omega))) =
                      ugroupArcCost inst ⟨k + s.1, by omega⟩ β
                        (ugammaVal β (tags[s.1]'(by omega)))) ∧
                c = ∑ s : Fin (inst.n - k),
                  ugroupArcCost inst ⟨k + s.1, by omega⟩ β
                    (ugammaVal β (tags[s.1]'(by omega)))) ∧
            (∀ c0 ch0, acc = some (c0, ch0) → ∃ q, res = some q ∧ q.1 ≤ c0) ∧
            (∀ t ∈ l, ∀ c0 ch0,
              uflatRelaxOneTag k a b
                ((uflatAllTables (toFlatUnboundedRRRS inst) β).getD k []) st.2 t = some (c0, ch0) →
              ∃ q, res = some q ∧ q.1 ≤ c0) := by
          intro l
          induction l with
          | nil =>
            intro _ acc hacc
            exact ⟨hacc, fun c0 ch0 h ↦ ⟨(c0, ch0), h, le_rfl⟩,
              fun _ h ↦ absurd h List.not_mem_nil⟩
          | cons t0 l ih =>
            intro hl acc hacc
            simp only [List.map_cons, List.foldl_cons]
            have hih := ih (fun t ht ↦ hl t (List.mem_cons_of_mem t0 ht)) _ (fun c ch h ↦ by
              rcases flatOptMin_eq_some_or h with h1 | h2
              · exact hacc c ch h1
              · exact hone_spec t0 (hl t0 List.mem_cons_self) c ch h2)
            refine ⟨hih.1, ?_, ?_⟩
            · intro c0 ch0 h0
              obtain ⟨q1, hq1, hq1le⟩ := flatOptMin_le_left h0
              obtain ⟨q, hq, hqle⟩ := hih.2.1 q1.1 q1.2 hq1
              exact ⟨q, hq, hqle.trans hq1le⟩
            · intro t ht c0 ch0 h0
              rcases List.mem_cons.mp ht with rfl | htl
              · obtain ⟨q1, hq1, hq1le⟩ := flatOptMin_le_right h0
                obtain ⟨q, hq, hqle⟩ := hih.2.1 q1.1 q1.2 hq1
                exact ⟨q, hq, hqle.trans hq1le⟩
              · exact hih.2.2 t htl c0 ch0 h0
        have hfs := hfold_spec (List.range 3) (fun _ ht ↦ List.mem_range.mp ht) none
          (fun _ _ h ↦ by cases h)
        refine ⟨hfs.1, fun tags hlen hval hsum ↦ ?_⟩
        cases tags with
        | nil => simp only [List.length_nil] at hlen; omega
        | cons tag rest =>
          let codeOf : UGammaTag → ℕ
            | .zero => 0
            | .beta => 1
            | .rem => 2
          set t : ℕ := codeOf tag
          have ht_lt' : t < 3 := by cases tag <;> decide
          have htag_eq' : tagOfCode t = tag := by cases tag <;> rfl
          have hval_k : IsValidUGamma inst ⟨k, hk⟩ β (ugammaVal β tag) := by
            simpa using hval ⟨0, by omega⟩
          obtain ⟨pk, hpk_eq, _⟩ := (uflatGroupTable_spec inst ⟨k, hk⟩ hβ tag).1 hval_k
          have hpk_eq' : ((uflatAllTables (toFlatUnboundedRRRS inst) β).getD k []).getD t none =
              some (ugroupArcCost inst ⟨k, hk⟩ β (ugammaVal β tag), pk.1) := by
            cases tag <;> exact hpk_eq
          obtain ⟨ha_inc, hb_inc⟩ := hcode_step t ht_lt'
          rw [htag_eq'] at ha_inc hb_inc
          have ha' : a + utagCodeAInc t < (k + 1) + 1 := by
            rw [ha_inc]; cases tag <;> simp <;> omega
          have hb' : b + utagCodeBInc t < (k + 1) + 1 := by
            rw [hb_inc]; cases tag <;> simp <;> omega
          have hrest_val : ∀ s : Fin (inst.n - (k + 1)),
              IsValidUGamma inst ⟨k + 1 + s.1, by omega⟩ β
                (ugammaVal β (rest[s.1]'(by simp at hlen; omega))) := by
            intro s
            have hfin : (⟨k + 1 + s.1, by omega⟩ : Fin inst.n) = ⟨k + (s.1 + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            simpa [hfin] using hval ⟨s.1 + 1, by omega⟩
          have hstep_lab := ustepState_label (K := ℚ) inst.r β
            (i := ⟨k, Nat.lt_succ_of_le hk.le⟩) hk ⟨a, ha_k⟩ ⟨b, hb_k⟩ tag
          have hst_eq := ustepState_eq (i := ⟨k, Nat.lt_succ_of_le hk.le⟩) hk
            ⟨a, ha_k⟩ ⟨b, hb_k⟩ tag (by simpa [ha_inc] using ha') (by simpa [hb_inc] using hb')
          rw [hst_eq] at hstep_lab
          have hlab_cast : uvertexLabel inst.r β (ULayeredVertex.state (n := inst.n)
              ⟨k + 1, Nat.lt_succ_of_le hk⟩ ⟨a + utagCodeAInc t, ha'⟩
              ⟨b + utagCodeBInc t, hb'⟩) =
              uvertexLabel inst.r β (ULayeredVertex.state (n := inst.n)
                ⟨k, Nat.lt_succ_of_le hk.le⟩ ⟨a, ha_k⟩ ⟨b, hb_k⟩) +
                ugammaVal β tag := by
            simpa [ha_inc, hb_inc] using hstep_lab
          have hsum_split : ∑ s : Fin (inst.n - k),
              ugammaVal β ((tag :: rest)[s.1]'(by omega)) =
              ugammaVal β tag + ∑ s : Fin (inst.n - (k + 1)),
                ugammaVal β (rest[s.1]'(by simp at hlen; omega)) := by
            have hnk : inst.n - k = (inst.n - (k + 1)) + 1 := by omega
            let e : Fin (inst.n - k) ≃ Fin ((inst.n - (k + 1)) + 1) := finCongr hnk
            rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
            refine congrArg₂ (· + ·) (by simp [e]) (Finset.sum_congr rfl fun s _ ↦ by simp [e])
          have hrest_sum : (inst.r : ℚ) ≤ uvertexLabel inst.r β
              (ULayeredVertex.state (n := inst.n) ⟨k + 1, Nat.lt_succ_of_le hk⟩
                ⟨a + utagCodeAInc t, ha'⟩ ⟨b + utagCodeBInc t, hb'⟩) +
              ∑ s : Fin (inst.n - (k + 1)), ugammaVal β (rest[s.1]'(by simp at hlen; omega)) := by
            rw [hlab_cast]; linarith
          obtain ⟨np, hnp_eq, hnp_le⟩ :=
            (hprev'.2 (a + utagCodeAInc t) ha' (b + utagCodeBInc t) hb').2
              rest (by simp at hlen; omega) hrest_val hrest_sum
          have hone_eq : uflatRelaxOneTag k a b
              ((uflatAllTables (toFlatUnboundedRRRS inst) β).getD k []) st.2 t =
              some (ugroupArcCost inst ⟨k, hk⟩ β (ugammaVal β tag) + np.1, pk.1 :: np.2) := by
            rw [uflatRelaxOneTag_eq, hpk_eq', Option.elim_some]
            have hnp_eq' : st.2.getD ((a + utagCodeAInc t) * (k + 2) + (b + utagCodeBInc t)) none =
                some np := by simpa [Nat.add_assoc] using hnp_eq
            rw [hnp_eq', Option.elim_some]
          obtain ⟨q, hq_eq, hq_le⟩ := hfs.2.2 t (List.mem_range.mpr ht_lt') _ _ hone_eq
          refine ⟨q, hq_eq, hq_le.trans ?_⟩
          have hcost_split : ∑ s : Fin (inst.n - k),
              ugroupArcCost inst ⟨k + s.1, by omega⟩ β
                (ugammaVal β ((tag :: rest)[s.1]'(by omega))) =
              ugroupArcCost inst ⟨k, hk⟩ β (ugammaVal β tag) +
                ∑ s : Fin (inst.n - (k + 1)),
                  ugroupArcCost inst ⟨k + 1 + s.1, by omega⟩ β
                    (ugammaVal β (rest[s.1]'(by simp at hlen; omega))) := by
            have hnk : inst.n - k = (inst.n - (k + 1)) + 1 := by omega
            let e : Fin (inst.n - k) ≃ Fin ((inst.n - (k + 1)) + 1) := finCongr hnk
            rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
            refine congrArg₂ (· + ·) (by simp [e]) (Finset.sum_congr rfl fun s _ ↦ ?_)
            have hidx : (e.symm s.succ).1 = s.1 + 1 := by simp [e]
            simp only [hidx, List.getElem_cons_succ]
            congr 1
            exact Fin.ext (by dsimp; omega)
          linarith
  have hdp0 : IsOptimalUFlatDPLayer inst β 0 (Nat.zero_le inst.n)
      ((uflatDPStep par)^[inst.n] (0, uflatDPBaseLayer (toFlatUnboundedRRRS inst) β)).2 := by
    simpa [Nat.sub_self] using (hdp inst.n le_rfl).2
  have h0 := hdp0.2 0 (Nat.zero_lt_succ 0) 0 (Nat.zero_lt_succ 0)
  have hres_eq : uflatSolveForBeta (toFlatUnboundedRRRS inst) β =
      (((uflatDPStep par)^[inst.n]
        (0, uflatDPBaseLayer (toFlatUnboundedRRRS inst) β)).2.getD 0 none).map
        fun q ↦ (q.1 + β * inst.gamma, q.2) := by
    rw [uflatSolveForBeta_eq _ hβ, hn, toFlatUnboundedRRRS_gamma]
  constructor
  · intro val ch hEq
    rw [hres_eq] at hEq
    cases hget : ((uflatDPStep par)^[inst.n]
        (0, uflatDPBaseLayer (toFlatUnboundedRRRS inst) β)).2.getD 0 none with
    | none => rw [hget] at hEq; cases hEq
    | some q =>
      rw [hget] at hEq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hget' : ((uflatDPStep par)^[inst.n]
          (0, uflatDPBaseLayer (toFlatUnboundedRRRS inst) β)).2.getD
          (0 * (0 + 1) + 0) none = some (q.1, q.2) := by simpa using hget
      obtain ⟨hch_len, tags, htags_len, hval_t, hsum_t, hch_spec, hcost_eq⟩ :=
        h0.1 q.1 q.2 hget'
      have hσ_ex : ∀ i : Fin inst.n, ∃ p : Fin (inst.m i),
          q.2[i.1]'(by omega) = p.1 ∧
          inst.C i p + ugroupSubproblemCost inst i β p
            (ugammaVal β (tags[i.1]'(by omega))) =
          ugroupArcCost inst i β (ugammaVal β (tags[i.1]'(by omega))) := by
        intro i
        obtain ⟨p, hp_idx, hp_cost⟩ := hch_spec ⟨i.1, by omega⟩
        have hfin : (⟨0 + i.1, by omega⟩ : Fin inst.n) = i := Fin.ext (by simp)
        have htrans : ∀ (q' : Fin inst.n) (hq' : (⟨0 + i.1, by omega⟩ : Fin inst.n) = q')
            (p0 : Fin (inst.m ⟨0 + i.1, by omega⟩)),
            q.2[i.1]'(by omega) = p0.1 →
            inst.C ⟨0 + i.1, by omega⟩ p0 +
              ugroupSubproblemCost inst ⟨0 + i.1, by omega⟩ β p0
                (ugammaVal β (tags[i.1]'(by omega))) =
              ugroupArcCost inst ⟨0 + i.1, by omega⟩ β (ugammaVal β (tags[i.1]'(by omega))) →
            ∃ p' : Fin (inst.m q'),
              q.2[i.1]'(by omega) = p'.1 ∧
              inst.C q' p' + ugroupSubproblemCost inst q' β p'
                (ugammaVal β (tags[i.1]'(by omega))) =
              ugroupArcCost inst q' β (ugammaVal β (tags[i.1]'(by omega))) := by
          intro q' hq' p0 h1 h2; subst hq'; exact ⟨p0, h1, h2⟩
        exact htrans i hfin p hp_idx hp_cost
      choose σ hσ_idx hσ_cost using hσ_ex
      refine ⟨σ, List.ext_getElem (by simp [hch_len]) fun k hk1 hk2 ↦ ?_, ?_⟩
      · have hk : k < inst.n := by omega
        have hc : (List.finRange inst.n)[k]'(by simp [hk]) = ⟨k, hk⟩ := Fin.ext (by simp)
        rw [List.getElem_map, hc]
        exact hσ_idx ⟨k, hk⟩
      · have hval_i : ∀ i : Fin inst.n,
            IsValidUGamma inst i β (ugammaVal β (tags[i.1]'(by omega))) := by
          intro i
          have hfin : (⟨0 + i.1, by omega⟩ : Fin inst.n) = i := Fin.ext (by simp)
          simpa [hfin] using hval_t ⟨i.1, by omega⟩
        have hlocal : ∀ i : Fin inst.n, ∃ y_i,
            USubproblemFeasible inst i β (σ i) (ugammaVal β (tags[i.1]'(by omega))) y_i ∧
            inst.C i (σ i) + usubproblemObj inst i y_i =
              ugroupArcCost inst i β (ugammaVal β (tags[i.1]'(by omega))) := by
          intro i
          obtain ⟨⟨y_i, hf, ho⟩, _⟩ :=
            ugroupSubproblemCost_isLeast ⟨hβ.1.le, hβ.2⟩ (σ i) (hval_i i)
          exact ⟨y_i, hf, by rw [← ho]; exact hσ_cost i⟩
        choose yLoc hfeasLoc hobjLoc using hlocal
        refine ⟨fun q' ↦ yLoc q'.1 q'.2, ?_, ?_⟩
        · rw [unboundedMipFeasible_iff]
          refine ⟨choiceToVec_mem_firstStageSet inst σ,
            fun i ↦ (usubproblemFeasible_iff.mp (hfeasLoc i)).1, ?_,
            fun ⟨i, j⟩ ↦ (usubproblemFeasible_iff.mp (hfeasLoc i)).2.1 j, hβ.1.le⟩
          rw [overlap_choiceToVec]
          have hlab0 : uvertexLabel inst.r β (ULayeredVertex.state
              ⟨0, Nat.zero_lt_succ inst.n⟩ ⟨0, Nat.zero_lt_succ 0⟩
              ⟨0, Nat.zero_lt_succ 0⟩) = 0 := by
            rw [uvertexLabel_state]; simp
          rw [hlab0, zero_add] at hsum_t
          let e : Fin (inst.n - 0) ≃ Fin inst.n := finCongr (Nat.sub_zero inst.n)
          rw [← Equiv.sum_comp e.symm] at hsum_t
          have hse : ∑ i : Fin inst.n, yLoc i (σ i) =
              ∑ i : Fin inst.n, ugammaVal β (tags[(e.symm i).1]'(by omega)) :=
            Finset.sum_congr rfl fun i _ ↦ (usubproblemFeasible_iff.mp (hfeasLoc i)).2.2
          rw [hse]; exact hsum_t
        · rw [unboundedMipObj_eq, hcost_eq]
          let e : Fin (inst.n - 0) ≃ Fin inst.n := finCongr (Nat.sub_zero inst.n)
          rw [← Equiv.sum_comp e.symm]
          have h1 : itemDot inst (firstStageCostVec inst) (choiceToVec inst σ) =
              ∑ i : Fin inst.n, inst.C i (σ i) := by
            simp only [itemDot_eq_sum, Fintype.sum_sigma, firstStageCostVec_apply]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single (σ i)]
            · simp [choiceToVec_apply]
            · intro j _ hne; simp [choiceToVec_apply, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h2 : itemDot inst (nomCostVec inst) (fun q' ↦ yLoc q'.1 q'.2) =
              ∑ i : Fin inst.n, usubproblemObj inst i (yLoc i) := by
            simp only [itemDot_eq_sum, Fintype.sum_sigma, nomCostVec_apply, usubproblemObj_eq]
          have h3 : ∑ i : Fin inst.n, (inst.C i (σ i) + usubproblemObj inst i (yLoc i)) =
              ∑ i : Fin inst.n, ugroupArcCost inst ⟨0 + (e.symm i).1, by omega⟩ β
                (ugammaVal β (tags[(e.symm i).1]'(by omega))) :=
            Finset.sum_congr rfl fun i _ ↦ by
              have hval : (e.symm i).1 = i.1 := by simp [e]
              have hfin : (⟨0 + (e.symm i).1, by omega⟩ : Fin inst.n) = i :=
                Fin.ext (by simp [hval])
              rw [hfin]
              simpa [hval] using hobjLoc i
          rw [Finset.sum_add_distrib] at h3
          linarith
  · intro p
    obtain ⟨tagsFn, hvalid, hsum, hpcost⟩ := uvalid_tags_of_path inst β p
    let tagsList : List UGammaTag := (List.finRange inst.n).map tagsFn
    have htl : tagsList.length = inst.n - 0 := by simp [tagsList]
    have hval_l : ∀ t : Fin (inst.n - 0), IsValidUGamma inst ⟨0 + t.1, by omega⟩ β
        (ugammaVal β (tagsList[t.1]'(by omega))) := by
      intro t
      have hfin : (⟨0 + t.1, by omega⟩ : Fin inst.n) = ⟨t.1, by omega⟩ := Fin.ext (by simp)
      simp only [tagsList, List.getElem_map, List.getElem_finRange, hfin]
      exact hvalid ⟨t.1, by omega⟩
    have hsum_l : (inst.r : ℚ) ≤ uvertexLabel inst.r β
        (ULayeredVertex.state ⟨0, Nat.zero_lt_succ inst.n⟩
          ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩) +
        ∑ t : Fin (inst.n - 0), ugammaVal β (tagsList[t.1]'(by omega)) := by
      have hlab0 : uvertexLabel inst.r β (ULayeredVertex.state
          ⟨0, Nat.zero_lt_succ inst.n⟩ ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩) = 0 := by
        rw [uvertexLabel_state]; simp
      rw [hlab0, zero_add]
      let e : Fin (inst.n - 0) ≃ Fin inst.n := finCongr (Nat.sub_zero inst.n)
      rw [← Equiv.sum_comp e.symm]
      have hse : ∑ i : Fin inst.n, ugammaVal β (tagsList[(e.symm i).1]'(by omega)) =
          ∑ i : Fin inst.n, ugammaVal β (tagsFn i) :=
        Finset.sum_congr rfl fun i _ ↦ by simp [tagsList, e]
      rw [hse]; exact hsum
    obtain ⟨q, hq_eq, hq_le⟩ := h0.2 tagsList htl hval_l hsum_l
    have hq_eq0 : ((uflatDPStep par)^[inst.n]
        (0, uflatDPBaseLayer (toFlatUnboundedRRRS inst) β)).2.getD 0 none = some q := by
      simpa using hq_eq
    have hcost_eq : ∑ t : Fin (inst.n - 0),
        ugroupArcCost inst ⟨0 + t.1, by omega⟩ β (ugammaVal β (tagsList[t.1]'(by omega))) =
        upathCost inst β p := by
      rw [hpcost]
      let e : Fin (inst.n - 0) ≃ Fin inst.n := finCongr (Nat.sub_zero inst.n)
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [tagsList, e]
    refine ⟨(q.1 + β * inst.gamma, q.2), ?_, by linarith⟩
    rw [hres_eq, hq_eq0]; rfl

/-- Exact optimality of `solveUnboundedRRRSFlat (toFlatUnboundedRRRS inst)` for every rational
`RRRSInstance ℚ` under unbounded second-stage deviations (`Δ_{ij} = ∞`, Section 5). -/
theorem solveUnboundedRRRSFlat_optimal (inst : RRRSInstance ℚ) :
    ∃ σ : ∀ i : Fin inst.n, Fin (inst.m i),
      (solveUnboundedRRRSFlat (toFlatUnboundedRRRS inst)).2 =
        (List.finRange inst.n).map (fun i ↦ (σ i).1) ∧
      IsOptimalUnboundedRRRS inst (choiceToVec inst σ)
        (solveUnboundedRRRSFlat (toFlatUnboundedRRRS inst)).1 := by
  obtain ⟨vStar, hvRRRS, hvMip⟩ := unboundedRRRS_eq_mip_min inst
  have hbetas_bd : ∀ β ∈ uflatBetaCandidates (toFlatUnboundedRRRS inst), 0 < β ∧ β ≤ 1 := by
    intro β hβ
    have hmem := mem_uflatBetaCandidates_iff (toFlatUnboundedRRRS inst) β
    dsimp only at hmem
    rw [hmem] at hβ
    rcases hβ with ⟨k, _, rfl⟩ | ⟨_, _, _, _, _, hm_pos, hlow, h1⟩
    · have hk1 : (1 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos k
      exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ hk1⟩
    · have hm_posQ : (0 : ℚ) < (minGroupSizeFlat (toFlatUnboundedRRRS inst).1.1 : ℚ) := by
        exact_mod_cast hm_pos
      exact ⟨lt_of_lt_of_le (inv_pos.mpr hm_posQ) hlow, h1⟩
  have hsweep : ∀ (betas : List ℚ) (hbd : ∀ β ∈ betas, 0 < β ∧ β ≤ 1)
      (acc : Option (ℚ × List ℕ)),
      (∀ val ch, acc = some (val, ch) →
        ∃ σ : ∀ i : Fin inst.n, Fin (inst.m i),
          ch = (List.finRange inst.n).map (fun i ↦ (σ i).1) ∧
          ∃ y β, UnboundedMipFeasible inst (choiceToVec inst σ) y β ∧
            unboundedMipObj inst (choiceToVec inst σ) y β = val) →
      let res := (betas.map fun β ↦ uflatSolveForBeta (toFlatUnboundedRRRS inst) β).foldl
        flatOptMin acc
      (∀ val ch, res = some (val, ch) →
        ∃ σ : ∀ i : Fin inst.n, Fin (inst.m i),
          ch = (List.finRange inst.n).map (fun i ↦ (σ i).1) ∧
          ∃ y β, UnboundedMipFeasible inst (choiceToVec inst σ) y β ∧
            unboundedMipObj inst (choiceToVec inst σ) y β = val) ∧
      (∀ val0 ch0, acc = some (val0, ch0) → ∃ q, res = some q ∧ q.1 ≤ val0) ∧
      (∀ β ∈ betas, ∀ p : (unboundedLayeredDigraph inst β).Path
          (ulayeredSource inst.n) (ulayeredSink inst.n),
        ∃ q, res = some q ∧ q.1 ≤ upathCost inst β p + β * inst.gamma) := by
    intro betas
    induction betas with
    | nil =>
      intro _ acc hacc
      exact ⟨hacc, fun val0 ch0 h ↦ ⟨(val0, ch0), h, le_rfl⟩, fun _ h ↦ absurd h List.not_mem_nil⟩
    | cons β rest ih =>
      intro hbd acc hacc
      simp only [List.map_cons, List.foldl_cons]
      have hβ := hbd β List.mem_cons_self
      have hsp := uflatSolveForBeta_spec inst hβ
      have hacc' : ∀ val ch, flatOptMin acc (uflatSolveForBeta (toFlatUnboundedRRRS inst) β) =
          some (val, ch) →
          ∃ σ : ∀ i : Fin inst.n, Fin (inst.m i),
            ch = (List.finRange inst.n).map (fun i ↦ (σ i).1) ∧
            ∃ y β', UnboundedMipFeasible inst (choiceToVec inst σ) y β' ∧
              unboundedMipObj inst (choiceToVec inst σ) y β' = val := by
        intro val ch h
        rcases flatOptMin_eq_some_or h with h1 | h2
        · exact hacc val ch h1
        · obtain ⟨σ, hch, y, hf, ho⟩ := hsp.1 val ch h2
          exact ⟨σ, hch, y, β, hf, ho⟩
      have hih := ih (fun b hb ↦ hbd b (List.mem_cons_of_mem β hb)) _ hacc'
      refine ⟨hih.1, ?_, ?_⟩
      · intro val0 ch0 h0
        obtain ⟨q1, hq1, hq1le⟩ := flatOptMin_le_left h0
        obtain ⟨q, hq, hqle⟩ := hih.2.1 q1.1 q1.2 hq1
        exact ⟨q, hq, hqle.trans hq1le⟩
      · intro b hb p
        rcases List.mem_cons.mp hb with rfl | hrest
        · obtain ⟨q0, hq0, hq0le⟩ := hsp.2 p
          obtain ⟨q1, hq1, hq1le⟩ := flatOptMin_le_right hq0
          obtain ⟨q, hq, hqle⟩ := hih.2.1 q1.1 q1.2 hq1
          exact ⟨q, hq, hqle.trans (hq1le.trans hq0le)⟩
        · exact hih.2.2 b hrest p
  have hsw := hsweep (uflatBetaCandidates (toFlatUnboundedRRRS inst)) hbetas_bd none
    (fun _ _ h ↦ by cases h)
  obtain ⟨x0, y0, β0, hfeas0, hobj0⟩ := hvMip.1
  obtain ⟨β_opt, hβ_mem, p_opt, hp_le⟩ :=
    (ulsp_iff_exists_beta inst vStar).mp ⟨x0, y0, β0, hfeas0, le_of_eq hobj0.symm⟩
  obtain ⟨q, hq_eq, hq_le⟩ :=
    hsw.2.2 β_opt (unboundedBetaCandidates_subset_uflatBetaCandidates inst hβ_mem) p_opt
  have hret : solveUnboundedRRRSFlat (toFlatUnboundedRRRS inst) = q := by
    rw [solveUnboundedRRRSFlat_eq, hq_eq]; rfl
  obtain ⟨σ, hch, y, β, hfeas, hobj⟩ := hsw.1 q.1 q.2 hq_eq
  have hq_ge : vStar ≤ q.1 := hvMip.2 ⟨choiceToVec inst σ, y, β, hfeas, hobj.symm⟩
  have hq_val : q.1 = vStar := le_antisymm (hq_le.trans hp_le) hq_ge
  have hx_mem : choiceToVec inst σ ∈ firstStageSet inst := choiceToVec_mem_firstStageSet inst σ
  obtain ⟨adv, hadv, hLP, _⟩ := unboundedAdversarial_eq_lp hx_mem
  have hadv_le : adv ≤ unboundedAdvObj inst (uadvPack y β) :=
    hLP.2 ⟨uadvPack y β, (unboundedMipFeasible_iff_unboundedAdvPolyhedron.mp hfeas).2, rfl⟩
  have htot_le : itemDot inst (firstStageCostVec inst) (choiceToVec inst σ) + adv ≤ vStar := by
    have hm := unboundedMipObj_eq_add_unboundedAdvObj inst (choiceToVec inst σ) y β
    linarith
  have htot_ge : vStar ≤ itemDot inst (firstStageCostVec inst) (choiceToVec inst σ) + adv :=
    (isUnboundedRRRSVal_iff.mp hvRRRS).2 ⟨choiceToVec inst σ, hx_mem, adv, hadv, rfl⟩
  refine ⟨σ, hret.symm ▸ hch, ?_⟩
  rw [hret, isOptimalUnboundedRRRS_iff]
  exact ⟨hx_mem, adv, hadv, by linarith, hq_val ▸ hvRRRS⟩

/-- Flat binary-encodable unbounded solver for the inclusion neighborhood `N_k^I` (`r = n - k`). -/
def solveUnboundedRRRSFlatInc (p : FlatUnboundedRRRS × ℕ) : ℚ × List ℕ :=
  solveUnboundedRRRSFlat ((p.1.1.1, p.1.1.1.length - p.2), p.1.2)

/-- Flat binary-encodable unbounded solver for the exclusion neighborhood `N_k^E` (`r = n - k`). -/
def solveUnboundedRRRSFlatExc (p : FlatUnboundedRRRS × ℕ) : ℚ × List ℕ :=
  solveUnboundedRRRSFlat ((p.1.1.1, p.1.1.1.length - p.2), p.1.2)

/-- Flat binary-encodable unbounded solver for the symmetric-difference neighborhood `N_k^S`
(`r = n - ⌊k / 2⌋`). -/
def solveUnboundedRRRSFlatSym (p : FlatUnboundedRRRS × ℕ) : ℚ × List ℕ :=
  solveUnboundedRRRSFlat ((p.1.1.1, p.1.1.1.length - p.2 / 2), p.1.2)

/-- **Section 5 Turing-Machine Binary Complexity**: For all three recovery neighborhoods
(`inclusionNeighborhood`, `exclusionNeighborhood`, `symmDiffNeighborhood`), the unbounded-deviation
rational RR-RS problem (`Δ_{ij} = ∞`) with binary-encoded costs, budget, and neighborhood
parameter `k` is solvable in polynomial time on a deterministic multi-tape Turing machine
(`ComputableInPolyTime`), returning both an exact optimal first-stage selection and its exact
optimal value. Combined with `theorem_strongly_poly_unbounded_rrrs` (`O(n^5 m_min + n^3 m^2 m_min)`
arithmetic operations), this completes the strongly polynomial-time certification for Section 5. -/
theorem theorem_strongly_poly_unbounded_rrrs_turing :
    (ComputableInPolyTime solveUnboundedRRRSFlatInc
        (encPair encFlatUnboundedRRRS encNat) encFlatOut ∧
      ∀ (inst : RRRSInstance ℚ) (k : ℕ),
        ∃ σ : ∀ i : Fin inst.n, Fin (inst.m i),
          (solveUnboundedRRRSFlatInc (toFlatUnboundedRRRS inst, k)).2 =
            (List.finRange inst.n).map (fun i ↦ (σ i).1) ∧
          IsOptimalUnboundedRRRSWithNeighborhood inst (fun x ↦ inclusionNeighborhood inst x k)
            (choiceToVec inst σ) (solveUnboundedRRRSFlatInc (toFlatUnboundedRRRS inst, k)).1) ∧
    (ComputableInPolyTime solveUnboundedRRRSFlatExc
        (encPair encFlatUnboundedRRRS encNat) encFlatOut ∧
      ∀ (inst : RRRSInstance ℚ) (k : ℕ),
        ∃ σ : ∀ i : Fin inst.n, Fin (inst.m i),
          (solveUnboundedRRRSFlatExc (toFlatUnboundedRRRS inst, k)).2 =
            (List.finRange inst.n).map (fun i ↦ (σ i).1) ∧
          IsOptimalUnboundedRRRSWithNeighborhood inst (fun x ↦ exclusionNeighborhood inst x k)
            (choiceToVec inst σ) (solveUnboundedRRRSFlatExc (toFlatUnboundedRRRS inst, k)).1) ∧
    (ComputableInPolyTime solveUnboundedRRRSFlatSym
        (encPair encFlatUnboundedRRRS encNat) encFlatOut ∧
      ∀ (inst : RRRSInstance ℚ) (k : ℕ),
        ∃ σ : ∀ i : Fin inst.n, Fin (inst.m i),
          (solveUnboundedRRRSFlatSym (toFlatUnboundedRRRS inst, k)).2 =
            (List.finRange inst.n).map (fun i ↦ (σ i).1) ∧
          IsOptimalUnboundedRRRSWithNeighborhood inst (fun x ↦ symmDiffNeighborhood inst x k)
            (choiceToVec inst σ) (solveUnboundedRRRSFlatSym (toFlatUnboundedRRRS inst, k)).1) := by
  let encIn := encPair encFlatUnboundedRRRS encNat
  have hx := ComputableInPolyTime.fst encFlatUnboundedRRRS encNat
  have hk := ComputableInPolyTime.snd encFlatUnboundedRRRS encNat
  have hgroups : ComputableInPolyTime (fun p : FlatUnboundedRRRS × ℕ ↦ p.1.1.1) encIn
      (encList encFlatUnboundedGroup) :=
    (ComputableInPolyTime.fst (encList encFlatUnboundedGroup) encNat).comp
      ((ComputableInPolyTime.fst (encPair (encList encFlatUnboundedGroup) encNat) encRat).comp hx)
  have hgamma : ComputableInPolyTime (fun p : FlatUnboundedRRRS × ℕ ↦ p.1.2) encIn encRat :=
    (ComputableInPolyTime.snd (encPair (encList encFlatUnboundedGroup) encNat) encRat).comp hx
  have hn_bin : ComputableInPolyTime
      (fun p : FlatUnboundedRRRS × ℕ ↦ p.1.1.1.length) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encFlatUnboundedGroup).comp hgroups)
  have hsub1 := ComputableInPolyTime.binary_sub' hn_bin hk
  have hsub2 := ComputableInPolyTime.binary_sub' hn_bin
    (ComputableInPolyTime.binary_div' hk (ComputableInPolyTime.const 2))
  have hpolyInc : ComputableInPolyTime solveUnboundedRRRSFlatInc encIn encFlatOut :=
    solveUnboundedRRRSFlat_computableInPolyTime.comp ((hgroups.prod hsub1).prod hgamma)
  have hpolySym : ComputableInPolyTime solveUnboundedRRRSFlatSym encIn encFlatOut :=
    solveUnboundedRRRSFlat_computableInPolyTime.comp ((hgroups.prod hsub2).prod hgamma)
  have hch_eq : ∀ (inst : RRRSInstance ℚ) (r' : ℕ) (hr' : r' ≤ inst.n)
      (σ : ∀ i : Fin inst.n, Fin (inst.m i)),
      choiceToVec { inst with r := r', hr := hr' } σ = choiceToVec inst σ := fun _ _ _ _ ↦ by
    funext ⟨i, j⟩; simp [choiceToVec_apply]
  refine ⟨⟨hpolyInc, fun inst k ↦ ?_⟩, ⟨hpolyInc, fun inst k ↦ ?_⟩, ⟨hpolySym, fun inst k ↦ ?_⟩⟩
  · let inst' : RRRSInstance ℚ := { inst with r := inst.n - k, hr := Nat.sub_le inst.n k }
    have heq : solveUnboundedRRRSFlatInc (toFlatUnboundedRRRS inst, k) =
        solveUnboundedRRRSFlat (toFlatUnboundedRRRS inst') := by
      unfold solveUnboundedRRRSFlatInc
      rw [toFlatUnboundedRRRS_length,
        ← toFlatUnboundedRRRS_with_r inst (inst.n - k) (Nat.sub_le inst.n k)]
    obtain ⟨σ, hch, hopt⟩ := solveUnboundedRRRSFlat_optimal inst'
    rw [hch_eq inst (inst.n - k) (Nat.sub_le inst.n k) σ] at hopt
    refine ⟨σ, by rw [heq]; exact hch, ?_⟩
    rw [heq]
    exact isOptimalUnboundedRRRSWithNeighborhood_of_eq (Nat.sub_le inst.n k)
      (fun x hx ↦ inclusionNeighborhood_eq hx k) hopt
  · let inst' : RRRSInstance ℚ := { inst with r := inst.n - k, hr := Nat.sub_le inst.n k }
    have heq : solveUnboundedRRRSFlatExc (toFlatUnboundedRRRS inst, k) =
        solveUnboundedRRRSFlat (toFlatUnboundedRRRS inst') := by
      unfold solveUnboundedRRRSFlatExc
      rw [toFlatUnboundedRRRS_length,
        ← toFlatUnboundedRRRS_with_r inst (inst.n - k) (Nat.sub_le inst.n k)]
    obtain ⟨σ, hch, hopt⟩ := solveUnboundedRRRSFlat_optimal inst'
    rw [hch_eq inst (inst.n - k) (Nat.sub_le inst.n k) σ] at hopt
    refine ⟨σ, by rw [heq]; exact hch, ?_⟩
    rw [heq]
    exact isOptimalUnboundedRRRSWithNeighborhood_of_eq (Nat.sub_le inst.n k)
      (fun x hx ↦ exclusionNeighborhood_eq hx k) hopt
  · let inst' : RRRSInstance ℚ :=
      { inst with r := inst.n - k / 2, hr := Nat.sub_le inst.n (k / 2) }
    have heq : solveUnboundedRRRSFlatSym (toFlatUnboundedRRRS inst, k) =
        solveUnboundedRRRSFlat (toFlatUnboundedRRRS inst') := by
      unfold solveUnboundedRRRSFlatSym
      rw [toFlatUnboundedRRRS_length,
        ← toFlatUnboundedRRRS_with_r inst (inst.n - k / 2) (Nat.sub_le inst.n (k / 2))]
    obtain ⟨σ, hch, hopt⟩ := solveUnboundedRRRSFlat_optimal inst'
    rw [hch_eq inst (inst.n - k / 2) (Nat.sub_le inst.n (k / 2)) σ] at hopt
    refine ⟨σ, by rw [heq]; exact hch, ?_⟩
    rw [heq]
    exact isOptimalUnboundedRRRSWithNeighborhood_of_eq (Nat.sub_le inst.n (k / 2))
      (fun x hx ↦ symmDiffNeighborhood_eq hx k) hopt

end UnboundedOptimalityBridge

end Papers.arxiv_2608_15836

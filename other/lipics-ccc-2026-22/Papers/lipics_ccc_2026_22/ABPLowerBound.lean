module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Borém Fabris, Nutan Limaye, Srikanth
   Srinivasan, and Amir Yehudayoff, "Multilinear Algebraic Branching Programs and the
   Min-Partition Rank Method", lipics-ccc-2026-22, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.22. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.lipics_ccc_2026_22.ABPDefs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Papers.lipics_ccc_2026_22.ABPUpperBound
import Papers.lipics_ccc_2026_22.FrechetLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds and Balanced-Chain Extraction for Multilinear ABPs

This module formalizes Sections 5.3 and 5.4 (together with the combined two-way Theorem 3) of
*Multilinear Algebraic Branching Programs and the Min-Partition Rank Method*
(Fabris, Limaye, Srinivasan, Yehudayoff; LIPIcs CCC 2026, `doi:10.4230/LIPIcs.CCC.2026.22`):

## Main results

* `theorem28_balanced_chain_from_mlabp` (Theorem 28 / Theorem 3 part 1): any syntactically
  multilinear ABP of size `s ≥ n` computing a `(p, ε)`-almost full-rank polynomial over `n ≥ 2`
  variables yields a `(p, O(log(s n / ε)))`-balanced-chain set system of size at most `3 s² n`.
* `theorem3_mlabp_balanced_chain_equivalence` (Theorem 3): combined two-way equivalence between
  full-rank mlABPs and balanced-chain set systems.
* `theorem29_sum_interval_mlabp_lower_bound` (Theorem 29 / Corollary 9): any `Σ_π mlABP`
  (sum of interval mlABPs) over any field computing a full-rank `n`-variate polynomial has size
  at least `2 ^ (c n ^ (1 / 5))`.
-/

public section

namespace Papers.lipics_ccc_2026_22

open Finset MvPolynomial

/-! ### 1. Step-Chain Interpolation and Maximal-Chain Assembly -/

section StepChain

variable {X : Type*} [DecidableEq X]

/-- `i`-th intermediate subset in a one-element-at-a-time chain from `A` to `B`. -/
@[nolint defsWithUnderscore]
noncomputable def stepChainAt (A B : Finset X) (i : ℕ) : Finset X :=
  A ∪ ((B \ A).toList.take i).toFinset

/-- Finite set of all one-element-at-a-time intermediate subsets between `A` and `B`. -/
@[nolint defsWithUnderscore]
noncomputable def stepChain (A B : Finset X) : Finset (Finset X) :=
  (Finset.range ((B \ A).card + 1)).image (stepChainAt A B)

theorem card_stepChain_le (A B : Finset X) : (stepChain A B).card ≤ (B \ A).card + 1 :=
  Finset.card_image_le.trans (by simp)

theorem stepChainAt_zero (A B : Finset X) : stepChainAt A B 0 = A := by
  simp [stepChainAt]

theorem stepChainAt_last {A B : Finset X} (hAB : A ⊆ B) :
    stepChainAt A B (B \ A).card = B := by
  have hlen : (B \ A).toList.length = (B \ A).card := Finset.length_toList _
  rw [stepChainAt, ← hlen, List.take_length, Finset.toList_toFinset]
  exact Finset.union_sdiff_of_subset hAB

theorem stepChainAt_mem (A B : Finset X) {i : ℕ} (hi : i ≤ (B \ A).card) :
    stepChainAt A B i ∈ stepChain A B :=
  Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩

theorem stepChainAt_subset_left (A B : Finset X) (i : ℕ) : A ⊆ stepChainAt A B i :=
  Finset.subset_union_left

theorem stepChainAt_subset_right {A B : Finset X} (hAB : A ⊆ B) (i : ℕ) :
    stepChainAt A B i ⊆ B := by
  refine Finset.union_subset hAB fun x hx => ?_
  rw [List.mem_toFinset] at hx
  exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.mem_of_mem_take hx))).1

theorem stepChainAt_mono (A B : Finset X) {i j : ℕ} (hij : i ≤ j) :
    stepChainAt A B i ⊆ stepChainAt A B j := by
  refine Finset.union_subset_union_right fun x hx => ?_
  rw [List.mem_toFinset] at hx ⊢
  exact List.take_subset_take_left _ hij hx

theorem card_stepChainAt (A B : Finset X) {i : ℕ} (hi : i ≤ (B \ A).card) :
    (stepChainAt A B i).card = A.card + i := by
  have hdisj : Disjoint A ((B \ A).toList.take i).toFinset := by
    rw [Finset.disjoint_left]
    intro x hxA hxL
    rw [List.mem_toFinset] at hxL
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.mem_of_mem_take hxL))).2 hxA
  rw [stepChainAt, Finset.card_union_of_disjoint hdisj]
  congr 1
  rw [List.toFinset_card_of_nodup (Finset.nodup_toList (B \ A)).take, List.length_take,
    Finset.length_toList, Nat.min_eq_left hi]

theorem mem_stepChain_between {A B S : Finset X} (hAB : A ⊆ B) (hS : S ∈ stepChain A B) :
    A ⊆ S ∧ S ⊆ B := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
  exact ⟨stepChainAt_subset_left A B i, stepChainAt_subset_right hAB i⟩

/-- Given a monotone sequence of `m + 2` subsets `U 0 = ∅ ⊆ U 1 ⊆ … ⊆ U (m + 1) = univ` whose
adjacent step-chains lie in `𝒳` and are `k`-balanced under `f`, `𝒳` contains a `k`-balanced
maximal chain under `f`. -/
theorem exists_maximalChain_of_finset_chain [Fintype X] {m : ℕ} (U : Fin (m + 2) → Finset X)
    (hU0 : U 0 = ∅) (hUlast : U (Fin.last (m + 1)) = Finset.univ)
    (hU_mono : ∀ j : Fin (m + 1), U j.castSucc ⊆ U j.succ)
    {𝒳 : Finset (Finset X)}
    (h𝒳 : ∀ j : Fin (m + 1), stepChain (U j.castSucc) (U j.succ) ⊆ 𝒳)
    {f : X → Bool} {k : ℕ}
    (hbal : ∀ j : Fin (m + 1), ∀ S ∈ stepChain (U j.castSucc) (U j.succ),
      (partSum f S).natAbs ≤ k) :
    HasBalancedChain 𝒳 f k := by
  classical
  have hU_mono' : Monotone U := by
    intro a b hab
    have haux : ∀ d : ℕ, ∀ (ha : a.val + d < m + 2), U a ⊆ U ⟨a.val + d, ha⟩ := by
      intro d
      induction d with
      | zero => intro _; exact Subset.rfl
      | succ d ih =>
        intro ha
        let j : Fin (m + 1) := ⟨a.val + d, by omega⟩
        have hstep := hU_mono j
        have h1 : j.castSucc = ⟨a.val + d, by omega⟩ := Fin.ext rfl
        have h2 : j.succ = ⟨a.val + d + 1, ha⟩ := Fin.ext rfl
        rw [h1, h2] at hstep
        exact (ih (by omega)).trans hstep
    have heq : b = ⟨a.val + (b.val - a.val), by have := b.isLt; omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [heq]
    exact haux (b.val - a.val) (by have := b.isLt; omega)
  have hex : ∀ t : Fin (Fintype.card X + 1), t.val < Fintype.card X →
      ∃ j : ℕ, ∃ hj : j < m + 1, t.val < (U ⟨j + 1, by omega⟩).card := by
    intro t ht
    refine ⟨m, by omega, ?_⟩
    have hl : (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := Fin.ext rfl
    rw [hl, hUlast, Finset.card_univ]
    exact ht
  let idx (t : Fin (Fintype.card X + 1)) (ht : t.val < Fintype.card X) : Fin (m + 1) :=
    ⟨Nat.find (hex t ht), (Nat.find_spec (hex t ht)).1⟩
  have hidx_hi : ∀ (t : Fin (Fintype.card X + 1)) (ht : t.val < Fintype.card X),
      t.val < (U (idx t ht).succ).card := fun t ht => (Nat.find_spec (hex t ht)).2
  have hidx_lo : ∀ (t : Fin (Fintype.card X + 1)) (ht : t.val < Fintype.card X),
      (U (idx t ht).castSucc).card ≤ t.val := by
    intro t ht
    by_cases h0 : (idx t ht).val = 0
    · have h0' : (idx t ht).castSucc = 0 := Fin.ext h0
      rw [h0', hU0, Finset.card_empty]
      exact Nat.zero_le _
    · by_contra hgt
      push Not at hgt
      have hprev_lt : (idx t ht).val - 1 < Nat.find (hex t ht) := by
        dsimp only [idx] at h0 ⊢; omega
      have hsucc : (⟨(idx t ht).val - 1 + 1, by have := (idx t ht).isLt; omega⟩ : Fin (m + 2)) =
          (idx t ht).castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
      exact Nat.find_min (hex t ht) hprev_lt ⟨by have := (idx t ht).isLt; omega, hsucc.symm ▸ hgt⟩
  let C : Fin (Fintype.card X + 1) → Finset X := fun t =>
    if ht : t.val < Fintype.card X then
      stepChainAt (U (idx t ht).castSucc) (U (idx t ht).succ)
        (t.val - (U (idx t ht).castSucc).card)
    else
      Finset.univ
  have hC_step : ∀ t : Fin (Fintype.card X + 1),
      ∃ j : Fin (m + 1), C t ∈ stepChain (U j.castSucc) (U j.succ) := by
    intro t
    by_cases ht : t.val < Fintype.card X
    · refine ⟨idx t ht, ?_⟩
      simp only [C, ht, ↓reduceDIte]
      apply stepChainAt_mem
      have hlo := hidx_lo t ht
      have hhi := hidx_hi t ht
      rw [Finset.card_sdiff_of_subset (hU_mono (idx t ht))]
      omega
    · refine ⟨Fin.last m, ?_⟩
      simp only [C, ht, ↓reduceDIte]
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
      have hEq : Finset.univ = stepChainAt (U (Fin.last m).castSucc) (U (Fin.last m).succ)
          (U (Fin.last m).succ \ U (Fin.last m).castSucc).card := by
        rw [stepChainAt_last (hU_mono _), hlast, hUlast]
      rw [hEq]
      exact stepChainAt_mem _ _ le_rfl
  refine ⟨C, ⟨fun t => ?_, fun t => ?_, fun t₁ t₂ hle => ?_⟩, fun t => ?_⟩
  · obtain ⟨j, hj⟩ := hC_step t
    exact h𝒳 j hj
  · by_cases ht : t.val < Fintype.card X
    · simp only [C, ht, ↓reduceDIte]
      have hlo := hidx_lo t ht
      have hhi := hidx_hi t ht
      rw [card_stepChainAt _ _ (by rw [Finset.card_sdiff_of_subset (hU_mono _)]; omega)]
      omega
    · simp only [C, ht, ↓reduceDIte, Finset.card_univ]
      have := t.isLt; omega
  · by_cases ht2 : t₂.val < Fintype.card X
    · have ht1 : t₁.val < Fintype.card X := lt_of_le_of_lt hle ht2
      simp only [C, ht1, ht2, ↓reduceDIte]
      have hj_le : idx t₁ ht1 ≤ idx t₂ ht2 :=
        Nat.find_min' (hex t₁ ht1) ⟨(idx t₂ ht2).isLt, lt_of_le_of_lt hle (hidx_hi t₂ ht2)⟩
      rcases eq_or_lt_of_le hj_le with heq | hlt
      · rw [heq]
        exact stepChainAt_mono _ _ (Nat.sub_le_sub_right hle _)
      · have hsub1 := stepChainAt_subset_right (hU_mono (idx t₁ ht1))
          (t₁.val - (U (idx t₁ ht1).castSucc).card)
        have hsub2 : U (idx t₁ ht1).succ ⊆ U (idx t₂ ht2).castSucc :=
          hU_mono' (by change (idx t₁ ht1).val + 1 ≤ (idx t₂ ht2).val; exact hlt)
        have hsub3 := stepChainAt_subset_left (U (idx t₂ ht2).castSucc) (U (idx t₂ ht2).succ)
          (t₂.val - (U (idx t₂ ht2).castSucc).card)
        exact hsub1.trans (hsub2.trans hsub3)
    · simp only [C, ht2, ↓reduceDIte]
      exact Finset.subset_univ _
  · obtain ⟨j, hj⟩ := hC_step t
    exact hbal j (C t) hj

end StepChain

/-! ### 2. Theorem 28 (First Part of Theorem 3) and Combined Theorem 3 -/

section Theorem28

private theorem evalFromTo_eq_evalFromToRestrict_true {X F : Type*} [Fintype X] [CommSemiring F]
    (A : MlABP X F) (u v : Fin A.size) :
    A.evalFromTo u v = A.evalFromToRestrict (fun _ _ => true) u v := by
  induction v using A.wf_edge.induction with
  | h v ih =>
    rw [A.evalFromTo_eq, A.evalFromToRestrict_eq]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : A.edge w v = true
    · simp only [hw, and_self, ↓reduceIte, ih w hw]
    · simp [hw]

private theorem rank_coeffMatrix_sum_le {X F ι : Type*} [Fintype X] [Field F]
    (f : X → Bool) (s : Finset ι) (P : ι → MvPolynomial X F) :
    (coeffMatrix f (∑ i ∈ s, P i)).rank ≤ ∑ i ∈ s, (coeffMatrix f (P i)).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffMatrix_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coeffMatrix_add]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem rank_coeffMatrix_list_sum_le {X F : Type*} [Fintype X] [Field F]
    (f : X → Bool) (L : List (MvPolynomial X F)) :
    (coeffMatrix f L.sum).rank ≤ (L.map fun P => (coeffMatrix f P).rank).sum := by
  induction L with
  | nil => simp [coeffMatrix_zero]
  | cons P Ps ih =>
    simp only [List.sum_cons, List.map_cons, coeffMatrix_add]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem natAbs_partSum_le_half_of_isBalanced {X : Type*} [Fintype X]
    {f : X → Bool} (hf : IsBalanced f) (S : Finset X) :
    (partSum f S).natAbs ≤ Fintype.card X / 2 := by
  classical
  have h1 : (S.filter fun x => f x = true).card ≤ Fintype.card X / 2 := by
    have hle := Finset.card_le_card
      (Finset.filter_subset_filter (fun x => f x = true) (Finset.subset_univ S))
    have hbal := (isBalanced_iff_card_filter f).mp hf
    omega
  have h2 : (S.filter fun x => f x = false).card ≤ Fintype.card X / 2 := by
    have hle := Finset.card_le_card
      (Finset.filter_subset_filter (fun x => f x = false) (Finset.subset_univ S))
    have hbal := (isBalanced_iff_card_false f).mp hf
    omega
  have hsum : (S.filter fun x => f x = true).card + (S.filter fun x => f x = false).card =
      S.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => f x = true)
    have hne : (S.filter fun x => ¬ f x = true) = (S.filter fun x => f x = false) := by
      ext x; simp
    rwa [hne] at h
  have hps := partSum_eq_two_mul_filter_sub_card f S
  omega

private theorem dagPath_transGen {V : Type*} {edge : V → V → Bool} {p : List V}
    (hp : IsDagPath edge p) :
    ∀ (k : ℕ) (hk0 : 0 < k) (hk : k < p.length),
      Relation.TransGen (fun a b => edge a b = true) p[0] p[k] := by
  intro k
  induction k with
  | zero => intro hk0; omega
  | succ k ih =>
    intro _ hk
    by_cases hk0 : k = 0
    · subst hk0
      exact Relation.TransGen.single (hp.2 0 hk)
    · exact (ih (by omega) (by omega)).tail (hp.2 k hk)

/-- In any acyclic mlABP, `varsTo src = ∅`. -/
theorem MlABP.varsTo_src_eq_empty {X F : Type*} [Fintype X] [CommSemiring F] (A : MlABP X F) :
    A.varsTo A.src = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨p, hp, hph, hpl, i, hi, _⟩
  have hplen : 0 < p.length := by omega
  have hp0 : p[0] = A.src := by
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hph; rfl
  have hplast : p[p.length - 1] = A.src := by
    obtain ⟨a, rfl⟩ := List.getLast?_eq_some_iff.mp hpl; simp
  have htg := dagPath_transGen hp (p.length - 1) (by omega) (by omega)
  rw [hp0, hplast] at htg
  exact A.acyclic A.src htg

/-- Helper: extract a list of vertices witnessing a `ReflTransGen` reachability proof. -/
private theorem exists_list_of_reflTransGen {V : Type*} {R : V → V → Prop} {u v : V}
    (h : Relation.ReflTransGen R u v) :
    ∃ (m : ℕ) (vs : Fin (m + 1) → V),
      vs 0 = u ∧ vs (Fin.last m) = v ∧ ∀ j : Fin m, R (vs j.castSucc) (vs j.succ) := by
  induction h with
  | refl => exact ⟨0, fun _ => u, rfl, rfl, fun j => Fin.elim0 j⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, vs, h0, hlast, hstep⟩ := ih
    refine ⟨m + 1, fun j => if h : j.val ≤ m then vs ⟨j.val, by omega⟩ else c, ?_, ?_, ?_⟩
    · simp [h0]
    · simp [Fin.last]
    · intro j
      by_cases hj : j.val < m
      · have hj1 : j.val ≤ m := by omega
        have hj2 : j.val + 1 ≤ m := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
        exact hstep ⟨j.val, hj⟩
      · have hjm : j.val = m := by have := j.isLt; omega
        have hj1 : j.val ≤ m := by omega
        have hj2 : ¬ j.val + 1 ≤ m := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
        have hlast' : vs ⟨j.val, by omega⟩ = b := by
          have : (⟨j.val, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hjm
          rw [this, hlast]
        rw [hlast']
        exact hbc

/-- **Theorem 28 (First part of Theorem 3)**: Let `X` be a finite variable set of size `n ≥ 2`,
`ε ∈ (0, 1]`, and let `A` be any syntactically multilinear ABP of size `s ≥ n` over a field `F`
computing a `(p, ε)`-almost full-rank polynomial. Then there exists a
`(p, 6 ln(s n / ε))`-balanced-chain set system `𝒳` over `X` of size at most `3 s² n`. -/
theorem theorem28_balanced_chain_from_mlabp {X F : Type*} [Fintype X] [DecidableEq X] [Field F]
    (hn : 2 ≤ Fintype.card X)
    {p ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (A : MlABP X F) (hs : Fintype.card X ≤ A.size)
    (hfull : IsAlmostFullRank p ε A.eval) :
    ∃ (𝒳 : Finset (Finset X)) (k : ℕ),
      𝒳.card ≤ 3 * A.size ^ 2 * Fintype.card X ∧
      (k : ℝ) ≤ 6 * Real.log ((A.size : ℝ) * (Fintype.card X : ℝ) / ε) ∧
      IsAvgBalancedChain p (k : ℝ) 𝒳 := by
  classical
  set n := Fintype.card X
  set s := A.size
  have hs_ge2 : 2 ≤ s := le_trans hn hs
  -- Finset version of `A.varsTo v`.
  let Vset (v : Fin s) : Finset X := (A.varsTo v).toFinset
  have hVset_coe : ∀ v, (Vset v : Set X) = A.varsTo v := fun v => Set.coe_toFinset _
  have hVset_src : Vset A.src = ∅ := by
    ext x; simp [Vset, A.varsTo_src_eq_empty]
  have hVset_mono : ∀ {u v : Fin s},
      Relation.ReflTransGen (fun a b => A.edge a b = true) A.src u →
      A.edge u v = true → Vset u ⊆ Vset v := by
    intro u v hreach huv x hx
    simp only [Vset, Set.mem_toFinset] at hx ⊢
    exact (A.varsTo_edge_mono huv hreach).1 hx
  -- Build `𝒳` as the union of step-chains over all ordered vertex pairs plus `Vset snk → univ`.
  let pairChain (e : Fin s × Fin s) : Finset (Finset X) :=
    if Relation.ReflTransGen (fun a b => A.edge a b = true) A.src e.1 ∧ A.edge e.1 e.2 = true then
      stepChain (Vset e.1) (Vset e.2)
    else ∅
  let tailChain : Finset (Finset X) := stepChain (Vset A.snk) Finset.univ
  let 𝒳 : Finset (Finset X) :=
    ((Finset.univ : Finset (Fin s × Fin s)).biUnion pairChain) ∪ tailChain
  have h𝒳_card : 𝒳.card ≤ 3 * s ^ 2 * n := by
    have hpair_le : ∀ e : Fin s × Fin s, (pairChain e).card ≤ n + 1 := by
      intro e
      simp only [pairChain]
      split_ifs
      · exact (card_stepChain_le _ _).trans (by
          have h1 : (Vset e.2 \ Vset e.1).card ≤ n :=
            (Finset.card_le_univ _).trans_eq rfl
          omega)
      · simp
    have htail_le : tailChain.card ≤ n + 1 :=
      (card_stepChain_le _ _).trans (by
        have h1 : (Finset.univ \ Vset A.snk).card ≤ n := (Finset.card_le_univ _).trans_eq rfl
        omega)
    have hbi : ((Finset.univ : Finset (Fin s × Fin s)).biUnion pairChain).card ≤
        s ^ 2 * (n + 1) := by
      calc _ ≤ ∑ e : Fin s × Fin s, (pairChain e).card := Finset.card_biUnion_le
        _ ≤ ∑ _e : Fin s × Fin s, (n + 1) := Finset.sum_le_sum fun e _ => hpair_le e
        _ = s ^ 2 * (n + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              smul_eq_mul, sq]
    calc 𝒳.card
        ≤ ((Finset.univ : Finset (Fin s × Fin s)).biUnion pairChain).card + tailChain.card :=
          Finset.card_union_le _ _
      _ ≤ s ^ 2 * (n + 1) + (n + 1) := Nat.add_le_add hbi htail_le
      _ = (s ^ 2 + 1) * (n + 1) := by ring
      _ ≤ 3 * s ^ 2 * n := by nlinarith
  -- Choose threshold `k = Nat.clog 2 (Nat.ceil (2 s² / ε)) + 1`.
  let M : ℕ := Nat.ceil (2 * (s : ℝ) ^ 2 / ε)
  let k : ℕ := Nat.clog 2 M + 1
  have hM_ge2 : 2 ≤ M := by
    have h8 : (8 : ℝ) ≤ 2 * (s : ℝ) ^ 2 / ε := by
      rw [le_div_iff₀ hε0]
      have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
      nlinarith
    have : (2 : ℝ) ≤ (M : ℝ) := le_trans (by norm_num) (h8.trans (Nat.le_ceil _))
    exact_mod_cast this
  have h2pow_k : 4 * (s : ℝ) ^ 2 / ε ≤ (2 : ℝ) ^ k := by
    have h1 : (M : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 M) := by
      exact_mod_cast Nat.le_pow_clog (by decide) M
    have h2 : 2 * (s : ℝ) ^ 2 / ε ≤ (M : ℝ) := Nat.le_ceil _
    have hk_pow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (Nat.clog 2 M) := by
      simp only [k, pow_succ']
    have h4eq : 4 * (s : ℝ) ^ 2 / ε = 2 * (2 * (s : ℝ) ^ 2 / ε) := by ring
    rw [hk_pow]
    linarith
  -- Upper bound `k ≤ 6 * log (s * n / ε)`.
  have hk_log : (k : ℝ) ≤ 6 * Real.log ((s : ℝ) * (n : ℝ) / ε) := by
    set Xr : ℝ := (s : ℝ) * (n : ℝ) / ε
    have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hXr_ge4 : (4 : ℝ) ≤ Xr := by
      simp only [Xr]; rw [le_div_iff₀ hε0]; nlinarith
    have hM_lt_Xr2 : (M : ℝ) ≤ Xr ^ 2 := by
      have h1 : (M : ℝ) < 2 * (s : ℝ) ^ 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 2 * (s : ℝ) ^ 2 / ε + 1 ≤ 4 * (s : ℝ) ^ 2 / ε := by
        have h4 : (1 : ℝ) ≤ 2 * (s : ℝ) ^ 2 / ε := by
          rw [le_div_iff₀ hε0]; nlinarith
        have h4eq : 4 * (s : ℝ) ^ 2 / ε = 2 * (2 * (s : ℝ) ^ 2 / ε) := by ring
        linarith
      have h3 : 4 * (s : ℝ) ^ 2 / ε ≤ Xr ^ 2 := by
        simp only [Xr]
        rw [div_pow, div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]
        have : 4 * (s : ℝ) ^ 2 * ε ^ 2 ≤ ((s : ℝ) * (n : ℝ)) ^ 2 * ε := by
          have h4n : 4 * (s : ℝ) ^ 2 ≤ ((s : ℝ) * (n : ℝ)) ^ 2 := by
            have hn4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
            rw [mul_pow]; nlinarith [sq_nonneg (s : ℝ)]
          have hεsq : ε ^ 2 ≤ ε := by nlinarith
          calc 4 * (s : ℝ) ^ 2 * ε ^ 2
              ≤ ((s : ℝ) * (n : ℝ)) ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_right h4n (sq_nonneg ε)
            _ ≤ ((s : ℝ) * (n : ℝ)) ^ 2 * ε := mul_le_mul_of_nonneg_left hεsq (sq_nonneg _)
        linarith
      linarith
    have hclog_pos : 1 ≤ Nat.clog 2 M := by
      have : Nat.clog 2 2 ≤ Nat.clog 2 M := Nat.clog_mono_right 2 hM_ge2
      have h2 : Nat.clog 2 2 = 1 := by decide
      omega
    have hpow_lt : (2 : ℝ) ^ (Nat.clog 2 M - 1) < (M : ℝ) := by
      have hlt := Nat.pow_pred_clog_lt_self (b := 2) (show 1 < M by omega)
      exact_mod_cast hlt
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlog_step : ((Nat.clog 2 M - 1 : ℕ) : ℝ) * Real.log 2 < 2 * Real.log Xr := by
      have h1 := Real.log_lt_log (by positivity) (lt_of_lt_of_le hpow_lt hM_lt_Xr2)
      rw [Real.log_pow, Real.log_pow] at h1
      simpa using h1
    have hlog_Xr_ge1 : (1 : ℝ) ≤ Real.log Xr := by
      have h1 : Real.log 4 ≤ Real.log Xr := Real.log_le_log (by norm_num) hXr_ge4
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      linarith
    have hk_eq : (k : ℝ) = ((Nat.clog 2 M - 1 : ℕ) : ℝ) + 2 := by
      have hnat : k = (Nat.clog 2 M - 1) + 2 := by omega
      exact_mod_cast hnat
    have hclog_le : ((Nat.clog 2 M - 1 : ℕ) : ℝ) ≤ 4 * Real.log Xr := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 M - 1)]
    linarith
  -- Main contrapositive: any balanced `f` with `¬ HasBalancedChain 𝒳 f k` has low rank.
  have hlow_rank : ∀ f : X → Bool, IsBalanced f → ¬ HasBalancedChain 𝒳 f k →
      ((coeffMatrix f A.eval).rank : ℝ) < ε * (2 : ℝ) ^ (n / 2) := by
    intro f hf hnotbal
    -- Helper: if `S` has `k + 1 ≤ |f(S)|`, then `2 * 2^(n/2 - |f(S)|) ≤ (ε / (2 s²)) * 2^(n/2)`.
    have hterm_bound : ∀ S : Finset X, k < (partSum f S).natAbs →
        2 * ((2 : ℝ) ^ (n / 2 - (partSum f S).natAbs)) ≤
          (ε / (2 * (s : ℝ) ^ 2)) * (2 : ℝ) ^ (n / 2) := by
      intro S hSk
      have hle_half : (partSum f S).natAbs ≤ n / 2 := natAbs_partSum_le_half_of_isBalanced hf S
      have hk1_le : k + 1 ≤ n / 2 := by omega
      have hpow_le : (2 : ℝ) ^ (n / 2 - (partSum f S).natAbs) ≤ (2 : ℝ) ^ (n / 2 - (k + 1)) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
      have hpow_eq : 2 * (2 : ℝ) ^ (n / 2 - (k + 1)) = (2 : ℝ) ^ (n / 2) / (2 : ℝ) ^ k := by
        rw [eq_div_iff (by positivity)]
        calc 2 * (2 : ℝ) ^ (n / 2 - (k + 1)) * (2 : ℝ) ^ k
            = (2 : ℝ) ^ (n / 2 - (k + 1)) * (2 : ℝ) ^ (k + 1) := by rw [pow_succ']; ring
          _ = (2 : ℝ) ^ (n / 2) := by rw [← pow_add, Nat.sub_add_cancel hk1_le]
      have hinv : (1 : ℝ) / (2 : ℝ) ^ k ≤ ε / (4 * (s : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h := (div_le_iff₀ hε0).mp h2pow_k
        linarith
      calc 2 * (2 : ℝ) ^ (n / 2 - (partSum f S).natAbs)
          ≤ 2 * (2 : ℝ) ^ (n / 2 - (k + 1)) := by linarith
        _ = (2 : ℝ) ^ (n / 2) * (1 / (2 : ℝ) ^ k) := by rw [hpow_eq]; ring
        _ ≤ (2 : ℝ) ^ (n / 2) * (ε / (4 * (s : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ ≤ (ε / (2 * (s : ℝ) ^ 2)) * (2 : ℝ) ^ (n / 2) := by
            have hpos : (0 : ℝ) ≤ ε * (2 : ℝ) ^ (n / 2) / (4 * (s : ℝ) ^ 2) := by positivity
            have hr1 : (2 : ℝ) ^ (n / 2) * (ε / (4 * (s : ℝ) ^ 2)) =
                ε * (2 : ℝ) ^ (n / 2) / (4 * (s : ℝ) ^ 2) := by ring
            have hr2 : (ε / (2 * (s : ℝ) ^ 2)) * (2 : ℝ) ^ (n / 2) =
                2 * (ε * (2 : ℝ) ^ (n / 2) / (4 * (s : ℝ) ^ 2)) := by ring
            linarith
    by_cases htail_bad : ∃ S ∈ tailChain, k < (partSum f S).natAbs
    · -- Case A: some set `S` between `Vset snk` and `univ` is unbalanced.
      obtain ⟨S, hS_mem, hSk⟩ := htail_bad
      have hsub : Vset A.snk ⊆ S := (mem_stepChain_between (Finset.subset_univ _) hS_mem).1
      have hP : A.eval ∈ MvPolynomial.supported F (S : Set X) := by
        have h1 : A.eval ∈ MvPolynomial.supported F (A.varsTo A.snk) := by
          rw [MlABP.eval_eq_evalFromTo, evalFromTo_eq_evalFromToRestrict_true]
          exact A.evalFromToRestrict_mem_supported_varsTo (fun _ _ => true) A.snk
        rw [← hVset_coe A.snk] at h1
        exact MvPolynomial.supported_mono (Finset.coe_subset.mpr hsub) h1
      have hQ : (1 : MvPolynomial X F) ∈ MvPolynomial.supported F ((Sᶜ : Finset X) : Set X) :=
        Subalgebra.one_mem _
      have hrk : (coeffMatrix f A.eval).rank ≤ 2 ^ (n / 2 - (partSum f S).natAbs) := by
        have h := rank_coeffMatrix_mul_le_of_isBalanced hf S hP hQ
        rwa [mul_one] at h
      have hrkR : ((coeffMatrix f A.eval).rank : ℝ) ≤
          (2 : ℝ) ^ (n / 2 - (partSum f S).natAbs) := by exact_mod_cast hrk
      have htb := hterm_bound S hSk
      have h1 : (ε / (2 * (s : ℝ) ^ 2)) * (2 : ℝ) ^ (n / 2) < ε * (2 : ℝ) ^ (n / 2) := by
        have hlt : ε / (2 * (s : ℝ) ^ 2) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
          have hs4 : (4 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
          nlinarith
        exact mul_lt_mul_of_pos_right hlt (by positivity)
      linarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (n / 2 - (partSum f S).natAbs)]
    · -- Case B: every set in `tailChain` is `k`-balanced. Cut along first bad edge!
      push Not at htail_bad
      let bad (u v : Fin s) : Bool :=
        decide (Relation.ReflTransGen (fun a b => A.edge a b = true) A.src u ∧
          A.edge u v = true ∧ ∃ S ∈ stepChain (Vset u) (Vset v), k < (partSum f S).natAbs)
      have hno_good_path :
          ¬ Relation.ReflTransGen (fun a b => A.edge a b = true ∧ (!bad a b) = true)
            A.src A.snk := by
        intro hreach
        obtain ⟨m, vs, hvs0, hvslast, hvs_step⟩ := exists_list_of_reflTransGen hreach
        -- Every `vs j` is reachable from `A.src` in `A`.
        have hvs_reach : ∀ j : Fin (m + 1),
            Relation.ReflTransGen (fun a b => A.edge a b = true) A.src (vs j) := by
          intro j
          have aux : ∀ r : ℕ, ∀ hr : r < m + 1,
              Relation.ReflTransGen (fun a b => A.edge a b = true) A.src (vs ⟨r, hr⟩) := by
            intro r; induction r with
            | zero =>
              intro hr
              have : (⟨0, hr⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
              rw [this, hvs0]
            | succ r ih =>
              intro hr
              have hst := (hvs_step ⟨r, by omega⟩).1
              exact (ih (by omega)).tail hst
          exact aux j.val j.isLt
        -- Build the `(m + 2)`-step finset chain `∅ = Vset (vs 0) ⊆ … ⊆ Vset (vs m) ⊆ univ`.
        let U : Fin (m + 2) → Finset X := fun j =>
          if hj : j.val ≤ m then Vset (vs ⟨j.val, by omega⟩) else Finset.univ
        have hU0 : U 0 = ∅ := by simp [U, hvs0, hVset_src]
        have hUlast : U (Fin.last (m + 1)) = Finset.univ := by simp [U, Fin.last]
        have hU_mono : ∀ j : Fin (m + 1), U j.castSucc ⊆ U j.succ := by
          intro j
          by_cases hj : j.val < m
          · have hj1 : j.val ≤ m := by omega
            have hj2 : j.val + 1 ≤ m := by omega
            simp only [U, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
            exact hVset_mono (hvs_reach ⟨j.val, by omega⟩) (hvs_step ⟨j.val, hj⟩).1
          · have hj1 : j.val ≤ m := by omega
            have hj2 : ¬ j.val + 1 ≤ m := by omega
            simp only [U, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
            exact Finset.subset_univ _
        have hU_in_𝒳 : ∀ j : Fin (m + 1), stepChain (U j.castSucc) (U j.succ) ⊆ 𝒳 := by
          intro j
          by_cases hj : j.val < m
          · have hj1 : j.val ≤ m := by omega
            have hj2 : j.val + 1 ≤ m := by omega
            simp only [U, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
            let e : Fin s × Fin s := (vs ⟨j.val, by omega⟩, vs ⟨j.val + 1, by omega⟩)
            have he_eq : pairChain e = stepChain (Vset e.1) (Vset e.2) := by
              have h1 : Relation.ReflTransGen (fun a b => A.edge a b = true) A.src e.1 :=
                hvs_reach ⟨j.val, by omega⟩
              have h2 : A.edge e.1 e.2 = true := (hvs_step ⟨j.val, hj⟩).1
              simp only [pairChain, h1, h2, and_self, ↓reduceIte]
            exact (he_eq ▸ Finset.subset_biUnion_of_mem pairChain (Finset.mem_univ e)).trans
              Finset.subset_union_left
          · have hjm : j.val = m := by have := j.isLt; omega
            have hj1 : j.val ≤ m := by omega
            have hj2 : ¬ j.val + 1 ≤ m := by omega
            simp only [U, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
            have hsnk : vs ⟨j.val, by omega⟩ = A.snk := by
              have : (⟨j.val, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hjm
              rw [this, hvslast]
            rw [hsnk]
            exact Finset.subset_union_right
        have hU_bal : ∀ j : Fin (m + 1), ∀ S ∈ stepChain (U j.castSucc) (U j.succ),
            (partSum f S).natAbs ≤ k := by
          intro j S hS
          by_cases hj : j.val < m
          · have hj1 : j.val ≤ m := by omega
            have hj2 : j.val + 1 ≤ m := by omega
            simp only [U, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte] at hS
            have hnb := (hvs_step ⟨j.val, hj⟩).2
            have hbf : bad (vs ⟨j.val, by omega⟩) (vs ⟨j.val + 1, by omega⟩) = false := by
              simpa using hnb
            simp only [bad, decide_eq_false_iff_not, not_and, not_exists, not_lt] at hbf
            exact hbf (hvs_reach ⟨j.val, by omega⟩) (hvs_step ⟨j.val, hj⟩).1 S hS
          · have hjm : j.val = m := by have := j.isLt; omega
            have hj1 : j.val ≤ m := by omega
            have hj2 : ¬ j.val + 1 ≤ m := by omega
            simp only [U, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte] at hS
            have hsnk : vs ⟨j.val, by omega⟩ = A.snk := by
              have : (⟨j.val, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hjm
              rw [this, hvslast]
            rw [hsnk] at hS
            exact htail_bad S hS
        exact hnotbal (exists_maximalChain_of_finset_chain U hU0 hUlast hU_mono hU_in_𝒳 hU_bal)
      -- Apply first-bad-edge decomposition and bound each bad edge term.
      have hdecomp := A.evalFromTo_eq_sum_first_bad_edge bad A.src A.snk
      have hzero_good := A.evalFromToRestrict_eq_zero_of_no_path (fun a b => !bad a b) hno_good_path
      rw [hzero_good, zero_add] at hdecomp
      change ((coeffMatrix f (A.evalFromTo A.src A.snk)).rank : ℝ) < ε * (2 : ℝ) ^ (n / 2)
      rw [hdecomp]
      have hterm_rk : ∀ a b : Fin s,
          ((coeffMatrix f (if A.edge a b = true ∧ bad a b = true then
            A.evalFromToRestrict (fun x y => !bad x y) A.src a *
              (A.label a b).toMvPolynomial * A.evalFromTo b A.snk else 0)).rank : ℝ) ≤
            (ε / (2 * (s : ℝ) ^ 2)) * (2 : ℝ) ^ (n / 2) := by
        intro a b
        by_cases hab : A.edge a b = true ∧ bad a b = true
        · simp only [hab, and_self, ↓reduceIte]
          have hbad_spec := of_decide_eq_true hab.2
          obtain ⟨hreach_a, h_eab, S, hS_mem, hSk⟩ := hbad_spec
          have hsub_ab : Vset a ⊆ Vset b := hVset_mono hreach_a h_eab
          obtain ⟨haS, hSb⟩ := mem_stepChain_between hsub_ab hS_mem
          have hpref_supp : A.evalFromToRestrict (fun x y => !bad x y) A.src a ∈
              MvPolynomial.supported F (S : Set X) := by
            have h1 := A.evalFromToRestrict_mem_supported_varsTo (fun x y => !bad x y) a
            rw [← hVset_coe a] at h1
            exact MvPolynomial.supported_mono (Finset.coe_subset.mpr haS) h1
          have hsuff_supp : A.evalFromTo b A.snk ∈
              MvPolynomial.supported F ((Sᶜ : Finset X) : Set X) := by
            have h1 := A.evalFromTo_mem_supported_varsFrom b
            have hdisj := A.disjoint_varsTo_varsFrom b
            refine MvPolynomial.supported_mono (fun x hx => ?_) h1
            simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe]
            intro hxS
            have hxb : x ∈ A.varsTo b := by
              rw [← hVset_coe b]; exact Finset.mem_coe.mpr (hSb hxS)
            exact Set.disjoint_left.mp hdisj hxb hx
          obtain ⟨pL, qR, hpL, hqR, hsplit⟩ := (A.label a b).split_supported S
          set P₁ := (A.evalFromToRestrict (fun x y => !bad x y) A.src a * pL) *
            A.evalFromTo b A.snk
          set P₂ := A.evalFromToRestrict (fun x y => !bad x y) A.src a *
            (qR * A.evalFromTo b A.snk)
          have hrew : A.evalFromToRestrict (fun x y => !bad x y) A.src a *
                (A.label a b).toMvPolynomial * A.evalFromTo b A.snk = P₁ + P₂ := by
            simp only [P₁, P₂]; rw [hsplit]; ring
          rw [hrew, coeffMatrix_add]
          have hr1 : (coeffMatrix f P₁).rank ≤ 2 ^ (n / 2 - (partSum f S).natAbs) :=
            rank_coeffMatrix_mul_le_of_isBalanced hf S
              (Subalgebra.mul_mem _ hpref_supp hpL) hsuff_supp
          have hr2 : (coeffMatrix f P₂).rank ≤ 2 ^ (n / 2 - (partSum f S).natAbs) :=
            rank_coeffMatrix_mul_le_of_isBalanced hf S
              hpref_supp (Subalgebra.mul_mem _ hqR hsuff_supp)
          have hle_nat : (coeffMatrix f P₁ + coeffMatrix f P₂).rank ≤
              2 * 2 ^ (n / 2 - (partSum f S).natAbs) := by
            have hadd := Matrix.rank_add_le (coeffMatrix f P₁) (coeffMatrix f P₂)
            omega
          have hle_R : ((coeffMatrix f P₁ + coeffMatrix f P₂).rank : ℝ) ≤
              2 * (2 : ℝ) ^ (n / 2 - (partSum f S).natAbs) := by exact_mod_cast hle_nat
          exact hle_R.trans (hterm_bound S hSk)
        · simp only [hab, ↓reduceIte, coeffMatrix_zero, Matrix.rank_zero, Nat.cast_zero]
          positivity
      let sumP : MvPolynomial X F :=
        ∑ a : Fin s, ∑ b : Fin s, if A.edge a b = true ∧ bad a b = true then
          A.evalFromToRestrict (fun x y => !bad x y) A.src a *
            (A.label a b).toMvPolynomial * A.evalFromTo b A.snk else 0
      have hsum_rk : ((coeffMatrix f sumP).rank : ℝ) ≤
          ∑ a : Fin s, ∑ b : Fin s, (ε / (2 * (s : ℝ) ^ 2)) * (2 : ℝ) ^ (n / 2) := by
        have hnat1 : (coeffMatrix f sumP).rank ≤ ∑ a : Fin s,
            (coeffMatrix f (∑ b : Fin s, if A.edge a b = true ∧ bad a b = true then
              A.evalFromToRestrict (fun x y => !bad x y) A.src a *
                (A.label a b).toMvPolynomial * A.evalFromTo b A.snk else 0)).rank :=
          rank_coeffMatrix_sum_le f Finset.univ _
        have hnat2 : ∀ a : Fin s,
            (coeffMatrix f (∑ b : Fin s, if A.edge a b = true ∧ bad a b = true then
              A.evalFromToRestrict (fun x y => !bad x y) A.src a *
                (A.label a b).toMvPolynomial * A.evalFromTo b A.snk else 0)).rank ≤
            ∑ b : Fin s, (coeffMatrix f (if A.edge a b = true ∧ bad a b = true then
              A.evalFromToRestrict (fun x y => !bad x y) A.src a *
                (A.label a b).toMvPolynomial * A.evalFromTo b A.snk else 0)).rank :=
          fun a => rank_coeffMatrix_sum_le f Finset.univ _
        have hnat : (coeffMatrix f sumP).rank ≤
            ∑ a : Fin s, ∑ b : Fin s, (coeffMatrix f (if A.edge a b = true ∧ bad a b = true then
              A.evalFromToRestrict (fun x y => !bad x y) A.src a *
                (A.label a b).toMvPolynomial * A.evalFromTo b A.snk else 0)).rank :=
          hnat1.trans (Finset.sum_le_sum fun a _ => hnat2 a)
        have hR : ((coeffMatrix f sumP).rank : ℝ) ≤
            ∑ a : Fin s, ∑ b : Fin s, ((coeffMatrix f (if A.edge a b = true ∧ bad a b = true then
              A.evalFromToRestrict (fun x y => !bad x y) A.src a *
                (A.label a b).toMvPolynomial * A.evalFromTo b A.snk else 0)).rank : ℝ) := by
          exact_mod_cast hnat
        exact hR.trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm_rk a b)
      have heval_sum : (∑ _a : Fin s, ∑ _b : Fin s,
            (ε / (2 * (s : ℝ) ^ 2)) * (2 : ℝ) ^ (n / 2)) =
          (ε / 2) * (2 : ℝ) ^ (n / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hs0 : (s : ℝ) ≠ 0 := by positivity
        field_simp
      rw [heval_sum] at hsum_rk
      have hpos : (0 : ℝ) < ε * (2 : ℝ) ^ (n / 2) := by positivity
      linarith
  -- Deduce `IsAvgBalancedChain p (k : ℝ) 𝒳` from `hfull` and `hlow_rank`.
  refine ⟨𝒳, k, h𝒳_card, hk_log, ?_⟩
  rw [isAvgBalancedChain_iff]
  have hprob_mono : balancedProb X (fun f =>
        ε * (2 : ℝ) ^ (n / 2) ≤ ((coeffMatrix f A.eval).rank : ℝ)) ≤
      balancedProb X (fun f => HasBalancedChainReal 𝒳 f (k : ℝ)) := by
    rw [balancedProb_eq_div, balancedProb_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Nat.cast_le.mpr (Finset.card_le_card fun f hf => ?_)
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨hf.1, ?_⟩
    rw [hasBalancedChainReal_natCast_iff]
    by_contra hnot
    have hlt := hlow_rank f (mem_balancedPartitions.mp hf.1) hnot
    linarith [hf.2]
  exact hfull.2.trans hprob_mono

/-- **Theorem 3 (Two-way equivalence between full-rank mlABPs and balanced-chain set systems)**:
1. Any mlABP of size `s ≥ n` over any field `F` computing a full-rank `n`-variate polynomial
   (even `n ≥ 2`) yields an `O(log(s n))`-balanced-chain set system of size at most `3 s² n`.
2. Conversely, any `l`-balanced-chain set system `𝒳` over even `X` yields over any infinite field
   `F` a full-rank polynomial computed by an mlABP of size at most `|𝒳| · ∑_{j ≤ l} C(n, j)`. -/
theorem theorem3_mlabp_balanced_chain_equivalence {X F : Type*} [Fintype X]
    [Field F] (heven : Even (Fintype.card X)) (hn : 2 ≤ Fintype.card X) :
    (∀ (A : MlABP X F), Fintype.card X ≤ A.size → IsFullRank A.eval →
      ∃ (𝒳 : Finset (Finset X)) (k : ℕ),
        𝒳.card ≤ 3 * A.size ^ 2 * Fintype.card X ∧
        (k : ℝ) ≤ 6 * Real.log ((A.size : ℝ) * (Fintype.card X : ℝ)) ∧
        IsBalancedChain k 𝒳) ∧
    (∀ [Infinite F] {l : ℕ} {𝒳 : Finset (Finset X)}, IsBalancedChain l 𝒳 →
      ∃ (P : MvPolynomial X F) (A : MlABP X F),
        IsFullRank P ∧
        A.size ≤ 𝒳.card * ∑ j ∈ Finset.range (l + 1), (Fintype.card X).choose j ∧
        A.eval = P) := by
  classical
  constructor
  · intro A hs hfull
    obtain ⟨𝒳, k, hcard, hk_log, havg⟩ :=
      theorem28_balanced_chain_from_mlabp hn (ε := 1) (by norm_num) le_rfl A hs
        (hfull.to_isAlmostFullRank heven)
    refine ⟨𝒳, k, hcard, by simpa using hk_log, ?_⟩
    rw [isBalancedChain_iff]
    intro f hf
    have hprob1 : balancedProb X (fun g => HasBalancedChainReal 𝒳 g (k : ℝ)) = 1 := by
      refine le_antisymm ?_ havg
      rw [balancedProb_eq_div, div_le_one]
      · exact_mod_cast Finset.card_filter_le _ _
      · exact_mod_cast (balancedPartitions_nonempty_of_even heven).card_pos
    rw [balancedProb_eq_div] at hprob1
    have hpos : (0 : ℝ) < (balancedPartitions X).card := by
      exact_mod_cast (balancedPartitions_nonempty_of_even heven).card_pos
    have hcard_eq : ((balancedPartitions X).filter
        (fun g => HasBalancedChainReal 𝒳 g (k : ℝ))).card = (balancedPartitions X).card := by
      exact_mod_cast (div_eq_one_iff_eq hpos.ne').mp hprob1
    have hfilt_eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (le_of_eq hcard_eq.symm)
    have hmem : f ∈ (balancedPartitions X).filter (fun g => HasBalancedChainReal 𝒳 g (k : ℝ)) := by
      rw [hfilt_eq]; exact mem_balancedPartitions.mpr hf
    exact hasBalancedChainReal_natCast_iff.mp (Finset.mem_filter.mp hmem).2
  · intro _ l 𝒳 h𝒳
    exact theorem26_full_rank_mlabp_infinite_field heven h𝒳

end Theorem28

/-! ### 3. Theorem 29 (Corollary 9): `2^{Ω(n^{1/5})}` Lower Bound for `Σ_π mlABP` -/

section Theorem29

private theorem balancedProb_permIntervalSetSystem {X : Type*} [Fintype X] [DecidableEq X]
    (π : Fin (Fintype.card X) ≃ X) (k : ℝ) :
    balancedProb X (fun f => HasBalancedChainReal (permIntervalSetSystem π) f k) =
      balancedProb (Fin (Fintype.card X))
        (fun g => HasBalancedChainReal (intervalSetSystem (Fintype.card X) 1) g k) := by
  classical
  rw [balancedProb_eq_div, balancedProb_eq_div]
  let n := Fintype.card X
  have hden : (balancedPartitions X).card = (balancedPartitions (Fin n)).card := by
    refine Finset.card_bij (fun f _ => f ∘ π)
      (fun f hf => mem_balancedPartitions.mpr ((isBalanced_comp_equiv π).mpr
        (mem_balancedPartitions.mp hf)))
      (fun f₁ _ f₂ _ heq => by
        funext x; simpa using congrFun heq (π.symm x))
      (fun g hg => ⟨g ∘ π.symm, mem_balancedPartitions.mpr (by
        have h1 : (g ∘ π.symm) ∘ π = g := by funext i; simp
        exact (isBalanced_comp_equiv π).mp (h1.symm ▸ mem_balancedPartitions.mp hg)),
        by funext i; simp⟩)
  have hchain_iff : ∀ f : X → Bool,
      HasBalancedChainReal (permIntervalSetSystem π) f k ↔
        HasBalancedChainReal (intervalSetSystem n 1) (f ∘ π) k := by
    intro f
    constructor
    · rintro ⟨C, hC, hCbal⟩
      refine ⟨fun i => (C (i.cast (by simp [n]))).map π.symm.toEmbedding, ⟨fun i => ?_, fun i => ?_,
        fun i j hij => ?_⟩, fun i => ?_⟩
      · have hm := mem_permIntervalSetSystem.mp (hC.1 (i.cast (by simp [n])))
        obtain ⟨I, hI, hIeq⟩ := hm
        have : (C (i.cast (by simp [n]))).map π.symm.toEmbedding = I := by
          rw [← hIeq]; ext y; simp
        dsimp only
        rw [this]
        exact mem_intervalSetSystem_one.mpr hI
      · rw [Finset.card_map, hC.2.1]; rfl
      · exact Finset.map_subset_map.mpr (hC.2.2 _ _ hij)
      · have hps : partSum (f ∘ π) ((C (i.cast (by simp [n]))).map π.symm.toEmbedding) =
            partSum f (C (i.cast (by simp [n]))) := by
          rw [partSum_map]; simp [Function.comp_def]
        rw [hps]; exact hCbal _
    · rintro ⟨C, hC, hCbal⟩
      refine ⟨fun i => (C (i.cast (by simp [n]))).map π.toEmbedding, ⟨fun i => ?_, fun i => ?_,
        fun i j hij => ?_⟩, fun i => ?_⟩
      · exact mem_permIntervalSetSystem.mpr
          ⟨C (i.cast (by simp [n])), mem_intervalSetSystem_one.mp (hC.1 _), rfl⟩
      · rw [Finset.card_map, hC.2.1]; rfl
      · exact Finset.map_subset_map.mpr (hC.2.2 _ _ hij)
      · have hps : partSum f ((C (i.cast (by simp [n]))).map π.toEmbedding) =
            partSum (f ∘ π) (C (i.cast (by simp [n]))) :=
          partSum_map f π.toEmbedding _
        rw [hps]; exact hCbal _
  have hnum : ((balancedPartitions X).filter
        (fun f => HasBalancedChainReal (permIntervalSetSystem π) f k)).card =
      ((balancedPartitions (Fin n)).filter
        (fun g => HasBalancedChainReal (intervalSetSystem n 1) g k)).card := by
    refine Finset.card_bij (fun f _ => f ∘ π)
      (fun f hf => by
        rw [Finset.mem_filter] at hf ⊢
        exact ⟨mem_balancedPartitions.mpr ((isBalanced_comp_equiv π).mpr
          (mem_balancedPartitions.mp hf.1)), (hchain_iff f).mp hf.2⟩)
      (fun f₁ _ f₂ _ heq => by funext x; simpa using congrFun heq (π.symm x))
      (fun g hg => by
        rw [Finset.mem_filter] at hg
        have hcomp : (g ∘ π.symm) ∘ π = g := by funext i; simp
        refine ⟨g ∘ π.symm, Finset.mem_filter.mpr ⟨mem_balancedPartitions.mpr
          ((isBalanced_comp_equiv π).mp (hcomp.symm ▸ mem_balancedPartitions.mp hg.1)),
          (hchain_iff _).mpr (hcomp.symm ▸ hg.2)⟩, hcomp⟩)
  rw [hnum, hden]

private theorem IntervalMlABP.evalFromToRestrict_mem_supported_vset {X F : Type*}
    [Fintype X] [DecidableEq X] [CommSemiring F]
    (A : IntervalMlABP X F) (keep : Fin A.abp.size → Fin A.abp.size → Bool)
    (v : Fin A.abp.size) :
    A.abp.evalFromToRestrict keep A.abp.src v ∈ MvPolynomial.supported F (A.vset v : Set X) := by
  induction v using A.abp.wf_edge.induction with
  | h v ih =>
    rw [A.abp.evalFromToRestrict_eq]
    refine Subalgebra.add_mem _ ?_ (Subalgebra.sum_mem _ fun w _ => ?_)
    · split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · split_ifs with hw
      · refine Subalgebra.mul_mem _
          (MvPolynomial.supported_mono (Finset.coe_subset.mpr (A.edge_subset w v hw.1)) (ih w hw.1))
          ((A.abp.label w v).toMvPolynomial_mem_supported fun x hx =>
            Finset.mem_coe.mpr (Finset.mem_sdiff.mp (A.edge_label_vars w v x hw.1 hx)).1)
      · exact Subalgebra.zero_mem _

private theorem IntervalMlABP.evalFromTo_mem_supported_vset_compl {X F : Type*}
    [Fintype X] [DecidableEq X] [CommSemiring F]
    (A : IntervalMlABP X F) (v : Fin A.abp.size) :
    A.abp.evalFromTo v A.abp.snk ∈ MvPolynomial.supported F ((A.vset v)ᶜ : Set X) := by
  induction v using A.abp.wf_edge_rev.induction with
  | h v ih =>
    rw [A.abp.evalFromTo_eq_first]
    refine Subalgebra.add_mem _ ?_ (Subalgebra.sum_mem _ fun w _ => ?_)
    · split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · split_ifs with hvw
      · have hcompl_sub : ((A.vset w)ᶜ : Set X) ⊆ ((A.vset v)ᶜ : Set X) :=
          Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (A.edge_subset v w hvw))
        refine Subalgebra.mul_mem _
          ((A.abp.label v w).toMvPolynomial_mem_supported fun x hx =>
            Set.mem_compl (Finset.mem_coe.not.mpr
              (Finset.mem_sdiff.mp (A.edge_label_vars v w x hvw hx)).2))
          (MvPolynomial.supported_mono hcompl_sub (ih w hvw))
      · exact Subalgebra.zero_mem _

/-- If `f` has no `k`-balanced chain in `permIntervalSetSystem A.π`, then the rank of
`coeffMatrix f A.abp.eval` is at most `A.abp.size * 2 ^ (|X| / 2 - (k + 1))`. -/
private theorem IntervalMlABP.rank_coeffMatrix_le_of_not_hasBalancedChain {X F : Type*}
    [Fintype X] [DecidableEq X] [Field F]
    (A : IntervalMlABP X F) {f : X → Bool} (hf : IsBalanced f) {k : ℕ}
    (hnot : ¬ HasBalancedChain (permIntervalSetSystem A.π) f k) :
    (coeffMatrix f A.abp.eval).rank ≤ A.abp.size * 2 ^ (Fintype.card X / 2 - (k + 1)) := by
  classical
  let bad (v : Fin A.abp.size) : Bool := decide (k < (partSum f (A.vset v)).natAbs)
  have hsrc_empty : A.vset A.abp.src = ∅ := by
    rw [← Finset.card_eq_zero, A.vset_card, A.src_layer]; rfl
  have hsnk_univ : A.vset A.abp.snk = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [A.vset_card, A.snk_layer]; rfl
  have hbad_src : bad A.abp.src = false := by
    simp [bad, hsrc_empty]
  have hbad_snk : bad A.abp.snk = false := by
    simp only [bad, hsnk_univ, decide_eq_false_iff_not, not_lt]
    have : partSum f Finset.univ = 0 := hf
    simp [this]
  have hno_path :
      ¬ Relation.ReflTransGen (fun a b => A.abp.edge a b = true ∧ (!bad b) = true)
        A.abp.src A.abp.snk := by
    intro hreach
    obtain ⟨m, vs, hvs0, hvslast, hvs_step⟩ := exists_list_of_reflTransGen hreach
    have hlayer : ∀ j : Fin (m + 1), (A.layer (vs j)).val = j.val := by
      intro j
      have aux : ∀ r : ℕ, ∀ hr : r < m + 1, (A.layer (vs ⟨r, hr⟩)).val = r := by
        intro r; induction r with
        | zero =>
          intro hr
          have : (⟨0, hr⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
          rw [this, hvs0, A.src_layer]; rfl
        | succ r ih =>
          intro hr
          have hst := A.edge_layer _ _ (hvs_step ⟨r, by omega⟩).1
          have hcs : (⟨r, by omega⟩ : Fin m).castSucc = ⟨r, by omega⟩ := rfl
          have hs : (⟨r, by omega⟩ : Fin m).succ = ⟨r + 1, hr⟩ := rfl
          rw [hcs, hs, ih (by omega)] at hst
          exact hst
      exact aux j.val j.isLt
    have hm_eq : m = Fintype.card X := by
      have h1 := hlayer (Fin.last m)
      rw [hvslast, A.snk_layer] at h1
      simpa using h1.symm
    let C : Fin (Fintype.card X + 1) → Finset X := fun i => A.vset (vs (i.cast (by omega)))
    have hC_bal : HasBalancedChain (permIntervalSetSystem A.π) f k := by
      refine ⟨C, ⟨fun i => A.vset_mem _, fun i => ?_, fun i j hij => ?_⟩, fun i => ?_⟩
      · rw [A.vset_card, hlayer]; rfl
      · have haux : ∀ d : ℕ, ∀ hi : i.val + d < Fintype.card X + 1,
            C i ⊆ C ⟨i.val + d, hi⟩ := by
          intro d; induction d with
          | zero => intro _; exact Subset.rfl
          | succ d ih =>
            intro hi
            have hst := A.edge_subset _ _ (hvs_step ⟨i.val + d, by omega⟩).1
            exact (ih (by omega)).trans hst
        have heq : j = ⟨i.val + (j.val - i.val), by have := j.isLt; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq]
        exact haux (j.val - i.val) (by have := j.isLt; omega)
      · by_cases hi0 : i.val = 0
        · have : vs (i.cast (by omega)) = A.abp.src := by
            have h0 : i.cast (by omega) = (0 : Fin (m + 1)) := Fin.ext hi0
            rw [h0, hvs0]
          simp [C, this, hsrc_empty]
        · have hnb := (hvs_step ⟨i.val - 1, by have := i.isLt; omega⟩).2
          have hsucc : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin m).succ =
              i.cast (by omega) := Fin.ext (by simp only [Fin.val_succ, Fin.val_cast]; omega)
          rw [hsucc] at hnb
          have hbf : bad (vs (i.cast (by omega))) = false := by simpa using hnb
          simp only [bad, decide_eq_false_iff_not, not_lt] at hbf
          exact hbf
    exact hnot hC_bal
  have hdecomp := A.abp.evalFromTo_eq_sum_first_bad_vertex bad hbad_src A.abp.snk
  have hzero := A.abp.evalFromToRestrict_eq_zero_of_no_path (fun _ y => !bad y) hno_path
  rw [hzero] at hdecomp
  simp only [hbad_snk, Bool.false_eq_true, ↓reduceIte, zero_add] at hdecomp
  change (coeffMatrix f (A.abp.evalFromTo A.abp.src A.abp.snk)).rank ≤ _
  rw [hdecomp]
  calc (coeffMatrix f _).rank
      ≤ ∑ w : Fin A.abp.size, (coeffMatrix f (if bad w = true then
          (∑ x : Fin A.abp.size, if A.abp.edge x w = true then
            A.abp.evalFromToRestrict (fun _ y => !bad y) A.abp.src x *
              (A.abp.label x w).toMvPolynomial else 0) *
            A.abp.evalFromTo w A.abp.snk else 0)).rank :=
        rank_coeffMatrix_sum_le f Finset.univ _
    _ ≤ ∑ _w : Fin A.abp.size, 2 ^ (Fintype.card X / 2 - (k + 1)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hbw : bad w = true
        · simp only [hbw, ↓reduceIte]
          have hL : (∑ x : Fin A.abp.size, if A.abp.edge x w = true then
              A.abp.evalFromToRestrict (fun _ y => !bad y) A.abp.src x *
                (A.abp.label x w).toMvPolynomial else 0) ∈
              MvPolynomial.supported F (A.vset w : Set X) := by
            refine Subalgebra.sum_mem _ fun x _ => ?_
            split_ifs with hxw
            · exact Subalgebra.mul_mem _
                (MvPolynomial.supported_mono (Finset.coe_subset.mpr (A.edge_subset x w hxw))
                  (A.evalFromToRestrict_mem_supported_vset _ x))
                ((A.abp.label x w).toMvPolynomial_mem_supported fun y hy =>
                  Finset.mem_coe.mpr (Finset.mem_sdiff.mp (A.edge_label_vars x w y hxw hy)).1)
            · exact Subalgebra.zero_mem _
          have hR : A.abp.evalFromTo w A.abp.snk ∈
              MvPolynomial.supported F (((A.vset w)ᶜ : Finset X) : Set X) := by
            simpa [Finset.coe_compl] using A.evalFromTo_mem_supported_vset_compl w
          have hrk := rank_coeffMatrix_mul_le_of_isBalanced hf (A.vset w) hL hR
          have hkw : k < (partSum f (A.vset w)).natAbs := of_decide_eq_true hbw
          exact hrk.trans (Nat.pow_le_pow_right (by decide) (by omega))
        · simp [hbw, coeffMatrix_zero]
    _ = A.abp.size * 2 ^ (Fintype.card X / 2 - (k + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Theorem 29 (Corollary 9)**: There exist universal constants `c > 0` and `N₀ : ℕ` such that
for every finite variable set `X` of even size `n ≥ N₀`, every field `F`, and every `Σ_π mlABP`
program `S` computing a full-rank polynomial over `X`, the size of `S` satisfies
`2 ^ (c * n ^ (1 / 5)) ≤ S.size`. -/
theorem theorem29_sum_interval_mlabp_lower_bound :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ {X F : Type*} [Fintype X] [DecidableEq X] [Field F],
        Even (Fintype.card X) → N₀ ≤ Fintype.card X →
        ∀ (S : SumIntervalMlABP X F), IsFullRank S.eval →
          (2 : ℝ) ^ (c * (Fintype.card X : ℝ) ^ ((1 : ℝ) / 5)) ≤ (S.size : ℝ) := by
  obtain ⟨c₁, N₀, hc₁, hthm23⟩ := theorem23_intervals_not_avg_balanced
  let c : ℝ := min (c₁ / 2) (1 / 2)
  have hc_pos : 0 < c := lt_min (by linarith) (by norm_num)
  refine ⟨c, max N₀ 32, hc_pos, ?_⟩
  intro X F _ _ _ heven hn S hfull
  classical
  set n := Fintype.card X
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_32 : 32 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by positivity
  by_contra hlt
  push Not at hlt
  -- Choose `k = ⌊n^(1/5) / 2⌋`.
  let k : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 5) / 2)
  have hn5_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
    have h32 : (2 : ℝ) ^ (5 : ℕ) ≤ (n : ℝ) := by norm_num; exact_mod_cast hn_32
    have hp := Real.rpow_le_rpow (by positivity) h32 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hp
    norm_num at hp; exact hp
  have hk_lt : (k : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 5) := by
    have h1 : (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) / 2 := Nat.floor_le (by positivity)
    linarith
  have hk1_gt : (n : ℝ) ^ ((1 : ℝ) / 5) / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk1_le_half : k + 1 ≤ n / 2 := by
    have hle : (n : ℝ) ^ ((1 : ℝ) / 5) ≤ (n : ℝ) / 2 := by
      have hpow5 : (n : ℝ) ≤ ((n : ℝ) / 2) ^ (5 : ℕ) := by
        have hnR : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_32
        have hhalf : (16 : ℝ) ≤ (n : ℝ) / 2 := by linarith
        have h4 : (2 : ℝ) ≤ ((n : ℝ) / 2) ^ (4 : ℕ) := by
          calc (2 : ℝ) ≤ (16 : ℝ) ^ (4 : ℕ) := by norm_num
            _ ≤ ((n : ℝ) / 2) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hhalf 4
        have h5 : ((n : ℝ) / 2) ^ (5 : ℕ) = ((n : ℝ) / 2) ^ (4 : ℕ) * ((n : ℝ) / 2) := by ring
        nlinarith
      have hp := Real.rpow_le_rpow (by positivity) hpow5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hp
      norm_num at hp; exact hp
    have hk_le : (k : ℝ) ≤ (n : ℝ) / 4 := by
      have h1 : (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) / 2 := Nat.floor_le (by positivity)
      linarith
    have hnat : 4 * k ≤ n := by exact_mod_cast (by linarith : 4 * (k : ℝ) ≤ (n : ℝ))
    omega
  -- Each summand has `balancedProb ≤ 2 ^ (-c₁ n^(1/5))` by Theorem 23.
  have heach_prob : ∀ A ∈ S.terms,
      balancedProb X (fun f => HasBalancedChain (permIntervalSetSystem A.π) f k) ≤
        (2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5)) := by
    intro A _
    have heq : balancedProb X (fun f => HasBalancedChain (permIntervalSetSystem A.π) f k) =
        balancedProb (Fin n) (fun g => HasBalancedChainReal (intervalSetSystem n 1) g (k : ℝ)) := by
      rw [← balancedProb_permIntervalSetSystem A.π (k : ℝ)]
      congr 1; funext f; exact propext hasBalancedChainReal_natCast_iff.symm
    rw [heq]
    by_contra hgt
    push Not at hgt
    exact hthm23 n _ (k : ℝ) hn_N₀ heven hgt hk_lt le_rfl
  -- Count of terms is at most `S.size` since every `MlABP` has `size ≥ 1` (`src : Fin size`).
  have hlen_le_size : S.terms.length ≤ S.size := by
    rw [SumIntervalMlABP.size_eq_sum]
    induction S.terms with
    | nil => simp
    | cons A As ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hpos : 1 ≤ A.abp.size := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ A.abp.src)
      omega
  -- Union bound over `S.terms`: total bad probability is strictly less than `1`.
  have hbad_lt_one :
      balancedProb X (fun f => ∃ A ∈ S.terms, HasBalancedChain (permIntervalSetSystem A.π) f k) <
        1 := by
    have hunion_card : ∀ L : List (IntervalMlABP X F),
        (((balancedPartitions X).filter fun f =>
            ∃ A ∈ L, HasBalancedChain (permIntervalSetSystem A.π) f k).card : ℝ) ≤
          (L.map fun A => (((balancedPartitions X).filter fun f =>
            HasBalancedChain (permIntervalSetSystem A.π) f k).card : ℝ)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons A As ih =>
        simp only [List.map_cons, List.sum_cons]
        have hsub : (balancedPartitions X).filter (fun f =>
              ∃ B ∈ A :: As, HasBalancedChain (permIntervalSetSystem B.π) f k) ⊆
            ((balancedPartitions X).filter fun f =>
              HasBalancedChain (permIntervalSetSystem A.π) f k) ∪
            ((balancedPartitions X).filter fun f =>
              ∃ B ∈ As, HasBalancedChain (permIntervalSetSystem B.π) f k) := by
          intro f hf
          rw [Finset.mem_filter] at hf
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rcases hf.2 with ⟨B, hB, hch⟩
          rcases List.mem_cons.mp hB with rfl | hB'
          · exact Or.inl ⟨hf.1, hch⟩
          · exact Or.inr ⟨hf.1, B, hB', hch⟩
        have hle : (((balancedPartitions X).filter fun f =>
              ∃ B ∈ A :: As, HasBalancedChain (permIntervalSetSystem B.π) f k).card : ℝ) ≤
            (((balancedPartitions X).filter fun f =>
              HasBalancedChain (permIntervalSetSystem A.π) f k).card : ℝ) +
            (((balancedPartitions X).filter fun f =>
              ∃ B ∈ As, HasBalancedChain (permIntervalSetSystem B.π) f k).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        linarith
    have hden_pos : (0 : ℝ) < (balancedPartitions X).card := by
      exact_mod_cast (balancedPartitions_nonempty_of_even heven).card_pos
    have hsum_le : (S.terms.map fun A => (((balancedPartitions X).filter fun f =>
          HasBalancedChain (permIntervalSetSystem A.π) f k).card : ℝ)).sum ≤
        (S.terms.length : ℝ) * ((2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5)) *
          ((balancedPartitions X).card : ℝ)) := by
      have haux : ∀ L : List (IntervalMlABP X F), (∀ A ∈ L, A ∈ S.terms) →
          (L.map fun A => (((balancedPartitions X).filter fun f =>
            HasBalancedChain (permIntervalSetSystem A.π) f k).card : ℝ)).sum ≤
          (L.length : ℝ) * ((2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5)) *
            ((balancedPartitions X).card : ℝ)) := by
        intro L hL
        induction L with
        | nil => simp
        | cons A As ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hA := heach_prob A (hL A (List.mem_cons_self ..))
          rw [balancedProb_eq_div, div_le_iff₀ hden_pos] at hA
          have hAs := ih fun B hB => hL B (List.mem_cons_of_mem _ hB)
          linarith
      exact haux S.terms fun _ h => h
    rw [balancedProb_eq_div, div_lt_one hden_pos]
    have hlenR : (S.terms.length : ℝ) ≤ (S.size : ℝ) := by exact_mod_cast hlen_le_size
    have hprod_lt : (S.size : ℝ) * (2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5)) < 1 := by
      calc (S.size : ℝ) * (2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5))
          < (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / 5)) *
              (2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5)) :=
            mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos (by norm_num) _)
        _ = (2 : ℝ) ^ ((c - c₁) * (n : ℝ) ^ ((1 : ℝ) / 5)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ < (2 : ℝ) ^ (0 : ℝ) := by
            refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
            have hc_lt : c < c₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
            nlinarith
        _ = 1 := Real.rpow_zero 2
    calc (((balancedPartitions X).filter _).card : ℝ)
        ≤ (S.terms.length : ℝ) * ((2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5)) *
            ((balancedPartitions X).card : ℝ)) := (hunion_card S.terms).trans hsum_le
      _ ≤ (S.size : ℝ) * ((2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5)) *
            ((balancedPartitions X).card : ℝ)) :=
          mul_le_mul_of_nonneg_right hlenR (by positivity)
      _ = ((S.size : ℝ) * (2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5))) *
            ((balancedPartitions X).card : ℝ) := by ring
      _ < 1 * ((balancedPartitions X).card : ℝ) := mul_lt_mul_of_pos_right hprod_lt hden_pos
      _ = ((balancedPartitions X).card : ℝ) := one_mul _
  -- Extract a balanced partition `f` with NO `k`-balanced chain in any summand.
  have hex_f : ∃ f : X → Bool, IsBalanced f ∧
      ∀ A ∈ S.terms, ¬ HasBalancedChain (permIntervalSetSystem A.π) f k := by
    by_contra hall
    push Not at hall
    have hfilt_eq : (balancedPartitions X).filter
        (fun f => ∃ A ∈ S.terms, HasBalancedChain (permIntervalSetSystem A.π) f k) =
        balancedPartitions X := by
      rw [Finset.filter_eq_self]
      intro f hf
      exact hall f (mem_balancedPartitions.mp hf)
    have hden_pos : (0 : ℝ) < (balancedPartitions X).card := by
      exact_mod_cast (balancedPartitions_nonempty_of_even heven).card_pos
    rw [balancedProb_eq_div, hfilt_eq, div_self hden_pos.ne'] at hbad_lt_one
    linarith
  obtain ⟨f, hf, hno_any⟩ := hex_f
  -- Bound the rank of `M_f(S.eval)` by `S.size * 2 ^ (n / 2 - (k + 1)) < 2 ^ (n / 2)`.
  have hrank_le : (coeffMatrix f S.eval).rank ≤ S.size * 2 ^ (n / 2 - (k + 1)) := by
    rw [SumIntervalMlABP.eval_eq_sum, SumIntervalMlABP.size_eq_sum]
    have h1 := rank_coeffMatrix_list_sum_le f (S.terms.map fun A => A.abp.eval)
    rw [List.map_map] at h1
    refine h1.trans ?_
    have haux : ∀ L : List (IntervalMlABP X F),
        (∀ A ∈ L, ¬ HasBalancedChain (permIntervalSetSystem A.π) f k) →
        (L.map fun A => (coeffMatrix f A.abp.eval).rank).sum ≤
          (L.map fun A => A.abp.size).sum * 2 ^ (n / 2 - (k + 1)) := by
      intro L hL
      induction L with
      | nil => simp
      | cons A As ih =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        exact Nat.add_le_add
          (A.rank_coeffMatrix_le_of_not_hasBalancedChain hf (hL A (List.mem_cons_self ..)))
          (ih fun B hB => hL B (List.mem_cons_of_mem _ hB))
    exact haux S.terms hno_any
  have hfull_f : (coeffMatrix f S.eval).rank = 2 ^ (n / 2) := hfull.2 f hf
  rw [hfull_f] at hrank_le
  have hrankR : (2 : ℝ) ^ (n / 2) ≤ (S.size : ℝ) * (2 : ℝ) ^ (n / 2 - (k + 1)) := by
    exact_mod_cast hrank_le
  have hstrict : (S.size : ℝ) * (2 : ℝ) ^ (n / 2 - (k + 1)) < (2 : ℝ) ^ (n / 2) := by
    have hk_pow_lt : (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / 5)) < (2 : ℝ) ^ (k + 1) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
      have hc_le : c ≤ 1 / 2 := min_le_right _ _
      push_cast
      nlinarith
    calc (S.size : ℝ) * (2 : ℝ) ^ (n / 2 - (k + 1))
        < (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / 5)) * (2 : ℝ) ^ (n / 2 - (k + 1)) :=
          mul_lt_mul_of_pos_right hlt (by positivity)
      _ < (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (n / 2 - (k + 1)) :=
          mul_lt_mul_of_pos_right hk_pow_lt (by positivity)
      _ = (2 : ℝ) ^ (n / 2) := by
          rw [← pow_add, Nat.add_sub_of_le hk1_le_half]
  linarith

end Theorem29

end Papers.lipics_ccc_2026_22

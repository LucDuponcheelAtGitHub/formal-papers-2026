module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentu Song, Kui Cai, Tony Q. S. Quek, "On
   the Sequence Reconstruction Problem for the Single-Deletion Two-Substitution Channel",
   arXiv:2601.07547 (v2), https://arxiv.org/abs/2601.07547. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07547.RunDefs
public import Papers.arxiv_2601_07547.SubstitutionVolume

import Mathlib.Tactic.Ring

/-!
# Word Reversal Equivariance, Adjacent-Swap Characterization, and Single-Deletion Unions

This module formalizes word-reversal equivariance of error balls, run decompositions, and
integer-indexed pairwise ball intersections, together with the one-sided deleted-subsequence
equality identity, Remark 3, and Claim 1 (with its proof from
Appendix A.1) of Wentu Song, Kui Cai, and Tony Q. S. Quek, *On the Sequence Reconstruction Problem
for the Single-Deletion Two-Substitution Channel*, `arXiv:2601.07547v2`, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2601_07547.revWord`, `Papers.arxiv_2601_07547.revWordEquiv`,
  `Papers.arxiv_2601_07547.deleteAt_revWord`, `Papers.arxiv_2601_07547.ePair_revWord`,
  `Papers.arxiv_2601_07547.eSingle_revWord`, `Papers.arxiv_2601_07547.delSubBallInter_revWord`:
  word reversal on $\Sigma_q^n$ and its equivariance with coordinate deletion and single-deletion
  two-substitution ball intersections.
* `Papers.arxiv_2601_07547.revRunEnd`, `Papers.arxiv_2601_07547.IsRunEndpoints.rev`,
  `Papers.arxiv_2601_07547.deleteAt_revWord_revRunEnd`,
  `Papers.arxiv_2601_07547.runEPair`, `Papers.arxiv_2601_07547.runEPair_revWord`,
  `Papers.arxiv_2601_07547.card_runEPair_revWord`,
  `Papers.arxiv_2601_07547.runEPair_subset_delSubBallInter`:
  reversed run right-endpoints, totalized integer-indexed pairwise ball intersections
  $E^{j_r}_{j'_{r'}}$, reversal equivariance, and inclusion in
  $B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')$.
* `Papers.arxiv_2601_07547.eSingle_eq_subBallFinset_of_deleteAt_eq`,
  `Papers.arxiv_2601_07547.card_eSingle_of_deleteAt_eq`:
  one-sided deleted-subsequence equality identity
  $E^p = B^{\mathrm{S}}_2(\bm x_{[n]\setminus\{p\}}) =
  B^{\mathrm{S}}_2(\bm x'_{[n]\setminus\{p'\}})$ and volume $|E^p| = \xi^{q,n-1}_{0,2}$.
* `Papers.arxiv_2601_07547.IsAdjacentSwap`, `Papers.arxiv_2601_07547.rem_both_i1_i2`,
  `Papers.arxiv_2601_07547.IsAdjacentSwap.rev`:
  adjacent-swap characterization $i_2 = i_1 + 1$, $x_{i_1} = x'_{i_2} \neq x_{i_2} = x'_{i_1}$,
  and closure under word reversal.
* `Papers.arxiv_2601_07547.claim_one_eSingle_first`,
  `Papers.arxiv_2601_07547.claim_one_eSingle_second`,
  `Papers.arxiv_2601_07547.claim_one_diffSupp`,
  `Papers.arxiv_2601_07547.claim_one_hammingDist`,
  `Papers.arxiv_2601_07547.claim_one_card`:
  exact characterizations and polynomial cardinality of $E^{i_1} \cup E^{i_2}$.

## Source correspondence

* Section III.A, Remark 3 (`\label{rem-both-i1-i2}`, lines 976–999): `IsAdjacentSwap`,
  `rem_both_i1_i2`, `IsAdjacentSwap.consec`, `IsAdjacentSwap.rev`.
* Section III.A, Claim 1 (lines 1218–1225) and Appendix A.1 (lines 2107–2136):
  `claim_one_eSingle_first`, `claim_one_eSingle_second`, `claim_one_diffSupp`,
  `claim_one_hammingDist`, `claim_one_card`.
* Section III.B, one-sided deleted-subsequence ball identity (lines 1452–1457):
  `eSingle_eq_subBallFinset_of_deleteAt_eq`, `card_eSingle_of_deleteAt_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07547

open Finset

/-! ### Word Reversal and Error-Ball Equivariance -/

/-- Reversal $\mathrm{rev}(\bm x)$ of a length-$n$ word $\bm x \in \Sigma_q^n$, mapping coordinate
$i$ to $x_{n - 1 - i}$. -/
def revWord {n q : ℕ} (x : Fin n → Fin q) : Fin n → Fin q :=
  fun i ↦ x i.rev

theorem revWord_def {n q : ℕ} (x : Fin n → Fin q) :
    revWord x = fun i ↦ x i.rev := by
  rfl

@[simp, grind =]
theorem revWord_apply {n q : ℕ} (x : Fin n → Fin q) (i : Fin n) :
    revWord x i = x i.rev := by
  rfl

@[simp]
theorem revWord_revWord {n q : ℕ} (x : Fin n → Fin q) :
    revWord (revWord x) = x := by
  funext i
  simp

theorem revWord_injective {n q : ℕ} :
    Function.Injective (revWord : (Fin n → Fin q) → Fin n → Fin q) :=
  Function.Involutive.injective revWord_revWord

@[simp]
theorem revWord_inj {n q : ℕ} {x x' : Fin n → Fin q} :
    revWord x = revWord x' ↔ x = x' :=
  revWord_injective.eq_iff

/-- Word reversal as a self-inverse bijection on $\Sigma_q^n$. -/
def revWordEquiv (n q : ℕ) : (Fin n → Fin q) ≃ (Fin n → Fin q) where
  toFun := revWord
  invFun := revWord
  left_inv := revWord_revWord
  right_inv := revWord_revWord

@[simp]
theorem revWordEquiv_apply {n q : ℕ} (x : Fin n → Fin q) :
    revWordEquiv n q x = revWord x := by
  rfl

@[simp]
theorem revWordEquiv_symm {n q : ℕ} :
    (revWordEquiv n q).symm = revWordEquiv n q := by
  rfl

@[simp]
theorem hammingDist_revWord {n q : ℕ} (x x' : Fin n → Fin q) :
    hammingDist (revWord x) (revWord x') = hammingDist x x' := by
  rw [hammingDist, hammingDist]
  refine Finset.card_bij (fun i _ ↦ i.rev)
    (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun i hi ↦ ⟨i.rev, by simpa using hi, Fin.rev_rev i⟩)

theorem mem_diffSupp_revWord {n q : ℕ} {x x' : Fin n → Fin q} {i : Fin n} :
    i ∈ diffSupp (revWord x) (revWord x') ↔ i.rev ∈ diffSupp x x' := by
  simp

theorem diffSupp_revWord {n q : ℕ} (x x' : Fin n → Fin q) :
    diffSupp (revWord x) (revWord x') =
      (diffSupp x x').map ⟨Fin.rev, Fin.rev_injective⟩ := by
  ext i
  simp only [mem_diffSupp_revWord, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun h ↦ ⟨i.rev, h, Fin.rev_rev i⟩, fun ⟨k, hk, hki⟩ ↦ by rwa [← hki, Fin.rev_rev]⟩

/-- Deleting coordinate $j^{\mathrm{rev}}$ from $\mathrm{rev}(\bm x)$ equals reversing
$\bm x_{[n]\setminus\{j\}}$. -/
@[simp]
theorem deleteAt_revWord {n q : ℕ} (x : Fin n → Fin q) (j : Fin n) :
    TauCeti.deleteAt (revWord x) j.rev = revWord (TauCeti.deleteAt x j) := by
  funext k
  rw [TauCeti.deleteAt_apply, revWord_apply, revWord_apply, TauCeti.deleteAt_apply]
  congr 1
  ext
  simp only [Fin.val_rev]
  rcases lt_or_ge k.val (n - (j.val + 1)) with hk | hk
  · have h1 : (Fin.deleteIdx j.rev k).val = k.val :=
      Fin.deleteIdx_of_lt (by rw [Fin.val_rev]; exact hk)
    have h2 : (Fin.deleteIdx j k.rev).val = k.rev.val + 1 :=
      Fin.deleteIdx_of_ge (by rw [Fin.val_rev]; omega)
    rw [h1, h2, Fin.val_rev]
    omega
  · have h1 : (Fin.deleteIdx j.rev k).val = k.val + 1 :=
      Fin.deleteIdx_of_ge (by rw [Fin.val_rev]; exact hk)
    have h2 : (Fin.deleteIdx j k.rev).val = k.rev.val :=
      Fin.deleteIdx_of_lt (by rw [Fin.val_rev]; omega)
    rw [h1, h2, Fin.val_rev]
    omega

theorem subBallFinset_revWord {n q : ℕ} (s : ℕ) (u : Fin n → Fin q) :
    subBallFinset s (revWord u) =
      (subBallFinset s u).map (revWordEquiv n q).toEmbedding := by
  ext v
  simp only [mem_subBallFinset, Finset.mem_map_equiv, revWordEquiv_symm, revWordEquiv_apply,
    ← hammingDist_revWord _ v, revWord_revWord]

theorem subBallInter_revWord {n q : ℕ} (s : ℕ) (u u' : Fin n → Fin q) :
    subBallInter s (revWord u) (revWord u') =
      (subBallInter s u u').map (revWordEquiv n q).toEmbedding := by
  ext v
  simp only [mem_subBallInter, Finset.mem_map_equiv, revWordEquiv_symm, revWordEquiv_apply,
    ← hammingDist_revWord _ v, revWord_revWord]

theorem ePair_revWord {n q : ℕ} (x x' : Fin n → Fin q) (j j' : Fin n) :
    ePair (revWord x) (revWord x') j.rev j'.rev =
      (ePair x x' j j').map (revWordEquiv (n - 1) q).toEmbedding := by
  rw [ePair_def, ePair_def, deleteAt_revWord, deleteAt_revWord, subBallInter_revWord]

@[simp]
theorem card_ePair_revWord {n q : ℕ} (x x' : Fin n → Fin q) (j j' : Fin n) :
    (ePair (revWord x) (revWord x') j.rev j'.rev).card = (ePair x x' j j').card := by
  rw [ePair_revWord, Finset.card_map]

theorem eSingle_revWord {n q : ℕ} (x x' : Fin n → Fin q) (j : Fin n) :
    eSingle (revWord x) (revWord x') j.rev =
      (eSingle x x' j).map (revWordEquiv (n - 1) q).toEmbedding := by
  ext v
  simp only [mem_eSingle, Finset.mem_map_equiv, revWordEquiv_symm, revWordEquiv_apply]
  constructor
  · rintro ⟨j', hj'⟩
    refine ⟨j'.rev, ?_⟩
    have h := ePair_revWord x x' j j'.rev
    rw [Fin.rev_rev] at h
    rwa [h, Finset.mem_map_equiv] at hj'
  · rintro ⟨j', hj'⟩
    exact ⟨j'.rev, by rw [ePair_revWord, Finset.mem_map_equiv]; simpa using hj'⟩

@[simp]
theorem card_eSingle_revWord {n q : ℕ} (x x' : Fin n → Fin q) (j : Fin n) :
    (eSingle (revWord x) (revWord x') j.rev).card = (eSingle x x' j).card := by
  rw [eSingle_revWord, Finset.card_map]

theorem delSubBallInter_revWord {n q : ℕ} (x x' : Fin n → Fin q) :
    delSubBallInter 1 2 (revWord x) (revWord x') =
      (delSubBallInter 1 2 x x').map (revWordEquiv (n - 1) q).toEmbedding := by
  ext v
  rw [delSubBallInter_one_two_eq_biUnion_eSingle, delSubBallInter_one_two_eq_biUnion_eSingle]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    revWordEquiv_symm, revWordEquiv_apply]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j.rev, ?_⟩
    have h := eSingle_revWord x x' j.rev
    rw [Fin.rev_rev] at h
    rwa [h, Finset.mem_map_equiv] at hj
  · rintro ⟨j, hj⟩
    exact ⟨j.rev, by rw [eSingle_revWord, Finset.mem_map_equiv]; simpa using hj⟩

@[simp]
theorem card_delSubBallInter_revWord {n q : ℕ} (x x' : Fin n → Fin q) :
    (delSubBallInter 1 2 (revWord x) (revWord x')).card =
      (delSubBallInter 1 2 x x').card := by
  rw [delSubBallInter_revWord, Finset.card_map]

/-! ### Reversed Run Endpoints and Totalized Run-Indexed Pairwise Intersections -/

/-- Right-endpoint sequence of the runs of `revWord x` induced by `hj : IsRunEndpoints x j`. -/
def revRunEnd {n q m : ℕ} {x : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) (r : Fin m) : Fin n :=
  if hr : r.val + 1 < m then
    ⟨n - 2 - (j ⟨m - 2 - r.val, by omega⟩).val, by
      obtain ⟨hmono, hend, _, _⟩ := isRunEndpoints_def x j ▸ hj
      rcases hend with ⟨rfl, rfl⟩ | ⟨_, _⟩
      · exact Fin.elim0 r
      · have hlt : (j ⟨m - 2 - r.val, by omega⟩).val < (j ⟨m - 1, by omega⟩).val :=
          hmono (Fin.mk_lt_mk.mpr (by omega))
        have := (j ⟨m - 1, by omega⟩).isLt
        omega⟩
  else
    ⟨n - 1, by
      obtain ⟨_, hend, _, _⟩ := isRunEndpoints_def x j ▸ hj
      rcases hend with ⟨rfl, rfl⟩ | ⟨_, hlast⟩
      · exact Fin.elim0 r
      · omega⟩

theorem val_revRunEnd_of_lt {n q m : ℕ} {x : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) {r : Fin m} (hr : r.val + 1 < m) :
    (revRunEnd hj r).val = n - 2 - (j ⟨m - 2 - r.val, by omega⟩).val := by
  unfold revRunEnd
  split_ifs
  rfl

theorem val_revRunEnd_of_not_lt {n q m : ℕ} {x : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) {r : Fin m} (hr : ¬ (r.val + 1 < m)) :
    (revRunEnd hj r).val = n - 1 := by
  unfold revRunEnd
  split_ifs
  rfl

/-- Reversing `hj : IsRunEndpoints x j` yields `IsRunEndpoints (revWord x) (revRunEnd hj)`. -/
theorem IsRunEndpoints.rev {n q m : ℕ} {x : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) :
    IsRunEndpoints (revWord x) (revRunEnd hj) := by
  obtain ⟨hmono, hrange⟩ := isRunEndpoints_iff_range.mp hj
  obtain ⟨_, hend, _, _⟩ := isRunEndpoints_def x j ▸ hj
  rw [isRunEndpoints_iff_range]
  refine ⟨?_, fun p ↦ ⟨?_, ?_⟩⟩
  · intro r₁ r₂ hlt
    rw [Fin.lt_def] at hlt ⊢
    by_cases h1 : r₁.val + 1 < m
    · rw [val_revRunEnd_of_lt hj h1]
      by_cases h2 : r₂.val + 1 < m
      · rw [val_revRunEnd_of_lt hj h2]
        have hgt : (j ⟨m - 2 - r₂.val, by omega⟩).val < (j ⟨m - 2 - r₁.val, by omega⟩).val :=
          hmono (Fin.mk_lt_mk.mpr (by omega))
        have hlast_lt : (j ⟨m - 2 - r₁.val, by omega⟩).val < (j ⟨m - 1, by omega⟩).val :=
          hmono (Fin.mk_lt_mk.mpr (by omega))
        have := (j ⟨m - 1, by omega⟩).isLt
        omega
      · rw [val_revRunEnd_of_not_lt hj h2]
        have hlast_lt : (j ⟨m - 2 - r₁.val, by omega⟩).val < (j ⟨m - 1, by omega⟩).val :=
          hmono (Fin.mk_lt_mk.mpr (by omega))
        have := (j ⟨m - 1, by omega⟩).isLt
        omega
    · omega
  · rintro ⟨r, rfl⟩
    rw [mem_runEndpoints]
    intro hp1
    by_cases hr : r.val + 1 < m
    · have hval := val_revRunEnd_of_lt hj hr
      simp only [revWord_apply]
      let s : Fin m := ⟨m - 2 - r.val, by omega⟩
      have hs_lt : (j s).val + 1 < n := by
        have hlast_lt : (j s).val < (j ⟨m - 1, by omega⟩).val :=
          hmono (Fin.mk_lt_mk.mpr (by omega))
        have := (j ⟨m - 1, by omega⟩).isLt
        omega
      have hsep := mem_runEndpoints.mp ((hrange (j s)).mp ⟨s, rfl⟩) hs_lt
      have h1 : (revRunEnd hj r).rev = ⟨(j s).val + 1, hs_lt⟩ := by
        ext
        simp only [Fin.val_rev, hval]
        change n - (n - 2 - (j s).val + 1) = (j s).val + 1
        omega
      have h2 : (⟨(revRunEnd hj r).val + 1, hp1⟩ : Fin n).rev = j s := by
        ext
        simp only [Fin.val_rev, hval]
        change n - (n - 2 - (j s).val + 1 + 1) = (j s).val
        omega
      rw [h1, h2]
      exact hsep.symm
    · rw [val_revRunEnd_of_not_lt hj hr] at hp1
      omega
  · intro hp
    rw [mem_runEndpoints] at hp
    by_cases hp_last : p.val + 1 = n
    · rcases hend with ⟨rfl, _⟩ | ⟨hm, _⟩
      · exact Fin.elim0 p
      · refine ⟨⟨m - 1, by omega⟩, Fin.ext ?_⟩
        rw [val_revRunEnd_of_not_lt hj (by change ¬ (m - 1 + 1 < m); omega)]
        omega
    · have hp1 : p.val + 1 < n := by omega
      have hneq := hp hp1
      simp only [revWord_apply] at hneq
      let q_idx : Fin n := ⟨n - 2 - p.val, by omega⟩
      have hq_end : q_idx ∈ runEndpoints x := by
        rw [mem_runEndpoints]
        intro h
        have h1 : p.rev = ⟨q_idx.val + 1, h⟩ := by
          ext; simp [Fin.val_rev, q_idx]; omega
        have h2 : (⟨p.val + 1, hp1⟩ : Fin n).rev = q_idx := by
          ext; simp [Fin.val_rev, q_idx]; omega
        rw [h1, h2] at hneq
        exact hneq.symm
      obtain ⟨s, hs⟩ := (hrange q_idx).mpr hq_end
      rcases hend with ⟨rfl, _⟩ | ⟨hm, hlast⟩
      · exact Fin.elim0 p
      · have hs_lt_m1 : s.val + 1 < m := by
          by_contra hge
          have hs_eq : s = ⟨m - 1, by omega⟩ := Fin.ext (show s.val = m - 1 by omega)
          rw [hs_eq] at hs
          have hval : (j ⟨m - 1, by omega⟩).val = n - 2 - p.val := congrArg Fin.val hs
          omega
        refine ⟨⟨m - 2 - s.val, by omega⟩, Fin.ext ?_⟩
        have hr_lt : (⟨m - 2 - s.val, by omega⟩ : Fin m).val + 1 < m := by
          change m - 2 - s.val + 1 < m
          omega
        rw [val_revRunEnd_of_lt hj hr_lt]
        have hidx : (⟨m - 2 - (m - 2 - s.val), by omega⟩ : Fin m) = s :=
          Fin.ext (show m - 2 - (m - 2 - s.val) = s.val by omega)
        change n - 2 - (j ⟨m - 2 - (m - 2 - s.val), _⟩).val = p.val
        rw [hidx, hs]
        change n - 2 - (n - 2 - p.val) = p.val
        omega

@[simp]
theorem numRuns_revWord {n q : ℕ} (x : Fin n → Fin q) :
    numRuns (revWord x) = numRuns x :=
  ((isRunEndpoints_runEnd x).rev.card_eq_numRuns).symm

/-- Deleting `revRunEnd hj r.rev` from `revWord x` produces `revWord (deleteAt x (j r))`, since
both `revRunEnd hj r.rev` and `(j r).rev` lie in the same constant run of `revWord x`. -/
theorem deleteAt_revWord_revRunEnd {n q m : ℕ} {x : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) (r : Fin m) :
    TauCeti.deleteAt (revWord x) (revRunEnd hj r.rev) = revWord (TauCeti.deleteAt x (j r)) := by
  rw [← deleteAt_revWord]
  obtain ⟨hmono, hend, hconst, _⟩ := isRunEndpoints_def x j ▸ hj
  rcases hend with ⟨rfl, rfl⟩ | ⟨hm, hlast⟩
  · exact Fin.elim0 r
  · symm
    refine deleteAt_eq_of_const_on_Icc ?_ fun k hk1 hk2 ↦ ?_
    · rw [Fin.le_iff_val_le_val, Fin.val_rev]
      by_cases hr : r.rev.val + 1 < m
      · rw [val_revRunEnd_of_lt hj hr]
        rw [Fin.val_rev] at hr
        have heq : (⟨m - 2 - r.rev.val, by omega⟩ : Fin m) = ⟨r.val - 1, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_rev]; omega)
        rw [heq]
        have hlt : (j ⟨r.val - 1, by omega⟩).val < (j r).val :=
          hmono (Fin.mk_lt_mk.mpr (by omega))
        have := (j r).isLt
        omega
      · rw [val_revRunEnd_of_not_lt hj hr]
        have := (j r).isLt
        omega
    · simp only [revWord_apply, Fin.rev_rev]
      have hk_hi : k.rev ≤ j r := by
        rw [Fin.le_iff_val_le_val, Fin.val_rev] at hk1 ⊢
        have := k.isLt
        have := (j r).isLt
        omega
      refine hconst r k.rev (j r) (fun hr ↦ ?_) hk_hi
        (fun hr ↦ hmono (Fin.mk_lt_mk.mpr (by omega))) le_rfl
      rw [Fin.lt_def, Fin.val_rev]
      have hr_lt : r.rev.val + 1 < m := by
        rw [Fin.val_rev]
        omega
      rw [Fin.le_iff_val_le_val, val_revRunEnd_of_lt hj hr_lt] at hk2
      have heq : (⟨m - 2 - r.rev.val, by omega⟩ : Fin m) = ⟨r.val - 1, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; omega)
      rw [heq] at hk2
      have hlt_last : (j ⟨r.val - 1, by omega⟩).val < (j ⟨m - 1, by omega⟩).val :=
        hmono (Fin.mk_lt_mk.mpr (by omega))
      omega

theorem ePair_revWord_revRunEnd {n q m m' : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j') (r : Fin m) (r' : Fin m') :
    ePair (revWord x) (revWord x') (revRunEnd hj r.rev) (revRunEnd hj' r'.rev) =
      (ePair x x' (j r) (j' r')).map (revWordEquiv (n - 1) q).toEmbedding := by
  rw [ePair_def, ePair_def, deleteAt_revWord_revRunEnd, deleteAt_revWord_revRunEnd,
    subBallInter_revWord]

theorem eSingle_revWord_revRunEnd {n q m : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} (hj : IsRunEndpoints x j) (r : Fin m) :
    eSingle (revWord x) (revWord x') (revRunEnd hj r.rev) =
      (eSingle x x' (j r)).map (revWordEquiv (n - 1) q).toEmbedding := by
  rw [← eSingle_revWord]
  ext v
  simp only [mem_eSingle, ePair_def, deleteAt_revWord_revRunEnd, deleteAt_revWord]

@[simp]
theorem card_eSingle_revWord_revRunEnd {n q m : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} (hj : IsRunEndpoints x j) (r : Fin m) :
    (eSingle (revWord x) (revWord x') (revRunEnd hj r.rev)).card =
      (eSingle x x' (j r)).card := by
  rw [eSingle_revWord_revRunEnd, Finset.card_map]

/-- Totalized integer-indexed pairwise ball intersection $E^{j_r}_{j'_{r'}}$, equal to
`ePair x x' (j ⟨r.toNat, _⟩) (j' ⟨r'.toNat, _⟩)` when $0 \le r < m$ and $0 \le r' < m'$ and
$\emptyset$ when either run index lies out of bounds. -/
noncomputable def runEPair {n q m m' : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (j' : Fin m' → Fin n) (r r' : ℤ) :
    Finset (Fin (n - 1) → Fin q) :=
  if h : 0 ≤ r ∧ r < m ∧ 0 ≤ r' ∧ r' < m' then
    ePair x x' (j ⟨r.toNat, by omega⟩) (j' ⟨r'.toNat, by omega⟩)
  else
    ∅

theorem runEPair_def {n q m m' : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (j' : Fin m' → Fin n) (r r' : ℤ) :
    runEPair x x' j j' r r' =
      if h : 0 ≤ r ∧ r < m ∧ 0 ≤ r' ∧ r' < m' then
        ePair x x' (j ⟨r.toNat, by omega⟩) (j' ⟨r'.toNat, by omega⟩)
      else ∅ := by
  rfl

theorem runEPair_of_bounds {n q m m' : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (j' : Fin m' → Fin n) {r r' : ℤ}
    (hb : 0 ≤ r ∧ r < m ∧ 0 ≤ r' ∧ r' < m') :
    runEPair x x' j j' r r' =
      ePair x x' (j ⟨r.toNat, by omega⟩) (j' ⟨r'.toNat, by omega⟩) := by
  rw [runEPair_def]
  split_ifs
  rfl

@[simp]
theorem runEPair_coe {n q m m' : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (j' : Fin m' → Fin n) (r : Fin m) (r' : Fin m') :
    runEPair x x' j j' r.val r'.val = ePair x x' (j r) (j' r') := by
  rw [runEPair_of_bounds x x' j j' ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr r.isLt,
    Int.natCast_nonneg _, Int.ofNat_lt.mpr r'.isLt⟩]
  simp

theorem runEPair_eq_empty_of_out {n q m m' : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (j' : Fin m' → Fin n) {r r' : ℤ}
    (hout : ¬ (0 ≤ r ∧ r < m ∧ 0 ≤ r' ∧ r' < m')) :
    runEPair x x' j j' r r' = ∅ := by
  rw [runEPair_def, dite_eq_right_iff.mpr fun hb ↦ absurd hb hout]

theorem runEPair_comm {n q m m' : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (j' : Fin m' → Fin n) (r r' : ℤ) :
    runEPair x x' j j' r r' = runEPair x' x j' j r' r := by
  by_cases hb : 0 ≤ r ∧ r < m ∧ 0 ≤ r' ∧ r' < m'
  · have hb' : 0 ≤ r' ∧ r' < m' ∧ 0 ≤ r ∧ r < m := by omega
    rw [runEPair_of_bounds x x' j j' hb, runEPair_of_bounds x' x j' j hb', ePair_comm]
  · have hb' : ¬ (0 ≤ r' ∧ r' < m' ∧ 0 ≤ r ∧ r < m) := by omega
    rw [runEPair_eq_empty_of_out x x' j j' hb, runEPair_eq_empty_of_out x' x j' j hb']

private lemma ePair_subset_delSubBallInter_aux {n q : ℕ} (x x' : Fin n → Fin q) (p p' : Fin n) :
    ePair x x' p p' ⊆ delSubBallInter 1 2 x x' := by
  intro v hv
  rw [delSubBallInter_one_two_eq_biUnion_eSingle, Finset.mem_biUnion]
  exact ⟨p, Finset.mem_univ p, ePair_subset_eSingle x x' p p' hv⟩

/-- Every totalized run-indexed pairwise intersection $E^{j_r}_{j'_{r'}}$ is contained in
$B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')$ for all $r, r' \in \mathbb{Z}$. -/
theorem runEPair_subset_delSubBallInter {n q m m' : ℕ} (x x' : Fin n → Fin q)
    (j : Fin m → Fin n) (j' : Fin m' → Fin n) (r r' : ℤ) :
    runEPair x x' j j' r r' ⊆ delSubBallInter 1 2 x x' := by
  by_cases hb : 0 ≤ r ∧ r < m ∧ 0 ≤ r' ∧ r' < m'
  · rw [runEPair_of_bounds x x' j j' hb]
    exact ePair_subset_delSubBallInter_aux x x' _ _
  · rw [runEPair_eq_empty_of_out x x' j j' hb]
    exact Finset.empty_subset _

/-- Reversal equivariance of `runEPair` for all integer run indices $r, r' \in \mathbb{Z}$. -/
theorem runEPair_revWord {n q m m' : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j') (r r' : ℤ) :
    runEPair (revWord x) (revWord x') (revRunEnd hj) (revRunEnd hj')
        ((m : ℤ) - 1 - r) ((m' : ℤ) - 1 - r') =
      (runEPair x x' j j' r r').map (revWordEquiv (n - 1) q).toEmbedding := by
  by_cases hb : 0 ≤ r ∧ r < m ∧ 0 ≤ r' ∧ r' < m'
  · have hb' : 0 ≤ (m : ℤ) - 1 - r ∧ (m : ℤ) - 1 - r < m ∧
        0 ≤ (m' : ℤ) - 1 - r' ∧ (m' : ℤ) - 1 - r' < m' := by omega
    rw [runEPair_of_bounds _ _ _ _ hb', runEPair_of_bounds _ _ _ _ hb]
    let rf : Fin m := ⟨r.toNat, by omega⟩
    let rf' : Fin m' := ⟨r'.toNat, by omega⟩
    have hrf : (⟨((m : ℤ) - 1 - r).toNat, by omega⟩ : Fin m) = rf.rev := by
      ext
      simp [Fin.val_rev, rf]
      omega
    have hrf' : (⟨((m' : ℤ) - 1 - r').toNat, by omega⟩ : Fin m') = rf'.rev := by
      ext
      simp [Fin.val_rev, rf']
      omega
    rw [hrf, hrf']
    exact ePair_revWord_revRunEnd hj hj' rf rf'
  · have hb' : ¬ (0 ≤ (m : ℤ) - 1 - r ∧ (m : ℤ) - 1 - r < m ∧
        0 ≤ (m' : ℤ) - 1 - r' ∧ (m' : ℤ) - 1 - r' < m') := by omega
    rw [runEPair_eq_empty_of_out _ _ _ _ hb', runEPair_eq_empty_of_out _ _ _ _ hb,
      Finset.map_empty]

@[simp]
theorem card_runEPair_revWord {n q m m' : ℕ} {x x' : Fin n → Fin q}
    {j : Fin m → Fin n} {j' : Fin m' → Fin n}
    (hj : IsRunEndpoints x j) (hj' : IsRunEndpoints x' j') (r r' : ℤ) :
    (runEPair (revWord x) (revWord x') (revRunEnd hj) (revRunEnd hj')
        ((m : ℤ) - 1 - r) ((m' : ℤ) - 1 - r')).card =
      (runEPair x x' j j' r r').card := by
  rw [runEPair_revWord hj hj' r r', Finset.card_map]

/-! ### One-Sided Deleted-Subsequence Equality Identity -/

/-- Whenever deleting coordinate $p$ from $\bm x$ equals deleting coordinate $p'$ from $\bm x'$,
the single-deletion union $E^p$ coincides with the full $2$-substitution ball
$B^{\mathrm{S}}_2(\bm x_{[n]\setminus\{p\}}) = B^{\mathrm{S}}_2(\bm x'_{[n]\setminus\{p'\}})$. -/
theorem eSingle_eq_subBallFinset_of_deleteAt_eq {n q : ℕ} {x x' : Fin n → Fin q}
    {p p' : Fin n} (h : TauCeti.deleteAt x p = TauCeti.deleteAt x' p') :
    eSingle x x' p = subBallFinset 2 (TauCeti.deleteAt x p) ∧
      subBallFinset 2 (TauCeti.deleteAt x p) = subBallFinset 2 (TauCeti.deleteAt x' p') := by
  refine ⟨Finset.Subset.antisymm ?_ ?_, by rw [h]⟩
  · intro v hv
    obtain ⟨j', hj'⟩ := mem_eSingle.mp hv
    exact ePair_subset_subBall_left x x' p j' hj'
  · intro v hv
    refine mem_eSingle.mpr ⟨p', ?_⟩
    rw [ePair_def, ← h, subBallInter_self]
    exact hv

/-- Whenever $\bm x_{[n]\setminus\{p\}} = \bm x'_{[n]\setminus\{p'\}}$, the single-deletion union
$E^p$ has exact cardinality $\xi^{q,n-1}_{0,2}$. -/
theorem card_eSingle_of_deleteAt_eq {n q : ℕ} {x x' : Fin n → Fin q}
    {p p' : Fin n} (h : TauCeti.deleteAt x p = TauCeti.deleteAt x' p') :
    (eSingle x x' p).card = xi0 q (n - 1) 2 := by
  rw [(eSingle_eq_subBallFinset_of_deleteAt_eq h).1, card_subBallFinset]

/-! ### Remark 3 and Claim 1: Adjacent-Swap Case -/

/-- Condition that $\bm x, \bm x' \in \Sigma_q^n$ differ at $i_1 < i_2$ with both cross-deleted
subsequences equal: $\bm x_{[n]\setminus\{i_1\}} = \bm x'_{[n]\setminus\{i_2\}}$ and
$\bm x_{[n]\setminus\{i_2\}} = \bm x'_{[n]\setminus\{i_1\}}$. -/
def IsAdjacentSwap {n q : ℕ} (x x' : Fin n → Fin q) (i₁ i₂ : Fin n) : Prop :=
  diffSupp x x' = {i₁, i₂} ∧ i₁ < i₂ ∧
    TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂ ∧
    TauCeti.deleteAt x i₂ = TauCeti.deleteAt x' i₁

theorem isAdjacentSwap_def {n q : ℕ} (x x' : Fin n → Fin q) (i₁ i₂ : Fin n) :
    IsAdjacentSwap x x' i₁ i₂ =
      (diffSupp x x' = {i₁, i₂} ∧ i₁ < i₂ ∧
        TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂ ∧
        TauCeti.deleteAt x i₂ = TauCeti.deleteAt x' i₁) := by
  rfl

@[simp, grind =]
theorem isAdjacentSwap_iff {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n} :
    IsAdjacentSwap x x' i₁ i₂ ↔
      diffSupp x x' = {i₁, i₂} ∧ i₁ < i₂ ∧
        TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂ ∧
        TauCeti.deleteAt x i₂ = TauCeti.deleteAt x' i₁ :=
  Iff.rfl

theorem IsAdjacentSwap.diffSupp_eq {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (h : IsAdjacentSwap x x' i₁ i₂) : diffSupp x x' = {i₁, i₂} :=
  h.1

theorem IsAdjacentSwap.lt {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (h : IsAdjacentSwap x x' i₁ i₂) : i₁ < i₂ :=
  h.2.1

theorem IsAdjacentSwap.deleteAt_first {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (h : IsAdjacentSwap x x' i₁ i₂) :
    TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂ :=
  h.2.2.1

theorem IsAdjacentSwap.deleteAt_second {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (h : IsAdjacentSwap x x' i₁ i₂) :
    TauCeti.deleteAt x i₂ = TauCeti.deleteAt x' i₁ :=
  h.2.2.2

/-- If $\mathrm{supp}(\bm x - \bm x') = \{i_1, i_2\}$ with $i_1 < i_2$,
$\bm x_{[n]\setminus\{i_1\}} = \bm x'_{[n]\setminus\{i_2\}}$, and
$\bm x_{[n]\setminus\{i_2\}} = \bm x'_{[n]\setminus\{i_1\}}$, then $i_2 = i_1 + 1$,
$x_{i_1} = x'_{i_2} \neq x_{i_2} = x'_{i_1}$, and $x_k = x'_k$ for all $k \notin \{i_1, i_2\}$. -/
theorem rem_both_i1_i2 {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (h : IsAdjacentSwap x x' i₁ i₂) :
    i₂.val = i₁.val + 1 ∧ x i₁ = x' i₂ ∧ x i₂ = x' i₁ ∧ x i₁ ≠ x i₂ ∧
      (∀ k : Fin n, k ≠ i₁ → k ≠ i₂ → x k = x' k) := by
  obtain ⟨hS, h12, hd1, hd2⟩ := h
  have hi₁_lt : i₁.val < i₂.val := h12
  have hn1 : i₁.val < n - 1 := by
    have := i₂.isLt
    omega
  let r : Fin (n - 1) := ⟨i₁.val, hn1⟩
  have hdel_ge : Fin.deleteIdx i₁ r = ⟨i₁.val + 1, by omega⟩ :=
    Fin.ext (Fin.deleteIdx_of_ge (le_refl i₁.val))
  have hdel_lt : Fin.deleteIdx i₂ r = i₁ := Fin.ext (Fin.deleteIdx_of_lt hi₁_lt)
  have heq1 : x ⟨i₁.val + 1, by omega⟩ = x' i₁ := by
    have := congrFun hd1 r
    rwa [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply, hdel_ge, hdel_lt] at this
  have heq2 : x i₁ = x' ⟨i₁.val + 1, by omega⟩ := by
    have := congrFun hd2 r
    rwa [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply, hdel_lt, hdel_ge] at this
  have hne_i₁ : x i₁ ≠ x' i₁ := mem_diffSupp.mp (hS ▸ by simp)
  have hmem_succ : (⟨i₁.val + 1, by omega⟩ : Fin n) ∈ diffSupp x x' := by
    rw [mem_diffSupp]
    intro heq
    exact hne_i₁ (heq2.trans (heq.symm.trans heq1))
  rw [hS, Finset.mem_insert, Finset.mem_singleton] at hmem_succ
  have hi₂_eq : i₂ = ⟨i₁.val + 1, by omega⟩ := by
    rcases hmem_succ with h_abs | h_ok
    · exfalso
      have := congrArg Fin.val h_abs
      change i₁.val + 1 = i₁.val at this
      omega
    · exact h_ok.symm
  refine ⟨by rw [hi₂_eq], by rw [hi₂_eq]; exact heq2, by rw [hi₂_eq]; exact heq1, ?_, ?_⟩
  · rw [hi₂_eq, heq1]
    exact hne_i₁
  · intro k hk1 hk2
    refine notMem_diffSupp.mp ?_
    rw [hS]
    simp [hk1, hk2]

theorem IsAdjacentSwap.consec {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (h : IsAdjacentSwap x x' i₁ i₂) : i₂.val = i₁.val + 1 :=
  (rem_both_i1_i2 h).1

theorem IsAdjacentSwap.two_le_n {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (h : IsAdjacentSwap x x' i₁ i₂) : 2 ≤ n := by
  have := h.consec
  have := i₂.isLt
  omega

theorem IsAdjacentSwap.two_le_q {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (h : IsAdjacentSwap x x' i₁ i₂) : 2 ≤ q := by
  have hne := (rem_both_i1_i2 h).2.2.2.1
  have := (x i₁).isLt
  have := (x i₂).isLt
  by_contra hlt
  exact hne (Fin.ext (by omega))

theorem IsAdjacentSwap.symm {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (h : IsAdjacentSwap x x' i₁ i₂) : IsAdjacentSwap x' x i₁ i₂ :=
  ⟨(diffSupp_comm x' x).trans h.1, h.2.1, h.2.2.2.symm, h.2.2.1.symm⟩

/-- Word reversal preserves `IsAdjacentSwap`, mapping $(i_1, i_2)$ to
$(i_2^{\mathrm{rev}}, i_1^{\mathrm{rev}})$. -/
theorem IsAdjacentSwap.rev {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (h : IsAdjacentSwap x x' i₁ i₂) :
    IsAdjacentSwap (revWord x) (revWord x') i₂.rev i₁.rev := by
  refine ⟨?_, Fin.rev_lt_rev.mpr h.2.1, ?_, ?_⟩
  · ext k
    rw [mem_diffSupp_revWord, h.1]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hk ↦ hk.elim (fun h1 ↦ Or.inr (by rw [← h1, Fin.rev_rev]))
        (fun h2 ↦ Or.inl (by rw [← h2, Fin.rev_rev])),
      fun hk ↦ hk.elim (fun h1 ↦ Or.inr (by rw [h1, Fin.rev_rev]))
        (fun h2 ↦ Or.inl (by rw [h2, Fin.rev_rev]))⟩
  · rw [deleteAt_revWord, deleteAt_revWord, h.2.2.2]
  · rw [deleteAt_revWord, deleteAt_revWord, h.2.2.1]

/-- First single-deletion ball identity for an adjacent-swap pair:
$E^{i_1} = B^{\mathrm{S}}_2(\bm x_{[n]\setminus\{i_1\}}) =
B^{\mathrm{S}}_2(\bm x'_{[n]\setminus\{i_2\}})$. -/
theorem claim_one_eSingle_first {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (h : IsAdjacentSwap x x' i₁ i₂) :
    eSingle x x' i₁ = subBallFinset 2 (TauCeti.deleteAt x i₁) ∧
      subBallFinset 2 (TauCeti.deleteAt x i₁) = subBallFinset 2 (TauCeti.deleteAt x' i₂) :=
  eSingle_eq_subBallFinset_of_deleteAt_eq h.2.2.1

/-- Second single-deletion ball identity for an adjacent-swap pair:
$E^{i_2} = B^{\mathrm{S}}_2(\bm x_{[n]\setminus\{i_2\}}) =
B^{\mathrm{S}}_2(\bm x'_{[n]\setminus\{i_1\}})$. -/
theorem claim_one_eSingle_second {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (h : IsAdjacentSwap x x' i₁ i₂) :
    eSingle x x' i₂ = subBallFinset 2 (TauCeti.deleteAt x i₂) ∧
      subBallFinset 2 (TauCeti.deleteAt x i₂) = subBallFinset 2 (TauCeti.deleteAt x' i₁) :=
  eSingle_eq_subBallFinset_of_deleteAt_eq h.2.2.2

/-- Difference support between $\bm x_{[n]\setminus\{i_1\}}$ and $\bm x_{[n]\setminus\{i_2\}}$ when
`IsAdjacentSwap x x' i₁ i₂`: they differ solely at coordinate $i_1$. -/
theorem claim_one_diffSupp {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (h : IsAdjacentSwap x x' i₁ i₂) :
    diffSupp (TauCeti.deleteAt x i₁) (TauCeti.deleteAt x i₂) =
      {⟨i₁.val, by have := h.consec; have := i₂.isLt; omega⟩} := by
  obtain ⟨hconsec, _, _, hne_ab, _⟩ := rem_both_i1_i2 h
  ext k
  rw [mem_diffSupp, Finset.mem_singleton, TauCeti.deleteAt_apply, TauCeti.deleteAt_apply]
  rcases lt_trichotomy k.val i₁.val with hlt | heq | hgt
  · have h1 : Fin.deleteIdx i₁ k = ⟨k.val, by omega⟩ := Fin.ext (Fin.deleteIdx_of_lt hlt)
    have h2 : Fin.deleteIdx i₂ k = ⟨k.val, by omega⟩ :=
      Fin.ext (Fin.deleteIdx_of_lt (by omega))
    rw [h1, h2]
    refine ⟨fun hne ↦ absurd rfl hne, fun hk ↦ ?_⟩
    simp only [Fin.ext_iff] at hk
    omega
  · have hk_eq : k = ⟨i₁.val, by have := i₂.isLt; omega⟩ := Fin.ext heq
    have h1 : Fin.deleteIdx i₁ k = i₂ :=
      Fin.ext ((Fin.deleteIdx_of_ge (by omega)).trans (by omega))
    have h2 : Fin.deleteIdx i₂ k = i₁ :=
      Fin.ext ((Fin.deleteIdx_of_lt (by omega)).trans heq)
    rw [h1, h2]
    exact ⟨fun _ ↦ hk_eq, fun _ ↦ hne_ab.symm⟩
  · have h1 : Fin.deleteIdx i₁ k = ⟨k.val + 1, by omega⟩ :=
      Fin.ext (Fin.deleteIdx_of_ge (by omega))
    have h2 : Fin.deleteIdx i₂ k = ⟨k.val + 1, by omega⟩ :=
      Fin.ext (Fin.deleteIdx_of_ge (by omega))
    rw [h1, h2]
    refine ⟨fun hne ↦ absurd rfl hne, fun hk ↦ ?_⟩
    simp only [Fin.ext_iff] at hk
    omega

/-- Hamming distance $d_{\mathrm{H}}(\bm x_{[n]\setminus\{i_1\}}, \bm x_{[n]\setminus\{i_2\}}) = 1$
for any adjacent-swap pair. -/
theorem claim_one_hammingDist {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (h : IsAdjacentSwap x x' i₁ i₂) :
    hammingDist (TauCeti.deleteAt x i₁) (TauCeti.deleteAt x i₂) = 1 := by
  rw [← card_diffSupp_eq_hammingDist, claim_one_diffSupp h, Finset.card_singleton]

/-- Exact polynomial cardinality of $E^{i_1} \cup E^{i_2}$ for an adjacent-swap pair:
$|E^{i_1} \cup E^{i_2}| = 2 \xi^{q,n-1}_{0,2} - \xi^{q,n-1}_{1,2} =
(q - 1)^2 n^2 - (4q^2 - 9q + 5) n + 4q^2 - 9q + 6$. -/
theorem claim_one_card {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (h : IsAdjacentSwap x x' i₁ i₂) :
    ((eSingle x x' i₁ ∪ eSingle x x' i₂).card : ℤ) =
        2 * (xi0 q (n - 1) 2 : ℤ) - (xi q (n - 1) 1 2 : ℤ) ∧
      ((eSingle x x' i₁ ∪ eSingle x x' i₂).card : ℤ) =
        ((q : ℤ) - 1) ^ 2 * (n : ℤ) ^ 2 -
          (4 * (q : ℤ) ^ 2 - 9 * (q : ℤ) + 5) * (n : ℤ) +
          (4 * (q : ℤ) ^ 2 - 9 * (q : ℤ) + 6) := by
  have h1 := (claim_one_eSingle_first h).1
  have h2 := (claim_one_eSingle_second h).1
  have hhq : 2 ≤ q := h.two_le_q
  have hhn : 2 ≤ n := h.two_le_n
  have hcard_u : (eSingle x x' i₁ ∪ eSingle x x' i₂).card +
      (eSingle x x' i₁ ∩ eSingle x x' i₂).card =
      (eSingle x x' i₁).card + (eSingle x x' i₂).card := Finset.card_union_add_card_inter _ _
  have hc1 : (eSingle x x' i₁).card = xi0 q (n - 1) 2 := by
    rw [h1, card_subBallFinset]
  have hc2 : (eSingle x x' i₂).card = xi0 q (n - 1) 2 := by
    rw [h2, card_subBallFinset]
  have hci : (eSingle x x' i₁ ∩ eSingle x x' i₂).card = xi q (n - 1) 1 2 := by
    rw [h1, h2, ← subBallInter_def]
    exact card_subBallInter_eq_xi 2 (claim_one_hammingDist h) le_rfl
  have heq1 : ((eSingle x x' i₁ ∪ eSingle x x' i₂).card : ℤ) =
      2 * (xi0 q (n - 1) 2 : ℤ) - (xi q (n - 1) 1 2 : ℤ) := by
    omega
  refine ⟨heq1, ?_⟩
  have hxi0 := xi0_two_sub_one_mul_two hhq (by omega : 1 ≤ n)
  have hxi1 := xi_one_two_int hhq hhn
  calc ((eSingle x x' i₁ ∪ eSingle x x' i₂).card : ℤ)
      = ((xi0 q (n - 1) 2 : ℕ) : ℤ) * 2 - ((xi q (n - 1) 1 2 : ℕ) : ℤ) := by
        rw [heq1]
        ring
    _ = ((q : ℤ) - 1) ^ 2 * (n : ℤ) ^ 2 -
          (4 * (q : ℤ) ^ 2 - 9 * (q : ℤ) + 5) * (n : ℤ) +
          (4 * (q : ℤ) ^ 2 - 9 * (q : ℤ) + 6) := by
        rw [hxi0, hxi1]
        ring

end Papers.arxiv_2601_07547

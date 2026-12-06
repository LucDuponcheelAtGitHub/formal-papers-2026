module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei-Huang Chang, Ma-Lian Chia, David Kuo,
   Guan-Ting Lai, "List-distance consistent vertices in trees are confined to a path",
   arXiv:2609.03803, https://arxiv.org/abs/2609.03803. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03803.TwoLeaves
public import PaperLib.Combinatorics.FailedZeroForcing.KaryTree

import Mathlib.Order.Prod.Lex.Basic

/-!
# Complete $k$-ary Trees

Formalization of Theorem 4.2 (`thm:kary`) of Chang–Chia–Kuo–Lai (`arXiv:2609.03803`): the exact
determination of `ldc(T^{k,h})` for all complete `k`-ary trees of height `h` (`k ≥ 2`, `h ≥ 1`).

## Main declarations

* `Papers.arxiv_2609_03803.completeKaryTreeOrder`: the vertex count
  `∑ j ∈ Finset.range (h + 1), k ^ j` of the complete `k`-ary tree of height `h`.
* `Papers.arxiv_2609_03803.completeKaryTreeOfHeight`: `T^{k,h}` realized on
  `SimpleGraph.completeKaryTree`.
* `Papers.arxiv_2609_03803.theorem_kary`: `ldc(T^{2,2}) = 5` and `ldc(T^{k,h}) = 3` for all
  other `k ≥ 2`, `h ≥ 1`.

## Source correspondence

* `thm:kary` (`kary.tex:50-202`)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_03803

open SimpleGraph

section CompleteKaryTrees

/-- The number of vertices `(k^{h+1} - 1) / (k - 1) = ∑_{j=0}^h k^j` of the complete `k`-ary
tree of height `h`. -/
def completeKaryTreeOrder (k h : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (h + 1), k ^ j

@[simp]
theorem completeKaryTreeOrder_zero (k : ℕ) : completeKaryTreeOrder k 0 = 1 := by
  simp [completeKaryTreeOrder]

theorem completeKaryTreeOrder_succ (k d : ℕ) :
    completeKaryTreeOrder k (d + 1) = completeKaryTreeOrder k d + k ^ (d + 1) := by
  simp [completeKaryTreeOrder, Finset.sum_range_succ]

theorem completeKaryTreeOrder_pos (k h : ℕ) : 0 < completeKaryTreeOrder k h := by
  induction h with
  | zero => simp
  | succ d ih => rw [completeKaryTreeOrder_succ]; omega

theorem completeKaryTreeOrder_succ_eq_mul_add_one (k d : ℕ) :
    completeKaryTreeOrder k (d + 1) = k * completeKaryTreeOrder k d + 1 := by
  induction d with
  | zero => simp [completeKaryTreeOrder_succ, Nat.add_comm]
  | succ d ih =>
    conv_lhs => rw [completeKaryTreeOrder_succ, ih]
    conv_rhs => rw [completeKaryTreeOrder_succ]
    ring

theorem completeKaryTreeOrder_mono (k : ℕ) : Monotone (completeKaryTreeOrder k) := by
  refine monotone_nat_of_le_succ fun d ↦ ?_
  rw [completeKaryTreeOrder_succ]
  omega

/-- The **complete `k`-ary tree of height `h`**, denoted `T^{k,h}`, realized via breadth-first heap
indexing on `Fin (completeKaryTreeOrder k h)`. -/
def completeKaryTreeOfHeight (k h : ℕ) : SimpleGraph (Fin (completeKaryTreeOrder k h)) :=
  SimpleGraph.completeKaryTree k (completeKaryTreeOrder k h)

instance instDecidableRelCompleteKaryTreeOfHeightAdj (k h : ℕ) :
    DecidableRel (completeKaryTreeOfHeight k h).Adj :=
  SimpleGraph.instDecidableRelCompleteKaryTreeAdj k (completeKaryTreeOrder k h)

/-- `completeKaryTreeOfHeight k h` is a tree whenever `1 ≤ k`. -/
theorem isTree_completeKaryTreeOfHeight {k h : ℕ} (hk : 1 ≤ k) :
    (completeKaryTreeOfHeight k h).IsTree :=
  isTree_completeKaryTree hk (completeKaryTreeOrder_pos k h)

/-- The root `0` of `completeKaryTreeOfHeight k h`. -/
def completeKaryRoot (k h : ℕ) : Fin (completeKaryTreeOrder k h) :=
  ⟨0, completeKaryTreeOrder_pos k h⟩

/-- The level (distance from the root) of a vertex `v` in `completeKaryTreeOfHeight k h`. -/
noncomputable def completeKaryLevel (k h : ℕ) (v : Fin (completeKaryTreeOrder k h)) : ℕ :=
  (completeKaryTreeOfHeight k h).dist (completeKaryRoot k h) v

/-- In any tree `T` rooted at `r`, `d(r, u) + d(r, v) = 2 d(r, med(r, u, v)) + d(u, v)`. -/
theorem dist_root_add_eq_two_mul_add_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r u v : V) :
    T.dist r u + T.dist r v = 2 * T.dist r (treeMedian hT r u v) + T.dist u v := by
  set w := treeMedian hT r u v
  have h1 : T.dist r w + T.dist w u = T.dist r u :=
    hT.dist_add_dist_eq_of_mem_uniquePath_support (treeMedian_mem_left hT r u v)
  have h2 : T.dist r w + T.dist w v = T.dist r v :=
    hT.dist_add_dist_eq_of_mem_uniquePath_support (treeMedian_mem_right hT r u v)
  have h3 : T.dist u w + T.dist w v = T.dist u v :=
    hT.dist_add_dist_eq_of_mem_uniquePath_support (treeMedian_mem_bottom hT r u v)
  have hcomm : T.dist u w = T.dist w u := SimpleGraph.dist_comm
  omega

private theorem dist_eq_succ_of_isChild {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r p v : V} (hchild : hT.IsChild r p v) :
    T.dist r v = T.dist r p + 1 := by
  have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hchild.2
  have h2 : T.dist p v = 1 := dist_eq_one_iff_adj.mpr hchild.1
  omega

/-- Exact level characterization in `completeKaryTreeOfHeight k h` (`2 ≤ k`, `d ≤ h`). -/
theorem completeKaryLevel_eq_iff {k h : ℕ} (hk : 2 ≤ k) {d : ℕ} (hd : d ≤ h)
    (v : Fin (completeKaryTreeOrder k h)) :
    completeKaryLevel k h v = d ↔
      (if d = 0 then v.val = 0
       else completeKaryTreeOrder k (d - 1) ≤ v.val ∧ v.val < completeKaryTreeOrder k d) := by
  have hTree := isTree_completeKaryTreeOfHeight (h := h) (by omega : 1 ≤ k)
  have hforward : ∀ (d : ℕ), d ≤ h → ∀ (v : Fin (completeKaryTreeOrder k h)),
      (if d = 0 then v.val = 0
       else completeKaryTreeOrder k (d - 1) ≤ v.val ∧ v.val < completeKaryTreeOrder k d) →
      completeKaryLevel k h v = d := by
    intro d
    induction d with
    | zero =>
      intro _ v hv
      simp only [↓reduceIte] at hv
      have hveq : v = completeKaryRoot k h := Fin.ext hv
      simp [completeKaryLevel, hveq, SimpleGraph.dist_self]
    | succ d ih =>
      intro hd' v hv
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hv
      have hd_pos : 1 ≤ completeKaryTreeOrder k d := completeKaryTreeOrder_pos k d
      have hv_pos : 0 < v.val := by omega
      let p : Fin (completeKaryTreeOrder k h) :=
        ⟨(v.val - 1) / k, (Nat.div_le_self _ _).trans_lt ((Nat.sub_le _ 1).trans_lt v.isLt)⟩
      have hp_cond : if d = 0 then p.val = 0
          else completeKaryTreeOrder k (d - 1) ≤ p.val ∧ p.val < completeKaryTreeOrder k d := by
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · simp only [↓reduceIte, completeKaryTreeOrder_zero,
            completeKaryTreeOrder_succ_eq_mul_add_one, mul_one] at hv ⊢
          exact Nat.div_eq_of_lt (by omega)
        · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdpos)
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hv ⊢
          change completeKaryTreeOrder k d' ≤ p.val ∧ p.val < completeKaryTreeOrder k d'.succ
          rw [completeKaryTreeOrder_succ_eq_mul_add_one k d',
            completeKaryTreeOrder_succ_eq_mul_add_one k (d' + 1)] at hv
          rw [completeKaryTreeOrder_succ_eq_mul_add_one k d']
          have hord_d1 : completeKaryTreeOrder k (d' + 1) = k * completeKaryTreeOrder k d' + 1 :=
            completeKaryTreeOrder_succ_eq_mul_add_one k d'
          rw [hord_d1] at hv
          have hcomm1 : completeKaryTreeOrder k d' * k = k * completeKaryTreeOrder k d' :=
            Nat.mul_comm _ _
          have hcomm2 : (k * completeKaryTreeOrder k d' + 1) * k =
              k * (k * completeKaryTreeOrder k d' + 1) := Nat.mul_comm _ _
          refine ⟨(Nat.le_div_iff_mul_le (by omega)).mpr (by omega),
            (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)⟩
      have hplvl : completeKaryLevel k h p = d := ih (by omega) p hp_cond
      have hchild : hTree.IsChild (completeKaryRoot k h) p v :=
        (isChild_completeKaryTree_iff (by omega) (completeKaryTreeOrder_pos k h) p v).mpr
          ⟨hv_pos, rfl⟩
      have hdist_child := dist_eq_succ_of_isChild hTree hchild
      dsimp only [completeKaryLevel] at hplvl ⊢
      omega
  have hexists : ∀ (m : ℕ), v.val < completeKaryTreeOrder k m →
      ∃ d ≤ m, if d = 0 then v.val = 0
        else completeKaryTreeOrder k (d - 1) ≤ v.val ∧ v.val < completeKaryTreeOrder k d := by
    intro m
    induction m with
    | zero =>
      intro hv0
      rw [completeKaryTreeOrder_zero] at hv0
      exact ⟨0, le_rfl, by simp; omega⟩
    | succ m ih =>
      intro hvm
      by_cases hlt : v.val < completeKaryTreeOrder k m
      · obtain ⟨d, hdm, hdcond⟩ := ih hlt
        exact ⟨d, by omega, hdcond⟩
      · exact ⟨m + 1, le_rfl, by simp; omega⟩
  refine ⟨fun hEq ↦ ?_, hforward d hd v⟩
  obtain ⟨d', hd'h, hd'cond⟩ := hexists h v.isLt
  have hEq' : completeKaryLevel k h v = d' := hforward d' hd'h v hd'cond
  have hd_eq : d' = d := hEq'.symm.trans hEq
  rwa [← hd_eq]

/-- Every vertex in `completeKaryTreeOfHeight k h` (`2 ≤ k`) has level at most `h`. -/
theorem completeKaryLevel_le_height {k h : ℕ} (hk : 2 ≤ k)
    (v : Fin (completeKaryTreeOrder k h)) :
    completeKaryLevel k h v ≤ h := by
  have hex : ∀ m : ℕ, v.val < completeKaryTreeOrder k m →
      ∃ d ≤ m, if d = 0 then v.val = 0
        else completeKaryTreeOrder k (d - 1) ≤ v.val ∧ v.val < completeKaryTreeOrder k d := by
    intro m
    induction m with
    | zero => intro hv0; rw [completeKaryTreeOrder_zero] at hv0; exact ⟨0, le_rfl, by simp; omega⟩
    | succ m ih =>
      intro hvm
      by_cases hlt : v.val < completeKaryTreeOrder k m
      · obtain ⟨d, hdm, hdcond⟩ := ih hlt; exact ⟨d, by omega, hdcond⟩
      · exact ⟨m + 1, le_rfl, by simp; omega⟩
  obtain ⟨d, hdh, hdcond⟩ := hex h v.isLt
  have hlvl := (completeKaryLevel_eq_iff hk hdh v).mpr hdcond
  omega

/-- Degrees and leaf characterization in `completeKaryTreeOfHeight k h` (`2 ≤ k`, `1 ≤ h`). -/
theorem completeKary_degree_eq {k h : ℕ} [DecidableRel (completeKaryTreeOfHeight k h).Adj]
    (hk : 2 ≤ k) (hh : 1 ≤ h) (v : Fin (completeKaryTreeOrder k h)) :
    (completeKaryTreeOfHeight k h).degree v =
      if completeKaryLevel k h v = 0 then k
      else if completeKaryLevel k h v < h then k + 1
      else 1 := by
  let T := completeKaryTreeOfHeight k h
  have hchild_set : ∀ u : Fin (completeKaryTreeOrder k h), completeKaryLevel k h u < h →
      (Finset.univ.filter (fun z : Fin (completeKaryTreeOrder k h) ↦
        0 < z.val ∧ (z.val - 1) / k = u.val)).card = k := by
    intro u hulvl
    have hu_lt : u.val < completeKaryTreeOrder k (h - 1) := by
      have hcond := (completeKaryLevel_eq_iff hk (le_of_lt hulvl) u).mp rfl
      rcases Nat.eq_zero_or_pos (completeKaryLevel k h u) with h0 | hpos
      · simp only [h0, ↓reduceIte] at hcond
        rw [hcond]
        exact completeKaryTreeOrder_pos k (h - 1)
      · have hne0 : completeKaryLevel k h u ≠ 0 := by omega
        simp only [hne0, ↓reduceIte] at hcond
        have hmono := completeKaryTreeOrder_mono k
          (show completeKaryLevel k h u ≤ h - 1 by omega)
        omega
    have hmul_bound : u.val * k + k < completeKaryTreeOrder k h := by
      have h1 : h = (h - 1) + 1 := by omega
      conv_rhs => rw [h1, completeKaryTreeOrder_succ_eq_mul_add_one]
      have hmul : (u.val + 1) * k ≤ completeKaryTreeOrder k (h - 1) * k :=
        Nat.mul_le_mul_right k (by omega)
      rw [Nat.add_mul, one_mul] at hmul
      have hcomm : completeKaryTreeOrder k (h - 1) * k = k * completeKaryTreeOrder k (h - 1) :=
        Nat.mul_comm _ _
      omega
    let f : Fin k → Fin (completeKaryTreeOrder k h) := fun r ↦
      ⟨u.val * k + 1 + r.val, by omega⟩
    have hf_inj : Function.Injective f := by
      intro r₁ r₂ heq
      have h1 := congrArg Fin.val heq
      dsimp only [f] at h1
      exact Fin.ext (by omega)
    have himg : (Finset.univ : Finset (Fin k)).image f =
        Finset.univ.filter (fun z : Fin (completeKaryTreeOrder k h) ↦
          0 < z.val ∧ (z.val - 1) / k = u.val) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, rfl⟩
        dsimp only [f]
        refine ⟨by omega, ?_⟩
        have hcomm : u.val * k = k * u.val := Nat.mul_comm _ _
        have hsub : u.val * k + 1 + r.val - 1 = r.val + k * u.val := by omega
        rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt r.isLt, zero_add]
      · rintro ⟨hzpos, hdiv⟩
        have hmod := Nat.div_add_mod (z.val - 1) k
        have hmodlt := Nat.mod_lt (z.val - 1) (by omega : 0 < k)
        rw [hdiv, Nat.mul_comm] at hmod
        exact ⟨⟨(z.val - 1) % k, hmodlt⟩, Fin.ext (by dsimp only [f]; omega)⟩
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hnochild : ∀ u : Fin (completeKaryTreeOrder k h), completeKaryLevel k h u = h →
      Finset.univ.filter (fun z : Fin (completeKaryTreeOrder k h) ↦
        0 < z.val ∧ (z.val - 1) / k = u.val) = ∅ := by
    intro u huh
    have hcond := (completeKaryLevel_eq_iff hk le_rfl u).mp huh
    simp only [show h ≠ 0 by omega, ↓reduceIte] at hcond
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro hzpos hdiv
    have hmod := Nat.div_add_mod (z.val - 1) k
    rw [hdiv, Nat.mul_comm] at hmod
    have h1 : h = (h - 1) + 1 := by omega
    have hzlt := z.isLt
    conv_rhs at hzlt => rw [h1, completeKaryTreeOrder_succ_eq_mul_add_one]
    have hmul_le : completeKaryTreeOrder k (h - 1) * k ≤ u.val * k :=
      Nat.mul_le_mul_right k hcond.1
    have hcomm : completeKaryTreeOrder k (h - 1) * k = k * completeKaryTreeOrder k (h - 1) :=
      Nat.mul_comm _ _
    omega
  rw [← card_neighborFinset_eq_degree]
  have hnb_decomp : T.neighborFinset v =
      (Finset.univ.filter (fun z : Fin (completeKaryTreeOrder k h) ↦
        0 < z.val ∧ (z.val - 1) / k = v.val)) ∪
      (if hv0 : 0 < v.val then
        {⟨(v.val - 1) / k, (Nat.div_le_self _ _).trans_lt ((Nat.sub_le _ 1).trans_lt v.isLt)⟩}
       else ∅) := by
    ext z
    simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [T, completeKaryTreeOfHeight, completeKaryTree_adj]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨hzpos, hdiv⟩ | ⟨hvpos, hdiv⟩⟩
      · exact Or.inl ⟨hzpos, hdiv⟩
      · right
        simp only [hvpos, ↓reduceDIte, Finset.mem_singleton]
        exact Fin.ext hdiv.symm
    · rintro (⟨hzpos, hdiv⟩ | hpar)
      · exact ⟨by omega, Or.inl ⟨hzpos, hdiv⟩⟩
      · split_ifs at hpar with hvpos
        · rw [Finset.mem_singleton] at hpar
          subst hpar
          exact ⟨by omega, Or.inr ⟨hvpos, rfl⟩⟩
        · simp at hpar
  have hdisj : Disjoint
      (Finset.univ.filter (fun z : Fin (completeKaryTreeOrder k h) ↦
        0 < z.val ∧ (z.val - 1) / k = v.val))
      (if hv0 : 0 < v.val then
        {⟨(v.val - 1) / k, (Nat.div_le_self _ _).trans_lt ((Nat.sub_le _ 1).trans_lt v.isLt)⟩}
       else ∅) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1
    split_ifs at hz2 with hvpos
    · rw [Finset.mem_singleton] at hz2
      have h1 := congrArg Fin.val hz2
      dsimp only at h1
      have hlt1 : (v.val - 1) / k < v.val :=
        (Nat.div_le_self (v.val - 1) k).trans_lt (Nat.sub_lt hvpos zero_lt_one)
      have hlt2 : (z.val - 1) / k < z.val :=
        (Nat.div_le_self (z.val - 1) k).trans_lt (Nat.sub_lt hz1.1 zero_lt_one)
      omega
    · simp at hz2
  rw [hnb_decomp, Finset.card_union_of_disjoint hdisj]
  have hlvl_le := completeKaryLevel_le_height hk v
  rcases Nat.eq_zero_or_pos (completeKaryLevel k h v) with hl0 | hlpos
  · have hv0 : v.val = 0 := by
      have hcond := (completeKaryLevel_eq_iff hk (by omega) v).mp hl0
      simp only [↓reduceIte] at hcond
      exact hcond
    have hnotpos : ¬0 < v.val := by omega
    simp only [hl0, hnotpos, ↓reduceIte, ↓reduceDIte, Finset.card_empty, add_zero]
    exact hchild_set v (by omega)
  · have hne0 : completeKaryLevel k h v ≠ 0 := by omega
    have hvpos : 0 < v.val := by
      have hcond := (completeKaryLevel_eq_iff hk hlvl_le v).mp rfl
      simp only [hne0, ↓reduceIte] at hcond
      have := completeKaryTreeOrder_pos k (completeKaryLevel k h v - 1)
      omega
    simp only [hne0, hvpos, ↓reduceIte, ↓reduceDIte, Finset.card_singleton]
    by_cases hlh : completeKaryLevel k h v < h
    · simp only [hlh, ↓reduceIte, hchild_set v hlh]
    · have hleq : completeKaryLevel k h v = h := by omega
      simp only [hlh, ↓reduceIte, hnochild v hleq, Finset.card_empty]

/-- In `completeKaryTreeOfHeight k h` (`2 ≤ k`, `1 ≤ h`), the only possible vertex of degree `2`
is the root when `k = 2`. -/
theorem degree_completeKaryTreeOfHeight_eq_two_iff {k h : ℕ}
    [DecidableRel (completeKaryTreeOfHeight k h).Adj]
    (hk : 2 ≤ k) (hh : 1 ≤ h) (v : Fin (completeKaryTreeOrder k h)) :
    (completeKaryTreeOfHeight k h).degree v = 2 ↔ k = 2 ∧ v = completeKaryRoot k h := by
  rw [completeKary_degree_eq hk hh v]
  split_ifs with hl0 hlh
  · have hv0 : v = completeKaryRoot k h := by
      apply Fin.ext
      have hcond := (completeKaryLevel_eq_iff hk (by omega) v).mp hl0
      simp only [↓reduceIte] at hcond
      exact hcond
    simp [hv0]
  · refine ⟨fun h ↦ by omega, fun ⟨hk2, hv0⟩ ↦ ?_⟩
    have : completeKaryLevel k h v = 0 := by
      simp [completeKaryLevel, hv0, SimpleGraph.dist_self]
    omega
  · refine ⟨fun h ↦ by omega, fun ⟨hk2, hv0⟩ ↦ ?_⟩
    have : completeKaryLevel k h v = 0 := by
      simp [completeKaryLevel, hv0, SimpleGraph.dist_self]
    omega

/-- **Theorem 4.2 (`thm:kary`)**: For all integers `k ≥ 2` and `h ≥ 1`,
`ldc(T^{2,2}) = 5` and `ldc(T^{k,h}) = 3` otherwise. -/
theorem theorem_kary {k h : ℕ} (hk : 2 ≤ k) (hh : 1 ≤ h) :
    listDistanceConsistency (completeKaryTreeOfHeight k h) =
      if k = 2 ∧ h = 2 then 5 else 3 := by
  have hcheck7 :
      let lvl : ℕ → ℕ := fun x ↦ if x = 0 then 0 else if x ≤ 2 then 1 else 2
      let side : ℕ → ℕ := fun x ↦ if x = 0 then 0 else if x = 1 ∨ x = 3 ∨ x = 4 then 1 else 2
      let d : Fin 7 → Fin 7 → ℕ := fun i j ↦
        if i = j then 0
        else if side i.val = side j.val then if lvl i.val = lvl j.val then 2 else 1
        else lvl i.val + lvl j.val
      let val : Fin 7 → ℕ := fun i ↦ match i with
        | 0 => 4 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 2 | 5 => 6 | 6 => 7
      ∀ x ∈ ({0, 1, 2, 4, 5} : Finset (Fin 7)), ∀ u v : Fin 7,
        d x u < d x v → Int.natAbs ((val x : ℤ) - val u) ≤ Int.natAbs ((val x : ℤ) - val v) := by
    decide
  classical
  let T := completeKaryTreeOfHeight k h
  have hTree : T.IsTree := isTree_completeKaryTreeOfHeight (by omega)
  -- Universal lower bound `3 ≤ ldc(T)` via `lemma_twoleaves`
  have hlower3 : 3 ≤ listDistanceConsistency T := by
    let u₀ : Fin (completeKaryTreeOrder k h) :=
      ⟨if h = 1 then 0 else completeKaryTreeOrder k (h - 2), by
        split_ifs with hh1
        · exact completeKaryTreeOrder_pos k h
        · have hlt_succ : completeKaryTreeOrder k (h - 2) < completeKaryTreeOrder k (h - 1) := by
            have h1 : h - 1 = (h - 2) + 1 := by omega
            rw [h1, completeKaryTreeOrder_succ_eq_mul_add_one]
            have hle_mul : completeKaryTreeOrder k (h - 2) ≤ k * completeKaryTreeOrder k (h - 2) :=
              Nat.le_mul_of_pos_left _ (by omega)
            omega
          exact lt_of_lt_of_le hlt_succ (completeKaryTreeOrder_mono k (by omega : h - 1 ≤ h))⟩
    have hu₀_lvl : completeKaryLevel k h u₀ = h - 1 := by
      rw [completeKaryLevel_eq_iff hk (by omega)]
      split_ifs with hh1
      · have heq1 : h = 1 := by omega
        simp [u₀, heq1]
      · have hne1 : h ≠ 1 := by omega
        have hsub : h - 1 - 1 = h - 2 := by omega
        rw [hsub]
        dsimp only [u₀]
        simp only [hne1, ↓reduceIte]
        refine ⟨le_rfl, ?_⟩
        have h1 : h - 1 = (h - 2) + 1 := by omega
        rw [h1, completeKaryTreeOrder_succ_eq_mul_add_one]
        have hle_mul : completeKaryTreeOrder k (h - 2) ≤ k * completeKaryTreeOrder k (h - 2) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
    have hu₀_bound : u₀.val < completeKaryTreeOrder k (h - 1) := by
      have hcond := (completeKaryLevel_eq_iff hk (by omega) u₀).mp hu₀_lvl
      split_ifs at hcond with hh1
      · rw [hcond]; exact completeKaryTreeOrder_pos k (h - 1)
      · exact hcond.2
    have hmul_bound : u₀.val * k + 2 < completeKaryTreeOrder k h := by
      have h1 : h = (h - 1) + 1 := by omega
      conv_rhs => rw [h1, completeKaryTreeOrder_succ_eq_mul_add_one]
      have hmul : (u₀.val + 1) * k ≤ completeKaryTreeOrder k (h - 1) * k :=
        Nat.mul_le_mul_right k (by omega)
      rw [Nat.add_mul, one_mul] at hmul
      have hcomm : completeKaryTreeOrder k (h - 1) * k = k * completeKaryTreeOrder k (h - 1) :=
        Nat.mul_comm _ _
      omega
    let x₁ : Fin (completeKaryTreeOrder k h) := ⟨u₀.val * k + 1, by omega⟩
    let x₂ : Fin (completeKaryTreeOrder k h) := ⟨u₀.val * k + 2, by omega⟩
    have hx12 : x₁ ≠ x₂ := by
      intro heq
      have h1 := congrArg Fin.val heq
      dsimp only [x₁, x₂] at h1
      omega
    have hw1 : T.Adj u₀ x₁ := by
      refine completeKaryTree_adj.mpr ⟨by omega, Or.inl ⟨by dsimp [x₁]; omega, ?_⟩⟩
      dsimp only [x₁]
      have hcomm : u₀.val * k = k * u₀.val := Nat.mul_comm _ _
      have hsub : u₀.val * k + 1 - 1 = 0 + k * u₀.val := by omega
      rw [hsub, Nat.add_mul_div_left _ _ (by omega)]
      simp
    have hw2 : T.Adj u₀ x₂ := by
      refine completeKaryTree_adj.mpr ⟨by omega, Or.inl ⟨by dsimp [x₂]; omega, ?_⟩⟩
      dsimp only [x₂]
      have hcomm : u₀.val * k = k * u₀.val := Nat.mul_comm _ _
      have hsub : u₀.val * k + 2 - 1 = 1 + k * u₀.val := by omega
      rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : 1 < k)]
      simp
    have hchild1 : hTree.IsChild (completeKaryRoot k h) u₀ x₁ :=
      (isChild_completeKaryTree_iff (by omega) (completeKaryTreeOrder_pos k h) u₀ x₁).mpr
        ⟨by dsimp [x₁]; omega, by
          dsimp only [x₁]
          have hcomm : u₀.val * k = k * u₀.val := Nat.mul_comm _ _
          have hsub : u₀.val * k + 1 - 1 = 0 + k * u₀.val := by omega
          rw [hsub, Nat.add_mul_div_left _ _ (by omega)]; simp⟩
    have hchild2 : hTree.IsChild (completeKaryRoot k h) u₀ x₂ :=
      (isChild_completeKaryTree_iff (by omega) (completeKaryTreeOrder_pos k h) u₀ x₂).mpr
        ⟨by dsimp [x₂]; omega, by
          dsimp only [x₂]
          have hcomm : u₀.val * k = k * u₀.val := Nat.mul_comm _ _
          have hsub : u₀.val * k + 2 - 1 = 1 + k * u₀.val := by omega
          rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : 1 < k)]; simp⟩
    have hl1_lvl : completeKaryLevel k h x₁ = h := by
      have hd := dist_eq_succ_of_isChild hTree hchild1
      change T.dist (completeKaryRoot k h) u₀ = h - 1 at hu₀_lvl
      change T.dist (completeKaryRoot k h) x₁ = h
      omega
    have hl2_lvl : completeKaryLevel k h x₂ = h := by
      have hd := dist_eq_succ_of_isChild hTree hchild2
      change T.dist (completeKaryRoot k h) u₀ = h - 1 at hu₀_lvl
      change T.dist (completeKaryRoot k h) x₂ = h
      omega
    have hne0 : h ≠ 0 := by omega
    have hl1 : T.IsLeaf x₁ := by
      rw [isLeaf_iff_degree_eq_one, completeKary_degree_eq hk hh x₁]
      simp [hl1_lvl, hne0]
    have hl2 : T.IsLeaf x₂ := by
      rw [isLeaf_iff_degree_eq_one, completeKary_degree_eq hk hh x₂]
      simp [hl2_lvl, hne0]
    exact lemma_twoleaves hTree hx12 hw1 hw2 hl1 hl2
  -- Lower bound `5 ≤ ldc(T^{2,2})`
  have hlower22 : k = 2 → h = 2 → 5 ≤ listDistanceConsistency T := by
    rintro rfl rfl
    have hord : completeKaryTreeOrder 2 2 = 7 := by decide
    let adj22 : Fin (completeKaryTreeOrder 2 2) → Fin (completeKaryTreeOrder 2 2) → Bool :=
      fun i j ↦ (0 < j.val && (j.val - 1) / 2 == i.val) || (0 < i.val && (i.val - 1) / 2 == j.val)
    have hadj22_iff : ∀ i j, T.Adj i j ↔ adj22 i j = true := by
      intro i j
      simp [T, completeKaryTreeOfHeight, completeKaryTree_adj, adj22]
    let lvl22 : ℕ → ℕ := fun x ↦ if x = 0 then 0 else if x ≤ 2 then 1 else 2
    let side22 : ℕ → ℕ :=
      fun x ↦ if x = 0 then 0 else if x = 1 ∨ x = 3 ∨ x = 4 then 1 else 2
    let d22 : Fin (completeKaryTreeOrder 2 2) → Fin (completeKaryTreeOrder 2 2) → ℕ :=
      fun i j ↦
        if i = j then 0
        else if side22 i.val = side22 j.val then
          if lvl22 i.val = lvl22 j.val then 2 else 1
        else lvl22 i.val + lvl22 j.val
    have hd22_0 : ∀ x y : Fin (completeKaryTreeOrder 2 2), d22 x y = 0 → x = y := by decide
    have hd22_1 : ∀ x y : Fin (completeKaryTreeOrder 2 2), d22 x y = 1 → adj22 x y = true := by
      decide
    have hd22_2 : ∀ x y : Fin (completeKaryTreeOrder 2 2),
        d22 x y = 2 → ∃ z, d22 x z = 1 ∧ d22 z y = 1 := by decide
    have hd22_3 : ∀ x y : Fin (completeKaryTreeOrder 2 2),
        d22 x y = 3 → ∃ z, d22 x z = 1 ∧ d22 z y = 2 := by decide
    have hd22_4 : ∀ x y : Fin (completeKaryTreeOrder 2 2),
        d22 x y = 4 → ∃ z, d22 x z = 2 ∧ d22 z y = 2 := by decide
    have hd22_le4 : ∀ x y : Fin (completeKaryTreeOrder 2 2), d22 x y ≤ 4 := by decide
    have hd22_step : ∀ x y z : Fin (completeKaryTreeOrder 2 2),
        adj22 x y = true → d22 x z ≤ d22 y z + 1 := by decide
    have hd22_eq : ∀ i j, T.dist i j = d22 i j := by
      intro i j
      apply le_antisymm
      · have hd1 : ∀ x y, d22 x y = 1 → T.dist x y ≤ 1 := fun x y h1 ↦
          (dist_eq_one_iff_adj.mpr ((hadj22_iff x y).mpr (hd22_1 x y h1))).le
        have hd2 : ∀ x y, d22 x y = 2 → T.dist x y ≤ 2 := by
          intro x y h2
          obtain ⟨z, hxz, hzy⟩ := hd22_2 x y h2
          exact hTree.connected.dist_triangle.trans (Nat.add_le_add (hd1 x z hxz) (hd1 z y hzy))
        have hle4 := hd22_le4 i j
        have hcases : d22 i j = 0 ∨ d22 i j = 1 ∨ d22 i j = 2 ∨ d22 i j = 3 ∨ d22 i j = 4 := by
          omega
        rcases hcases with h0 | h1 | h2 | h3 | h4
        · have hij := hd22_0 i j h0
          subst hij
          simp [SimpleGraph.dist_self, h0]
        · rw [h1]; exact hd1 i j h1
        · rw [h2]; exact hd2 i j h2
        · obtain ⟨z, hxz, hzy⟩ := hd22_3 i j h3
          rw [h3]
          exact hTree.connected.dist_triangle.trans (Nat.add_le_add (hd1 i z hxz) (hd2 z j hzy))
        · obtain ⟨z, hxz, hzy⟩ := hd22_4 i j h4
          rw [h4]
          exact hTree.connected.dist_triangle.trans (Nat.add_le_add (hd2 i z hxz) (hd2 z j hzy))
      · obtain ⟨w, hw⟩ := hTree.connected.exists_walk_length_eq_dist i j
        rw [← hw]
        induction w with
        | nil => simp [d22]
        | @cons u0 u w_end hadj w' ih =>
          have hw' : w'.length = T.dist u w_end := by
            have hle := T.dist_le w'
            have htri : T.dist u0 w_end ≤ 1 + T.dist u w_end := by
              calc T.dist u0 w_end ≤ T.dist u0 u + T.dist u w_end := hTree.connected.dist_triangle
                _ = 1 + T.dist u w_end := by rw [dist_eq_one_iff_adj.mpr hadj]
            simp only [Walk.length_cons] at hw
            omega
          have h1 := hd22_step u0 u w_end ((hadj22_iff u0 u).mp hadj)
          have h2 := ih hw'
          simp only [Walk.length_cons]
          omega
    let val7 : ℕ → ℕ := fun i ↦ match i with
      | 0 => 3 | 1 => 2 | 2 => 4 | 3 => 0 | 4 => 1 | 5 => 5 | _ => 6
    let inv7 : ℕ → ℕ := fun j ↦ match j with
      | 3 => 0 | 2 => 1 | 4 => 2 | 0 => 3 | 1 => 4 | 5 => 5 | _ => 6
    have hval7_lt : ∀ n < 7, val7 n < 7 := by
      intro n hn
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hinv7_lt : ∀ n < 7, inv7 n < 7 := by
      intro n hn
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hinv_val7 : ∀ n < 7, inv7 (val7 n) = n := by
      intro n hn
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hval_inv7 : ∀ n < 7, val7 (inv7 n) = n := by
      intro n hn
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hord7 : completeKaryTreeOrder 2 2 = 7 := hord
    have hcard7 : Fintype.card (Fin (completeKaryTreeOrder 2 2)) = 7 := by
      rw [Fintype.card_fin, hord]
    let c22 : VertexLabeling (Fin (completeKaryTreeOrder 2 2)) :=
      { toFun := fun i ↦
          ⟨val7 i.val, by have hi := i.isLt; have := hval7_lt i.val (by omega); omega⟩
        invFun := fun j ↦
          ⟨inv7 j.val, by have hj := j.isLt; have := hinv7_lt j.val (by omega); omega⟩
        left_inv := fun i ↦ Fin.ext (by have hi := i.isLt; exact hinv_val7 i.val (by omega))
        right_inv := fun j ↦ Fin.ext (by have hj := j.isLt; exact hval_inv7 j.val (by omega)) }
    have hlbl22 : ∀ z : Fin (completeKaryTreeOrder 2 2),
        oneBasedLabel c22 z =
          (match (⟨z.val, by rw [← hord]; exact z.isLt⟩ : Fin 7) with
            | 0 => 4 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 2 | 5 => 6 | 6 => 7) := by
      intro z
      have hz := z.isLt
      change val7 z.val + 1 = _
      rcases (by omega : z.val = 0 ∨ z.val = 1 ∨ z.val = 2 ∨ z.val = 3 ∨
        z.val = 4 ∨ z.val = 5 ∨ z.val = 6) with h0 | h1 | h2 | h3 | h4 | h5 | h6
      · simp only [h0]; rfl
      · simp only [h1]; rfl
      · simp only [h2]; rfl
      · simp only [h3]; rfl
      · simp only [h4]; rfl
      · simp only [h5]; rfl
      · simp only [h6]; rfl
    have hd22_fin7 : ∀ x y : Fin (completeKaryTreeOrder 2 2),
        d22 x y =
          (let lvl : ℕ → ℕ := fun n ↦ if n = 0 then 0 else if n ≤ 2 then 1 else 2
           let side : ℕ → ℕ := fun n ↦ if n = 0 then 0 else if n = 1 ∨ n = 3 ∨ n = 4 then 1 else 2
           let x' : Fin 7 := ⟨x.val, by rw [← hord]; exact x.isLt⟩
           let y' : Fin 7 := ⟨y.val, by rw [← hord]; exact y.isLt⟩
           if x' = y' then 0
           else if side x'.val = side y'.val then if lvl x'.val = lvl y'.val then 2 else 1
           else lvl x'.val + lvl y'.val) := by
      intro x y
      simp only [d22, side22, lvl22, Fin.ext_iff]
    let S22 : Finset (Fin (completeKaryTreeOrder 2 2)) :=
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩}
    have hsub5 : S22 ⊆ consistentSet T c22 := by
      intro x hx
      rw [mem_consistentSet]
      intro u v hdist
      rw [hd22_eq, hd22_eq, hd22_fin7, hd22_fin7] at hdist
      simp only [labelDist_def, hlbl22]
      let x' : Fin 7 := ⟨x.val, by rw [← hord]; exact x.isLt⟩
      let u' : Fin 7 := ⟨u.val, by rw [← hord]; exact u.isLt⟩
      let v' : Fin 7 := ⟨v.val, by rw [← hord]; exact v.isLt⟩
      have hx' : x' ∈ ({0, 1, 2, 4, 5} : Finset (Fin 7)) := by
        simp only [S22, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, x'] at hx ⊢
        rcases hx with h | h | h | h | h <;> simp [h]
      exact hcheck7 x' hx' u' v' hdist
    have hcard5 : S22.card = 5 := by decide
    calc 5 = S22.card := hcard5.symm
      _ ≤ (consistentSet T c22).card := Finset.card_le_card hsub5
      _ ≤ listDistanceConsistency T := le_listDistanceConsistency_of_card c22 le_rfl
  -- Upper bound for any labeling `c` of `T`
  have hupper : ∀ c : VertexLabeling (Fin (completeKaryTreeOrder k h)),
      (consistentSet T c).card ≤ if k = 2 ∧ h = 2 then 5 else 3 := by
    intro c
    by_cases hS4 : (consistentSet T c).card ≤ 3
    · split_ifs <;> omega
    push Not at hS4
    have hS2 : 2 ≤ (consistentSet T c).card := by omega
    have hS_ne : (consistentSet T c).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha_mem, ha_min⟩ :=
      Finset.exists_min_image (consistentSet T c) (oneBasedLabel c) hS_ne
    obtain ⟨b, hb_mem, hb_max⟩ :=
      Finset.exists_max_image (consistentSet T c) (oneBasedLabel c) hS_ne
    let p := hTree.uniquePath a b
    let m := p.length + 1
    obtain ⟨hpart1, _, _⟩ := theorem_path hTree c hS2 ha_mem hb_mem ha_min hb_max
    have hm_ge4 : 4 ≤ m := by
      have hcard_le : (consistentSet T c).card ≤ m := by
        calc (consistentSet T c).card
            ≤ p.support.toFinset.card :=
              Finset.card_le_card (fun x hx ↦ List.mem_toFinset.mpr (hpart1 x hx))
          _ ≤ p.support.length := List.toFinset_card_le _
          _ = m := Walk.length_support p
      omega
    -- `h = 1` is impossible because `diam(T^{k,1}) = 2`, so `m ≤ 3`
    have hh_ge2 : 2 ≤ h := by
      by_contra hh1
      have hheq : h = 1 := by omega
      have hla := completeKaryLevel_le_height hk a
      have hlb := completeKaryLevel_le_height hk b
      change T.dist (completeKaryRoot k h) a ≤ h at hla
      change T.dist (completeKaryRoot k h) b ≤ h at hlb
      have htri : T.dist a b ≤ T.dist a (completeKaryRoot k h) + T.dist (completeKaryRoot k h) b :=
        hTree.connected.dist_triangle
      rw [SimpleGraph.dist_comm (u := a) (v := completeKaryRoot k h)] at htri
      have hplen := hTree.uniquePath_length_eq_dist a b
      dsimp only [m, p] at hm_ge4
      omega
    -- Apply `corollary_ballgrowth` with `t = 1` and `t = 2`
    have hbg1 := corollary_ballgrowth hTree c hS2 ha_mem hb_mem ha_min hb_max
      (t := 1) le_rfl (by dsimp only [m, p] at hm_ge4; omega)
    have hbg2 := corollary_ballgrowth hTree c hS2 ha_mem hb_mem ha_min hb_max
      (t := 2) (by decide) (by dsimp only [m, p] at hm_ge4; omega)
    have hball1_a : T.degree a ≤ 3 := by
      have hsub : insert a (T.neighborFinset a) ⊆ T.closedBallFinset a 1 := by
        intro z hz
        rw [hTree.connected.mem_closedBallFinset_iff]
        simp only [Finset.mem_insert, mem_neighborFinset] at hz
        rcases hz with rfl | hadj
        · simp [SimpleGraph.dist_self]
        · rw [dist_eq_one_iff_adj.mpr hadj]
      have ha_not : a ∉ T.neighborFinset a := by simp [mem_neighborFinset]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem ha_not, card_neighborFinset_eq_degree] at hcard
      have := hbg1.2.1
      omega
    have hball1_b : T.degree b ≤ 3 := by
      have hsub : insert b (T.neighborFinset b) ⊆ T.closedBallFinset b 1 := by
        intro z hz
        rw [hTree.connected.mem_closedBallFinset_iff]
        simp only [Finset.mem_insert, mem_neighborFinset] at hz
        rcases hz with rfl | hadj
        · simp [SimpleGraph.dist_self]
        · rw [dist_eq_one_iff_adj.mpr hadj]
      have hb_not : b ∉ T.neighborFinset b := by simp [mem_neighborFinset]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hb_not, card_neighborFinset_eq_degree] at hcard
      have := hbg1.2.2.2
      omega
    have hbr := corollary_branch hTree c hS2 ha_mem hb_mem ha_min hb_max
    by_cases hk3 : 3 ≤ k
    · -- Case 1: `k ≥ 3`
      have ha_leaf : completeKaryLevel k h a = h := by
        have hdeg := completeKary_degree_eq hk (by omega) a
        rw [hdeg] at hball1_a
        split_ifs at hball1_a with hl0 hlh
        · -- `k = 3` and `a = root`: then `|B_2(a)| ≥ 13 > 6`, contradiction
          have hkeq : k = 3 := by omega
          have ha0 : a = completeKaryRoot k h := by
            apply Fin.ext
            have h := (completeKaryLevel_eq_iff hk (by omega) a).mp hl0
            simp only [↓reduceIte] at h
            exact h
          have hS2_le : 13 ≤ completeKaryTreeOrder k h := by
            have hmono := completeKaryTreeOrder_mono k hh_ge2
            have h2 : completeKaryTreeOrder 3 2 = 13 := by decide
            rw [hkeq] at hmono ⊢
            omega
          have hsub13 : (Finset.univ.filter (fun z : Fin (completeKaryTreeOrder k h) ↦
              z.val < 13)) ⊆ T.closedBallFinset a 2 := by
            intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            rw [hTree.connected.mem_closedBallFinset_iff, ha0]
            have h2 : completeKaryTreeOrder k 2 = 13 := by rw [hkeq]; decide
            have hex : z.val = 0 ∨
                (completeKaryTreeOrder k 0 ≤ z.val ∧ z.val < completeKaryTreeOrder k 1) ∨
                (completeKaryTreeOrder k 1 ≤ z.val ∧ z.val < completeKaryTreeOrder k 2) := by
              simp only [completeKaryTreeOrder_zero, completeKaryTreeOrder_succ_eq_mul_add_one,
                hkeq]
              omega
            rcases hex with hz0 | hz1 | hz2
            · have := (completeKaryLevel_eq_iff hk (by omega) z (d := 0)).mpr
                (by simp only [↓reduceIte]; exact hz0)
              dsimp [completeKaryLevel, T] at this ⊢; omega
            · have := (completeKaryLevel_eq_iff hk (by omega) z (d := 1)).mpr
                (by simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; exact hz1)
              dsimp [completeKaryLevel, T] at this ⊢; omega
            · have := (completeKaryLevel_eq_iff hk hh_ge2 z (d := 2)).mpr
                (by simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]; exact hz2)
              dsimp [completeKaryLevel, T] at this ⊢; omega
          have hcard13 : (Finset.univ.filter (fun z : Fin (completeKaryTreeOrder k h) ↦
              z.val < 13)).card = 13 := by
            let g : Fin 13 → Fin (completeKaryTreeOrder k h) := fun i ↦ ⟨i.val, by omega⟩
            have hg_inj : Function.Injective g :=
              fun i j hij ↦ Fin.ext (congrArg (Fin.val : Fin (completeKaryTreeOrder k h) → ℕ) hij)
            have himg : (Finset.univ : Finset (Fin 13)).image g =
                Finset.univ.filter (fun z : Fin (completeKaryTreeOrder k h) ↦ z.val < 13) := by
              ext z
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
                Fin.ext_iff, g]
              exact ⟨by rintro ⟨i, hi⟩; rw [← hi]; exact i.isLt, fun hz ↦ ⟨⟨z.val, hz⟩, rfl⟩⟩
            rw [← himg, Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
          have hle6 := hbg2.2.1
          have := Finset.card_le_card hsub13
          omega
        · omega
        · have := completeKaryLevel_le_height hk a; omega
      have hb_leaf : completeKaryLevel k h b = h := by
        have hdeg := completeKary_degree_eq hk (by omega) b
        rw [hdeg] at hball1_b
        split_ifs at hball1_b with hl0 hlh
        · have hkeq : k = 3 := by omega
          have hb0 : b = completeKaryRoot k h := by
            apply Fin.ext
            have h := (completeKaryLevel_eq_iff hk (by omega) b).mp hl0
            simp only [↓reduceIte] at h
            exact h
          have hS2_le : 13 ≤ completeKaryTreeOrder k h := by
            have hmono := completeKaryTreeOrder_mono k hh_ge2
            have h2 : completeKaryTreeOrder 3 2 = 13 := by decide
            rw [hkeq] at hmono ⊢
            omega
          have hsub13 : (Finset.univ.filter (fun z : Fin (completeKaryTreeOrder k h) ↦
              z.val < 13)) ⊆ T.closedBallFinset b 2 := by
            intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            rw [hTree.connected.mem_closedBallFinset_iff, hb0]
            have h2 : completeKaryTreeOrder k 2 = 13 := by rw [hkeq]; decide
            have hex : z.val = 0 ∨
                (completeKaryTreeOrder k 0 ≤ z.val ∧ z.val < completeKaryTreeOrder k 1) ∨
                (completeKaryTreeOrder k 1 ≤ z.val ∧ z.val < completeKaryTreeOrder k 2) := by
              simp only [completeKaryTreeOrder_zero, completeKaryTreeOrder_succ_eq_mul_add_one,
                hkeq]
              omega
            rcases hex with hz0 | hz1 | hz2
            · have := (completeKaryLevel_eq_iff hk (by omega) z (d := 0)).mpr
                (by simp only [↓reduceIte]; exact hz0)
              dsimp [completeKaryLevel, T] at this ⊢; omega
            · have := (completeKaryLevel_eq_iff hk (by omega) z (d := 1)).mpr
                (by simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; exact hz1)
              dsimp [completeKaryLevel, T] at this ⊢; omega
            · have := (completeKaryLevel_eq_iff hk hh_ge2 z (d := 2)).mpr
                (by simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]; exact hz2)
              dsimp [completeKaryLevel, T] at this ⊢; omega
          have hcard13 : (Finset.univ.filter (fun z : Fin (completeKaryTreeOrder k h) ↦
              z.val < 13)).card = 13 := by
            let g : Fin 13 → Fin (completeKaryTreeOrder k h) := fun i ↦ ⟨i.val, by omega⟩
            have hg_inj : Function.Injective g :=
              fun i j hij ↦ Fin.ext (congrArg (Fin.val : Fin (completeKaryTreeOrder k h) → ℕ) hij)
            have himg : (Finset.univ : Finset (Fin 13)).image g =
                Finset.univ.filter (fun z : Fin (completeKaryTreeOrder k h) ↦ z.val < 13) := by
              ext z
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
                Fin.ext_iff, g]
              exact ⟨by rintro ⟨i, hi⟩; rw [← hi]; exact i.isLt, fun hz ↦ ⟨⟨z.val, hz⟩, rfl⟩⟩
            rw [← himg, Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
          have hle6 := hbg2.2.2.2
          have := Finset.card_le_card hsub13
          omega
        · omega
        · have := completeKaryLevel_le_height hk b; omega
      have hparity := dist_root_add_eq_two_mul_add_dist hTree (completeKaryRoot k h) a b
      change T.dist (completeKaryRoot k h) a = h at ha_leaf
      change T.dist (completeKaryRoot k h) b = h at hb_leaf
      have hp_len := hTree.uniquePath_length_eq_dist a b
      have hm_ge5 : 5 ≤ m := by dsimp only [m, p] at hm_ge4 ⊢; omega
      have hdeg_p2 := hbr.2.2 2 le_rfl (by dsimp only [m, p] at hm_ge5 ⊢; omega)
      rw [degree_completeKaryTreeOfHeight_eq_two_iff hk (by omega)] at hdeg_p2
      omega
    · -- Case 2: `k = 2`
      have hk2 : k = 2 := by omega
      -- At most one index in `[2, m - 3]` has degree `2` (only the root), so `m ≤ 5`
      have hm_le5 : m ≤ 5 := by
        by_contra hm6
        have hdeg2 := hbr.2.2 2 le_rfl (by dsimp only [m, p] at hm6 ⊢; omega)
        have hdeg3 := hbr.2.2 3 (by decide) (by dsimp only [m, p] at hm6 ⊢; omega)
        rw [degree_completeKaryTreeOfHeight_eq_two_iff hk (by omega)] at hdeg2 hdeg3
        have hp23 : p.getVert 2 = p.getVert 3 := hdeg2.2.trans hdeg3.2.symm
        have hadj23 : T.Adj (p.getVert 2) (p.getVert 3) := by
          simpa using p.adj_getVert_succ (by dsimp only [m] at hm6; omega : 2 < p.length)
        rw [hp23] at hadj23
        exact T.loopless.irrefl _ hadj23
      by_cases hh2 : h = 2
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot ⟨hk2, hh2⟩).elim)]
        have hcard_le : (consistentSet T c).card ≤ m := by
          calc (consistentSet T c).card
              ≤ p.support.toFinset.card :=
                Finset.card_le_card (fun x hx ↦ List.mem_toFinset.mpr (hpart1 x hx))
            _ ≤ p.support.length := List.toFinset_card_le _
            _ = m := Walk.length_support p
        omega
      · -- Subcase `k = 2` and `h ≥ 3`: derive contradiction
        have hh_ge3 : 3 ≤ h := by omega
        -- Every vertex at level `≤ h - 2` has `|B_2(v)| ≥ 7 > 6`
        have hlvl_ge_hm1 : ∀ v : Fin (completeKaryTreeOrder k h),
            (T.closedBallFinset v 2).card ≤ 6 → h - 1 ≤ completeKaryLevel k h v := by
          intro v hball2
          by_contra hlt
          have hvlvl : completeKaryLevel k h v ≤ h - 2 := by omega
          have hv_lt : v.val < completeKaryTreeOrder k (h - 2) := by
            have hcond := (completeKaryLevel_eq_iff hk (by omega) v).mp rfl
            rcases Nat.eq_zero_or_pos (completeKaryLevel k h v) with h0 | hpos
            · simp only [h0, ↓reduceIte] at hcond
              rw [hcond]
              exact completeKaryTreeOrder_pos k (h - 2)
            · have hne0 : completeKaryLevel k h v ≠ 0 := by omega
              rw [ite_eq_right_iff.mpr (fun h0' ↦ (hne0 h0').elim)] at hcond
              exact lt_of_lt_of_le hcond.2 (completeKaryTreeOrder_mono k (by omega))
          have hbound_c : v.val * k + 2 < completeKaryTreeOrder k (h - 1) := by
            have h1 : h - 1 = (h - 2) + 1 := by omega
            rw [h1, completeKaryTreeOrder_succ_eq_mul_add_one]
            have hmul : (v.val + 1) * k ≤ completeKaryTreeOrder k (h - 2) * k :=
              Nat.mul_le_mul_right k (by omega)
            rw [Nat.add_mul, one_mul] at hmul
            have hcomm :
                completeKaryTreeOrder k (h - 2) * k = k * completeKaryTreeOrder k (h - 2) :=
              Nat.mul_comm _ _
            omega
          have hbound_g : (v.val * k + 2) * k + 2 < completeKaryTreeOrder k h := by
            have h1 : h = (h - 1) + 1 := by omega
            conv_rhs => rw [h1, completeKaryTreeOrder_succ_eq_mul_add_one]
            have hmul : (v.val * k + 3) * k ≤ completeKaryTreeOrder k (h - 1) * k :=
              Nat.mul_le_mul_right k (by omega)
            rw [Nat.add_mul] at hmul
            have hexp : (v.val * k + 2) * k = (v.val * k) * k + 2 * k := by ring
            have hcomm :
                completeKaryTreeOrder k (h - 1) * k = k * completeKaryTreeOrder k (h - 1) :=
              Nat.mul_comm _ _
            omega
          have hord_le : completeKaryTreeOrder k (h - 1) ≤ completeKaryTreeOrder k h :=
            completeKaryTreeOrder_mono k (by omega)
          have hle12 : (v.val * k + 1) * k ≤ (v.val * k + 2) * k :=
            Nat.mul_le_mul_right k (by omega)
          let v0 : Fin (completeKaryTreeOrder k h) := v
          let v1 : Fin (completeKaryTreeOrder k h) := ⟨v.val * k + 1, by omega⟩
          let v2 : Fin (completeKaryTreeOrder k h) := ⟨v.val * k + 2, by omega⟩
          let v3 : Fin (completeKaryTreeOrder k h) := ⟨(v.val * k + 1) * k + 1, by omega⟩
          let v4 : Fin (completeKaryTreeOrder k h) := ⟨(v.val * k + 1) * k + 2, by omega⟩
          let v5 : Fin (completeKaryTreeOrder k h) := ⟨(v.val * k + 2) * k + 1, by omega⟩
          let v6 : Fin (completeKaryTreeOrder k h) := ⟨(v.val * k + 2) * k + 2, by omega⟩
          have hadj_c : ∀ x y : Fin (completeKaryTreeOrder k h),
              0 < y.val → (y.val - 1) / k = x.val → T.Adj x y :=
            fun x y hypos hdiv ↦ completeKaryTree_adj.mpr ⟨by omega, Or.inl ⟨hypos, hdiv⟩⟩
          have hv01 : T.Adj v0 v1 := hadj_c v0 v1 (by dsimp [v1]; omega) (by
            dsimp [v0, v1]
            exact Nat.mul_div_cancel _ (by omega))
          have hv02 : T.Adj v0 v2 := hadj_c v0 v2 (by dsimp [v2]; omega) (by
            dsimp [v0, v2]
            have hsub : v.val * k + 1 = 1 + k * v.val := by ring
            rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : 1 < k)]
            simp)
          have hv13 : T.Adj v1 v3 := hadj_c v1 v3 (by dsimp [v3]; omega) (by
            dsimp [v1, v3]
            exact Nat.mul_div_cancel _ (by omega))
          have hv14 : T.Adj v1 v4 := hadj_c v1 v4 (by dsimp [v4]; omega) (by
            dsimp [v1, v4]
            have hsub : (v.val * k + 1) * k + 1 = 1 + k * (v.val * k + 1) := by ring
            rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : 1 < k)]
            simp)
          have hv25 : T.Adj v2 v5 := hadj_c v2 v5 (by dsimp [v5]; omega) (by
            dsimp [v2, v5]
            exact Nat.mul_div_cancel _ (by omega))
          have hv26 : T.Adj v2 v6 := hadj_c v2 v6 (by dsimp [v6]; omega) (by
            dsimp [v2, v6]
            have hsub : (v.val * k + 2) * k + 1 = 1 + k * (v.val * k + 2) := by ring
            rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : 1 < k)]
            simp)
          let S7 : Finset (Fin (completeKaryTreeOrder k h)) := {v0, v1, v2, v3, v4, v5, v6}
          have hsub7 : S7 ⊆ T.closedBallFinset v 2 := by
            intro z hz
            rw [hTree.connected.mem_closedBallFinset_iff]
            simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp [SimpleGraph.dist_self]
            · rw [dist_eq_one_iff_adj.mpr hv01]; decide
            · rw [dist_eq_one_iff_adj.mpr hv02]; decide
            · calc T.dist v0 v3 ≤ T.dist v0 v1 + T.dist v1 v3 := hTree.connected.dist_triangle
                _ = 2 := by rw [dist_eq_one_iff_adj.mpr hv01, dist_eq_one_iff_adj.mpr hv13]
            · calc T.dist v0 v4 ≤ T.dist v0 v1 + T.dist v1 v4 := hTree.connected.dist_triangle
                _ = 2 := by rw [dist_eq_one_iff_adj.mpr hv01, dist_eq_one_iff_adj.mpr hv14]
            · calc T.dist v0 v5 ≤ T.dist v0 v2 + T.dist v2 v5 := hTree.connected.dist_triangle
                _ = 2 := by rw [dist_eq_one_iff_adj.mpr hv02, dist_eq_one_iff_adj.mpr hv25]
            · calc T.dist v0 v6 ≤ T.dist v0 v2 + T.dist v2 v6 := hTree.connected.dist_triangle
                _ = 2 := by rw [dist_eq_one_iff_adj.mpr hv02, dist_eq_one_iff_adj.mpr hv26]
          have hcard7 : S7.card = 7 := by
            have hinj : Function.Injective (fun i : Fin 7 ↦ match i with
                | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | 6 => v6) := by
              intro i j hij
              have hval := congrArg Fin.val hij
              fin_cases i <;> fin_cases j <;> dsimp [v0, v1, v2, v3, v4, v5, v6] at hval <;>
                simp only [hk2] at hval <;> first | rfl | omega
            have himg7 : (Finset.univ : Finset (Fin 7)).image (fun i : Fin 7 ↦ match i with
                | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | 6 => v6) = S7 := by
              ext z
              simp only [S7, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              refine ⟨?_, ?_⟩
              · rintro ⟨i, rfl⟩; fin_cases i <;> simp
              · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
                · exact ⟨0, rfl⟩
                · exact ⟨1, rfl⟩
                · exact ⟨2, rfl⟩
                · exact ⟨3, rfl⟩
                · exact ⟨4, rfl⟩
                · exact ⟨5, rfl⟩
                · exact ⟨6, rfl⟩
            rw [← himg7, Finset.card_image_of_injective _ hinj, Finset.card_fin]
          have := Finset.card_le_card hsub7
          omega
        have hla_ge := hlvl_ge_hm1 a hbg2.2.1
        have hlb_ge := hlvl_ge_hm1 b hbg2.2.2.2
        have hla_le := completeKaryLevel_le_height hk a
        have hlb_le := completeKaryLevel_le_height hk b
        have hparity := dist_root_add_eq_two_mul_add_dist hTree (completeKaryRoot k h) a b
        have hp_len := hTree.uniquePath_length_eq_dist a b
        by_cases hsame : completeKaryLevel k h a = completeKaryLevel k h b
        · -- Case 2a: `a` and `b` have the same level (`h` or `h - 1`)
          change T.dist (completeKaryRoot k h) a = T.dist (completeKaryRoot k h) b at hsame
          change h - 1 ≤ T.dist (completeKaryRoot k h) a at hla_ge
          change T.dist (completeKaryRoot k h) a ≤ h at hla_le
          change h - 1 ≤ T.dist (completeKaryRoot k h) b at hlb_ge
          change T.dist (completeKaryRoot k h) b ≤ h at hlb_le
          have hm5 : m = 5 := by dsimp only [m, p] at hm_ge4 hm_le5 ⊢; omega
          have hdeg_p2 := hbr.2.2 2 le_rfl (by dsimp only [m, p] at hm5 ⊢; omega)
          rw [degree_completeKaryTreeOfHeight_eq_two_iff hk (by omega)] at hdeg_p2
          have hda_p2 : T.dist a (p.getVert 2) = 2 :=
            (dist_getVert_of_length_eq_dist hp_len (by dsimp only [m, p] at hm5 ⊢; omega)).1
          rw [hdeg_p2.2, SimpleGraph.dist_comm] at hda_p2
          have hh3 : h = 3 := by omega
          -- In `T^{2,3}`, a vertex `a` at level `2` has `|B_3(a)| = 9 > 8`, contradicting `t = 3`
          have hbg3 := corollary_ballgrowth hTree c hS2 ha_mem hb_mem ha_min hb_max
            (t := 3) (by decide) (by dsimp only [m, p] at hm5; omega)
          have hle8 := hbg3.2.1
          have ha_val_range : 3 ≤ a.val ∧ a.val ≤ 6 := by
            have hcond := (completeKaryLevel_eq_iff hk (by omega : 2 ≤ h) a).mp hda_p2
            simp only [hk2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at hcond
            rw [show (2 - 1 : ℕ) = 1 from rfl] at hcond
            have ho1 : completeKaryTreeOrder 2 1 = 3 := by decide
            have ho2 : completeKaryTreeOrder 2 2 = 7 := by decide
            omega
          have hord23 : completeKaryTreeOrder k h = 15 := by rw [hk2, hh3]; decide
          let u_a : Fin (completeKaryTreeOrder k h) := a
          let u_p : Fin (completeKaryTreeOrder k h) := ⟨(a.val - 1) / 2, by omega⟩
          let u_r : Fin (completeKaryTreeOrder k h) := ⟨0, by omega⟩
          let u_c1 : Fin (completeKaryTreeOrder k h) := ⟨a.val * 2 + 1, by omega⟩
          let u_c2 : Fin (completeKaryTreeOrder k h) := ⟨a.val * 2 + 2, by omega⟩
          let u_sib : Fin (completeKaryTreeOrder k h) :=
            ⟨if a.val % 2 = 1 then a.val + 1 else a.val - 1, by split_ifs <;> omega⟩
          let u_oth : Fin (completeKaryTreeOrder k h) := ⟨3 - (a.val - 1) / 2, by omega⟩
          let u_n1 : Fin (completeKaryTreeOrder k h) :=
            ⟨u_sib.val * 2 + 1, by dsimp [u_sib]; split_ifs <;> omega⟩
          let u_n2 : Fin (completeKaryTreeOrder k h) :=
            ⟨u_sib.val * 2 + 2, by dsimp [u_sib]; split_ifs <;> omega⟩
          have hadj_2 : ∀ x y : Fin (completeKaryTreeOrder k h),
              0 < y.val → (y.val - 1) / 2 = x.val → T.Adj x y := by
            intro x y hypos hdiv
            exact completeKaryTree_adj.mpr
              ⟨by omega, Or.inl ⟨hypos, by simp only [hk2]; exact hdiv⟩⟩
          have ha_p : T.Adj u_p u_a := hadj_2 u_p u_a (by dsimp [u_a]; omega) rfl
          have ha_c1 : T.Adj u_a u_c1 :=
            hadj_2 u_a u_c1 (by dsimp [u_c1]; omega) (by dsimp [u_a, u_c1]; omega)
          have ha_c2 : T.Adj u_a u_c2 :=
            hadj_2 u_a u_c2 (by dsimp [u_c2]; omega) (by dsimp [u_a, u_c2]; omega)
          have hp_r : T.Adj u_r u_p :=
            hadj_2 u_r u_p (by dsimp [u_p]; omega) (by dsimp [u_r, u_p]; omega)
          have hp_sib : T.Adj u_p u_sib :=
            hadj_2 u_p u_sib (by dsimp [u_sib]; split_ifs <;> omega) (by
              rcases (by omega : a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6) with
                h | h | h | h <;> simp [u_p, u_sib, h])
          have hr_oth : T.Adj u_r u_oth := hadj_2 u_r u_oth (by dsimp [u_oth]; omega) (by
            rcases (by omega : a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6) with
              h | h | h | h <;> simp [u_r, u_oth, h])
          have hsib_n1 : T.Adj u_sib u_n1 :=
            hadj_2 u_sib u_n1 (by dsimp [u_n1]; omega) (by dsimp [u_sib, u_n1]; omega)
          have hsib_n2 : T.Adj u_sib u_n2 :=
            hadj_2 u_sib u_n2 (by dsimp [u_n2]; omega) (by dsimp [u_sib, u_n2]; omega)
          let S9 : Finset (Fin (completeKaryTreeOrder k h)) :=
            {u_a, u_p, u_r, u_c1, u_c2, u_sib, u_oth, u_n1, u_n2}
          have hsub9 : S9 ⊆ T.closedBallFinset a 3 := by
            intro z hz
            rw [hTree.connected.mem_closedBallFinset_iff]
            simp only [S9, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp [SimpleGraph.dist_self]
            · rw [dist_eq_one_iff_adj.mpr ha_p.symm]; decide
            · calc T.dist u_a u_r
                  ≤ T.dist u_a u_p + T.dist u_p u_r := hTree.connected.dist_triangle
                _ ≤ 3 := by
                  rw [dist_eq_one_iff_adj.mpr ha_p.symm, dist_eq_one_iff_adj.mpr hp_r.symm]
                  decide
            · rw [dist_eq_one_iff_adj.mpr ha_c1]; decide
            · rw [dist_eq_one_iff_adj.mpr ha_c2]; decide
            · calc T.dist u_a u_sib
                  ≤ T.dist u_a u_p + T.dist u_p u_sib := hTree.connected.dist_triangle
                _ ≤ 3 := by
                  rw [dist_eq_one_iff_adj.mpr ha_p.symm, dist_eq_one_iff_adj.mpr hp_sib]
                  decide
            · calc T.dist u_a u_oth
                  ≤ T.dist u_a u_p + T.dist u_p u_oth := hTree.connected.dist_triangle
                _ ≤ T.dist u_a u_p + (T.dist u_p u_r + T.dist u_r u_oth) :=
                  Nat.add_le_add_left hTree.connected.dist_triangle _
                _ = 3 := by
                  rw [dist_eq_one_iff_adj.mpr ha_p.symm, dist_eq_one_iff_adj.mpr hp_r.symm,
                    dist_eq_one_iff_adj.mpr hr_oth]
            · calc T.dist u_a u_n1
                  ≤ T.dist u_a u_p + T.dist u_p u_n1 := hTree.connected.dist_triangle
                _ ≤ T.dist u_a u_p + (T.dist u_p u_sib + T.dist u_sib u_n1) :=
                  Nat.add_le_add_left hTree.connected.dist_triangle _
                _ = 3 := by
                  rw [dist_eq_one_iff_adj.mpr ha_p.symm, dist_eq_one_iff_adj.mpr hp_sib,
                    dist_eq_one_iff_adj.mpr hsib_n1]
            · calc T.dist u_a u_n2
                  ≤ T.dist u_a u_p + T.dist u_p u_n2 := hTree.connected.dist_triangle
                _ ≤ T.dist u_a u_p + (T.dist u_p u_sib + T.dist u_sib u_n2) :=
                  Nat.add_le_add_left hTree.connected.dist_triangle _
                _ = 3 := by
                  rw [dist_eq_one_iff_adj.mpr ha_p.symm, dist_eq_one_iff_adj.mpr hp_sib,
                    dist_eq_one_iff_adj.mpr hsib_n2]
          have hcard9 : S9.card = 9 := by
            let f9 : Fin 9 → Fin (completeKaryTreeOrder k h) := fun i ↦ match i with
              | 0 => u_a | 1 => u_p | 2 => u_r | 3 => u_c1 | 4 => u_c2
              | 5 => u_sib | 6 => u_oth | 7 => u_n1 | 8 => u_n2
            let val9 : ℕ → Fin 9 → ℕ := fun m i ↦ match i with
              | 0 => m | 1 => (m - 1) / 2 | 2 => 0 | 3 => m * 2 + 1 | 4 => m * 2 + 2
              | 5 => if m % 2 = 1 then m + 1 else m - 1 | 6 => 3 - (m - 1) / 2
              | 7 => (if m % 2 = 1 then m + 1 else m - 1) * 2 + 1
              | 8 => (if m % 2 = 1 then m + 1 else m - 1) * 2 + 2
            have hval9_inj : ∀ m : ℕ, 3 ≤ m → m ≤ 6 → Function.Injective (val9 m) := by
              intro m hm3 hm6
              have hm : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
              rcases hm with rfl | rfl | rfl | rfl <;> decide
            have hf9_inj : Function.Injective f9 := by
              intro i j hij
              apply hval9_inj a.val ha_val_range.1 ha_val_range.2
              have hval := congrArg Fin.val hij
              fin_cases i <;> fin_cases j <;> exact hval
            have himg9 : (Finset.univ : Finset (Fin 9)).image f9 = S9 := by
              ext z
              simp only [S9, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              refine ⟨?_, ?_⟩
              · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f9]
              · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
                · exact ⟨0, rfl⟩
                · exact ⟨1, rfl⟩
                · exact ⟨2, rfl⟩
                · exact ⟨3, rfl⟩
                · exact ⟨4, rfl⟩
                · exact ⟨5, rfl⟩
                · exact ⟨6, rfl⟩
                · exact ⟨7, rfl⟩
                · exact ⟨8, rfl⟩
            rw [← himg9, Finset.card_image_of_injective _ hf9_inj, Finset.card_fin]
          have := Finset.card_le_card hsub9
          omega
        · -- Case 2b: one of `a, b` is at level `h` and the other at level `h - 1`, so `m = 4`
          change T.dist (completeKaryRoot k h) a ≠ T.dist (completeKaryRoot k h) b at hsame
          change h - 1 ≤ T.dist (completeKaryRoot k h) a at hla_ge
          change T.dist (completeKaryRoot k h) a ≤ h at hla_le
          change h - 1 ≤ T.dist (completeKaryRoot k h) b at hlb_ge
          change T.dist (completeKaryRoot k h) b ≤ h at hlb_le
          have hm4 : m = 4 := by dsimp only [m, p] at hm_ge4 hm_le5 ⊢; omega
          -- WLOG `a` is at level `h` and `b` is at level `h - 1` (by `proposition_basic_reverse`)
          suffices hwlog : ∀ (c' : VertexLabeling (Fin (completeKaryTreeOrder k h)))
              (a' b' : Fin (completeKaryTreeOrder k h)),
              (consistentSet T c').card = (consistentSet T c).card →
              a' ∈ consistentSet T c' → b' ∈ consistentSet T c' →
              (∀ x ∈ consistentSet T c', oneBasedLabel c' a' ≤ oneBasedLabel c' x) →
              (∀ x ∈ consistentSet T c', oneBasedLabel c' x ≤ oneBasedLabel c' b') →
              T.dist (completeKaryRoot k h) a' = h →
              T.dist (completeKaryRoot k h) b' = h - 1 →
              False by
            have hmed_le := completeKaryLevel_le_height hk
              (treeMedian hTree (completeKaryRoot k h) a b)
            change T.dist (completeKaryRoot k h)
              (treeMedian hTree (completeKaryRoot k h) a b) ≤ h at hmed_le
            have hab_ne : a ≠ b := fun heq ↦ by rw [heq] at hsame; exact hsame rfl
            have hdist_pos : 0 < T.dist a b := hTree.connected.pos_dist_of_ne hab_ne
            by_cases ha_top : T.dist (completeKaryRoot k h) a = h
            · exact (hwlog c a b rfl ha_mem hb_mem ha_min hb_max ha_top (by omega)).elim
            · have hb_top : T.dist (completeKaryRoot k h) b = h := by omega
              have ha_sub1 : T.dist (completeKaryRoot k h) a = h - 1 := by omega
              let c' := reverseLabeling c
              have hcard_c' : (consistentSet T c').card = (consistentSet T c).card := by
                rw [consistentSet_reverseLabeling]
              have ha'_mem : b ∈ consistentSet T c' := by
                rw [consistentSet_reverseLabeling]; exact hb_mem
              have hb'_mem : a ∈ consistentSet T c' := by
                rw [consistentSet_reverseLabeling]; exact ha_mem
              have ha'_min : ∀ x ∈ consistentSet T c', oneBasedLabel c' b ≤ oneBasedLabel c' x := by
                intro x hx
                rw [consistentSet_reverseLabeling] at hx
                rw [oneBasedLabel_reverseLabeling, oneBasedLabel_reverseLabeling]
                have := hb_max x hx
                omega
              have hb'_max : ∀ x ∈ consistentSet T c', oneBasedLabel c' x ≤ oneBasedLabel c' a := by
                intro x hx
                rw [consistentSet_reverseLabeling] at hx
                rw [oneBasedLabel_reverseLabeling, oneBasedLabel_reverseLabeling]
                have := ha_min x hx
                omega
              exact (hwlog c' b a hcard_c' ha'_mem hb'_mem ha'_min hb'_max hb_top ha_sub1).elim
          intro c' a' b' hcard_c' ha'_mem hb'_mem ha'_min hb'_max ha'_lvl hb'_lvl
          have hS2' : 2 ≤ (consistentSet T c').card := by omega
          let p' := hTree.uniquePath a' b'
          obtain ⟨hpart1', ⟨hpi', _, _⟩, hpart3'⟩ :=
            theorem_path hTree c' hS2' ha'_mem hb'_mem ha'_min hb'_max
          have hp'_ge3 : 3 ≤ (hTree.uniquePath a' b').length := by
            have hcard_le : (consistentSet T c').card ≤ (hTree.uniquePath a' b').length + 1 := by
              calc (consistentSet T c').card
                  ≤ (hTree.uniquePath a' b').support.toFinset.card :=
                    Finset.card_le_card (fun x hx ↦ List.mem_toFinset.mpr (hpart1' x hx))
                _ ≤ (hTree.uniquePath a' b').support.length := List.toFinset_card_le _
                _ = (hTree.uniquePath a' b').length + 1 := Walk.length_support _
            omega
          have hbr' := corollary_branch hTree c' hS2' ha'_mem hb'_mem ha'_min hb'_max
          have hp'_le4 : (hTree.uniquePath a' b').length ≤ 4 := by
            by_contra hgt4
            have hdeg2 := hbr'.2.2 2 le_rfl (by omega)
            have hdeg3 := hbr'.2.2 3 (by decide) (by omega)
            rw [degree_completeKaryTreeOfHeight_eq_two_iff hk (by omega)] at hdeg2 hdeg3
            have hp23 := hdeg2.2.trans hdeg3.2.symm
            have hadj23 : T.Adj ((hTree.uniquePath a' b').getVert 2)
                ((hTree.uniquePath a' b').getVert 3) := by
              simpa using (hTree.uniquePath a' b').adj_getVert_succ
                (by omega : 2 < (hTree.uniquePath a' b').length)
            rw [hp23] at hadj23
            exact T.loopless.irrefl _ hadj23
          have hp'_len : (hTree.uniquePath a' b').length = 3 := by
            have hlen_eq : (hTree.uniquePath a' b').length = T.dist a' b' :=
              hTree.uniquePath_length_eq_dist a' b'
            have hpar := dist_root_add_eq_two_mul_add_dist hTree (completeKaryRoot k h) a' b'
            omega
          have hbg1_b' := corollary_ballgrowth hTree c' hS2' ha'_mem hb'_mem ha'_min hb'_max
            (t := 1) le_rfl (by omega)
          -- `p'.getVert 2` lies at level `h - 2 ≥ 1`, so it has a parent `w` off `p'`
          have hp'2_lvl : completeKaryLevel k h (p'.getVert 2) = h - 2 := by
            have hlen_p' : (hTree.uniquePath a' b').length = T.dist a' b' :=
              hTree.uniquePath_length_eq_dist a' b'
            have hd_a' : T.dist a' (p'.getVert 2) = 2 :=
              (dist_getVert_of_length_eq_dist hlen_p' (by omega)).1
            have hd_b' : T.dist b' (p'.getVert 2) = (hTree.uniquePath a' b').length - 2 :=
              (dist_getVert_of_length_eq_dist hlen_p' (by omega)).2
            have htri1 : T.dist (completeKaryRoot k h) a' ≤
                T.dist (completeKaryRoot k h) (p'.getVert 2) +
                T.dist (p'.getVert 2) a' :=
              hTree.connected.dist_triangle
            rw [SimpleGraph.dist_comm (u := p'.getVert 2)] at htri1
            have hpar_b' :=
              dist_root_add_eq_two_mul_add_dist hTree (completeKaryRoot k h) b' (p'.getVert 2)
            have hp2_le_h := completeKaryLevel_le_height hk (p'.getVert 2)
            change T.dist (completeKaryRoot k h) (p'.getVert 2) ≤ h at hp2_le_h
            have hp2_ne_h : T.dist (completeKaryRoot k h) (p'.getVert 2) ≠ h := by
              intro hp2_eq_h
              have hp1_le := completeKaryLevel_le_height hk (p'.getVert 1)
              change T.dist (completeKaryRoot k h) (p'.getVert 1) ≤ h at hp1_le
              have hadj_12 : T.Adj (p'.getVert 1) (p'.getVert 2) :=
                p'.adj_getVert_succ (by dsimp only [p']; omega : 1 < p'.length)
              have hd_12 : T.dist (p'.getVert 1) (p'.getVert 2) = 1 :=
                dist_eq_one_iff_adj.mpr hadj_12
              have htri_12 : T.dist (completeKaryRoot k h) (p'.getVert 2) ≤
                  T.dist (completeKaryRoot k h) (p'.getVert 1) +
                  T.dist (p'.getVert 1) (p'.getVert 2) :=
                hTree.connected.dist_triangle
              have hpar_12 := dist_root_add_eq_two_mul_add_dist hTree
                (completeKaryRoot k h) (p'.getVert 1) (p'.getVert 2)
              have hp1_lvl : T.dist (completeKaryRoot k h) (p'.getVert 1) = h - 1 := by omega
              have hadj_b2 : T.Adj b' (p'.getVert 2) := dist_eq_one_iff_adj.mp (by omega)
              have hpar_eq : ∀ u : Fin (completeKaryTreeOrder k h),
                  T.Adj u (p'.getVert 2) → T.dist (completeKaryRoot k h) u = h - 1 →
                  ((p'.getVert 2).val - 1) / k = u.val := by
                intro u hadj_u hu_lvl
                rcases (completeKaryTree_adj.mp hadj_u).2 with ⟨_, hdiv⟩ | ⟨hupos, hdiv⟩
                · exact hdiv
                · exfalso
                  have hchild_u : hTree.IsChild (completeKaryRoot k h) (p'.getVert 2) u :=
                    (isChild_completeKaryTree_iff (by omega) (completeKaryTreeOrder_pos k h)
                      (p'.getVert 2) u).mpr ⟨hupos, hdiv⟩
                  have hd_u := dist_eq_succ_of_isChild hTree hchild_u
                  omega
              have hu1_eq_b' : p'.getVert 1 = b' :=
                Fin.ext ((hpar_eq (p'.getVert 1) hadj_12 hp1_lvl).symm.trans
                  (hpar_eq b' hadj_b2 hb'_lvl))
              have hd_b1 : T.dist b' (p'.getVert 1) = (hTree.uniquePath a' b').length - 1 :=
                (dist_getVert_of_length_eq_dist hlen_p' (by omega)).2
              rw [hu1_eq_b', SimpleGraph.dist_self] at hd_b1
              omega
            change T.dist (completeKaryRoot k h) (p'.getVert 2) = h - 2
            omega
          have hp'2_pos : 0 < (p'.getVert 2).val := by
            have hcond := (completeKaryLevel_eq_iff hk (by omega) (p'.getVert 2)).mp hp'2_lvl
            simp only [show h - 2 ≠ 0 by omega, ↓reduceIte] at hcond
            have := completeKaryTreeOrder_pos k (h - 2 - 1)
            omega
          let w : Fin (completeKaryTreeOrder k h) :=
            ⟨((p'.getVert 2).val - 1) / k,
              (Nat.div_le_self _ _).trans_lt ((Nat.sub_le _ 1).trans_lt (p'.getVert 2).isLt)⟩
          have hadj_p2w : T.Adj (p'.getVert 2) w :=
            completeKaryTree_adj.mpr ⟨by omega, Or.inr ⟨hp'2_pos, rfl⟩⟩
          have hw_lvl : completeKaryLevel k h w = h - 3 := by
            have hchild : hTree.IsChild (completeKaryRoot k h) w (p'.getVert 2) :=
              (isChild_completeKaryTree_iff (by omega) (completeKaryTreeOrder_pos k h) w
                (p'.getVert 2)).mpr ⟨hp'2_pos, rfl⟩
            have hd := dist_eq_succ_of_isChild hTree hchild
            change T.dist (completeKaryRoot k h) (p'.getVert 2) = h - 2 at hp'2_lvl
            change T.dist (completeKaryRoot k h) w = h - 3
            omega
          have hw_not_p' : w ∉ p'.support := by
            intro hw_mem
            obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw_mem
            dsimp only [p'] at hj_le
            rw [hp'_len] at hj_le
            rw [← hj_eq] at hw_lvl
            have hd_a' : T.dist a' (p'.getVert j) = j :=
              (dist_getVert_of_length_eq_dist
                (hTree.uniquePath_length_eq_dist a' b') (by omega)).1
            have hd_b' : T.dist b' (p'.getVert j) = (hTree.uniquePath a' b').length - j :=
              (dist_getVert_of_length_eq_dist
                (hTree.uniquePath_length_eq_dist a' b') (by omega)).2
            have htri : T.dist (completeKaryRoot k h) a' ≤
                T.dist (completeKaryRoot k h) (p'.getVert j) +
                T.dist (p'.getVert j) a' :=
              hTree.connected.dist_triangle
            have htri_b : T.dist (completeKaryRoot k h) b' ≤
                T.dist (completeKaryRoot k h) (p'.getVert j) +
                T.dist (p'.getVert j) b' :=
              hTree.connected.dist_triangle
            rw [SimpleGraph.dist_comm (u := p'.getVert j)] at htri htri_b
            change T.dist (completeKaryRoot k h) (p'.getVert j) = h - 3 at hw_lvl
            omega
          -- `c'(w) > c'(b')` by `corollary_branch(ii)` with `i = 2`, while `c'(w) ≤ c'(b') + 1`
          have hw_gt_b' : oneBasedLabel c' b' < oneBasedLabel c' w :=
            hbr'.2.1 2 w le_rfl (by omega) hadj_p2w hw_not_p'
          have hp'2_cons : p'.getVert 2 ∈ consistentSet T c' := by
            have hcard_eq : (consistentSet T c').card = p'.support.toFinset.card := by
              apply le_antisymm
              · exact Finset.card_le_card (fun x hx ↦ List.mem_toFinset.mpr (hpart1' x hx))
              · rw [List.toFinset_card_of_nodup (hTree.uniquePath_isPath a' b').support_nodup,
                  Walk.length_support]
                omega
            have heq_set : consistentSet T c' = p'.support.toFinset :=
              Finset.eq_of_subset_of_card_le
                (fun x hx ↦ List.mem_toFinset.mpr (hpart1' x hx)) (by omega)
            rw [heq_set, List.mem_toFinset]
            exact p'.getVert_mem_support 2
          have hw_le_b'1 : oneBasedLabel c' w ≤ oneBasedLabel c' b' + 1 := by
            have hd_p2_a' : T.dist (p'.getVert 2) a' = 2 := by
              rw [SimpleGraph.dist_comm]
              exact (dist_getVert_of_length_eq_dist
                (hTree.uniquePath_length_eq_dist a' b') (by omega)).1
            have hd_p2_w : T.dist (p'.getVert 2) w = 1 := dist_eq_one_iff_adj.mpr hadj_p2w
            have hcons := (mem_consistentSet.mp hp'2_cons) w a' (by omega)
            have hpi_2 : oneBasedLabel c' (p'.getVert 2) = oneBasedLabel c' a' + 2 :=
              hpi' 2 (by omega)
            have hpi_3 : oneBasedLabel c' (p'.getVert 3) = oneBasedLabel c' a' + 3 :=
              hpi' 3 (by omega)
            have hp'3_eq : p'.getVert 3 = b' := by
              have h := Walk.getVert_length p'
              dsimp only [p'] at h
              rw [hp'_len] at h
              exact h
            rw [hp'3_eq] at hpi_3
            have hle_2w : oneBasedLabel c' (p'.getVert 2) ≤ oneBasedLabel c' w := by omega
            have hge_a2 : oneBasedLabel c' a' ≤ oneBasedLabel c' (p'.getVert 2) := by omega
            rw [labelDist_of_le c' hle_2w, labelDist_of_ge c' hge_a2, hpi_2] at hcons
            rw [hpi_3]
            omega
          have hw_eq_b'1 : oneBasedLabel c' w = oneBasedLabel c' b' + 1 := by omega
          -- Meanwhile `b'` has two children `x, y` at level `h`,
          -- forcing `{c'(x), c'(y)} = {c'(b')+1, c'(b')+2}`
          have hb'_lt_h : completeKaryLevel k h b' < h := by
            dsimp only [completeKaryLevel, T] at hb'_lvl ⊢; omega
          have hb'_lt_ord : b'.val < completeKaryTreeOrder k (h - 1) := by
            have hcond := (completeKaryLevel_eq_iff hk (by omega) b').mp hb'_lvl
            simp only [show h - 1 ≠ 0 by omega, ↓reduceIte] at hcond
            exact hcond.2
          have hord_h : completeKaryTreeOrder k h = k * completeKaryTreeOrder k (h - 1) + 1 := by
            conv_lhs => rw [show h = (h - 1) + 1 by omega]
            exact completeKaryTreeOrder_succ_eq_mul_add_one k (h - 1)
          have hmul_b' : b'.val * k + 2 < completeKaryTreeOrder k h := by
            have hmul : (b'.val + 1) * k ≤ completeKaryTreeOrder k (h - 1) * k :=
              Nat.mul_le_mul_right k (by omega)
            rw [Nat.add_mul, one_mul] at hmul
            have hcomm :
                completeKaryTreeOrder k (h - 1) * k = k * completeKaryTreeOrder k (h - 1) :=
              Nat.mul_comm _ _
            omega
          let cx : Fin (completeKaryTreeOrder k h) := ⟨b'.val * k + 1, by omega⟩
          let cy : Fin (completeKaryTreeOrder k h) := ⟨b'.val * k + 2, by omega⟩
          have hcxy : cx ≠ cy := fun h ↦ by
            have h1 := congrArg Fin.val h; dsimp [cx, cy] at h1; omega
          have hadj_bcx : T.Adj b' cx :=
            completeKaryTree_adj.mpr
              ⟨by omega, Or.inl ⟨by simp only [cx]; omega, by simp only [cx, hk2]; omega⟩⟩
          have hadj_bcy : T.Adj b' cy :=
            completeKaryTree_adj.mpr
              ⟨by omega, Or.inl ⟨by simp only [cy]; omega, by simp only [cy, hk2]; omega⟩⟩
          have hb'_ge_ord : completeKaryTreeOrder k (h - 2) ≤ b'.val := by
            have hcond := (completeKaryLevel_eq_iff hk (by omega : h - 1 ≤ h) b').mp hb'_lvl
            simp only [show h - 1 ≠ 0 by omega, ↓reduceIte] at hcond
            exact hcond.1
          have hord_hm1 : completeKaryTreeOrder k (h - 1) ≤ b'.val * k + 1 := by
            have h1 : h - 1 = (h - 2) + 1 := by omega
            rw [h1, completeKaryTreeOrder_succ_eq_mul_add_one]
            have hmul_le : completeKaryTreeOrder k (h - 2) * k ≤ b'.val * k :=
              Nat.mul_le_mul_right k hb'_ge_ord
            have hcomm :
                k * completeKaryTreeOrder k (h - 2) = completeKaryTreeOrder k (h - 2) * k :=
              Nat.mul_comm _ _
            omega
          have hcx_lvl : completeKaryLevel k h cx = h := by
            refine (completeKaryLevel_eq_iff hk le_rfl cx).mpr ?_
            simp only [show h ≠ 0 by omega, ↓reduceIte]
            exact ⟨by simp only [cx]; omega, cx.isLt⟩
          have hcy_lvl : completeKaryLevel k h cy = h := by
            refine (completeKaryLevel_eq_iff hk le_rfl cy).mpr ?_
            simp only [show h ≠ 0 by omega, ↓reduceIte]
            exact ⟨by simp only [cy]; omega, cy.isLt⟩
          have hcx_not_p' : cx ∉ p'.support := by
            intro hmem
            obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
            have hd_b' := (dist_getVert_of_length_eq_dist
              (hTree.uniquePath_length_eq_dist a' b') hj_le).2
            rw [hp'_len, hj_eq] at hd_b'
            have h1 : T.dist b' cx = 1 := dist_eq_one_iff_adj.mpr hadj_bcx
            rw [hd_b'] at h1
            have hj2 : j = 2 := by omega
            subst hj2
            have hp2_lvl : completeKaryLevel k h (p'.getVert 2) = h := hj_eq ▸ hcx_lvl
            rw [hp'2_lvl] at hp2_lvl
            omega
          have hcy_not_p' : cy ∉ p'.support := by
            intro hmem
            obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
            have hd_b' := (dist_getVert_of_length_eq_dist
              (hTree.uniquePath_length_eq_dist a' b') hj_le).2
            rw [hp'_len, hj_eq] at hd_b'
            have h1 : T.dist b' cy = 1 := dist_eq_one_iff_adj.mpr hadj_bcy
            rw [hd_b'] at h1
            have hj2 : j = 2 := by omega
            subst hj2
            have hp2_lvl : completeKaryLevel k h (p'.getVert 2) = h := hj_eq ▸ hcy_lvl
            rw [hp'2_lvl] at hp2_lvl
            omega
          have hcx_range : oneBasedLabel c' b' + 1 ≤ oneBasedLabel c' cx ∧
              oneBasedLabel c' cx ≤ oneBasedLabel c' b' + 2 := by
            have hmem : cx ∈ T.closedBallFinset b' 1 := by
              rw [hTree.connected.mem_closedBallFinset_iff, dist_eq_one_iff_adj.mpr hadj_bcx]
            have hsub := hbg1_b'.2.2.1 hmem
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
              Finset.mem_univ, true_and] at hsub
            rcases hsub with ⟨i, hi, heq⟩ | hrange
            · exfalso
              apply hcx_not_p'
              rw [← heq]
              exact p'.getVert_mem_support _
            · omega
          have hcy_range : oneBasedLabel c' b' + 1 ≤ oneBasedLabel c' cy ∧
              oneBasedLabel c' cy ≤ oneBasedLabel c' b' + 2 := by
            have hmem : cy ∈ T.closedBallFinset b' 1 := by
              rw [hTree.connected.mem_closedBallFinset_iff, dist_eq_one_iff_adj.mpr hadj_bcy]
            have hsub := hbg1_b'.2.2.1 hmem
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
              Finset.mem_univ, true_and] at hsub
            rcases hsub with ⟨i, hi, heq⟩ | hrange
            · exfalso
              apply hcy_not_p'
              rw [← heq]
              exact p'.getVert_mem_support _
            · omega
          have hne_cxy : oneBasedLabel c' cx ≠ oneBasedLabel c' cy :=
            (oneBasedLabel_injective c').ne hcxy
          have hne_wcx : oneBasedLabel c' w ≠ oneBasedLabel c' cx :=
            (oneBasedLabel_injective c').ne (fun h ↦ by rw [h, hcx_lvl] at hw_lvl; omega)
          have hne_wcy : oneBasedLabel c' w ≠ oneBasedLabel c' cy :=
            (oneBasedLabel_injective c').ne (fun h ↦ by rw [h, hcy_lvl] at hw_lvl; omega)
          omega
  apply le_antisymm
  · exact listDistanceConsistency_le_of_forall hupper
  · split_ifs with h22
    · exact hlower22 h22.1 h22.2
    · exact hlower3

end CompleteKaryTrees

end Papers.arxiv_2609_03803

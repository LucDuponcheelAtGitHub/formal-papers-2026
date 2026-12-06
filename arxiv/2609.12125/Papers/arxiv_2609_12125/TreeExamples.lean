module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Curvature-Distortion Numbers of
   Graphs: Nonnegative Lin--Lu--Yau Curvature", arXiv:2609.12125,
   https://arxiv.org/abs/2609.12125. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12125.TreeFixedPoint
public import PaperLib.Combinatorics.DistanceSpectrum.Starlike

/-!
# Examples of Finite-Tree Fixed Points and Distortion Numbers

Formalizes Section 4.2 (Examples 4.1 and 4.2) of Qing Xia, *Curvature-Distortion Numbers of
Graphs: Nonnegative Lin--Lu--Yau Curvature* (`arXiv:2609.12125`), under standard Lean axioms:

* **Double stars (`ST_{m,n}`)**: for `m, n ≥ 1`, `doubleStar m n` is a tree whose unique
  non-pendant edge `s(.inl none, .inr none)` carries canonical fixed-point weight `√(m * n)`,
  giving `DN_LLY(ST_{m,n}) = √(m * n)`. When `m, n ≥ 2`, the unit weight has negative Lin--Lu--Yau
  curvature on the central edge while `|B(ST_{m,n})| = 2`, showing that `|B(T)|` alone does not
  bound `DN_LLY(T)` from above.
* **Three-center tree**: a tree with three branch vertices `x ∼ y ∼ z`, `m ≥ 2` leaves attached at
  each of `x` and `z`, and `r ≥ 1` leaves attached at `y`, satisfies the fixed-point system
  `a ^ 2 = m * (r + b)`, `b ^ 2 = m * (r + a)`, forcing `a = b = (m + √(m ^ 2 + 4 * m * r)) / 2`
  and `DN_LLY(T) = (m + √(m ^ 2 + 4 * m * r)) / 2`, specializing to `1 + √3` when `m = 2, r = 1`.

## Source correspondence

Corresponds to Section 4.2 of the staged source paper (`arXiv:2609.12125`):

* `\label{ex:double-star}`, `\label{eq:double-star-DN}`: `doubleStar_isTree`,
  `doubleStarCanonWeight`, `isDistortionFixedPoint_doubleStarCanonWeight`,
  `canonicalTreeWeight_doubleStar`, `llyDistortion_doubleStar`,
  `doubleStar_unit_weightedLinLuYau_neg`, `card_branchVertexFinset_doubleStar`.
* `\label{ex:three-center}`, `\label{eq:three-center-DN}`:
  `ThreeCenterVertex`, `threeCenterTree`, `threeCenterTree_isTree`,
  `card_branchVertexFinset_threeCenterTree`, `threeCenterTree_fixed_point_system`,
  `llyDistortion_threeCenterTree`, `llyDistortion_threeCenterTree_two_one`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2609_12125

/-! ### 1. Example 4.1: Double Stars (`ST_{m,n}`) -/

section DoubleStarExample

/-- Every double star `doubleStar m n` is a tree. -/
theorem doubleStar_isTree {m n : ℕ} : (doubleStar m n).IsTree :=
  isTree_doubleStar m n

/-- The canonical fixed-point weight on `doubleStar m n`: `√(m * n)` on the central edge
`s(.inl none, .inr none)` and `1` on every pendant edge. -/
noncomputable def doubleStarCanonWeight (m n : ℕ) (e : (doubleStar m n).edgeSet) : ℝ :=
  if e.1 = s(.inl none, .inr none) then Real.sqrt ((m : ℝ) * n) else 1

lemma doubleStarCanonWeight_def (m n : ℕ) (e : (doubleStar m n).edgeSet) :
    doubleStarCanonWeight m n e =
      if e.1 = s(.inl none, .inr none) then Real.sqrt ((m : ℝ) * n) else 1 := by
  rfl

@[simp, grind =] lemma doubleStarCanonWeight_center (m n : ℕ) :
    doubleStarCanonWeight m n ⟨s(.inl none, .inr none), by simp⟩ = Real.sqrt ((m : ℝ) * n) := by
  rw [doubleStarCanonWeight_def]; split_ifs <;> simp_all

@[simp, grind =] lemma doubleStarCanonWeight_inl_some (m n : ℕ) (i : Fin m) :
    doubleStarCanonWeight m n ⟨s(.inl none, .inl (some i)), by simp⟩ = 1 := by
  rw [doubleStarCanonWeight_def]; split_ifs with h
  · simp at h
  · rfl

@[simp, grind =] lemma doubleStarCanonWeight_inr_some (m n : ℕ) (j : Fin n) :
    doubleStarCanonWeight m n ⟨s(.inr none, .inr (some j)), by simp⟩ = 1 := by
  rw [doubleStarCanonWeight_def]; split_ifs with h
  · simp at h
  · rfl

private lemma one_le_sqrt_mul_cast {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    1 ≤ Real.sqrt ((m : ℝ) * n) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (m : ℝ) * n := one_le_mul_of_one_le_of_one_le hm1 hn1
  simpa using Real.sqrt_le_sqrt h1

private def doubleStarInlEmb (m n : ℕ) : Fin m ↪ Option (Fin m) ⊕ Option (Fin n) :=
  ⟨fun i ↦ .inl (some i), fun _ _ h ↦ Option.some.inj (Sum.inl.inj h)⟩

private def doubleStarInrEmb (m n : ℕ) : Fin n ↪ Option (Fin m) ⊕ Option (Fin n) :=
  ⟨fun j ↦ .inr (some j), fun _ _ h ↦ Option.some.inj (Sum.inr.inj h)⟩

private lemma doubleStarInlEmb_apply (m n : ℕ) (i : Fin m) :
    doubleStarInlEmb m n i = .inl (some i) := rfl

private lemma doubleStarInrEmb_apply (m n : ℕ) (j : Fin n) :
    doubleStarInrEmb m n j = .inr (some j) := rfl

private lemma compLoad_doubleStarCanonWeight_inl (m n : ℕ) :
    compLoad (doubleStar m n) (doubleStarCanonWeight m n) (.inl none) (.inr none) = m := by
  rw [compLoad_eq_sum_erase _ _ (by simp)]
  have hmap : ((doubleStar m n).neighborFinset (.inl none)).erase (.inr none) =
      Finset.univ.map (doubleStarInlEmb m n) := by
    ext v
    simp only [Finset.mem_erase, mem_neighborFinset, Finset.mem_map, Finset.mem_univ, true_and,
      doubleStarInlEmb_apply]
    rcases v with (_ | i) | (_ | j)
    · simp
    · exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ by simp⟩
    · simp
    · simp
  rw [hmap, Finset.sum_map]
  have hsum : ∑ i : Fin m, (doubleStar m n).edgeWeightFun (doubleStarCanonWeight m n)
      (.inl none) (doubleStarInlEmb m n i) = ∑ _ : Fin m, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [doubleStarInlEmb_apply, edgeWeightFun_of_adj _ _ (by simp),
      doubleStarCanonWeight_inl_some]
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

private lemma compLoad_doubleStarCanonWeight_inr (m n : ℕ) :
    compLoad (doubleStar m n) (doubleStarCanonWeight m n) (.inr none) (.inl none) = n := by
  rw [compLoad_eq_sum_erase _ _ (by simp)]
  have hmap : ((doubleStar m n).neighborFinset (.inr none)).erase (.inl none) =
      Finset.univ.map (doubleStarInrEmb m n) := by
    ext v
    simp only [Finset.mem_erase, mem_neighborFinset, Finset.mem_map, Finset.mem_univ, true_and,
      doubleStarInrEmb_apply]
    rcases v with (_ | i) | (_ | j)
    · simp
    · simp
    · simp
    · exact ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ by simp⟩
  rw [hmap, Finset.sum_map]
  have hsum : ∑ j : Fin n, (doubleStar m n).edgeWeightFun (doubleStarCanonWeight m n)
      (.inr none) (doubleStarInrEmb m n j) = ∑ _ : Fin n, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [doubleStarInrEmb_apply, edgeWeightFun_of_adj _ _ (by simp),
      doubleStarCanonWeight_inr_some]
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

/-- For `m, n ≥ 1`, `doubleStarCanonWeight m n` is a fixed point of
`distortionMap (doubleStar m n)`. -/
theorem isDistortionFixedPoint_doubleStarCanonWeight {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsDistortionFixedPoint (doubleStar m n) (doubleStarCanonWeight m n) := by
  rw [isDistortionFixedPoint_iff]
  have hge : ∀ e : (doubleStar m n).edgeSet, 1 ≤ doubleStarCanonWeight m n e := fun e ↦ by
    rw [doubleStarCanonWeight_def]
    split_ifs
    · exact one_le_sqrt_mul_cast hm hn
    · exact le_rfl
  refine ⟨hge, ?_⟩
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : (doubleStar m n).Adj u v := he
    rcases u with (_ | i) | (_ | j) <;> rcases v with (_ | i') | (_ | j')
    · simp at huv
    · have hp : IsPendantEdge (doubleStar m n) ⟨s(.inl none, .inl (some i')), huv⟩ :=
        (isPendantEdge_mk_iff _ huv).2 (Or.inr (isLeaf_doubleStar_inl_some m n i'))
      rw [distortionMap_of_isPendantEdge _ hp, doubleStarCanonWeight_inl_some]
    · rw [distortionMap_mk _ _ huv, compLoad_doubleStarCanonWeight_inl,
        compLoad_doubleStarCanonWeight_inr, max_eq_right (one_le_sqrt_mul_cast hm hn),
        doubleStarCanonWeight_center]
    · simp at huv
    · have hp : IsPendantEdge (doubleStar m n) ⟨s(.inl (some i), .inl none), huv⟩ :=
        (isPendantEdge_mk_iff _ huv).2 (Or.inl (isLeaf_doubleStar_inl_some m n i))
      rw [distortionMap_of_isPendantEdge _ hp]
      have hswap : (⟨s(.inl (some i), .inl none), huv⟩ : (doubleStar m n).edgeSet) =
          ⟨s(.inl none, .inl (some i)), by simp⟩ := Subtype.ext Sym2.eq_swap
      rw [hswap, doubleStarCanonWeight_inl_some]
    · simp at huv
    · simp at huv
    · simp at huv
    · rw [distortionMap_mk _ _ huv, compLoad_doubleStarCanonWeight_inr,
        compLoad_doubleStarCanonWeight_inl, mul_comm,
        max_eq_right (one_le_sqrt_mul_cast hm hn)]
      have hswap : (⟨s(.inr none, .inl none), huv⟩ : (doubleStar m n).edgeSet) =
          ⟨s(.inl none, .inr none), by simp⟩ := Subtype.ext Sym2.eq_swap
      rw [hswap, doubleStarCanonWeight_center]
    · simp at huv
    · simp at huv
    · have hp : IsPendantEdge (doubleStar m n) ⟨s(.inr none, .inr (some j')), huv⟩ :=
        (isPendantEdge_mk_iff _ huv).2 (Or.inr (isLeaf_doubleStar_inr_some m n j'))
      rw [distortionMap_of_isPendantEdge _ hp, doubleStarCanonWeight_inr_some]
    · simp at huv
    · simp at huv
    · have hp : IsPendantEdge (doubleStar m n) ⟨s(.inr (some j), .inr none), huv⟩ :=
        (isPendantEdge_mk_iff _ huv).2 (Or.inl (isLeaf_doubleStar_inr_some m n j))
      rw [distortionMap_of_isPendantEdge _ hp]
      have hswap : (⟨s(.inr (some j), .inr none), huv⟩ : (doubleStar m n).edgeSet) =
          ⟨s(.inr none, .inr (some j)), by simp⟩ := Subtype.ext Sym2.eq_swap
      rw [hswap, doubleStarCanonWeight_inr_some]
    · simp at huv

/-- For `m, n ≥ 1`, the canonical tree weight of `doubleStar m n` is
`doubleStarCanonWeight m n`. -/
theorem canonicalTreeWeight_doubleStar {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    canonicalTreeWeight (doubleStar m n) doubleStar_isTree = doubleStarCanonWeight m n :=
  (eq_canonicalTreeWeight_of_isDistortionFixedPoint doubleStar_isTree
    (isDistortionFixedPoint_doubleStarCanonWeight hm hn)).symm

/-- **Example 4.1**: for `m, n ≥ 1`,
`DN_LLY(ST_{m,n}) = √(m * n)`. -/
theorem llyDistortion_doubleStar {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    llyDistortion (doubleStar m n) = ((Real.sqrt ((m : ℝ) * n) : ℝ) : EReal) := by
  have hne : Nonempty (doubleStar m n).edgeSet := ⟨⟨s(.inl none, .inr none), by simp⟩⟩
  rw [llyDistortion_eq_sSup_canonicalTreeWeight doubleStar_isTree,
    canonicalTreeWeight_doubleStar hm hn]
  congr 1
  refine IsGreatest.csSup_eq ⟨⟨⟨s(.inl none, .inr none), by simp⟩,
    doubleStarCanonWeight_center m n⟩, ?_⟩
  rintro _ ⟨e, rfl⟩
  rw [doubleStarCanonWeight_def]
  split_ifs
  · exact le_rfl
  · exact one_le_sqrt_mul_cast hm hn

/-- For `m, n ≥ 2`, the unweighted (unit-weight) Lin--Lu--Yau curvature of `doubleStar m n` on
its central edge `s(.inl none, .inr none)` is `2 * ((m + 1)⁻¹ + (n + 1)⁻¹) - 2 < 0`. -/
theorem doubleStar_unit_weightedLinLuYau_neg {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (doubleStar m n).weightedLinLuYau (fun _ ↦ 1) (.inl none) (.inr none) =
        2 * (((m + 1 : ℝ))⁻¹ + ((n + 1 : ℝ))⁻¹) - 2 ∧
      (doubleStar m n).weightedLinLuYau (fun _ ↦ 1) (.inl none) (.inr none) < 0 := by
  have htl : (doubleStar m n).IsTreeLikeEdge (.inl none) (.inr none) :=
    (doubleStar m n).isTreeLikeEdge_of_isAcyclic doubleStar_isTree.isAcyclic (by simp)
  have heq : (doubleStar m n).weightedLinLuYau (fun _ ↦ 1) (.inl none) (.inr none) =
      2 * (((m + 1 : ℝ))⁻¹ + ((n + 1 : ℝ))⁻¹) - 2 := by
    rw [treeLike_curvature_formula ((doubleStar m n).isPosEdgeSetWeight_const zero_lt_one) htl,
      (doubleStar m n).edgeWeightFun_const_one (by simp),
      (doubleStar m n).edgeWeightedDegree_const_one,
      (doubleStar m n).edgeWeightedDegree_const_one,
      degree_doubleStar_inl_none, degree_doubleStar_inr_none]
    push_cast
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hm3 : (3 : ℝ) ≤ m + 1 := by exact_mod_cast (by omega : 3 ≤ m + 1)
  have hn3 : (3 : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : 3 ≤ n + 1)
  have him : ((m + 1 : ℝ))⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hm3
  have hin : ((n + 1 : ℝ))⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hn3
  linarith

/-- For `m, n ≥ 2`, `doubleStar m n` has exactly two branch vertices (its two centers). -/
theorem card_branchVertexFinset_doubleStar {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (doubleStar m n).branchVertexFinset.card = 2 := by
  have hset : (doubleStar m n).branchVertexFinset = {.inl none, .inr none} := by
    ext v
    rw [mem_branchVertexFinset]
    rcases v with (_ | i) | (_ | j)
    · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, iff_true]
      rw [isBranchVertex_iff_three_le_degree, degree_doubleStar_inl_none]
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inl.injEq,
        Option.some_ne_none, or_self, iff_false]
      exact fun h ↦ h.not_isLeaf (isLeaf_doubleStar_inl_some m n i)
    · simp only [Finset.mem_insert, Finset.mem_singleton, or_true, iff_true]
      rw [isBranchVertex_iff_three_le_degree, degree_doubleStar_inr_none]
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq,
        Option.some_ne_none, or_self, iff_false]
      exact fun h ↦ h.not_isLeaf (isLeaf_doubleStar_inr_some m n j)
  rw [hset, Finset.card_pair (by simp)]

end DoubleStarExample

/-! ### 2. Example 4.2: Three-Center Tree -/

section ThreeCenterExample

/-- Vertex type of the three-center tree: three path centers
`xCenter ∼ yCenter ∼ zCenter`, `m` leaves at `xCenter`, `r` leaves at `yCenter`, and `m` leaves at
`zCenter`. -/
inductive ThreeCenterVertex (m r : ℕ) : Type
  | xCenter
  | yCenter
  | zCenter
  | xLeaf (i : Fin m)
  | yLeaf (j : Fin r)
  | zLeaf (k : Fin m)
  deriving DecidableEq, Fintype

/-- The three-center tree on `ThreeCenterVertex m r`: edges
`xCenter ∼ yCenter`, `yCenter ∼ zCenter`, `xCenter ∼ xLeaf i`, `yCenter ∼ yLeaf j`, and
`zCenter ∼ zLeaf k`. -/
def threeCenterTree (m r : ℕ) : SimpleGraph (ThreeCenterVertex m r) where
  Adj
    | .xCenter, .yCenter | .yCenter, .xCenter => True
    | .yCenter, .zCenter | .zCenter, .yCenter => True
    | .xCenter, .xLeaf _ | .xLeaf _, .xCenter => True
    | .yCenter, .yLeaf _ | .yLeaf _, .yCenter => True
    | .zCenter, .zLeaf _ | .zLeaf _, .zCenter => True
    | _, _ => False
  symm := ⟨by
    rintro (_ | _ | _ | i | j | k) (_ | _ | _ | i' | j' | k') h <;> exact h⟩
  loopless := ⟨by
    rintro (_ | _ | _ | i | j | k) h <;> exact h⟩

lemma threeCenterTree_def (m r : ℕ) :
    (threeCenterTree m r).Adj = fun u v ↦ match u, v with
      | .xCenter, .yCenter | .yCenter, .xCenter => True
      | .yCenter, .zCenter | .zCenter, .yCenter => True
      | .xCenter, .xLeaf _ | .xLeaf _, .xCenter => True
      | .yCenter, .yLeaf _ | .yLeaf _, .yCenter => True
      | .zCenter, .zLeaf _ | .zLeaf _, .zCenter => True
      | _, _ => False := by
  rfl

@[simp, grind =] lemma threeCenterTree_adj_iff (m r : ℕ) (u v : ThreeCenterVertex m r) :
    (threeCenterTree m r).Adj u v ↔
      (u = .xCenter ∧ v = .yCenter) ∨ (u = .yCenter ∧ v = .xCenter) ∨
      (u = .yCenter ∧ v = .zCenter) ∨ (u = .zCenter ∧ v = .yCenter) ∨
      (u = .xCenter ∧ ∃ i, v = .xLeaf i) ∨ ((∃ i, u = .xLeaf i) ∧ v = .xCenter) ∨
      (u = .yCenter ∧ ∃ j, v = .yLeaf j) ∨ ((∃ j, u = .yLeaf j) ∧ v = .yCenter) ∨
      (u = .zCenter ∧ ∃ k, v = .zLeaf k) ∨ ((∃ k, u = .zLeaf k) ∧ v = .zCenter) := by
  cases u <;> cases v <;> simp [threeCenterTree_def]

/-- Adjacency in `threeCenterTree m r` is decidable. -/
instance instDecidableRelThreeCenterTreeAdj (m r : ℕ) :
    DecidableRel (threeCenterTree m r).Adj
  | .xCenter, .yCenter | .yCenter, .xCenter => isTrue (by simp)
  | .yCenter, .zCenter | .zCenter, .yCenter => isTrue (by simp)
  | .xCenter, .xLeaf _ | .xLeaf _, .xCenter => isTrue (by simp)
  | .yCenter, .yLeaf _ | .yLeaf _, .yCenter => isTrue (by simp)
  | .zCenter, .zLeaf _ | .zLeaf _, .zCenter => isTrue (by simp)
  | .xCenter, .xCenter | .xCenter, .zCenter | .xCenter, .yLeaf _ | .xCenter, .zLeaf _
  | .yCenter, .yCenter | .yCenter, .xLeaf _ | .yCenter, .zLeaf _
  | .zCenter, .xCenter | .zCenter, .zCenter | .zCenter, .xLeaf _ | .zCenter, .yLeaf _
  | .xLeaf _, .yCenter | .xLeaf _, .zCenter | .xLeaf _, .xLeaf _ | .xLeaf _, .yLeaf _
  | .xLeaf _, .zLeaf _
  | .yLeaf _, .xCenter | .yLeaf _, .zCenter | .yLeaf _, .xLeaf _ | .yLeaf _, .yLeaf _
  | .yLeaf _, .zLeaf _
  | .zLeaf _, .xCenter | .zLeaf _, .yCenter | .zLeaf _, .xLeaf _ | .zLeaf _, .yLeaf _
  | .zLeaf _, .zLeaf _ => isFalse (by simp)

private lemma isLeaf_threeCenterTree_xLeaf (m r : ℕ) (i : Fin m) :
    (threeCenterTree m r).IsLeaf (.xLeaf i) :=
  ⟨.xCenter, by simp, fun w hw ↦ by cases w <;> simp_all⟩

private lemma isLeaf_threeCenterTree_yLeaf (m r : ℕ) (j : Fin r) :
    (threeCenterTree m r).IsLeaf (.yLeaf j) :=
  ⟨.yCenter, by simp, fun w hw ↦ by cases w <;> simp_all⟩

private lemma isLeaf_threeCenterTree_zLeaf (m r : ℕ) (k : Fin m) :
    (threeCenterTree m r).IsLeaf (.zLeaf k) :=
  ⟨.zCenter, by simp, fun w hw ↦ by cases w <;> simp_all⟩

private lemma isBridge_of_adj_isLeaf {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hv : G.IsLeaf v) : G.IsBridge s(u, v) := by
  rw [isBridge_iff]
  rintro ⟨p⟩
  have hne : v ≠ u := (G.ne_of_adj huv).symm
  cases hrev : p.reverse with
  | nil => exact hne rfl
  | @cons _ w _ hvw _ =>
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hvw
    have hwu : w = u := hv.eq_of_adj hvw.1 huv.symm
    subst hwu
    exact hvw.2 Sym2.eq_swap

/-- For all `m r : ℕ`, `threeCenterTree m r` is a tree. -/
theorem threeCenterTree_isTree (m r : ℕ) : (threeCenterTree m r).IsTree := by
  have : Nonempty (ThreeCenterVertex m r) := ⟨.yCenter⟩
  have hconn : (threeCenterTree m r).Connected := by
    have hr : ∀ v : ThreeCenterVertex m r, (threeCenterTree m r).Reachable v .yCenter
      | .yCenter => .refl _
      | .xCenter | .zCenter | .yLeaf _ => Adj.reachable (by simp)
      | .xLeaf i =>
        (Adj.reachable (by simp : (threeCenterTree m r).Adj (.xLeaf i) .xCenter)).trans
          (Adj.reachable (by simp))
      | .zLeaf k =>
        (Adj.reachable (by simp : (threeCenterTree m r).Adj (.zLeaf k) .zCenter)).trans
          (Adj.reachable (by simp))
    exact ⟨fun u v ↦ (hr u).trans (hr v).symm⟩
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun u v huv ↦ ?_⟩
  have hbridge_xy : (threeCenterTree m r).IsBridge s(.xCenter, .yCenter) := by
    rw [isBridge_iff]; rintro ⟨p⟩
    let sideL : ThreeCenterVertex m r → Bool
      | .xCenter | .xLeaf _ => true
      | _ => false
    have hside : ∀ {a b : ThreeCenterVertex m r},
        ((threeCenterTree m r).deleteEdges {s(.xCenter, .yCenter)}).Walk a b →
        sideL a = sideL b := fun q ↦ by
      induction q with
      | nil => rfl
      | @cons a b _ hstep _ ih =>
        obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hstep
        cases a <;> cases b <;> simp at hadj
        all_goals first
          | exact ih
          | exact absurd rfl hne
          | exact absurd Sym2.eq_swap hne
    have h := hside p
    simp [sideL] at h
  have hbridge_yz : (threeCenterTree m r).IsBridge s(.yCenter, .zCenter) := by
    rw [isBridge_iff]; rintro ⟨p⟩
    let sideR : ThreeCenterVertex m r → Bool
      | .zCenter | .zLeaf _ => true
      | _ => false
    have hside : ∀ {a b : ThreeCenterVertex m r},
        ((threeCenterTree m r).deleteEdges {s(.yCenter, .zCenter)}).Walk a b →
        sideR a = sideR b := fun q ↦ by
      induction q with
      | nil => rfl
      | @cons a b _ hstep _ ih =>
        obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hstep
        cases a <;> cases b <;> simp at hadj
        all_goals first
          | exact ih
          | exact absurd rfl hne
          | exact absurd Sym2.eq_swap hne
    have h := hside p
    simp [sideR] at h
  cases u <;> cases v <;> first
    | (simp at huv; done)
    | exact hbridge_xy
    | (rw [Sym2.eq_swap]; exact hbridge_xy)
    | exact hbridge_yz
    | (rw [Sym2.eq_swap]; exact hbridge_yz)
    | exact isBridge_of_adj_isLeaf huv (isLeaf_threeCenterTree_xLeaf m r _)
    | (rw [Sym2.eq_swap]; exact isBridge_of_adj_isLeaf huv.symm
        (isLeaf_threeCenterTree_xLeaf m r _))
    | exact isBridge_of_adj_isLeaf huv (isLeaf_threeCenterTree_yLeaf m r _)
    | (rw [Sym2.eq_swap]; exact isBridge_of_adj_isLeaf huv.symm
        (isLeaf_threeCenterTree_yLeaf m r _))
    | exact isBridge_of_adj_isLeaf huv (isLeaf_threeCenterTree_zLeaf m r _)
    | (rw [Sym2.eq_swap]; exact isBridge_of_adj_isLeaf huv.symm
        (isLeaf_threeCenterTree_zLeaf m r _))

private def xLeafEmb (m r : ℕ) : Fin m ↪ ThreeCenterVertex m r :=
  ⟨.xLeaf, fun _ _ h ↦ by cases h; rfl⟩

private def yLeafEmb (m r : ℕ) : Fin r ↪ ThreeCenterVertex m r :=
  ⟨.yLeaf, fun _ _ h ↦ by cases h; rfl⟩

private def zLeafEmb (m r : ℕ) : Fin m ↪ ThreeCenterVertex m r :=
  ⟨.zLeaf, fun _ _ h ↦ by cases h; rfl⟩

private lemma xLeafEmb_apply (m r : ℕ) (i : Fin m) : xLeafEmb m r i = .xLeaf i := rfl

private lemma yLeafEmb_apply (m r : ℕ) (j : Fin r) : yLeafEmb m r j = .yLeaf j := rfl

private lemma zLeafEmb_apply (m r : ℕ) (k : Fin m) : zLeafEmb m r k = .zLeaf k := rfl

private lemma neighborFinset_xCenter (m r : ℕ) :
    (threeCenterTree m r).neighborFinset .xCenter =
      insert .yCenter (Finset.univ.map (xLeafEmb m r)) := by
  ext v
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and,
    xLeafEmb_apply]
  cases v with
  | xLeaf i => exact ⟨fun _ ↦ Or.inr ⟨i, rfl⟩, fun _ ↦ by simp⟩
  | _ => simp

private lemma neighborFinset_yCenter (m r : ℕ) :
    (threeCenterTree m r).neighborFinset .yCenter =
      insert .xCenter (insert .zCenter (Finset.univ.map (yLeafEmb m r))) := by
  ext v
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and,
    yLeafEmb_apply]
  cases v with
  | yLeaf j => exact ⟨fun _ ↦ Or.inr (Or.inr ⟨j, rfl⟩), fun _ ↦ by simp⟩
  | _ => simp

private lemma neighborFinset_zCenter (m r : ℕ) :
    (threeCenterTree m r).neighborFinset .zCenter =
      insert .yCenter (Finset.univ.map (zLeafEmb m r)) := by
  ext v
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and,
    zLeafEmb_apply]
  cases v with
  | zLeaf k => exact ⟨fun _ ↦ Or.inr ⟨k, rfl⟩, fun _ ↦ by simp⟩
  | _ => simp

private lemma degree_xCenter (m r : ℕ) : (threeCenterTree m r).degree .xCenter = m + 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_xCenter,
    Finset.card_insert_of_notMem (by simp [xLeafEmb_apply]), Finset.card_map, Finset.card_fin]

private lemma degree_yCenter (m r : ℕ) : (threeCenterTree m r).degree .yCenter = r + 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_yCenter,
    Finset.card_insert_of_notMem (by simp [yLeafEmb_apply]),
    Finset.card_insert_of_notMem (by simp [yLeafEmb_apply]),
    Finset.card_map, Finset.card_fin]

private lemma degree_zCenter (m r : ℕ) : (threeCenterTree m r).degree .zCenter = m + 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_zCenter,
    Finset.card_insert_of_notMem (by simp [zLeafEmb_apply]), Finset.card_map, Finset.card_fin]

/-- For `m ≥ 2` and `r ≥ 1`, `threeCenterTree m r` has exactly three branch vertices:
`xCenter`, `yCenter`, and `zCenter`. -/
theorem card_branchVertexFinset_threeCenterTree {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    (threeCenterTree m r).branchVertexFinset.card = 3 := by
  have hset : (threeCenterTree m r).branchVertexFinset = {.xCenter, .yCenter, .zCenter} := by
    ext v
    rw [mem_branchVertexFinset]
    cases v with
    | xCenter =>
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, iff_true]
      rw [isBranchVertex_iff_three_le_degree, degree_xCenter]; omega
    | yCenter =>
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, true_or, or_true,
        iff_true]
      rw [isBranchVertex_iff_three_le_degree, degree_yCenter]; omega
    | zCenter =>
      simp only [Finset.mem_insert, Finset.mem_singleton, or_true, iff_true]
      rw [isBranchVertex_iff_three_le_degree, degree_zCenter]; omega
    | xLeaf i =>
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, iff_false]
      exact fun h ↦ h.not_isLeaf (isLeaf_threeCenterTree_xLeaf m r i)
    | yLeaf j =>
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, iff_false]
      exact fun h ↦ h.not_isLeaf (isLeaf_threeCenterTree_yLeaf m r j)
    | zLeaf k =>
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, iff_false]
      exact fun h ↦ h.not_isLeaf (isLeaf_threeCenterTree_zLeaf m r k)
  rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]

private lemma compLoad_threeCenter_xCenter_yCenter {m r : ℕ} :
    compLoad (threeCenterTree m r)
      (canonicalTreeWeight (threeCenterTree m r) (threeCenterTree_isTree m r))
      .xCenter .yCenter = m := by
  set w := canonicalTreeWeight (threeCenterTree m r) (threeCenterTree_isTree m r)
  rw [compLoad_eq_sum_erase _ _ (by simp), neighborFinset_xCenter,
    Finset.erase_insert (by simp [xLeafEmb_apply]), Finset.sum_map]
  have hsum : ∑ i : Fin m, (threeCenterTree m r).edgeWeightFun w .xCenter (xLeafEmb m r i) =
      ∑ _ : Fin m, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [xLeafEmb_apply, edgeWeightFun_of_adj _ _ (by simp)]
    exact canonicalTreeWeight_of_isPendantEdge (threeCenterTree_isTree m r)
      ((isPendantEdge_mk_iff _ (by simp)).2 (Or.inr (isLeaf_threeCenterTree_xLeaf m r i)))
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

private lemma compLoad_threeCenter_zCenter_yCenter {m r : ℕ} :
    compLoad (threeCenterTree m r)
      (canonicalTreeWeight (threeCenterTree m r) (threeCenterTree_isTree m r))
      .zCenter .yCenter = m := by
  set w := canonicalTreeWeight (threeCenterTree m r) (threeCenterTree_isTree m r)
  rw [compLoad_eq_sum_erase _ _ (by simp), neighborFinset_zCenter,
    Finset.erase_insert (by simp [zLeafEmb_apply]), Finset.sum_map]
  have hsum : ∑ k : Fin m, (threeCenterTree m r).edgeWeightFun w .zCenter (zLeafEmb m r k) =
      ∑ _ : Fin m, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zLeafEmb_apply, edgeWeightFun_of_adj _ _ (by simp)]
    exact canonicalTreeWeight_of_isPendantEdge (threeCenterTree_isTree m r)
      ((isPendantEdge_mk_iff _ (by simp)).2 (Or.inr (isLeaf_threeCenterTree_zLeaf m r k)))
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

private lemma compLoad_threeCenter_yCenter_xCenter {m r : ℕ} :
    compLoad (threeCenterTree m r)
      (canonicalTreeWeight (threeCenterTree m r) (threeCenterTree_isTree m r))
      .yCenter .xCenter =
      (r : ℝ) + canonicalTreeWeight (threeCenterTree m r) (threeCenterTree_isTree m r)
        ⟨s(.yCenter, .zCenter), by simp⟩ := by
  set w := canonicalTreeWeight (threeCenterTree m r) (threeCenterTree_isTree m r)
  rw [compLoad_eq_sum_erase _ _ (by simp), neighborFinset_yCenter,
    Finset.erase_insert (by simp [yLeafEmb_apply]),
    Finset.sum_insert (by simp [yLeafEmb_apply]), Finset.sum_map,
    edgeWeightFun_of_adj _ _ (by simp)]
  have hsum : ∑ j : Fin r, (threeCenterTree m r).edgeWeightFun w .yCenter (yLeafEmb m r j) =
      ∑ _ : Fin r, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [yLeafEmb_apply, edgeWeightFun_of_adj _ _ (by simp)]
    exact canonicalTreeWeight_of_isPendantEdge (threeCenterTree_isTree m r)
      ((isPendantEdge_mk_iff _ (by simp)).2 (Or.inr (isLeaf_threeCenterTree_yLeaf m r j)))
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, add_comm]

private lemma compLoad_threeCenter_yCenter_zCenter {m r : ℕ} :
    compLoad (threeCenterTree m r)
      (canonicalTreeWeight (threeCenterTree m r) (threeCenterTree_isTree m r))
      .yCenter .zCenter =
      (r : ℝ) + canonicalTreeWeight (threeCenterTree m r) (threeCenterTree_isTree m r)
        ⟨s(.xCenter, .yCenter), by simp⟩ := by
  set w := canonicalTreeWeight (threeCenterTree m r) (threeCenterTree_isTree m r)
  rw [compLoad_eq_sum_erase _ _ (by simp), neighborFinset_yCenter]
  have her : (insert (ThreeCenterVertex.xCenter : ThreeCenterVertex m r)
      (insert .zCenter (Finset.univ.map (yLeafEmb m r)))).erase .zCenter =
      insert .xCenter (Finset.univ.map (yLeafEmb m r)) := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and,
      yLeafEmb_apply]
    cases v with
    | yLeaf j => exact ⟨fun ⟨_, h⟩ ↦ Or.inr ⟨j, rfl⟩, fun h ↦ ⟨by simp, Or.inr (Or.inr ⟨j, rfl⟩)⟩⟩
    | _ => simp
  rw [her, Finset.sum_insert (by simp [yLeafEmb_apply]), Finset.sum_map,
    edgeWeightFun_of_adj _ _ (by simp)]
  have hsum : ∑ j : Fin r, (threeCenterTree m r).edgeWeightFun w .yCenter (yLeafEmb m r j) =
      ∑ _ : Fin r, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [yLeafEmb_apply, edgeWeightFun_of_adj _ _ (by simp)]
    exact canonicalTreeWeight_of_isPendantEdge (threeCenterTree_isTree m r)
      ((isPendantEdge_mk_iff _ (by simp)).2 (Or.inr (isLeaf_threeCenterTree_yLeaf m r j)))
  have hswap : (⟨s(.yCenter, .xCenter), by simp⟩ : (threeCenterTree m r).edgeSet) =
      ⟨s(.xCenter, .yCenter), by simp⟩ := Subtype.ext Sym2.eq_swap
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, hswap, add_comm]

/-- **Example 4.2**: for `m ≥ 2` and `r ≥ 1`, the canonical
weights `a = w^\star_{xy}` and `b = w^\star_{yz}` satisfy `a ^ 2 = m * (r + b)`,
`b ^ 2 = m * (r + a)`, and `a = b`. -/
theorem threeCenterTree_fixed_point_system {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    let w := canonicalTreeWeight (threeCenterTree m r) (threeCenterTree_isTree m r)
    let a := w ⟨s(.xCenter, .yCenter), by simp⟩
    let b := w ⟨s(.yCenter, .zCenter), by simp⟩
    a ^ 2 = (m : ℝ) * (r + b) ∧ b ^ 2 = (m : ℝ) * (r + a) ∧ a = b := by
  intro w a b
  have hT := threeCenterTree_isTree m r
  have hfp := isDistortionFixedPoint_canonicalTreeWeight hT
  have hnx : ¬ (threeCenterTree m r).IsLeaf .xCenter := by
    rw [isLeaf_iff_degree_eq_one, degree_xCenter]; omega
  have hny : ¬ (threeCenterTree m r).IsLeaf .yCenter := by
    rw [isLeaf_iff_degree_eq_one, degree_yCenter]; omega
  have hnz : ¬ (threeCenterTree m r).IsLeaf .zCenter := by
    rw [isLeaf_iff_degree_eq_one, degree_zCenter]; omega
  have hnp_xy : IsNonPendantEdge (threeCenterTree m r) ⟨s(.xCenter, .yCenter), by simp⟩ :=
    (isNonPendantEdge_mk_iff _ (by simp)).2 ⟨hnx, hny⟩
  have hnp_yz : IsNonPendantEdge (threeCenterTree m r) ⟨s(.yCenter, .zCenter), by simp⟩ :=
    (isNonPendantEdge_mk_iff _ (by simp)).2 ⟨hny, hnz⟩
  have ha1 : 1 ≤ a := one_le_canonicalTreeWeight hT _
  have hb1 : 1 ≤ b := one_le_canonicalTreeWeight hT _
  have ha_eq : a = Real.sqrt ((m : ℝ) * (r + b)) := by
    have h1 := congrFun hfp.map_eq ⟨s(.xCenter, .yCenter), by simp⟩
    rw [distortionMap_of_isNonPendantEdge hfp.one_le (by simp) hnp_xy,
      compLoad_threeCenter_xCenter_yCenter, compLoad_threeCenter_yCenter_xCenter] at h1
    exact h1.symm
  have hb_eq : b = Real.sqrt ((m : ℝ) * (r + a)) := by
    have h1 := congrFun hfp.map_eq ⟨s(.yCenter, .zCenter), by simp⟩
    rw [distortionMap_of_isNonPendantEdge hfp.one_le (by simp) hnp_yz,
      compLoad_threeCenter_yCenter_zCenter, compLoad_threeCenter_zCenter_yCenter,
      mul_comm] at h1
    exact h1.symm
  have ha_sq : a ^ 2 = (m : ℝ) * (r + b) := by
    rw [ha_eq, Real.sq_sqrt (by positivity)]
  have hb_sq : b ^ 2 = (m : ℝ) * (r + a) := by
    rw [hb_eq, Real.sq_sqrt (by positivity)]
  have hfact : (a - b) * (a + b + m) = 0 := by linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsum_pos : 0 < a + b + m := by linarith
  have hab : a = b := sub_eq_zero.1 ((mul_eq_zero.1 hfact).resolve_right hsum_pos.ne')
  exact ⟨ha_sq, hb_sq, hab⟩

/-- **Example 4.2**: for `m ≥ 2` and `r ≥ 1`,
`DN_LLY(threeCenterTree m r) = (m + √(m ^ 2 + 4 * m * r)) / 2`. -/
theorem llyDistortion_threeCenterTree {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    llyDistortion (threeCenterTree m r) =
      ((((m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 4 * m * r)) / 2 : ℝ) : EReal) := by
  have hT := threeCenterTree_isTree m r
  have hne : Nonempty (threeCenterTree m r).edgeSet := ⟨⟨s(.xCenter, .yCenter), by simp⟩⟩
  set w := canonicalTreeWeight (threeCenterTree m r) hT
  set a := w ⟨s(.xCenter, .yCenter), by simp⟩
  set b := w ⟨s(.yCenter, .zCenter), by simp⟩
  obtain ⟨ha_sq, _, hab⟩ := threeCenterTree_fixed_point_system hm hr
  have ha_quad : a ^ 2 = (m : ℝ) * (r + a) := by rw [ha_sq, ← hab]
  have ha1 : 1 ≤ a := one_le_canonicalTreeWeight hT _
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hma_lt : (m : ℝ) * a < a * a := by nlinarith [mul_pos hm_pos hr_pos]
  have hm_lt_a : (m : ℝ) < a := lt_of_mul_lt_mul_right hma_lt (by linarith)
  have hdisc : (m : ℝ) ^ 2 + 4 * m * r = (2 * a - m) ^ 2 := by linarith
  have hsqrt : Real.sqrt ((m : ℝ) ^ 2 + 4 * m * r) = 2 * a - m := by
    rw [hdisc, Real.sqrt_sq (by linarith)]
  have ha_formula : a = ((m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 4 * m * r)) / 2 := by
    linarith
  have hsup : sSup (Set.range w) = a := by
    refine IsGreatest.csSup_eq ⟨⟨⟨s(.xCenter, .yCenter), by simp⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : (threeCenterTree m r).Adj u v := he
      cases u <;> cases v
      all_goals try (simp at huv; done)
      · exact le_rfl
      · exact le_of_eq_of_le (canonicalTreeWeight_of_isPendantEdge hT
          ((isPendantEdge_mk_iff _ huv).2 (Or.inr (isLeaf_threeCenterTree_xLeaf m r _)))) ha1
      · have hswap : (⟨s(.yCenter, .xCenter), huv⟩ : (threeCenterTree m r).edgeSet) =
            ⟨s(.xCenter, .yCenter), by simp⟩ := Subtype.ext Sym2.eq_swap
        rw [hswap]
      · exact hab.ge
      · exact le_of_eq_of_le (canonicalTreeWeight_of_isPendantEdge hT
          ((isPendantEdge_mk_iff _ huv).2 (Or.inr (isLeaf_threeCenterTree_yLeaf m r _)))) ha1
      · have hswap : (⟨s(.zCenter, .yCenter), huv⟩ : (threeCenterTree m r).edgeSet) =
            ⟨s(.yCenter, .zCenter), by simp⟩ := Subtype.ext Sym2.eq_swap
        rw [hswap]; exact hab.ge
      · exact le_of_eq_of_le (canonicalTreeWeight_of_isPendantEdge hT
          ((isPendantEdge_mk_iff _ huv).2 (Or.inr (isLeaf_threeCenterTree_zLeaf m r _)))) ha1
      · exact le_of_eq_of_le (canonicalTreeWeight_of_isPendantEdge hT
          ((isPendantEdge_mk_iff _ huv).2 (Or.inl (isLeaf_threeCenterTree_xLeaf m r _)))) ha1
      · exact le_of_eq_of_le (canonicalTreeWeight_of_isPendantEdge hT
          ((isPendantEdge_mk_iff _ huv).2 (Or.inl (isLeaf_threeCenterTree_yLeaf m r _)))) ha1
      · exact le_of_eq_of_le (canonicalTreeWeight_of_isPendantEdge hT
          ((isPendantEdge_mk_iff _ huv).2 (Or.inl (isLeaf_threeCenterTree_zLeaf m r _)))) ha1
  rw [llyDistortion_eq_sSup_canonicalTreeWeight hT, hsup, ha_formula]

/-- For `m = 2` and `r = 1`, `DN_LLY(threeCenterTree 2 1) = 1 + √3`. -/
theorem llyDistortion_threeCenterTree_two_one :
    llyDistortion (threeCenterTree 2 1) = ((1 + Real.sqrt 3 : ℝ) : EReal) := by
  rw [llyDistortion_threeCenterTree (by decide : 2 ≤ 2) (by decide : 1 ≤ 1)]
  congr 1
  push_cast
  have h12 : (2 : ℝ) ^ 2 + 4 * 2 * 1 = (2 : ℝ) ^ 2 * 3 := by norm_num
  rw [h12, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2),
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
  ring

end ThreeCenterExample

end Papers.arxiv_2609_12125

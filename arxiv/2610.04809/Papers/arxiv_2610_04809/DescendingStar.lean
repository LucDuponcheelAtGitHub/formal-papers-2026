module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Pan, Mark Skandera, Jiayuan Wang,
   "From Unit Interval Orders to Totally Nonnegative Matrices: Permanental Inequalities and
   Bruhat-Increasing Bijections", arXiv:2610.04809, https://arxiv.org/abs/2610.04809. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Papers.arxiv_2610_04809.StarNetwork
public import Papers.arxiv_2610_04809.UnitIntervalOrder

import Mathlib.Tactic.FinCases

/-!
# Descending Star Networks, Block Decompositions, and Unit Interval Orders

Formalizes Section 2 (part 2) of Pan, Skandera, and Wang (`arXiv:2610.04809v2`): descending
star networks $\mathcal{D}_n$, their $0$-$1$ path matrix characterization,
composition-indexed block lower-triangular and block-diagonal matrices, parabolic permutation
monomial invariance, the finest block composition
$\alpha(A)$, the truncation $\psi : \mathcal{A}_n \to
\mathcal{P}_n$, and mutual inverse bijections.

## Formalization Notes

None.
-/

@[expose] public section
open Finset Matrix TauCeti
namespace Papers.arxiv_2610_04809

/-! ### 1. Descending star networks $\mathcal{D}_n$ and Lemma 2.7 -/

/-- A descending star network $F = F_{[c_1, d_1]} \bullet \cdots \bullet F_{[c_t, d_t]} \in
\mathcal{D}_n$: intervals `[c_m, d_m]` in `Fin n` with `c_m ≤ d_m`, strictly
decreasing endpoints (`c_1 > \cdots > c_t` and `d_1 > \cdots > d_t`), and full coverage. -/
@[ext] structure DescendingStarNetwork (n : ℕ) : Type where
  /-- Defining interval sequence `[(c_1, d_1), ..., (c_t, d_t)]` with descending endpoints. -/
  intervals : List (Fin n × Fin n)
  /-- Each interval `[c_m, d_m]` satisfies `c_m ≤ d_m`. -/
  fst_le_snd : ∀ iv ∈ intervals, iv.1 ≤ iv.2
  /-- Left endpoints strictly decrease: `c_1 > \cdots > c_t`. -/
  fst_anti : intervals.Pairwise (fun u v ↦ v.1 < u.1)
  /-- Right endpoints strictly decrease: `d_1 > \cdots > d_t`. -/
  snd_anti : intervals.Pairwise (fun u v ↦ v.2 < u.2)
  /-- Every vertex index in `Fin n` lies in at least one defining interval. -/
  covering : ∀ i : Fin n, ∃ iv ∈ intervals, iv.1 ≤ i ∧ i ≤ iv.2
  deriving DecidableEq

/-- Right-associated condensed concatenation
$F_{[c_1, d_1]} \bullet \cdots \bullet F_{[c_t, d_t]}$. -/
def dsnListToPlanar {n : ℕ} : List (Fin n × Fin n) → PlanarNetwork n
  | [] => PlanarNetwork.trivial
  | [iv] => PlanarNetwork.simpleStar iv.1 iv.2
  | iv :: iv₂ :: rest =>
    (PlanarNetwork.simpleStar iv.1 iv.2).condComp (dsnListToPlanar (iv₂ :: rest))
@[simp, grind =] theorem dsnListToPlanar_nil (n : ℕ) :
    dsnListToPlanar ([] : List (Fin n × Fin n)) = PlanarNetwork.trivial := rfl
@[simp, grind =] theorem dsnListToPlanar_singleton {n : ℕ} (iv : Fin n × Fin n) :
    dsnListToPlanar [iv] = PlanarNetwork.simpleStar iv.1 iv.2 := rfl
@[simp, grind =] theorem dsnListToPlanar_cons_cons {n : ℕ} (iv iv₂ : Fin n × Fin n)
    (rest : List (Fin n × Fin n)) : dsnListToPlanar (iv :: iv₂ :: rest) =
      (PlanarNetwork.simpleStar iv.1 iv.2).condComp (dsnListToPlanar (iv₂ :: rest)) := rfl
private lemma dsnList_pos_cons {n : ℕ} (iv : Fin n × Fin n) (rest : List (Fin n × Fin n))
    (i j : Fin n) : 0 < (dsnListToPlanar (iv :: rest)).pathMatrix i j ↔
      0 < (dsnListToPlanar rest).pathMatrix i j ∨ (iv.1 ≤ i ∧ i ≤ iv.2 ∧ ∃ k : Fin n,
        iv.1 ≤ k ∧ k ≤ iv.2 ∧ 0 < (dsnListToPlanar rest).pathMatrix k j) := by
  cases rest with
  | cons _ _ =>
    rw [dsnListToPlanar_cons_cons, PlanarNetwork.pathMatrix_condComp_pos_iff,
      Matrix.mul_apply, Finset.sum_pos_iff]
    simp only [mem_univ, true_and, Nat.pos_iff_ne_zero, mul_ne_zero_iff,
      PlanarNetwork.pathMatrix_simpleStar, ne_eq, ite_eq_right_iff, one_ne_zero, not_forall]
    refine ⟨fun ⟨k, h1, h2⟩ ↦ (eq_or_ne i k).elim (· ▸ .inl h2) fun hn ↦ ?_,
      fun h ↦ h.elim (⟨i, by simp, ·⟩) fun ⟨_, _, k, _, _, e⟩ ↦ ⟨k, by simp [*], e⟩⟩
    simp only [hn, false_or] at h1; exact .inr ⟨h1.1.1, h1.1.2.1, k, h1.1.2.2.1, h1.1.2.2.2, h2⟩
  | nil =>
    simp only [dsnListToPlanar_singleton, dsnListToPlanar_nil,
      PlanarNetwork.pathMatrix_simpleStar, PlanarNetwork.pathMatrix_trivial, Matrix.one_apply]
    by_cases hij : i = j; · simp [hij]
    by_cases h : iv.1 ≤ i ∧ i ≤ iv.2 ∧ iv.1 ≤ j ∧ j ≤ iv.2
    · exact iff_of_true (by simp [h]) (.inr ⟨h.1, h.2.1, j, h.2.2.1, h.2.2.2, by simp⟩)
    · exact iff_of_false (by simp [h, hij]) fun h1 ↦ h1.elim (by simp [hij])
        fun ⟨h1, h2, k, hk1, hk2, hkj⟩ ↦ h ⟨h1, h2, by by_cases he : k = j <;> simp_all⟩
private lemma dsnList_diag_pos {n : ℕ} (L : List (Fin n × Fin n)) (i : Fin n) :
    0 < (dsnListToPlanar L).pathMatrix i i := by
  induction L with
  | nil => simp | cons iv _ ih => exact (dsnList_pos_cons iv _ i i).mpr (.inl ih)
private lemma dsnList_pos_iff_eq_of_gt {n : ℕ} (L : List (Fin n × Fin n)) (d i j : Fin n)
    (hd : ∀ u ∈ L, u.2 ≤ d) (hij : d < i ∨ d < j) :
    0 < (dsnListToPlanar L).pathMatrix i j ↔ i = j := by
  induction L generalizing i with
  | nil => by_cases hij : i = j <;> simp [PlanarNetwork.pathMatrix_trivial, hij]
  | cons iv rest ih =>
    have hd0 := hd iv List.mem_cons_self; have hr u (hu : u ∈ rest) := hd u (.tail _ hu)
    rw [dsnList_pos_cons iv rest i j, ih i hr hij]
    exact or_iff_left fun ⟨_, hi, k, _, hk, hkp⟩ ↦ hij.elim (fun h ↦ (hd0.trans_lt h).not_ge hi)
      fun h ↦ ((hk.trans hd0).trans_lt h).ne ((ih k hr (.inr h)).mp hkp)
private lemma dsnList_subsingleton {n : ℕ} (L : List (Fin n × Fin n))
    (hfst : L.Pairwise (fun u v ↦ v.1 < u.1)) (hsnd : L.Pairwise (fun u v ↦ v.2 < u.2))
    (w : NetVertex n (Fin (dsnListToPlanar L).toNetwork.numMid)) (j : Fin n) :
    Subsingleton (ArrowWalk (dsnListToPlanar L).toNetwork.Adj w (.snk j)) := by
  induction L generalizing j with
  | nil => exact subsingleton_arrowWalk_trivialQuiver n w j
  | cons iv rest ih => cases rest with
    | nil => exact subsingleton_arrowWalk_simpleStarQuiver iv.1 iv.2 w j
    | cons iv₂ tail =>
      obtain ⟨hf1, hfr⟩ := List.pairwise_cons.mp hfst
      obtain ⟨_, hsr⟩ := List.pairwise_cons.mp hsnd
      have hdr u (hu : u ∈ iv₂ :: tail) :=
        (List.mem_cons.mp hu).elim (· ▸ le_rfl) fun hm ↦ ((List.pairwise_cons.mp hsr).1 u hm).le
      refine subsingleton_arrowWalk_condCompQuiver_simpleStar
        (dsnListToPlanar (iv₂ :: tail)).toNetwork iv.1 iv.2 (fun u m ↦ ih hfr hsr u m)
        (fun k₁ k₂ m hk1 _ hk2 _ hp1 hp2 ↦ ?_) w j
      by_cases hm : iv₂.2 < m
      · rw [(dsnList_pos_iff_eq_of_gt _ iv₂.2 k₁ m hdr (.inr hm)).mp hp1,
          (dsnList_pos_iff_eq_of_gt _ iv₂.2 k₂ m hdr (.inr hm)).mp hp2]
      have hb k (hka : iv.1 ≤ k) (hp : 0 < (dsnListToPlanar (iv₂ :: tail)).pathMatrix k m) :
          iv₂.1 ≤ k ∧ k ≤ iv₂.2 := ⟨(hf1 iv₂ List.mem_cons_self).le.trans hka,
        by_contra fun hn ↦ (not_lt.mp hm).not_gt <| ((dsnList_pos_iff_eq_of_gt _ iv₂.2 k m hdr
          (.inl (not_le.mp hn))).mp hp) ▸ not_le.mp hn⟩
      cases tail with
      | nil => exact src_unique_simpleStarQuiver_eq (hb k₁ hk1 hp1) (hb k₂ hk2 hp2)
      | cons iv₃ tail' =>
        rw [dsnListToPlanar_cons_cons, PlanarNetwork.toNetwork_condComp,
          PlanarNetwork.toNetwork_simpleStar]
        exact src_unique_condCompQuiver_simpleStar_eq (dsnListToPlanar (iv₃ :: tail')).toNetwork
          (hb k₁ hk1 hp1) (hb k₂ hk2 hp2)
private lemma dsnList_pos_of_lt {n : ℕ} (L : List (Fin n × Fin n))
    (hsnd : L.Pairwise (fun u v ↦ v.2 < u.2)) {i j : Fin n} (hij : i < j) :
    0 < (dsnListToPlanar L).pathMatrix i j ↔ ∃ iv ∈ L, iv.1 ≤ i ∧ j ≤ iv.2 := by
  induction L with | nil => simp [hij.ne] | cons iv rest ih =>
    obtain ⟨hs1, hsr⟩ := List.pairwise_cons.mp hsnd
    rw [dsnList_pos_cons iv rest i j, ih hsr]; simp only [List.mem_cons, exists_eq_or_imp]
    refine ⟨fun h ↦ h.elim .inr fun ⟨hai, _, k, _, hkb, hkp⟩ ↦ .inl ⟨hai, by_contra fun hn ↦
      (not_le.mp hn).not_ge <| (dsnList_pos_iff_eq_of_gt rest iv.2 k j (fun u hu ↦ (hs1 u hu).le)
        (.inr (not_le.mp hn))).mp hkp ▸ hkb⟩,
      fun h ↦ h.elim (fun ⟨hai, hjb⟩ ↦
        .inr ⟨hai, hij.le.trans hjb, j, hai.trans hij.le, hjb, dsnList_diag_pos _ j⟩) .inl⟩
private lemma dsnList_pos_of_gt_iff_forall {n : ℕ} (L : List (Fin n × Fin n))
    (hsnd : L.Pairwise (fun u v ↦ v.2 < u.2)) {i j : Fin n} (hji : j < i) :
    0 < (dsnListToPlanar L).pathMatrix i j ↔
      ∀ k : ℕ, j.val ≤ k → k < i.val → ∃ iv ∈ L, iv.1.val ≤ k ∧ k + 1 ≤ iv.2.val := by
  induction L generalizing i j with
  | nil => exact iff_of_false (by simp [hji.ne']) fun h ↦ by simpa using h j.val le_rfl hji
  | cons iv rest ih =>
    obtain ⟨hs1, hsr⟩ := List.pairwise_cons.mp hsnd
    rw [dsnList_pos_cons iv rest i j, ih hsr hji]; refine ⟨?_, fun hall ↦ ?_⟩
    · rintro (h | ⟨hai, hib, m, _, _, hmpos⟩) k hjk hki
      · exact let ⟨u, hu, h1, h2⟩ := h k hjk hki; ⟨u, .tail _ hu, h1, h2⟩
      · refine (le_or_gt iv.1.val k).elim (⟨iv, .head _, ·, hki.trans_le hib⟩) fun hka ↦ ?_
        have ⟨u, hu, h1, h2⟩ := (ih hsr (Fin.lt_def.mpr ((hjk.trans_lt hka).trans_le
          (by omega : iv.1 ≤ m)))).mp hmpos k hjk (by omega)
        exact ⟨u, .tail _ hu, h1, h2⟩
    · obtain ⟨u, hu, _, h2⟩ := hall (i.val - 1) (Nat.le_pred_of_lt hji) (by omega)
      have hi_le : i ≤ iv.2 := Fin.le_def.mpr <| (List.mem_cons.mp hu).elim
        (fun e ↦ by subst e; omega) fun hm ↦ by have := (hs1 _ hm).le; omega
      have htail {ub : Fin n} (hub : ub ≤ i) (hlt : ∀ k, j.val ≤ k → k < ub.val → k < iv.1.val)
          k hjk hku : ∃ u ∈ rest, u.1.val ≤ k ∧ k + 1 ≤ u.2.val :=
        let ⟨u, hu, hu1, hu2⟩ := hall k hjk (hku.trans_le hub)
        (List.mem_cons.mp hu).elim (fun e ↦ absurd (e ▸ hu1) (hlt k hjk hku).not_ge)
          (⟨u, ·, hu1, hu2⟩)
      by_cases hai : iv.1 ≤ i
      · exact .inr <| if haj : iv.1 ≤ j then
          ⟨hai, hi_le, j, haj, hji.le.trans hi_le, dsnList_diag_pos _ j⟩
        else ⟨hai, hi_le, iv.1, le_rfl, hai.trans hi_le,
          (ih hsr (not_le.mp haj)).mpr (htail hai fun _ _ hk ↦ hk)⟩
      exact .inl (htail le_rfl fun _ _ hk ↦ hk.trans (Fin.lt_def.mp (not_le.mp hai)))

namespace DescendingStarNetwork
variable {n : ℕ} (F : DescendingStarNetwork n)
@[simp] theorem intervals_eq_nil_iff : F.intervals = [] ↔ n = 0 :=
  ⟨fun h ↦ by_contra fun hn ↦ by
    have ⟨_, hi, _⟩ := F.covering ⟨0, Nat.pos_of_ne_zero hn⟩; simp [h] at hi,
   by rintro rfl; cases h : F.intervals with | nil => rfl | cons iv _ => exact Fin.elim0 iv.1⟩
theorem intervals_ne_nil_iff : F.intervals ≠ [] ↔ 0 < n := by
  rw [ne_eq, F.intervals_eq_nil_iff, Nat.pos_iff_ne_zero]
theorem length_intervals_pos_iff : 0 < F.intervals.length ↔ 0 < n := by
  rw [List.length_pos_iff_ne_nil, F.intervals_ne_nil_iff]
theorem fst_le_snd_getElem (t : ℕ) (ht : t < F.intervals.length) :
    (F.intervals[t]).1 ≤ (F.intervals[t]).2 := F.fst_le_snd _ (List.getElem_mem ht)
theorem fst_strictAnti {a b : ℕ} (hab : a < b) (hb : b < F.intervals.length) :
    (F.intervals[b]).1 < (F.intervals[a]'(hab.trans hb)).1 :=
  List.pairwise_iff_getElem.mp F.fst_anti a b (hab.trans hb) hb hab
theorem snd_strictAnti {a b : ℕ} (hab : a < b) (hb : b < F.intervals.length) :
    (F.intervals[b]).2 < (F.intervals[a]'(hab.trans hb)).2 :=
  List.pairwise_iff_getElem.mp F.snd_anti a b (hab.trans hb) hb hab
theorem fst_le_of_le {a b : ℕ} (hab : a ≤ b) (hb : b < F.intervals.length) :
    (F.intervals[b]).1 ≤ (F.intervals[a]'(hab.trans_lt hb)).1 :=
  hab.eq_or_lt.elim (fun h ↦ by subst h; exact le_rfl) fun h ↦ (F.fst_strictAnti h hb).le
theorem snd_le_of_le {a b : ℕ} (hab : a ≤ b) (hb : b < F.intervals.length) :
    (F.intervals[b]).2 ≤ (F.intervals[a]'(hab.trans_lt hb)).2 :=
  hab.eq_or_lt.elim (fun h ↦ by subst h; exact le_rfl) fun h ↦ (F.snd_strictAnti h hb).le
/-- Consecutive intervals in `F` leave no uncovered gap: `c_t ≤ d_{t+1} + 1`. -/
theorem fst_le_snd_succ_add_one (t : ℕ) (ht : t + 1 < F.intervals.length) :
    (F.intervals[t]).1.val ≤ (F.intervals[t + 1]).2.val + 1 := by
  by_contra hlt; have hlt' : (F.intervals[t + 1]).2.val + 1 < (F.intervals[t]).1.val := by omega
  obtain ⟨_, hiv, h1, h2⟩ := F.covering ⟨_, hlt'.trans (F.intervals[t]).1.isLt⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hiv
  exact (le_or_gt s t).elim (fun h ↦ ((F.fst_le_of_le h (by omega)).trans h1).not_gt hlt')
    fun h ↦ (h2.trans (F.snd_le_of_le h hs)).not_gt (Fin.lt_def.mpr (by dsimp; omega))
/-- The first interval ends at `n - 1` when `F.intervals ≠ []`. -/
theorem intervals_head_snd (h : 0 < F.intervals.length) : (F.intervals[0]).2.val = n - 1 := by
  have hn0 : 0 < n := F.length_intervals_pos_iff.mp h
  obtain ⟨_, hiv, _, h2⟩ := F.covering ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hiv
  have hle : n - 1 ≤ (F.intervals[0]).2.val :=
    Fin.le_def.mp (h2.trans (F.snd_le_of_le (Nat.zero_le s) hs))
  have hlt : (F.intervals[0]).2.val < n := (F.intervals[0]).2.isLt
  omega
/-- The last interval starts at `0` when `F.intervals ≠ []`. -/
theorem intervals_getLast_fst (h : 0 < F.intervals.length) :
    (F.intervals[F.intervals.length - 1]).1.val = 0 := by
  obtain ⟨_, hiv, h1, _⟩ := F.covering ⟨0, F.length_intervals_pos_iff.mp h⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hiv
  exact Nat.le_zero.mp <| (F.fst_le_of_le (Nat.le_sub_one_of_lt hs) (by omega)).trans h1
/-- Interpretation of `F` as a `PlanarNetwork n`. -/
def toPlanarNetwork : PlanarNetwork n := dsnListToPlanar F.intervals
/-- Underlying `AcyclicQuiverNetwork n` of `F`. -/
def toNetwork : AcyclicQuiverNetwork n := F.toPlanarNetwork.toNetwork
/-- Unweighted path matrix of `F`. -/
noncomputable def pathMatrix : Matrix (Fin n) (Fin n) ℕ := F.toPlanarNetwork.pathMatrix
@[grind =] theorem pathMatrix_apply (i j : Fin n) :
    F.pathMatrix i j = F.toNetwork.pathMatrix i j := rfl
/-- Path families $\Pi_{I,J}(F)$ in `F`. -/
def PathFamily (I J : Finset (Fin n)) (hIJ : I.card = J.card) : Type :=
  F.toPlanarNetwork.PathFamily I J hIJ
/-- Pairwise non-intersecting path families in `F`. -/
def NonIntersectingPathFamily (I J : Finset (Fin n)) (hIJ : I.card = J.card) : Type :=
  Papers.arxiv_2610_04809.NonIntersectingPathFamily F.toNetwork I J hIJ
instance instFinitePathFamily (I J : Finset (Fin n)) (hIJ : I.card = J.card) :
    Finite (F.PathFamily I J hIJ) :=
  Papers.arxiv_2610_04809.instFinitePathFamily F.toNetwork I J hIJ
instance instFiniteNonIntersectingPathFamily (I J : Finset (Fin n)) (hIJ : I.card = J.card) :
    Finite (F.NonIntersectingPathFamily I J hIJ) :=
  Papers.arxiv_2610_04809.instFiniteNonIntersectingPathFamily F.toNetwork I J hIJ
theorem permanent_pathMatrix_submatrix (I J : Finset (Fin n)) (hIJ : I.card = J.card) :
    (F.pathMatrix.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).permanent =
      Nat.card (F.PathFamily I J hIJ) :=
  Papers.arxiv_2610_04809.permanent_pathMatrix_submatrix F.toNetwork I J hIJ
theorem det_pathMatrix_submatrix (I J : Finset (Fin n)) (hIJ : I.card = J.card) :
    ((F.pathMatrix.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).map
      (Nat.cast : ℕ → ℤ)).det = (Nat.card (F.NonIntersectingPathFamily I J hIJ) : ℤ) :=
  Papers.arxiv_2610_04809.det_pathMatrix_submatrix F.toNetwork I J hIJ
theorem subsingleton_arrowWalk (w : NetVertex n (Fin F.toNetwork.numMid)) (j : Fin n) :
    Subsingleton (ArrowWalk F.toNetwork.Adj w (.snk j)) :=
  dsnList_subsingleton F.intervals F.fst_anti F.snd_anti w j
/-- **Lemma 2.7**: `F.pathMatrix` is a $0$-$1$ matrix. -/
theorem pathMatrix_le_one (i j : Fin n) : F.pathMatrix i j ≤ 1 :=
  F.toNetwork.pathMatrix_le_one_of_subsingleton i j (F.subsingleton_arrowWalk (.src i) j)
theorem pathMatrix_eq_zero_or_one (i j : Fin n) :
    F.pathMatrix i j = 0 ∨ F.pathMatrix i j = 1 := by have := F.pathMatrix_le_one i j; omega
theorem pathMatrix_eq_one_iff_pos (i j : Fin n) :
    F.pathMatrix i j = 1 ↔ 0 < F.pathMatrix i j := by have := F.pathMatrix_le_one i j; omega
@[simp, grind =] theorem pathMatrix_diag (i : Fin n) : F.pathMatrix i i = 1 :=
  (F.pathMatrix_eq_one_iff_pos i i).mpr (dsnList_diag_pos F.intervals i)
private lemma zero_one_ite {x : ℕ} {P : Prop} [Decidable P] (hx : x = 0 ∨ x = 1)
    (h : x = 1 ↔ P) : x = if P then 1 else 0 := by
  by_cases hP : P <;> rcases hx with rfl | rfl <;> simp_all
theorem pathMatrix_eq_one_iff_of_le {i j : Fin n} (hij : i ≤ j) :
    F.pathMatrix i j = 1 ↔ ∃ iv ∈ F.intervals, iv.1 ≤ i ∧ j ≤ iv.2 :=
  hij.eq_or_lt.elim (fun e ↦ e ▸ iff_of_true (F.pathMatrix_diag i) (F.covering i))
    fun hlt ↦ (F.pathMatrix_eq_one_iff_pos i j).trans (dsnList_pos_of_lt _ F.snd_anti hlt)
/-- **Lemma 2.7 (`\label{l:dsn}`, `\ref{eq:biji<j}`)**: `b_{i,j} = 1` for `i ≤ j`. -/
theorem pathMatrix_of_le {i j : Fin n} (hij : i ≤ j) :
    F.pathMatrix i j = if (∃ iv ∈ F.intervals, iv.1 ≤ i ∧ j ≤ iv.2) then 1 else 0 := by
  classical exact zero_one_ite (F.pathMatrix_eq_zero_or_one i j) (F.pathMatrix_eq_one_iff_of_le hij)
theorem pathMatrix_eq_one_iff_of_gt {i j : Fin n} (hji : j < i) :
    F.pathMatrix i j = 1 ↔ ∀ (k : Fin n) (hk : k < i), j ≤ k →
      F.pathMatrix k ⟨k.val + 1, (Nat.succ_le_of_lt hk).trans_lt i.isLt⟩ = 1 :=
  (F.pathMatrix_eq_one_iff_pos i j).trans <|
    (dsnList_pos_of_gt_iff_forall F.intervals F.snd_anti hji).trans ⟨fun hall k hk hjk ↦
      (F.pathMatrix_eq_one_iff_of_le (Fin.le_def.mpr (Nat.le_succ _))).mpr (hall k.val hjk hk),
      fun hall k hjk hki ↦ (F.pathMatrix_eq_one_iff_of_le (Fin.le_def.mpr (Nat.le_succ _))).mp
        (hall ⟨k, hki.trans i.isLt⟩ hki hjk)⟩
/-- **Lemma 2.7 (`\label{l:dsn}`, `\ref{eq:biji>j}`)**: `b_{i,j} = 1` for `j < i`. -/
theorem pathMatrix_of_gt {i j : Fin n} (hji : j < i) :
    F.pathMatrix i j = if (∀ (k : Fin n) (hk : k < i), j ≤ k →
        F.pathMatrix k ⟨k.val + 1, (Nat.succ_le_of_lt hk).trans_lt i.isLt⟩ = 1)
      then 1 else 0 := by
  classical exact zero_one_ite (F.pathMatrix_eq_zero_or_one i j) (F.pathMatrix_eq_one_iff_of_gt hji)
private lemma pathMatrix_mono_pair {i₁ i₂ j₁ j₂ : Fin n} (h₁ : i₁ ≤ j₁) (h₂ : i₂ ≤ j₂)
    (hi : i₁ ≤ i₂) (hj : j₂ ≤ j₁) : F.pathMatrix i₁ j₁ ≤ F.pathMatrix i₂ j₂ :=
  (F.pathMatrix_eq_zero_or_one i₁ j₁).elim (fun h0 ↦ by simp [h0]) fun h1 ↦ by
    obtain ⟨iv, hiv, hfst, hsnd⟩ := (F.pathMatrix_eq_one_iff_of_le h₁).mp h1
    rw [h1, (F.pathMatrix_eq_one_iff_of_le h₂).mpr ⟨iv, hiv, hfst.trans hi, hj.trans hsnd⟩]
theorem pathMatrix_col_mono_of_le {i₁ i₂ j : Fin n} (hi : i₁ ≤ i₂) (hj : i₂ ≤ j) :
    F.pathMatrix i₁ j ≤ F.pathMatrix i₂ j := F.pathMatrix_mono_pair (hi.trans hj) hj hi le_rfl
theorem pathMatrix_row_anti_of_le {i j₁ j₂ : Fin n} (hi : i ≤ j₁) (hj : j₁ ≤ j₂) :
    F.pathMatrix i j₂ ≤ F.pathMatrix i j₁ := F.pathMatrix_mono_pair (hi.trans hj) hi le_rfl hj
end DescendingStarNetwork

/-! ### 2. Block lower-triangular matrices, parabolic subgroups, and `Obs eq:superdiagonal0` -/

section BlockDecompositions
/-- The `m`-th contiguous block $I_m \subseteq \mathrm{Fin}\,n$ for `α : Composition n`. -/
def blockFinset {n : ℕ} (α : Composition n) (m : Fin α.length) : Finset (Fin n) :=
  Finset.univ.filter (α.index · = m)
@[simp, grind =] theorem mem_blockFinset {n : ℕ} (α : Composition n) (m : Fin α.length)
    (i : Fin n) : i ∈ blockFinset α m ↔ α.index i = m := by simp [blockFinset]
theorem mem_blockFinset_iff_sizeUpTo {n : ℕ} (α : Composition n) (m : Fin α.length) (i : Fin n) :
    i ∈ blockFinset α m ↔ α.sizeUpTo m ≤ i.val ∧ i.val < α.sizeUpTo (m.val + 1) := by
  rw [mem_blockFinset, eq_comm, ← α.mem_range_embedding_iff', α.mem_range_embedding_iff]
@[simp] theorem card_blockFinset {n : ℕ} (α : Composition n) (m : Fin α.length) :
    (blockFinset α m).card = α.blocksFun m := by
  have heq : blockFinset α m = Finset.univ.map (α.embedding m).toEmbedding := by
    ext i; simp [mem_blockFinset, eq_comm, ← α.mem_range_embedding_iff']
  rw [heq, card_map, card_univ, Fintype.card_fin]
theorem composition_index_mono {n : ℕ} (α : Composition n) : Monotone α.index := fun i j hij ↦
  by_contra fun hlt ↦ ((α.lt_sizeUpTo_index_succ j).trans_le ((α.monotone_sizeUpTo
    (Nat.succ_le_of_lt (not_le.mp hlt))).trans (α.sizeUpTo_index_le i))).not_ge hij
private lemma mem_boundaries_succ_iff {n : ℕ} (α : Composition n) (k : ℕ) (hk : k + 1 < n) :
    (⟨k + 1, by omega⟩ : Fin (n + 1)) ∈ α.boundaries ↔
      α.index ⟨k, by omega⟩ < α.index ⟨k + 1, hk⟩ := by
  let u : Fin n := ⟨k, by omega⟩; let v : Fin n := ⟨k + 1, hk⟩
  simp only [Composition.boundaries, mem_map, mem_univ, true_and]
  refine ⟨fun ⟨r, hr⟩ ↦ lt_of_le_of_ne (composition_index_mono α (Fin.le_def.mpr
      (Nat.le_succ k))) fun heq ↦ ?_,
    fun hlt ↦ ⟨⟨(α.index u).val + 1, Nat.succ_lt_succ (α.index u).isLt⟩, Fin.ext <| le_antisymm
      ((α.monotone_sizeUpTo (Nat.succ_le_of_lt hlt)).trans (α.sizeUpTo_index_le v))
      (α.lt_sizeUpTo_index_succ u)⟩⟩
  have h1 : α.sizeUpTo r.val = k + 1 := by
    simpa [Composition.boundary] using congrArg Fin.val hr
  have heq' : α.index u = α.index v := heq
  rcases le_or_gt r.val (α.index u).val with h | h
  · have := (h1 ▸ α.monotone_sizeUpTo h).trans (α.sizeUpTo_index_le u)
    change k + 1 ≤ k at this; omega
  · have hlt := (α.lt_sizeUpTo_index_succ v).trans_le
      (by simpa [← heq', h1] using α.monotone_sizeUpTo (Nat.succ_le_of_lt h))
    change k + 1 < k + 1 at hlt; omega
private lemma composition_index_eq_iff_of_le {n : ℕ} (α : Composition n) {i j : Fin n}
    (hij : i ≤ j) : α.index i = α.index j ↔ ∀ (k : ℕ) (_ : k + 1 < n), i.val ≤ k → k < j.val →
      (⟨k + 1, by omega⟩ : Fin (n + 1)) ∉ α.boundaries := by
  refine ⟨fun heq k hk hik hkj hm ↦ ?_, fun hall ↦ ?_⟩
  · have := (mem_boundaries_succ_iff α k hk).mp hm
    have := composition_index_mono α (show i ≤ ⟨k, by omega⟩ from hik)
    have := composition_index_mono α (show ⟨k + 1, hk⟩ ≤ j from Nat.succ_le_of_lt hkj); omega
  · have hstep : ∀ d (hd : i.val + d ≤ j.val),
        α.index i = α.index ⟨i.val + d, Nat.lt_of_le_of_lt hd j.isLt⟩ := fun d ↦ by
      induction d with | zero => exact fun _ ↦ rfl | succ d ih =>
        intro hd; have hd' : i.val + d + 1 < n := Nat.lt_of_le_of_lt hd j.isLt
        rw [ih (Nat.le_of_succ_le hd)]
        exact le_antisymm (composition_index_mono α (Fin.le_def.mpr (Nat.le_succ _)))
          (not_lt.mp (mt (mem_boundaries_succ_iff α (i.val + d) hd').mpr
            (hall (i.val + d) hd' (Nat.le_add_right _ _) (Nat.lt_of_succ_le hd))))
    simpa [Nat.add_sub_of_le (Fin.le_def.mp hij)] using hstep (j.val - i.val) (by omega)
/-- Composition `α` refines `β` (`main.tex:1565-1568`) if `β.boundaries ⊆ α.boundaries`. -/
def CompRefines {n : ℕ} (α β : Composition n) : Prop := β.boundaries ⊆ α.boundaries
private lemma mem_boundaries_cases {n : ℕ} (α : Composition n) (b : Fin (n + 1))
    (h : ∀ k : ℕ, (hk : k + 1 < n) → b.val = k + 1 →
      (⟨k + 1, by omega⟩ : Fin (n + 1)) ∈ α.boundaries) : b ∈ α.boundaries := by
  rcases eq_or_ne b.val 0 with h0 | h0
  · exact (Fin.ext h0 : b = 0) ▸ α.toCompositionAsSet.zero_mem
  rcases eq_or_ne b.val n with hn | hn
  · exact (Fin.ext hn : b = Fin.last n) ▸ α.toCompositionAsSet.getLast_mem
  exact (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)).symm :
    b = ⟨(b.val - 1) + 1, by omega⟩) ▸
      h (b.val - 1) (by omega) (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)).symm
theorem compRefines_iff_index_eq {n : ℕ} (α β : Composition n) :
    CompRefines α β ↔ ∀ i j : Fin n, α.index i = α.index j → β.index i = β.index j := by
  refine ⟨fun hsub i j heq ↦ ?_, fun hall b hb ↦ mem_boundaries_cases α b fun k hk hbk ↦ ?_⟩
  · wlog hij : i ≤ j generalizing i j; · exact (this j i heq.symm (le_of_not_ge hij)).symm
    exact (composition_index_eq_iff_of_le β hij).mpr fun k hk hik hkj hm ↦
      (composition_index_eq_iff_of_le α hij).mp heq k hk hik hkj (hsub hm)
  · rw [show b = ⟨k + 1, by omega⟩ from Fin.ext hbk] at hb
    exact (mem_boundaries_succ_iff α k hk).mpr <| lt_of_le_of_ne
      (composition_index_mono α (Fin.le_def.mpr (Nat.le_succ _)))
      fun heq ↦ ((mem_boundaries_succ_iff β k hk).mp hb).ne (hall _ _ heq)
/-- A matrix `A` is `α`-block lower-triangular if `A i j = 0` whenever `α.index i < α.index j`. -/
def IsBlockLowerTriangular {n : ℕ} {R : Type*} [Zero R] (α : Composition n)
    (A : Matrix (Fin n) (Fin n) R) : Prop := ∀ i j : Fin n, α.index i < α.index j → A i j = 0
/-- A matrix `A` is `α`-block diagonal if `A` and `Aᵀ` are `α`-block lower-triangular. -/
def IsBlockDiagonal {n : ℕ} {R : Type*} [Zero R] (α : Composition n)
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  IsBlockLowerTriangular α A ∧ IsBlockLowerTriangular α Aᵀ
theorem isBlockDiagonal_iff {n : ℕ} {R : Type*} [Zero R] (α : Composition n)
    (A : Matrix (Fin n) (Fin n) R) :
    IsBlockDiagonal α A ↔ ∀ i j : Fin n, α.index i ≠ α.index j → A i j = 0 :=
  ⟨fun ⟨h1, h2⟩ i j hne ↦ (lt_or_gt_of_ne hne).elim (h1 i j) (h2 j i),
   fun h ↦ ⟨fun i j hlt ↦ h i j hlt.ne, fun i j hlt ↦ h j i hlt.ne'⟩⟩
theorem IsBlockLowerTriangular.of_refines {n : ℕ} {R : Type*} [Zero R] {α β : Composition n}
    {A : Matrix (Fin n) (Fin n) R} (href : CompRefines α β) (hA : IsBlockLowerTriangular α A) :
    IsBlockLowerTriangular β A := fun i j hlt ↦ hA i j <| lt_of_not_ge fun hge ↦
  (eq_or_lt_of_le hge).elim (fun e ↦ hlt.ne ((compRefines_iff_index_eq α β).mp href j i e).symm)
    fun hgt ↦ hlt.not_ge (composition_index_mono β
      (lt_of_not_ge fun hij ↦ hgt.not_ge (composition_index_mono α hij)).le)
theorem IsBlockDiagonal.of_refines {n : ℕ} {R : Type*} [Zero R] {α β : Composition n}
    {A : Matrix (Fin n) (Fin n) R} (href : CompRefines α β) (hA : IsBlockDiagonal α A) :
    IsBlockDiagonal β A := ⟨hA.1.of_refines href, hA.2.of_refines href⟩
/-- Block-diagonal truncation $A_{I_1, I_1} \oplus \cdots \oplus A_{I_r, I_r}$ of `A`. -/
def blockDiagOf {n : ℕ} {R : Type*} [Zero R] (α : Composition n)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if α.index i = α.index j then A i j else 0
@[simp, grind =] theorem blockDiagOf_apply {n : ℕ} {R : Type*} [Zero R] (α : Composition n)
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    blockDiagOf α A i j = if α.index i = α.index j then A i j else 0 := rfl
theorem isBlockDiagonal_blockDiagOf {n : ℕ} {R : Type*} [Zero R] (α : Composition n)
    (A : Matrix (Fin n) (Fin n) R) : IsBlockDiagonal α (blockDiagOf α A) :=
  (isBlockDiagonal_iff α _).mpr fun _ _ hne ↦ by simp [hne]
/-- The parabolic subgroup $\mathfrak{S}_\alpha \le \mathfrak{S}_n$ of block-preserving perms. -/
def parabolicSubgroup {n : ℕ} (α : Composition n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := { w | ∀ i : Fin n, α.index (w i) = α.index i }
  one_mem' _ := rfl; mul_mem' hw₁ hw₂ i := (hw₁ _).trans (hw₂ i)
  inv_mem' {w} hw i := by simpa using (hw (w⁻¹ i)).symm
@[simp, grind =] theorem mem_parabolicSubgroup_iff {n : ℕ} (α : Composition n)
    (w : Equiv.Perm (Fin n)) :
    w ∈ parabolicSubgroup α ↔ ∀ i : Fin n, α.index (w i) = α.index i := Iff.rfl
/-- Finite set of permutations in the parabolic subgroup $\mathfrak{S}_\alpha$. -/
def parabolicPerm {n : ℕ} (α : Composition n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun w ↦ ∀ i : Fin n, α.index (w i) = α.index i
@[simp, grind =] theorem mem_parabolicPerm_iff {n : ℕ} (α : Composition n)
    (w : Equiv.Perm (Fin n)) :
    w ∈ parabolicPerm α ↔ ∀ i : Fin n, α.index (w i) = α.index i := by simp [parabolicPerm]
private lemma eq_comp_of_prod_ne_zero {ι β R : Type*} [Fintype ι] [LinearOrder β]
    [CommMonoidWithZero R] (b : ι → β) (M : Matrix ι ι R)
    (hM : ∀ x y : ι, b x < b y → M x y = 0) {w : Equiv.Perm ι}
    (hprod : ∏ x : ι, M x (w x) ≠ 0) : ∀ x : ι, b (w x) = b x := by
  classical
  by_contra hnot
  obtain ⟨x₁, hx₁⟩ := not_forall.mp hnot
  let S := Finset.univ.filter fun x ↦ b (w x) ≠ b x
  have hSb : (S.image b).Nonempty := ⟨b x₁, mem_image_of_mem b (mem_filter.mpr ⟨mem_univ _, hx₁⟩)⟩
  obtain ⟨x₀, hx₀S, hx₀c⟩ := mem_image.mp (min'_mem (S.image b) hSb)
  let c := (S.image b).min' hSb; let T := Finset.univ.filter fun x ↦ b x < c
  have hT_eq : T.image w = T := eq_of_subset_of_card_le (fun y hy ↦ by
    obtain ⟨x, hxT, rfl⟩ := mem_image.mp hy; have hlt := (mem_filter.mp hxT).2
    exact mem_filter.mpr ⟨mem_univ _, by_contra fun hge ↦ hlt.not_ge <| min'_le _ _ <|
      mem_image_of_mem b (mem_filter.mpr ⟨mem_univ _, fun he ↦ (he ▸ hlt).not_ge (not_lt.mp hge)⟩)⟩)
    (by rw [card_image_of_injective T w.injective])
  refine hprod (prod_eq_zero (mem_univ x₀) (hM x₀ (w x₀) (hx₀c ▸ lt_of_le_of_ne
    (not_lt.mp fun hlt ↦ ?_) (hx₀c ▸ (mem_filter.mp hx₀S).2).symm)))
  have hm : w x₀ ∈ T := mem_filter.mpr ⟨mem_univ _, hlt⟩; rw [← hT_eq] at hm
  obtain ⟨y, hyT, hwy⟩ := mem_image.mp hm; exact (mem_filter.mp hyT).2.ne (w.injective hwy ▸ hx₀c)
private lemma prod_diag_eq {ι β R : Type*} [Fintype ι] [LinearOrder β] [CommMonoidWithZero R]
    (b : ι → β) (M : Matrix ι ι R) (hM : ∀ x y : ι, b x < b y → M x y = 0) (w : Equiv.Perm ι) :
    ∏ x : ι, M x (w x) = ∏ x : ι, (if b x = b (w x) then M x (w x) else 0) := by
  classical by_cases h0 : ∏ x : ι, M x (w x) = 0
  · rw [h0]; symm; by_cases hall : ∀ x : ι, b x = b (w x)
    · simpa [← h0] using prod_congr rfl fun x _ ↦ by simp [hall x]
    obtain ⟨x₀, hx₀⟩ := not_forall.mp hall
    exact prod_eq_zero (mem_univ x₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hx₀)
  exact prod_congr rfl fun x _ ↦
    (ite_eq_left_iff.mpr fun h ↦ absurd (eq_comp_of_prod_ne_zero b M hM h0 x).symm h).symm
private lemma permanent_submatrix_if_eq {ι β R : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder β] [CommSemiring R] (b : ι → β) (M : Matrix ι ι R)
    (hM : ∀ x y : ι, b x < b y → M x y = 0) :
    M.permanent = (Matrix.of fun x y : ι ↦ if b x = b y then M x y else 0).permanent := by
  classical refine sum_congr rfl fun σ _ ↦ ?_
  simpa using (Equiv.prod_comp σ fun x ↦ M x (σ⁻¹ x)).trans <| (prod_diag_eq b M hM σ⁻¹).trans
    (Equiv.prod_comp σ fun x ↦ if b x = b (σ⁻¹ x) then M x (σ⁻¹ x) else 0).symm
/-- **Proposition 2.9**: if `A` is `α`-block lower-triangular and
`∏ i, A i (w i) ≠ 0`, then `w ∈ parabolicPerm α` (`w ∈ \mathfrak{S}_\alpha`). -/
theorem mem_parabolicPerm_of_prod_ne_zero {n : ℕ} {R : Type*} [CommMonoidWithZero R]
    {α : Composition n} {A : Matrix (Fin n) (Fin n) R} (hA : IsBlockLowerTriangular α A)
    {w : Equiv.Perm (Fin n)} (hprod : ∏ i : Fin n, A i (w i) ≠ 0) : w ∈ parabolicPerm α :=
  (mem_parabolicPerm_iff α w).mpr (eq_comp_of_prod_ne_zero α.index A hA hprod)
theorem mem_parabolicSubgroup_of_prod_ne_zero {n : ℕ} {R : Type*} [CommMonoidWithZero R]
    {α : Composition n} {A : Matrix (Fin n) (Fin n) R} (hA : IsBlockLowerTriangular α A)
    {w : Equiv.Perm (Fin n)} (hprod : ∏ i : Fin n, A i (w i) ≠ 0) : w ∈ parabolicSubgroup α :=
  eq_comp_of_prod_ne_zero α.index A hA hprod
/-- **Corollary 2.10 (`\label{c:AB}`, `\ref{eq:awbw}`)**: for `α`-block lower-triangular `A`
and `blockDiagOf α A`, all permutation monomials agree. -/
theorem prod_blockDiagOf_eq {n : ℕ} {R : Type*} [CommMonoidWithZero R] {α : Composition n}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsBlockLowerTriangular α A) (w : Equiv.Perm (Fin n)) :
    ∏ i : Fin n, A i (w i) = ∏ i : Fin n, blockDiagOf α A i (w i) := prod_diag_eq α.index A hA w
/-- Principal-submatrix permanent invariance between `α`-block lower-triangular `A` and
`blockDiagOf α A`. -/
theorem permanent_submatrix_blockDiagOf_eq {n : ℕ} {R : Type*} [CommSemiring R]
    {α : Composition n} {A : Matrix (Fin n) (Fin n) R} (hA : IsBlockLowerTriangular α A)
    (L : Finset (Fin n)) :
    (A.submatrix (L.orderEmbOfFin rfl) (L.orderEmbOfFin rfl)).permanent =
      ((blockDiagOf α A).submatrix (L.orderEmbOfFin rfl) (L.orderEmbOfFin rfl)).permanent :=
  permanent_submatrix_if_eq (fun r ↦ α.index (L.orderEmbOfFin rfl r))
    (A.submatrix (L.orderEmbOfFin rfl) (L.orderEmbOfFin rfl)) (fun _ _ hlt ↦ hA _ _ hlt)
theorem permanent_blockDiagOf_eq {n : ℕ} {R : Type*} [CommSemiring R] {α : Composition n}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsBlockLowerTriangular α A) :
    A.permanent = (blockDiagOf α A).permanent := permanent_submatrix_if_eq α.index A hA
/-- Increasing list of 1-based superdiagonal zero positions $K = \{k_1 < \cdots < k_{r-1}\}$. -/
def superdiagZeroList {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : List ℕ :=
  ((List.finRange (n - 1)).filter fun k ↦
    A ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ = 0).map fun k ↦ k.val + 1
/-- Finest composition $\alpha(A)$ from superdiagonal zeros. -/
def finestComp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Composition n :=
  CompositionAsSet.toComposition
    { boundaries := Finset.univ.filter fun b : Fin (n + 1) ↦ b.val = 0 ∨ b.val = n ∨
          ∃ (_ : 0 < b.val) (h2 : b.val < n), A ⟨b.val - 1, by omega⟩ ⟨b.val, h2⟩ = 0
      zero_mem := by simp, getLast_mem := by simp }
private lemma mem_finestComp_boundaries_succ_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (k : ℕ)
    (hk : k + 1 < n) : (⟨k + 1, by omega⟩ : Fin (n + 1)) ∈ (finestComp A).boundaries ↔
      A ⟨k, by omega⟩ ⟨k + 1, hk⟩ = 0 := by
  rw [finestComp, CompositionAsSet.toComposition_boundaries]; simp only [mem_filter, mem_univ,
    true_and]
  exact ⟨by rintro (h0 | hn | ⟨_, _, h⟩) <;> [omega; omega; exact h],
    (.inr <| .inr ⟨by omega, hk, ·⟩)⟩
/-- Block-index equality in `finestComp A` for `i ≤ j`. -/
theorem finestComp_index_eq_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) {i j : Fin n}
    (hij : i ≤ j) : (finestComp A).index i = (finestComp A).index j ↔
      ∀ (k : ℕ) (hk : k + 1 < n), i.val ≤ k → k < j.val → A ⟨k, by omega⟩ ⟨k + 1, hk⟩ ≠ 0 :=
  (composition_index_eq_iff_of_le (finestComp A) hij).trans <|
    forall₄_congr fun k hk _ _ ↦ not_congr (mem_finestComp_boundaries_succ_iff A k hk)
private lemma mem_superdiagZeroList_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (x : ℕ) :
    x ∈ superdiagZeroList A ↔ ∃ (_ : 0 < x) (h2 : x < n), A ⟨x - 1, by omega⟩ ⟨x, h2⟩ = 0 := by
  simp only [superdiagZeroList, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  exact ⟨by rintro ⟨k, hk, rfl⟩; exact ⟨Nat.succ_pos _, by omega, by simpa using hk⟩,
    fun ⟨h1, h2, hA⟩ ↦ ⟨⟨x - 1, by omega⟩, by simpa [Fin.ext_iff, Nat.sub_add_cancel h1] using hA,
      Nat.sub_add_cancel h1⟩⟩
/-- **Observation 2.8 (`\label{eq:superdiagonal0}`, `\ref{eq:alphaK}`)**: for `0 < n`, the block
sizes of `finestComp A` equal `(k_1, k_2 - k_1, ..., n - k_{r-1})`. -/
theorem finestComp_blocks_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (hn : 0 < n) :
    (finestComp A).blocks =
      List.zipWith (fun b a ↦ b - a) (superdiagZeroList A ++ [n]) (0 :: superdiagZeroList A) := by
  let K := superdiagZeroList A; let P := 0 :: (K ++ [n])
  have hKb x (hx : x ∈ K) : 0 < x ∧ x < n :=
    let ⟨h1, h2, _⟩ := (mem_superdiagZeroList_iff A x).mp hx; ⟨h1, h2⟩
  have hPs : P.Pairwise (· < ·) := List.pairwise_cons.mpr ⟨fun x hx ↦ (List.mem_append.mp hx).elim
    (fun h ↦ (hKb x h).1) fun h ↦ by simp only [List.mem_singleton] at h; omega,
    List.pairwise_append.mpr ⟨List.pairwise_map.mpr <| ((List.pairwise_iff_getElem.mpr
      fun _ _ _ _ h ↦ by simpa using h : (List.finRange (n - 1)).Pairwise (· < ·)).filter _).imp
      fun h ↦ by omega, List.pairwise_singleton _ n, fun x hx _ hy ↦ by simp_all [(hKb x hx).2]⟩⟩
  let L := List.zipWith (fun b a ↦ b - a) (K ++ [n]) (0 :: K)
  have hLL : L.length = K.length + 1 := by simp [L]
  have hK0 i (hi : i < K.length + 1) : (0 :: K)[i]'(by simp; omega) = P[i]'(by simp [P]; omega) :=
    match i with | 0 => rfl | _ + 1 => (List.getElem_append_left (by omega)).symm
  have hLt i (hi : i ≤ L.length) : (L.take i).sum = P[i]'(by simp [P, hLL] at hi ⊢; omega) := by
    induction i with | zero => simp [P] | succ i ih =>
      have hlt := List.pairwise_iff_getElem.mp hPs i (i + 1)
        (by simp [P, hLL] at hi ⊢; omega) (by simp [P, hLL] at hi ⊢; omega) (Nat.lt_succ_self i)
      rw [List.sum_take_succ _ _ (by omega), ih (Nat.le_of_succ_le hi)]
      simp only [L, List.getElem_zipWith]; rw [hK0 i (by omega)]
      exact (Nat.add_sub_of_le hlt.le).trans (by simp [P])
  let c : Composition n := {
    blocks := L
    blocks_pos := fun {d} hd ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
      simp only [L, List.getElem_zipWith]; rw [hK0 i (by omega)]
      exact Nat.sub_pos_of_lt (List.pairwise_iff_getElem.mp hPs i (i + 1)
        (by simp [P, hLL] at hi ⊢; omega) (by simp [P, hLL] at hi ⊢; omega) (Nat.lt_succ_self i))
    blocks_sum := (List.take_length ▸ hLt L.length le_rfl).trans
      (by simp [P, hLL, List.getElem_cons_succ, List.getElem_append_right]) }
  suffices hc : finestComp A = c by simpa [c] using congrArg Composition.blocks hc
  symm; apply (compositionEquiv n).injective; ext b
  change b ∈ c.toCompositionAsSet.boundaries ↔ b ∈ (finestComp A).toCompositionAsSet.boundaries
  rw [Composition.toCompositionAsSet_boundaries, Composition.toCompositionAsSet_boundaries,
    finestComp, CompositionAsSet.toComposition_boundaries, Composition.boundaries, mem_map,
    mem_filter]; simp only [mem_univ, true_and]
  have hcl : c.length = K.length + 1 := by simp [c, Composition.length, L]
  have hbnd (j : Fin (c.length + 1)) : (c.boundary j).val = P[j.val]'(by simp [P]; omega) := by
    simpa [Composition.boundary, Composition.sizeUpTo] using hLt j.val (by omega)
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hb ↦ ?_⟩
  · have hbj : b.val ∈ P := hj ▸ (hbnd j).symm ▸ List.getElem_mem _
    exact (List.mem_cons.mp hbj).elim .inl fun htl ↦ .inr <| (List.mem_append.mp htl).elim
      (fun hK ↦ .inr ((mem_superdiagZeroList_iff A b.val).mp hK)) (fun hsn ↦ .inl (by simp_all))
  · have hmemP : b.val ∈ P := hb.elim (· ▸ .head _) fun h ↦ .tail _ <| h.elim
      (fun hn ↦ List.mem_append_right _ (by simp [hn]))
      fun hK ↦ List.mem_append_left _ ((mem_superdiagZeroList_iff A b.val).mpr hK)
    obtain ⟨j, hj, hPj⟩ := List.mem_iff_getElem.mp hmemP
    have hjc : j < c.length + 1 := by simp [P] at hj; omega
    exact ⟨⟨j, hjc⟩, Fin.ext ((hbnd ⟨j, hjc⟩).trans hPj)⟩
/-- **Observation 2.8**: `(finestComp A)`-block lower
triangularity from column-monotone and row-antitone hypotheses above the diagonal. -/
theorem isBlockLowerTriangular_finestComp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (hcol : ∀ i₁ i₂ j : Fin n, i₁ ≤ i₂ → i₂ ≤ j → A i₁ j ≤ A i₂ j)
    (hrow : ∀ i j₁ j₂ : Fin n, i ≤ j₁ → j₁ ≤ j₂ → A i j₂ ≤ A i j₁) :
    IsBlockLowerTriangular (finestComp A) A := fun i j hlt ↦ by
  have hij : i ≤ j := le_of_not_gt fun hgt ↦
    hlt.not_ge (composition_index_mono (finestComp A) hgt.le)
  obtain ⟨k, hk, hik, hkj, h0⟩ := by
    have := mt (finestComp_index_eq_iff A hij).mpr hlt.ne; push Not at this; exact this
  exact Nat.le_zero.mp (((hcol i ⟨k, by omega⟩ j hik (Fin.le_def.mpr (Nat.le_of_lt hkj))).trans
    (hrow ⟨k, by omega⟩ ⟨k + 1, hk⟩ j (Fin.le_def.mpr (Nat.le_succ k))
      (Fin.le_def.mpr (Nat.succ_le_of_lt hkj)))).trans_eq h0)
/-- `finestComp A` refines every composition `β` for which `A` is `β`-block lower-triangular. -/
theorem compRefines_finestComp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) {β : Composition n}
    (hβ : IsBlockLowerTriangular β A) : CompRefines (finestComp A) β := fun b hb ↦
  mem_boundaries_cases (finestComp A) b fun k hk hbk ↦ by
    have hbe : b = ⟨k + 1, by omega⟩ := Fin.ext hbk; rw [hbe] at hb
    exact (mem_finestComp_boundaries_succ_iff A k hk).mpr
      (hβ _ _ ((mem_boundaries_succ_iff β k hk).mp hb))
theorem isBlockLowerTriangular_of_isAntiAdjUIO {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsAntiAdjUIO A) : IsBlockLowerTriangular (finestComp A) A :=
  isBlockLowerTriangular_finestComp A (fun _ _ j hi _ ↦ hA.col_mono j hi)
    (fun i _ _ _ hj ↦ hA.row_anti i hj)
/-- Block-diagonal truncation map $\psi : \mathcal{A}_n \to \mathcal{P}_n$. -/
def psiMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  blockDiagOf (finestComp A) A
@[simp, grind =] theorem psiMap_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    psiMap A i j = if (finestComp A).index i = (finestComp A).index j then A i j else 0 := rfl
theorem isBlockDiagonal_psiMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    IsBlockDiagonal (finestComp A) (psiMap A) := isBlockDiagonal_blockDiagOf (finestComp A) A
theorem permanent_psiMap_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) :
    A.permanent = (psiMap A).permanent :=
  permanent_blockDiagOf_eq (isBlockLowerTriangular_of_isAntiAdjUIO hA)
/-- Principal-submatrix permanent invariance between $A \in \mathcal{A}_n$ and $\psi(A)$. -/
theorem permanent_submatrix_psiMap_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A)
    (L : Finset (Fin n)) :
    (A.submatrix (L.orderEmbOfFin rfl) (L.orderEmbOfFin rfl)).permanent =
      ((psiMap A).submatrix (L.orderEmbOfFin rfl) (L.orderEmbOfFin rfl)).permanent :=
  permanent_submatrix_blockDiagOf_eq (isBlockLowerTriangular_of_isAntiAdjUIO hA) L
end BlockDecompositions

/-! ### 3. Bijection $P \leftrightarrow F$ (`Alg a:PtoF`, `Alg a:FtoP`) and `Prop p:P A F psiA` -/

section Bijection
/-- For $A \in \mathcal{A}_n$ and `i ≤ j`, `A i j = 1` iff some peak `(c, d)` has
`c ≤ i` and `j ≤ d`. -/
theorem exists_isAntiAdjPeak_iff_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsAntiAdjUIO A) {i j : Fin n} (_hij : i ≤ j) :
    (∃ c d : Fin n, IsAntiAdjPeak A c d ∧ c ≤ i ∧ j ≤ d) ↔ A i j = 1 := by
  refine ⟨fun ⟨_, _, hp, hci, hjd⟩ ↦ hA.one_of_one_mono hci hjd hp.1, fun hij1 ↦ ?_⟩
  let Sc := Finset.univ.filter (A · j = 1); have hSc : Sc.Nonempty := ⟨i, by simp [Sc, hij1]⟩
  let c := Sc.min' hSc; let Sd := Finset.univ.filter (A c · = 1)
  have hcj : A c j = 1 := (mem_filter.mp (Sc.min'_mem hSc)).2
  have hSd : Sd.Nonempty := ⟨j, by simp [Sd, hcj]⟩
  have hjd : j ≤ Sd.max' hSd := Sd.le_max' j (by simp [Sd, hcj])
  exact ⟨c, Sd.max' hSd, ⟨(mem_filter.mp (Sd.max'_mem hSd)).2,
    fun y hdy ↦ (hA.entry_zero_or_one c y).resolve_right fun h1 ↦
      hdy.not_ge (Sd.le_max' y (by simp [Sd, h1])),
    fun x hxc ↦ (hA.entry_zero_or_one x _).resolve_right fun h1 ↦
      hxc.not_ge (Sc.min'_le x (by simp [Sc, hA.one_of_one_mono le_rfl hjd h1]))⟩,
    Sc.min'_le i (by simp [Sc, hij1]), hjd⟩
private lemma isAntiAdjPeak_snd_eq_of_fst_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    {c d₁ d₂ : Fin n} (hp₁ : IsAntiAdjPeak A c d₁) (hp₂ : IsAntiAdjPeak A c d₂) : d₁ = d₂ :=
  (lt_trichotomy d₁ d₂).elim (fun h ↦ absurd ((hp₁.2.1 d₂ h).symm.trans hp₂.1) zero_ne_one)
    fun h ↦ h.elim id fun h' ↦ absurd ((hp₂.2.1 d₁ h').symm.trans hp₁.1) zero_ne_one
private lemma isAntiAdjPeak_snd_lt_of_fst_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsAntiAdjUIO A) {c₁ d₁ c₂ d₂ : Fin n} (hp₁ : IsAntiAdjPeak A c₁ d₁)
    (hp₂ : IsAntiAdjPeak A c₂ d₂) (hc : c₂ < c₁) : d₂ < d₁ :=
  not_le.mp fun hle ↦ by have := hp₁.2.2 c₂ hc; have := hA.one_of_one_mono le_rfl hle hp₂.1; omega
/-- Ordered list of Dyck-path peaks `(c, d)` of `A` with `c_1 > \cdots > c_t`. -/
def antiadjPeakList {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).reverse.filterMap fun c ↦
    ((List.finRange n).find? fun d ↦ decide (IsAntiAdjPeak A c d)).map (c, ·)
@[simp, grind =] theorem mem_antiadjPeakList_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (iv : Fin n × Fin n) : iv ∈ antiadjPeakList A ↔ IsAntiAdjPeak A iv.1 iv.2 := by
  rcases iv with ⟨c, d⟩; simp only [antiadjPeakList, List.mem_filterMap, List.mem_reverse,
    List.mem_finRange, true_and, Option.map_eq_some_iff, Prod.mk.injEq]
  refine ⟨fun ⟨_, _, hf, hc, hd⟩ ↦ hc ▸ hd ▸ of_decide_eq_true
      (List.find?_some (p := fun x ↦ decide (IsAntiAdjPeak A _ x)) hf), fun hp ↦ ?_⟩
  cases hf : (List.finRange n).find? (fun d' ↦ decide (IsAntiAdjPeak A c d')) with
  | none => exact absurd (decide_eq_true hp) (List.find?_eq_none.mp hf d (List.mem_finRange d))
  | some d' => exact ⟨c, d', hf, rfl, isAntiAdjPeak_snd_eq_of_fst_eq
      (of_decide_eq_true (List.find?_some (p := fun x ↦ decide (IsAntiAdjPeak A c x)) hf)) hp⟩
theorem antiadjPeakList_fst_anti {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    (antiadjPeakList A).Pairwise (fun u v ↦ v.1 < u.1) :=
  (List.pairwise_reverse.mpr (List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦
    by simpa using h : (List.finRange n).Pairwise (· < ·))).filterMap _ fun _ _ hab _ ha _ hb ↦ by
      rcases Option.map_eq_some_iff.mp ha with ⟨_, _, rfl⟩
      rcases Option.map_eq_some_iff.mp hb with ⟨_, _, rfl⟩; exact hab
theorem antiadjPeakList_snd_anti {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) :
    (antiadjPeakList A).Pairwise (fun u v ↦ v.2 < u.2) :=
  List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ isAntiAdjPeak_snd_lt_of_fst_lt hA
    ((mem_antiadjPeakList_iff A _).mp (List.getElem_mem ha))
    ((mem_antiadjPeakList_iff A _).mp (List.getElem_mem hb))
    (List.pairwise_iff_getElem.mp (antiadjPeakList_fst_anti A) a b ha hb hab)
/-- **Algorithm 2.5**: construct the descending star network $F(P) \in
\mathcal{D}_n$ from an antiadjacency matrix $A \in \mathcal{A}_n$ via its peak intervals. -/
def antiadjToDSN {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) :
    DescendingStarNetwork n where
  intervals := antiadjPeakList A
  fst_le_snd iv hiv := ((mem_antiadjPeakList_iff A iv).mp hiv).le hA
  fst_anti := antiadjPeakList_fst_anti A; snd_anti := antiadjPeakList_snd_anti hA
  covering i := let ⟨c, d, hp, hci, hid⟩ :=
    (exists_isAntiAdjPeak_iff_eq_one hA le_rfl).mpr (hA.diag_eq_one i)
    ⟨(c, d), (mem_antiadjPeakList_iff A (c, d)).mpr hp, hci, hid⟩
@[simp, grind =] theorem intervals_antiadjToDSN {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsAntiAdjUIO A) : (antiadjToDSN hA).intervals = antiadjPeakList A := rfl
/-- **Algorithm 2.5 (`\label{a:PtoF}`, poset form)**: descending star network $F(P)$ from
an `IsARLabeling` `e : Fin n ≃ α` on a finite unit interval order `α`. -/
def IsARLabeling.toDSN {α : Type*} [Fintype α] [PartialOrder α] [DecidableLE α] [DecidableLT α]
    {n : ℕ} {e : Fin n ≃ α} (hα : IsUnitIntervalOrder α) (he : IsARLabeling e) :
    DescendingStarNetwork n := antiadjToDSN (he.isAntiAdjUIO hα)
theorem IsARLabeling.mem_intervals_toDSN_iff {α : Type*} [Fintype α] [PartialOrder α]
    [DecidableLE α] [DecidableLT α] {n : ℕ} {e : Fin n ≃ α}
    (hα : IsUnitIntervalOrder α) (he : IsARLabeling e) {c d : Fin n} (hcd : c ≤ d) :
    (c, d) ∈ (he.toDSN hα).intervals ↔ IsMaxAntichain (· ≤ ·) (e '' Set.Icc c d) := by
  rw [IsARLabeling.toDSN, intervals_antiadjToDSN, mem_antiadjPeakList_iff,
    he.isMaxAntichain_image_Icc_iff_peak hα hcd]
/-- Unique directed walk $\pi_i$ from `.src i` to `.snk i` in `F` (`\label{a:FtoP}` step 1). -/
noncomputable def dsnDiagWalk {n : ℕ} (F : DescendingStarNetwork n) (i : Fin n) :
    ArrowWalk F.toNetwork.Adj (.src i) (.snk i) :=
  Classical.choice
    ((F.toNetwork.pathMatrix_pos_iff_nonempty i i).mp (by simp [← F.pathMatrix_apply]))
theorem dsnDiagWalk_eq {n : ℕ} (F : DescendingStarNetwork n) (i : Fin n)
    (p : ArrowWalk F.toNetwork.Adj (.src i) (.snk i)) : p = dsnDiagWalk F i :=
  (F.subsingleton_arrowWalk (.src i) i).elim p (dsnDiagWalk F i)
/-- For `i < j`, the unique diagonal walks `dsnDiagWalk F i` and `dsnDiagWalk F j` are
vertex-disjoint if and only if `F.pathMatrix i j = 0`. -/
theorem areVertexDisjoint_dsnDiagWalk_iff {n : ℕ} (F : DescendingStarNetwork n) {i j : Fin n}
    (hij : i < j) :
    AreVertexDisjoint (dsnDiagWalk F i) (dsnDiagWalk F j) ↔ F.pathMatrix i j = 0 := by
  classical
  let I : Finset (Fin n) := {i, j}; have hc : I.card = 2 := card_pair hij.ne
  let e := I.orderEmbOfFin rfl; let iso := (Fin.castOrderIso hc).toEquiv
  have h0 : e ⟨0, hc ▸ zero_lt_two⟩ = i := (orderEmbOfFin_zero (s := I) rfl
    (hc ▸ zero_lt_two)).trans <| le_antisymm (min'_le _ _ (by simp [I])) (le_min' I _ i
      fun x h ↦ (mem_insert.mp h).elim (· ▸ le_rfl) (mem_singleton.mp · ▸ hij.le))
  have h1 : e ⟨1, hc ▸ Nat.one_lt_two⟩ = j := by
    have hx := orderEmbOfFin_last (s := I) rfl (hc ▸ zero_lt_two)
    simp only [hc, Nat.add_one_sub_one] at hx
    exact hx.trans <| le_antisymm
      (max'_le I _ j fun x h ↦ (mem_insert.mp h).elim (· ▸ hij.le) (mem_singleton.mp · ▸ le_rfl))
      (le_max' _ _ (by simp [I]))
  have hji1 : F.pathMatrix i j = 1 → F.pathMatrix j i = 1 := fun hij1 ↦ by
    obtain ⟨iv, hiv, hai, hjb⟩ := (F.pathMatrix_eq_one_iff_of_le hij.le).mp hij1
    exact (F.pathMatrix_eq_one_iff_of_gt hij).mpr fun k hk hjk ↦
      (F.pathMatrix_eq_one_iff_of_le (Fin.le_def.mpr (Nat.le_succ k.val))).mpr
        ⟨iv, hiv, hai.trans hjk, Fin.le_def.mpr ((Nat.succ_le_of_lt hk).trans hjb)⟩
  have hlgv := F.det_pathMatrix_submatrix I I rfl
  have hdet : ((F.pathMatrix.submatrix e e).map (Nat.cast : ℕ → ℤ)).det =
      1 - (F.pathMatrix i j : ℤ) := by
    rw [← Matrix.det_reindex_self iso ((F.pathMatrix.submatrix e e).map (Nat.cast : ℕ → ℤ)),
      Matrix.det_fin_two]
    simp only [reindex_apply, submatrix_apply, map_apply,
      show iso.symm 0 = ⟨0, by omega⟩ from rfl,
      show iso.symm 1 = ⟨1, by omega⟩ from rfl, h0, h1, F.pathMatrix_diag]
    rcases F.pathMatrix_eq_zero_or_one i j with h | h <;> simp [h, hji1]
  have hsub : Subsingleton (F.NonIntersectingPathFamily I I rfl) :=
    ⟨fun P Q ↦ Subtype.ext (funext fun r ↦ (F.subsingleton_arrowWalk _ _).elim (P.1 r) (Q.1 r))⟩
  have hne : Nonempty (F.NonIntersectingPathFamily I I rfl) ↔
      AreVertexDisjoint (dsnDiagWalk F i) (dsnDiagWalk F j) := by
    have heq {a b c d : Fin n} (ha : a = b) (hb : c = d) : AreVertexDisjoint (dsnDiagWalk F a)
        (dsnDiagWalk F c) → AreVertexDisjoint (dsnDiagWalk F b) (dsnDiagWalk F d) := by
      subst ha hb; exact id
    refine ⟨fun ⟨P⟩ ↦ ?_, fun hd ↦ ⟨⟨fun r ↦ dsnDiagWalk F (e r),
      isNonIntersecting_iff_forall_lt.mpr fun a b hab ↦ ?_⟩⟩⟩
    · have hd := isNonIntersecting_iff.mp P.2 (show (⟨0, by omega⟩ : Fin I.card) ≠ ⟨1, by omega⟩
        by simp [Fin.ext_iff])
      rw [dsnDiagWalk_eq F _ (P.1 _), dsnDiagWalk_eq F _ (P.1 _)] at hd; exact heq h0 h1 hd
    · have hbl : b.val < 2 := hc ▸ b.isLt; have habv : a.val < b.val := hab
      have ha0 : a.val = 0 := by omega
      have hb1 : b.val = 1 := by omega
      exact heq ((congrArg e (Fin.ext ha0)).trans h0).symm
        ((congrArg e (Fin.ext hb1)).trans h1).symm hd
  rw [hdet] at hlgv; by_cases hd : AreVertexDisjoint (dsnDiagWalk F i) (dsnDiagWalk F j)
  · rw [@Nat.card_unique _ (hne.mpr hd) hsub] at hlgv; exact ⟨fun _ ↦ by omega, fun _ ↦ hd⟩
  rw [@Nat.card_of_isEmpty _ ⟨fun P ↦ hd (hne.mp ⟨P⟩)⟩] at hlgv
  exact ⟨fun h ↦ absurd h hd, fun h ↦ by omega⟩
/-- **Algorithm 2.6**: antiadjacency matrix of $P(F)$ from $F \in
\mathcal{D}_n$; `(i, j)` (`i < j`) is `0` iff `dsnDiagWalk F i` and `j` are disjoint. -/
noncomputable def dsnToAntiadj {n : ℕ} (F : DescendingStarNetwork n) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if i < j then
    @ite _ (AreVertexDisjoint (dsnDiagWalk F i) (dsnDiagWalk F j)) (Classical.propDecidable _) 0 1
  else 1
/-- Explicit entry formula for `dsnToAntiadj F`: `1` on/below diagonal, `F.pathMatrix` above. -/
theorem dsnToAntiadj_apply_eq {n : ℕ} (F : DescendingStarNetwork n) (i j : Fin n) :
    dsnToAntiadj F i j = if j ≤ i then 1 else F.pathMatrix i j := by
  classical dsimp [dsnToAntiadj]; by_cases hji : j ≤ i; · simp [hji, hji.not_gt]
  simp only [not_le.mp hji, ↓reduceIte, hji, areVertexDisjoint_dsnDiagWalk_iff F (not_le.mp hji)]
  rcases F.pathMatrix_eq_zero_or_one i j with h | h <;> simp [h]
@[simp] theorem dsnToAntiadj_apply_of_le {n : ℕ} (F : DescendingStarNetwork n) {i j : Fin n}
    (hij : i ≤ j) : dsnToAntiadj F i j = F.pathMatrix i j := by
  rw [dsnToAntiadj_apply_eq]
  exact (eq_or_lt_of_le hij).elim (fun e ↦ by subst e; simp) fun hlt ↦ by simp [hlt.not_ge]
/-- `dsnToAntiadj F` always belongs to $\mathcal{A}_n$. -/
theorem isAntiAdjUIO_dsnToAntiadj {n : ℕ} (F : DescendingStarNetwork n) :
    IsAntiAdjUIO (dsnToAntiadj F) := by
  refine ⟨fun i j ↦ ?_, fun i₁ i₂ j hi ↦ ?_, fun i j₁ j₂ hj ↦ ?_,
    fun i j hij ↦ by simp [dsnToAntiadj_apply_eq, hij]⟩
  · rw [dsnToAntiadj_apply_eq]; split_ifs; exacts [Or.inr rfl, F.pathMatrix_eq_zero_or_one i j]
  · simp only [dsnToAntiadj_apply_eq]; split_ifs with h1 h2 h2
    exacts [le_rfl, absurd (h1.trans hi) h2, F.pathMatrix_le_one i₁ j,
      F.pathMatrix_col_mono_of_le hi (not_le.mp h2).le]
  · simp only [dsnToAntiadj_apply_eq]; split_ifs with h1 h2 h2
    exacts [le_rfl, absurd (hj.trans h1) h2, F.pathMatrix_le_one i j₂,
      F.pathMatrix_row_anti_of_le (not_le.mp h2).le hj]
/-- Algorithms 2.5 and 2.6 compose to the identity on $\mathcal{A}_n$. -/
@[simp] theorem dsnToAntiadj_antiadjToDSN {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsAntiAdjUIO A) : dsnToAntiadj (antiadjToDSN hA) = A := by
  ext i j; by_cases hji : j ≤ i
  · rw [dsnToAntiadj_apply_eq, ite_eq_left_iff.mpr fun h ↦ absurd hji h, hA.one_of_ge hji]
  have hij : i ≤ j := (not_le.mp hji).le
  rw [dsnToAntiadj_apply_of_le _ hij, (antiadjToDSN hA).pathMatrix_of_le hij]
  have hiff : (∃ iv ∈ (antiadjToDSN hA).intervals, iv.1 ≤ i ∧ j ≤ iv.2) ↔ A i j = 1 := by
    simpa only [intervals_antiadjToDSN, mem_antiadjPeakList_iff, Prod.exists]
      using exists_isAntiAdjPeak_iff_eq_one hA hij
  rcases hA.entry_zero_or_one i j with h | h
  · rw [h, ite_eq_right_iff]; exact fun hc ↦ absurd (hiff.mp hc) (by omega)
  · rw [h, ite_eq_left_iff]; exact fun hc ↦ absurd (hiff.mpr h) hc
/-- The Dyck-path peaks of `dsnToAntiadj F` are precisely the defining intervals of `F`. -/
theorem isAntiAdjPeak_dsnToAntiadj_iff {n : ℕ} (F : DescendingStarNetwork n) (c d : Fin n) :
    IsAntiAdjPeak (dsnToAntiadj F) c d ↔ (c, d) ∈ F.intervals := by
  have hpeak u v (huv : (u, v) ∈ F.intervals) : IsAntiAdjPeak (dsnToAntiadj F) u v := by
    have huv_le := F.fst_le_snd (u, v) huv; obtain ⟨r, hr, hrev⟩ := List.mem_iff_getElem.mp huv
    have hbad x y (hxu : x ≤ u) (hvy : v ≤ y) (hst : x < u ∨ v < y) : dsnToAntiadj F x y = 0 :=
      (isAntiAdjUIO_dsnToAntiadj F).entry_zero_or_one x y |>.resolve_right fun h1 ↦ by
        rw [dsnToAntiadj_apply_of_le F ((hxu.trans huv_le).trans hvy),
          F.pathMatrix_eq_one_iff_of_le ((hxu.trans huv_le).trans hvy)] at h1
        obtain ⟨iv, hiv, h1x, hy2⟩ := h1; obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hiv
        have hrf : F.intervals[r].1 = u := congrArg Prod.fst hrev
        have hrs' : F.intervals[r].2 = v := congrArg Prod.snd hrev
        rcases lt_trichotomy s r with hsr | rfl | hrs
        · exact (le_trans h1x hxu).not_gt (by rw [← hrf]; exact F.fst_strictAnti hsr hr)
        · exact hst.elim (fun h ↦ h.not_ge (by rwa [← hrf])) fun h ↦ h.not_ge (by rwa [← hrs'])
        · exact (le_trans hvy hy2).not_gt (by rw [← hrs']; exact F.snd_strictAnti hrs hs)
    exact ⟨(dsnToAntiadj_apply_of_le F huv_le).trans
        ((F.pathMatrix_eq_one_iff_of_le huv_le).mpr ⟨(u, v), huv, le_rfl, le_rfl⟩),
      fun j hvj ↦ hbad u j le_rfl hvj.le (.inr hvj),
      fun i hiu ↦ hbad i v hiu.le le_rfl (.inl hiu)⟩
  refine ⟨fun hp ↦ ?_, hpeak c d⟩
  have hAF := isAntiAdjUIO_dsnToAntiadj F; have hcd := hp.le hAF; have hp1 := hp.1
  rw [dsnToAntiadj_apply_of_le F hcd, F.pathMatrix_eq_one_iff_of_le hcd] at hp1
  obtain ⟨⟨u, v⟩, huv, huc, hdv⟩ := hp1; have hup := hpeak u v huv
  obtain rfl : u = c := le_antisymm huc (not_lt.mp fun hlt ↦ by
    have := hAF.one_of_one_mono le_rfl hdv hup.1; have := hp.2.2 u hlt; omega)
  obtain rfl : d = v := le_antisymm hdv (not_lt.mp fun hlt ↦ by
    have := hp.2.1 v hlt; have := hup.1; omega); exact huv
private lemma eq_of_pairwise_fst_gt_of_mem_iff {n : ℕ} {L₁ L₂ : List (Fin n × Fin n)}
    (h₁ : L₁.Pairwise (fun u v ↦ v.1 < u.1)) (h₂ : L₂.Pairwise (fun u v ↦ v.1 < u.1))
    (hmem : ∀ iv, iv ∈ L₁ ↔ iv ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil => cases L₂ with | nil => rfl | cons b _ =>
    exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | cons a tl₁ ih =>
    obtain ⟨ha₁, htl₁⟩ := List.pairwise_cons.mp h₁
    cases L₂ with | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp) | cons b tl₂ =>
      obtain ⟨hb₂, htl₂⟩ := List.pairwise_cons.mp h₂
      obtain rfl : a = b := by_contra fun hne ↦ ((ha₁ b ((List.mem_cons.mp
        ((hmem b).mpr List.mem_cons_self)).resolve_left (Ne.symm hne))).trans
        (hb₂ a ((List.mem_cons.mp ((hmem a).mp List.mem_cons_self)).resolve_left hne))).false
      exact congrArg (List.cons a) (ih htl₁ htl₂ fun x ↦
        ⟨fun hx ↦ (List.mem_cons.mp ((hmem x).mp (.tail a hx))).resolve_left
          fun h ↦ (ha₁ x hx).ne (congrArg Prod.fst h),
         fun hx ↦ (List.mem_cons.mp ((hmem x).mpr (.tail a hx))).resolve_left
          fun h ↦ (hb₂ x hx).ne (congrArg Prod.fst h)⟩)
/-- Algorithms 2.6 and 2.5 compose to the identity on $\mathcal{D}_n$. -/
@[simp] theorem antiadjToDSN_dsnToAntiadj {n : ℕ} (F : DescendingStarNetwork n) :
    antiadjToDSN (isAntiAdjUIO_dsnToAntiadj F) = F :=
  DescendingStarNetwork.ext <| eq_of_pairwise_fst_gt_of_mem_iff (antiadjPeakList_fst_anti _)
    F.fst_anti fun iv ↦ (mem_antiadjPeakList_iff _ iv).trans
      (isAntiAdjPeak_dsnToAntiadj_iff F iv.1 iv.2)
/-- Mutual inverse bijection between antiadjacency matrices
$\mathcal{A}_n$ of unit interval orders and descending star networks $\mathcal{D}_n$. -/
noncomputable def antiadjEquivDSN (n : ℕ) : AntiAdjUIO n ≃ DescendingStarNetwork n where
  toFun A := antiadjToDSN A.2; invFun F := ⟨dsnToAntiadj F, isAntiAdjUIO_dsnToAntiadj F⟩
  left_inv A := Subtype.ext (dsnToAntiadj_antiadjToDSN A.2)
  right_inv F := antiadjToDSN_dsnToAntiadj F
@[simp, grind =] theorem antiadjEquivDSN_apply (n : ℕ) (A : AntiAdjUIO n) :
    antiadjEquivDSN n A = antiadjToDSN A.2 := rfl
@[simp, grind =] theorem antiadjEquivDSN_symm_apply_coe (n : ℕ) (F : DescendingStarNetwork n) :
    ((antiadjEquivDSN n).symm F).1 = dsnToAntiadj F := rfl
instance instFiniteDescendingStarNetwork (n : ℕ) : Finite (DescendingStarNetwork n) :=
  Finite.of_equiv (AntiAdjUIO n) (antiadjEquivDSN n)
noncomputable instance instFintypeDescendingStarNetwork (n : ℕ) :
    Fintype (DescendingStarNetwork n) := Fintype.ofFinite (DescendingStarNetwork n)
/-- **Proposition 2.11**: for every $A \in \mathcal{A}_n$, the path
matrix of the descending star network $F(P) = \text{antiadjToDSN}(A)$ equals $\psi(A)$. -/
theorem pathMatrix_antiadjToDSN {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) :
    (antiadjToDSN hA).pathMatrix = psiMap A := by
  let F := antiadjToDSN hA
  have hle x y (hxy : x ≤ y) : F.pathMatrix x y = A x y := by
    rw [← dsnToAntiadj_apply_of_le F hxy, dsnToAntiadj_antiadjToDSN hA]
  ext i j; by_cases hij : i ≤ j
  · rw [hle i j hij, psiMap_apply]; split_ifs with hblk; · rfl
    exact isBlockLowerTriangular_of_isAntiAdjUIO hA i j
      (lt_of_le_of_ne (composition_index_mono (finestComp A) hij) hblk)
  have hji : j < i := not_le.mp hij
  rw [F.pathMatrix_of_gt hji, psiMap_apply, hA.one_of_ge hji.le]
  have hiff : (∀ (k : Fin n) (hk : k < i), j ≤ k →
      F.pathMatrix k ⟨k.val + 1, (Nat.succ_le_of_lt hk).trans_lt i.isLt⟩ = 1) ↔
      (finestComp A).index i = (finestComp A).index j := by
    rw [eq_comm, finestComp_index_eq_iff A hji.le]
    refine ⟨fun hall k hk hjk hki ↦ ?_, fun hall k hk hjk ↦ ?_⟩
    · have h1 := hall ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr hki) hjk
      rw [hle ⟨k, by omega⟩ _ (Fin.le_def.mpr (Nat.le_succ k))] at h1
      exact hA.entry_eq_one_iff_ne_zero.mp h1
    · rw [hle k _ (Fin.le_def.mpr (Nat.le_succ k.val)), hA.entry_eq_one_iff_ne_zero]
      exact hall k.val ((Nat.succ_le_of_lt hk).trans_lt i.isLt) hjk hk
  split_ifs with h1 h2 h2; exacts [rfl, absurd (hiff.mp h1) h2, absurd (hiff.mpr h2) h1, rfl]
/-- **Proposition 2.11 (`\label{p:P A F psiA}`, poset form)**: for any finite unit interval order
`α` with `IsARLabeling` `e : Fin n ≃ α`, the path matrix of `he.toDSN hα` equals
`psiMap (posetAntiAdj e)`. -/
theorem IsARLabeling.pathMatrix_toDSN {α : Type*} [Fintype α] [PartialOrder α] [DecidableLE α]
    [DecidableLT α] {n : ℕ} {e : Fin n ≃ α} (hα : IsUnitIntervalOrder α) (he : IsARLabeling e) :
    (he.toDSN hα).pathMatrix = psiMap (posetAntiAdj e) :=
  pathMatrix_antiadjToDSN (he.isAntiAdjUIO hα)
end Bijection

/-! ### 4. Concrete `Fin 4` non-vacuity witnesses -/

section Witnesses
/-- Concrete `Fin 4` benchmark on `exampleMatrixFour` (`UnitIntervalOrder.lean`). -/
theorem exampleMatrixFour_dsn_witness :
    (antiadjToDSN isAntiAdjUIO_exampleMatrixFour).intervals = [(3, 3), (1, 2), (0, 0)] ∧
    superdiagZeroList exampleMatrixFour = [1, 3] ∧
    (finestComp exampleMatrixFour).blocks = [1, 2, 1] ∧
    (antiadjToDSN isAntiAdjUIO_exampleMatrixFour).pathMatrix =
      !![1, 0, 0, 0; 0, 1, 1, 0; 0, 1, 1, 0; 0, 0, 0, 1] ∧
    psiMap exampleMatrixFour = !![1, 0, 0, 0; 0, 1, 1, 0; 0, 1, 1, 0; 0, 0, 0, 1] := by
  have hivs : (antiadjToDSN isAntiAdjUIO_exampleMatrixFour).intervals =
      [(3, 3), (1, 2), (0, 0)] := by rw [intervals_antiadjToDSN]; decide
  have hsz : superdiagZeroList exampleMatrixFour = [1, 3] := by decide
  have hblocks : (finestComp exampleMatrixFour).blocks = [1, 2, 1] := by
    rw [finestComp_blocks_eq exampleMatrixFour (by decide), hsz]; decide
  have hpsi : psiMap exampleMatrixFour = !![1, 0, 0, 0; 0, 1, 1, 0; 0, 1, 1, 0; 0, 0, 0, 1] := by
    let α := finestComp exampleMatrixFour
    have h01 : α.index 0 < α.index 1 := (mem_boundaries_succ_iff α 0 (by decide)).mp
      ((mem_finestComp_boundaries_succ_iff _ 0 (by decide)).mpr (by decide))
    have h23 : α.index 2 < α.index 3 := (mem_boundaries_succ_iff α 2 (by decide)).mp
      ((mem_finestComp_boundaries_succ_iff _ 2 (by decide)).mpr (by decide))
    have h12 : α.index 1 = α.index 2 := (finestComp_index_eq_iff _ (by decide)).mpr
      fun k hk h1 h2 ↦ by
        obtain rfl : k = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1
        exact (by decide : exampleMatrixFour 1 2 ≠ 0)
    have h02 := h12 ▸ h01; have h03 := h02.trans h23
    have hidx : ∀ u v : Fin 4, α.index u = α.index v ↔
        (u = 0 ∧ v = 0) ∨ ((u = 1 ∨ u = 2) ∧ (v = 1 ∨ v = 2)) ∨ (u = 3 ∧ v = 3) := by
      intro u v; fin_cases u <;> fin_cases v <;>
        simp [h02.ne, h02.ne', h03.ne, h03.ne', h12, h23.ne, h23.ne']
    ext i j; rw [psiMap_apply]; split_ifs with h
    · have h' := (hidx i j).mp h; fin_cases i <;> fin_cases j <;> first | contradiction | decide
    have h' := mt (hidx i j).mpr h; fin_cases i <;> fin_cases j <;>
      first | exact absurd (by decide) h' | decide
  exact ⟨hivs, hsz, hblocks,
    (pathMatrix_antiadjToDSN isAntiAdjUIO_exampleMatrixFour).trans hpsi, hpsi⟩
end Witnesses
end Papers.arxiv_2610_04809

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

public import Papers.arxiv_2609_12125.InfiniteRayEnds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Sequences

/-!
# Infinite-Tree Fixed-Point Uniqueness and Exhaustion Convergence

Formalizes the geometric uniqueness and full-sequence exhaustion-convergence machinery for
Theorem 1.6 of Qing Xia, *Curvature-Distortion
Numbers of Graphs: Nonnegative Lin--Lu--Yau Curvature* (`arXiv:2609.12125`, Section 5.2), in the
double-ray and attached-ray regimes, under standard Lean axioms:

* Isomorphism transport of `weightSupNorm`, `IsNormalizedWeight`, `compLoad`, `distortionMap`,
  `IsDistortionFixedPoint`, and `IsBoundedNormFixedPoint`.
* Uniqueness of the bounded normalized fixed point on double rays (`hasse ℤ` and any
  `IsDoubleRay T`, where `w_T^\star ≡ 1`).
* Pendant-edge reachability and uniqueness of the bounded normalized fixed point on every
  locally finite tree obtained from a finite tree by attaching a degree-two ray
  (`IsTreeWithAttachedRay T`).
* Uniqueness of the normalized optimal weight (and characterization of all optimal weights up to
  positive scalar multiplication) in both regimes.
* Full-sequence pointwise convergence of the canonical weights `w_{T_n}^\star` along any
  finite-subtree exhaustion `T_n` whenever the bounded normalized fixed point is unique.

## Source correspondence

Corresponds to Section 1 (Theorem 1.6) and Section 5.2 (proof of Theorem 1.6) of the staged
source paper (`arXiv:2609.12125`):

* `\label{thm:infinite-fixed-exhaustion-intro}` (uniqueness of `w_T^\star` in both regimes):
  `boundedNormFixedPoint_hasse_int_eq_one`, `existsUnique_boundedNormFixedPoint_of_isDoubleRay`,
  `existsUnique_boundedNormFixedPoint_of_isTreeWithAttachedRay`,
  `existsUnique_boundedNormFixedPoint_of_class`.
* `\label{eq:infinite-fixed-formula-intro}` (supremum formula and uniqueness of optimal weights):
  `llyDistortion_eq_weightSupNorm_of_existsUnique`,
  `eq_of_isNormalizedWeight_isOptimalWeight_of_class`,
  `isOptimalWeight_iff_exists_pos_smul_of_class`.
* `\label{eq:exhaustion-intro}` (full-sequence exhaustion convergence):
  `tendsto_canonicalTreeWeight_exhaustion_of_existsUnique`,
  `tendsto_canonicalTreeWeight_exhaustion_of_class`.

## Formalization Notes

None.
-/

public section

open Filter SimpleGraph Topology
open scoped BigOperators

namespace Papers.arxiv_2609_12125

/-! ### 1. Exhaustion Accessors and Isomorphism Transport -/

section ExhaustionAccessorsAndIso

variable {V W : Type*}

lemma IsTreeExhaustion.finite {T : SimpleGraph V} {U : ℕ → Set V}
    (hU : IsTreeExhaustion T U) (n : ℕ) : (U n).Finite :=
  ((isTreeExhaustion_iff T U).1 hU).1 n

lemma IsTreeExhaustion.isTree {T : SimpleGraph V} {U : ℕ → Set V}
    (hU : IsTreeExhaustion T U) (n : ℕ) : (T.induce (U n)).IsTree :=
  ((isTreeExhaustion_iff T U).1 hU).2.1 n

lemma IsTreeExhaustion.monotone {T : SimpleGraph V} {U : ℕ → Set V}
    (hU : IsTreeExhaustion T U) : Monotone U :=
  ((isTreeExhaustion_iff T U).1 hU).2.2.1

lemma IsTreeExhaustion.iUnion_eq_univ {T : SimpleGraph V} {U : ℕ → Set V}
    (hU : IsTreeExhaustion T U) : ⋃ n, U n = Set.univ :=
  ((isTreeExhaustion_iff T U).1 hU).2.2.2

private lemma range_comp_mapEdgeSet {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (w : H.edgeSet → ℝ) :
    Set.range (w ∘ φ.mapEdgeSet) = Set.range w := by
  ext r
  simp only [Set.mem_range, Function.comp_apply]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨φ.mapEdgeSet e, he⟩, fun ⟨e, he⟩ ↦ ⟨φ.mapEdgeSet.symm e, ?_⟩⟩
  simpa only [Equiv.apply_symm_apply] using he

/-- Supremum norm is invariant under graph isomorphisms. -/
theorem weightSupNorm_comp_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (w : H.edgeSet → ℝ) :
    weightSupNorm G (w ∘ φ.mapEdgeSet) = weightSupNorm H w := by
  rw [weightSupNorm_def, weightSupNorm_def, range_comp_mapEdgeSet φ w]

/-- Normalization of edge weights is invariant under graph isomorphisms. -/
theorem isNormalizedWeight_comp_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (w : H.edgeSet → ℝ) :
    IsNormalizedWeight G (w ∘ φ.mapEdgeSet) ↔ IsNormalizedWeight H w := by
  rw [isNormalizedWeight_iff, isNormalizedWeight_iff, φ.isPosEdgeSetWeight_iff,
    range_comp_mapEdgeSet φ w]
  refine and_congr_right fun _ ↦
    ⟨fun h ⟨e⟩ ↦ h ⟨φ.mapEdgeSet.symm e⟩, fun h ⟨e⟩ ↦ h ⟨φ.mapEdgeSet e⟩⟩

private lemma edgeWeightFun_comp_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (w : H.edgeSet → ℝ) (u v : V) :
    G.edgeWeightFun (w ∘ φ.mapEdgeSet) u v = H.edgeWeightFun w (φ u) (φ v) := by
  by_cases huv : G.Adj u v
  · have hφuv : H.Adj (φ u) (φ v) := φ.map_adj_iff.2 huv
    rw [G.edgeWeightFun_of_adj _ huv, H.edgeWeightFun_of_adj _ hφuv, Function.comp_apply]
    rfl
  · have hφuv : ¬ H.Adj (φ u) (φ v) := fun h ↦ huv (φ.map_adj_iff.1 h)
    rw [G.edgeWeightFun_of_not_adj _ huv, H.edgeWeightFun_of_not_adj _ hφuv]

private lemma edgeWeightedDegree_comp_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (φ : G ≃g H) (w : H.edgeSet → ℝ) (u : V) :
    G.edgeWeightedDegree (w ∘ φ.mapEdgeSet) u = H.edgeWeightedDegree w (φ u) := by
  classical
  rw [edgeWeightedDegree_def, edgeWeightedDegree_def]
  have hmap : (G.neighborFinset u).map φ.toEquiv.toEmbedding = H.neighborFinset (φ u) := by
    ext y
    simp only [Finset.mem_map, mem_neighborFinset, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hux, rfl⟩
      exact φ.map_adj_iff.2 hux
    · intro huy
      refine ⟨φ.symm y, ?_, by simp⟩
      have h1 : H.Adj (φ u) (φ (φ.symm y)) := by simpa using huy
      exact φ.map_adj_iff.1 h1
  rw [← hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact edgeWeightFun_comp_iso φ w u x

/-- Complementary loads commute with graph isomorphisms. -/
theorem compLoad_comp_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (φ : G ≃g H) (w : H.edgeSet → ℝ) (u v : V) :
    compLoad G (w ∘ φ.mapEdgeSet) u v = compLoad H w (φ u) (φ v) := by
  rw [compLoad_def, compLoad_def, edgeWeightedDegree_comp_iso, edgeWeightFun_comp_iso]

/-- The distortion map `F_G` commutes with graph isomorphisms. -/
theorem distortionMap_comp_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (φ : G ≃g H) (w : H.edgeSet → ℝ) (e : G.edgeSet) :
    distortionMap G (w ∘ φ.mapEdgeSet) e = distortionMap H w (φ.mapEdgeSet e) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := hs
    have hφuv : H.Adj (φ u) (φ v) := φ.map_adj_iff.2 huv
    have hmap : φ.mapEdgeSet ⟨s(u, v), huv⟩ = ⟨s(φ u, φ v), hφuv⟩ :=
      Subtype.ext (Sym2.map_mk _ _ _)
    rw [hmap, distortionMap_mk G _ huv, distortionMap_mk H _ hφuv,
      compLoad_comp_iso φ w u v, compLoad_comp_iso φ w v u]

/-- Fixed points of the distortion map transport across graph isomorphisms. -/
theorem isDistortionFixedPoint_comp_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (φ : G ≃g H) (w : H.edgeSet → ℝ) :
    IsDistortionFixedPoint G (w ∘ φ.mapEdgeSet) ↔ IsDistortionFixedPoint H w := by
  rw [isDistortionFixedPoint_iff, isDistortionFixedPoint_iff]
  constructor
  · rintro ⟨h1, hfp⟩
    refine ⟨fun e ↦ ?_, funext fun e ↦ ?_⟩
    · have h := h1 (φ.mapEdgeSet.symm e)
      rwa [Function.comp_apply, Equiv.apply_symm_apply] at h
    · have h := congrFun hfp (φ.mapEdgeSet.symm e)
      rw [distortionMap_comp_iso, Function.comp_apply, Equiv.apply_symm_apply] at h
      exact h
  · rintro ⟨h1, hfp⟩
    refine ⟨fun e ↦ h1 (φ.mapEdgeSet e), funext fun e ↦ ?_⟩
    rw [distortionMap_comp_iso, Function.comp_apply]
    exact congrFun hfp (φ.mapEdgeSet e)

/-- Bounded normalized fixed points transport across graph isomorphisms. -/
theorem isBoundedNormFixedPoint_comp_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (φ : G ≃g H) (w : H.edgeSet → ℝ) :
    IsBoundedNormFixedPoint G (w ∘ φ.mapEdgeSet) ↔ IsBoundedNormFixedPoint H w := by
  rw [isBoundedNormFixedPoint_iff, isBoundedNormFixedPoint_iff,
    isDistortionFixedPoint_comp_iso_iff φ w, range_comp_mapEdgeSet φ w,
    isNormalizedWeight_comp_iso_iff φ w]

end ExhaustionAccessorsAndIso

/-! ### 2. Double-Ray Fixed-Point Uniqueness -/

section DoubleRayUniqueness

variable {V : Type*}

private lemma degree_hasse_int_eq_two (a : ℤ) : (hasse ℤ).degree a = 2 := by
  classical
  have hmem : ∀ b : ℤ,
      b ∈ (hasse ℤ).neighborFinset a ↔ b ∈ ({a + 1, a - 1} : Finset ℤ) := by
    intro b
    simp only [mem_neighborFinset, adj_hasse_int_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← card_neighborFinset_eq_degree, Finset.ext hmem, Finset.card_pair (by omega)]

/-- The constant-`1` edge weight is a bounded normalized fixed point on the double ray
`hasse ℤ`. -/
theorem isBoundedNormFixedPoint_hasse_int_const_one :
    IsBoundedNormFixedPoint (hasse ℤ) (fun _ ↦ 1) := by
  have : Nonempty (hasse ℤ).edgeSet := ⟨⟨s(0, 1), adj_hasse_int_iff.2 (Or.inl rfl)⟩⟩
  rw [isBoundedNormFixedPoint_iff]
  refine ⟨(isDistortionFixedPoint_iff _ _).2 ⟨fun _ ↦ le_rfl, funext fun e ↦ ?_⟩, ?_, ?_⟩
  · rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ x y =>
      have hxy : (hasse ℤ).Adj x y := hs
      rw [distortionMap_mk (hasse ℤ) (fun _ ↦ 1) hxy, compLoad_def, compLoad_def,
        (hasse ℤ).edgeWeightedDegree_const_one, (hasse ℤ).edgeWeightedDegree_const_one,
        (hasse ℤ).edgeWeightFun_const_one hxy, (hasse ℤ).edgeWeightFun_const_one hxy.symm,
        degree_hasse_int_eq_two x, degree_hasse_int_eq_two y]
      norm_num
  · rw [Set.range_const]
    exact bddAbove_singleton
  · rw [isNormalizedWeight_iff]
    refine ⟨(hasse ℤ).isPosEdgeSetWeight_const zero_lt_one, fun _ ↦ ?_⟩
    rw [Set.range_const, csInf_singleton]

/-- Every bounded normalized fixed point on the double ray `hasse ℤ` is identically `1`. -/
theorem boundedNormFixedPoint_hasse_int_eq_one {x : (hasse ℤ).edgeSet → ℝ}
    (hx : IsBoundedNormFixedPoint (hasse ℤ) x) :
    x = fun _ ↦ 1 := by
  have h01 : (hasse ℤ).Adj (0 : ℤ) 1 := adj_hasse_int_iff.2 (Or.inl rfl)
  have hne : Nonempty (hasse ℤ).edgeSet := ⟨⟨s(0, 1), h01⟩⟩
  have hprop := hx.fixedPoint.admissible_and_zero_on_nonPendant isTree_hasse_int.isAcyclic
  have hpos : (hasse ℤ).IsPosEdgeSetWeight x := hprop.1.pos
  have hinf : 0 < sInf (Set.range x) := by
    rw [hx.normalized.sInf_eq_one hne]
    exact zero_lt_one
  have hsup : BddAbove (Set.range x) := hx.bddAbove
  have hzero : ∀ e : (hasse ℤ).edgeSet,
      IsNonPendantEdge (hasse ℤ) e → (hasse ℤ).edgeWeightedLinLuYau x e = 0 := hprop.2.2
  let rPos : ℕ → ℤ := fun n ↦ (n : ℤ)
  have hrPos : (hasse ℤ).IsRay rPos :=
    ⟨fun _ _ h ↦ Nat.cast_injective h,
      fun n ↦ adj_hasse_int_iff.2 (Or.inl (by dsimp only [rPos]; push_cast; omega))⟩
  let rNeg : ℕ → ℤ := fun n ↦ 1 - (n : ℤ)
  have hrNeg : (hasse ℤ).IsRay rNeg :=
    ⟨fun m n h ↦ by dsimp only [rNeg] at h; omega,
      fun n ↦ adj_hasse_int_iff.2 (Or.inr (by dsimp only [rNeg]; push_cast; omega))⟩
  have hconst_pos := edgeWeightFun_const_of_degreeTwoRay_zero_curv isTree_hasse_int hpos hinf hsup
    hzero hrPos (fun j _ ↦ degree_hasse_int_eq_two _)
  have hconst_neg := edgeWeightFun_const_of_degreeTwoRay_zero_curv isTree_hasse_int hpos hinf hsup
    hzero hrNeg (fun j _ ↦ degree_hasse_int_eq_two _)
  set c : ℝ := x ⟨s(0, 1), h01⟩
  have hconst : ∀ e : (hasse ℤ).edgeSet, x e = c := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      have hab : (hasse ℤ).Adj a b := hs
      have hstep : ∀ k : ℤ, (hk : (hasse ℤ).Adj k (k + 1)) → x ⟨s(k, k + 1), hk⟩ = c := by
        intro k hk
        by_cases hk0 : 0 ≤ k
        · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
          have h := hconst_pos j
          rw [(hasse ℤ).edgeWeightFun_of_adj x (hrPos.2 j),
            (hasse ℤ).edgeWeightFun_of_adj x (hrPos.2 0)] at h
          have heq1 : (⟨s(rPos j, rPos (j + 1)), hrPos.2 j⟩ : (hasse ℤ).edgeSet) =
              ⟨s((j : ℤ), (j : ℤ) + 1), hk⟩ := Subtype.ext (by simp [rPos])
          have heq0 : (⟨s(rPos 0, rPos 1), hrPos.2 0⟩ : (hasse ℤ).edgeSet) =
              ⟨s(0, 1), h01⟩ := Subtype.ext (by simp [rPos])
          rwa [heq1, heq0] at h
        · push Not at hk0
          obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
          have hj1 : 1 ≤ j := by omega
          have hk_eq : k = -(j : ℤ) := by omega
          have h := hconst_neg j
          rw [(hasse ℤ).edgeWeightFun_of_adj x (hrNeg.2 j),
            (hasse ℤ).edgeWeightFun_of_adj x (hrNeg.2 0)] at h
          have heq1 : (⟨s(rNeg j, rNeg (j + 1)), hrNeg.2 j⟩ : (hasse ℤ).edgeSet) =
              ⟨s(k, k + 1), hk⟩ := by
            apply Subtype.ext
            have h1 : rNeg j = k + 1 := by dsimp only [rNeg]; omega
            have h2 : rNeg (j + 1) = k := by dsimp only [rNeg]; push_cast; omega
            dsimp only
            rw [h1, h2, Sym2.eq_swap]
          have heq0 : (⟨s(rNeg 0, rNeg 1), hrNeg.2 0⟩ : (hasse ℤ).edgeSet) =
              ⟨s(0, 1), h01⟩ := by
            apply Subtype.ext
            simp [rNeg, Sym2.eq_swap]
          rwa [heq1, heq0] at h
      rcases adj_hasse_int_iff.1 hab with h1 | h2
      · subst h1
        exact hstep a hab
      · have hba : (hasse ℤ).Adj b (b + 1) := by simpa [h2] using hab.symm
        have heq : (⟨s(a, b), hab⟩ : (hasse ℤ).edgeSet) = ⟨s(b, b + 1), hba⟩ := by
          apply Subtype.ext
          dsimp only
          rw [h2, Sym2.eq_swap]
        rw [heq]
        exact hstep b hba
  have hc_eq : c = 1 := by
    have hrange : Set.range x = {c} := by
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨e, he⟩ ↦ he ▸ hconst e, fun hy ↦ ⟨⟨s(0, 1), h01⟩, hy.symm⟩⟩
    have hinf1 := hx.normalized.sInf_eq_one hne
    rwa [hrange, csInf_singleton] at hinf1
  funext e
  rw [hconst e, hc_eq]

/-- On any double ray `T`, the constant-`1` edge weight is a bounded normalized fixed point. -/
theorem isBoundedNormFixedPoint_const_one_of_isDoubleRay {T : SimpleGraph V} [T.LocallyFinite]
    (h : IsDoubleRay T) :
    IsBoundedNormFixedPoint T (fun _ ↦ 1) := by
  obtain ⟨φ⟩ := (isDoubleRay_iff T).1 h
  exact (isBoundedNormFixedPoint_comp_iso_iff φ (fun _ ↦ 1)).2
    isBoundedNormFixedPoint_hasse_int_const_one

/-- Every double ray `T` has a unique bounded normalized fixed point, namely the constant-`1`
weight. -/
theorem existsUnique_boundedNormFixedPoint_of_isDoubleRay {T : SimpleGraph V} [T.LocallyFinite]
    (h : IsDoubleRay T) :
    ∃! wStar : T.edgeSet → ℝ, IsBoundedNormFixedPoint T wStar := by
  obtain ⟨φ⟩ := (isDoubleRay_iff T).1 h
  refine ⟨fun _ ↦ 1, isBoundedNormFixedPoint_const_one_of_isDoubleRay h, fun y hy ↦ ?_⟩
  have hyZ : IsBoundedNormFixedPoint (hasse ℤ) (y ∘ φ.symm.mapEdgeSet) :=
    (isBoundedNormFixedPoint_comp_iso_iff φ.symm y).2 hy
  have heqZ := boundedNormFixedPoint_hasse_int_eq_one hyZ
  funext e
  have h1 := congrFun heqZ (φ.mapEdgeSet e)
  have he_eq : φ.symm.mapEdgeSet (φ.mapEdgeSet e) = e := by
    apply Subtype.ext
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v => simp
  rwa [Function.comp_apply, he_eq] at h1

end DoubleRayUniqueness

/-! ### 3. Attached-Ray Pendant Reachability and Fixed-Point Uniqueness -/

section AttachedRayUniqueness

variable {V : Type*}

private lemma neighborFinset_ray_succ_eq {T : SimpleGraph V} [T.LocallyFinite] [DecidableEq V]
    {r : ℕ → V} (hr : T.IsRay r) (n : ℕ) (hdeg : T.degree (r (n + 1)) = 2) :
    T.neighborFinset (r (n + 1)) = {r n, r (n + 2)} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (T.mem_neighborFinset _ _).2 (hr.2 n).symm
    · exact (T.mem_neighborFinset _ _).2 (hr.2 (n + 1))
  · have hne : r n ≠ r (n + 2) := hr.1.ne (by omega)
    rw [Finset.card_pair hne, T.card_neighborFinset_eq_degree, hdeg]

private def rayPathWalk {T : SimpleGraph V} {r : ℕ → V} (hr : T.IsRay r) :
    ∀ k : ℕ, T.Walk (r 0) (r k)
  | 0 => .nil
  | k + 1 => (rayPathWalk hr k).concat (hr.2 k)

private lemma rayPathWalk_length {T : SimpleGraph V} {r : ℕ → V} (hr : T.IsRay r) (k : ℕ) :
    (rayPathWalk hr k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rayPathWalk, ih]

private lemma rayPathWalk_support {T : SimpleGraph V} {r : ℕ → V} (hr : T.IsRay r) (k : ℕ) :
    (rayPathWalk hr k).support = (List.range (k + 1)).map r := by
  induction k with
  | zero => simp [rayPathWalk]
  | succ k ih => simp [rayPathWalk, ih, List.range_succ, List.append_assoc]

private lemma rayPathWalk_isPath {T : SimpleGraph V} {r : ℕ → V} (hr : T.IsRay r) (k : ℕ) :
    (rayPathWalk hr k).IsPath := by
  rw [Walk.isPath_def, rayPathWalk_support hr k]
  exact List.nodup_range.map hr.1

/-- In a locally finite tree `T` obtained from a finite tree by attaching a degree-two ray,
there exists a pendant edge `e_end`, and any edge property that propagates across adjacent
edges holds at `e_end` whenever it holds at a given edge `e`. -/
theorem exists_pendant_reachable_edge_of_isTreeWithAttachedRay {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hatt : IsTreeWithAttachedRay T) (e : T.edgeSet) :
    ∃ e_end : T.edgeSet, IsPendantEdge T e_end ∧
      ∀ P : T.edgeSet → Prop, P e →
        (∀ f g : T.edgeSet, ¬ Disjoint (f.1 : Set V) (g.1 : Set V) → P f → P g) →
        P e_end := by
  classical
  obtain ⟨K, r, hK_fin, hK_tree, hr_deg2, huniv, hinter⟩ := (isTreeWithAttachedRay_iff T).1 hatt
  have hr0_mem : r 0 ∈ K := by
    have h0 : r 0 ∈ K ∩ Set.range r := by rw [hinter]; rfl
    exact h0.1
  have hcard0 : (T.neighborFinset (r 0)).card = 2 := by
    rw [T.card_neighborFinset_eq_degree, hr_deg2.degree_eq_two 0]
  have hr1_mem : r 1 ∈ T.neighborFinset (r 0) :=
    (T.mem_neighborFinset _ _).2 (hr_deg2.isRay.2 0)
  have herase_pos : 0 < ((T.neighborFinset (r 0)).erase (r 1)).card := by
    rw [Finset.card_erase_of_mem hr1_mem, hcard0]
    decide
  obtain ⟨v, hv_mem⟩ := Finset.card_pos.1 herase_pos
  have hvr1 : v ≠ r 1 := (Finset.mem_erase.1 hv_mem).1
  have hvr0_adj : T.Adj (r 0) v := (T.mem_neighborFinset _ _).1 (Finset.mem_erase.1 hv_mem).2
  have hv_K : v ∈ K := by
    by_contra hv_not_K
    obtain ⟨k, rfl⟩ : v ∈ Set.range r := (huniv ▸ Set.mem_univ v).resolve_left hv_not_K
    have hk0 : k ≠ 0 := fun h ↦ hv_not_K (h ▸ hr0_mem)
    have hk1 : k ≠ 1 := fun h ↦ hvr1 (congrArg r h)
    have hdist1 : T.dist (r 0) (r k) = 1 := dist_eq_one_iff_adj.2 hvr0_adj
    have hdistk : T.dist (r 0) (r k) = k := by
      rw [hT.dist_eq_length_of_isPath (rayPathWalk_isPath hr_deg2.isRay k), rayPathWalk_length]
    omega
  have hK_bdry : ∀ x ∈ K, x ≠ r 0 → T.neighborSet x ⊆ K := by
    intro x hxK hxr0 y hxy
    by_contra hy_not_K
    obtain ⟨k, rfl⟩ : y ∈ Set.range r := (huniv ▸ Set.mem_univ y).resolve_left hy_not_K
    have hk0 : k ≠ 0 := fun h ↦ hy_not_K (h ▸ hr0_mem)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hnbr := neighborFinset_ray_succ_eq hr_deg2.isRay m (hr_deg2.degree_eq_two (m + 1))
    have hx_mem : x ∈ T.neighborFinset (r (m + 1)) := (T.mem_neighborFinset _ _).2 hxy.symm
    rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    have hx_range : x ∈ Set.range r := by
      rcases hx_mem with rfl | rfl
      · exact ⟨m, rfl⟩
      · exact ⟨m + 2, rfl⟩
    have hx_inter : x ∈ K ∩ Set.range r := ⟨hxK, hx_range⟩
    rw [hinter, Set.mem_singleton_iff] at hx_inter
    exact hxr0 hx_inter
  have : Finite K := hK_fin.to_subtype
  have : Fintype K := Fintype.ofFinite K
  let r0K : K := ⟨r 0, hr0_mem⟩
  let vK : K := ⟨v, hv_K⟩
  have : Nonempty K := ⟨r0K⟩
  obtain ⟨ℓ, _, hℓ_max⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := K)) ((T.induce K).vertexLength r0K)
  have hvK_ne : vK ≠ r0K := fun h ↦ hvr0_adj.ne (congrArg Subtype.val h).symm
  have hℓ_ne : ℓ ≠ r0K := fun h ↦ by
    have hv_le : (T.induce K).vertexLength r0K vK ≤ (T.induce K).vertexLength r0K ℓ :=
      hℓ_max ▸ Finset.le_sup' ((T.induce K).vertexLength r0K) (Finset.mem_univ vK)
    have hv_pos : 0 < (T.induce K).vertexLength r0K vK :=
      hK_tree.vertexLength_pos_of_ne hvK_ne
    rw [h, (T.induce K).vertexLength_self] at hv_le
    omega
  have hℓ_leaf_K : (T.induce K).IsLeaf ℓ :=
    isLeaf_iff.2 ⟨hK_tree.treeParent r0K ℓ, (hK_tree.adj_treeParent hℓ_ne).symm,
      fun z hz ↦ by
        rcases (hK_tree.adj_iff_isChild_or_isChild (o := r0K)).1 hz with hc | hc
        · have hlt : (T.induce K).vertexLength r0K ℓ < (T.induce K).vertexLength r0K z := by
            rw [hc.vertexLength_eq]; omega
          have hle : (T.induce K).vertexLength r0K z ≤ (T.induce K).vertexLength r0K ℓ :=
            hℓ_max ▸ Finset.le_sup' ((T.induce K).vertexLength r0K) (Finset.mem_univ z)
          omega
        · exact (hK_tree.isAncestor_treeParent_of_isChild hc).symm⟩
  obtain ⟨wK, hℓwK, hℓwK_uniq⟩ := isLeaf_iff.1 hℓ_leaf_K
  have hℓ_ne_r0 : ℓ.1 ≠ r 0 := fun h ↦ hℓ_ne (Subtype.ext h)
  have hℓ_leaf : T.IsLeaf ℓ.1 := by
    refine isLeaf_iff.2 ⟨wK.1, hℓwK, fun z hz ↦ ?_⟩
    have hzK : z ∈ K := hK_bdry ℓ.1 ℓ.2 hℓ_ne_r0 hz
    exact congrArg Subtype.val (hℓwK_uniq ⟨z, hzK⟩ hz)
  have hℓw : T.Adj ℓ.1 wK.1 := hℓwK
  let e_end : T.edgeSet := ⟨s(ℓ.1, wK.1), hℓw⟩
  have hp_end : IsPendantEdge T e_end := (isPendantEdge_mk_iff T hℓw).2 (Or.inl hℓ_leaf)
  refine ⟨e_end, hp_end, fun P hPe hprop ↦ ?_⟩
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u₀ v₀ =>
    have huv₀ : T.Adj u₀ v₀ := hs
    obtain ⟨p⟩ := hT.connected u₀ ℓ.1
    have hwalk : ∀ {a b : V} (q : T.Walk a b) (f₀ : T.edgeSet),
        a ∈ f₀.1 → P f₀ → ∀ f₁ : T.edgeSet, b ∈ f₁.1 → P f₁ := by
      intro a b q
      induction q with
      | @nil a =>
        intro f₀ ha hPf₀ f₁ hb
        exact hprop f₀ f₁ (Set.not_disjoint_iff.2 ⟨a, ha, hb⟩) hPf₀
      | @cons a m b ham q ih =>
        intro f₀ ha hPf₀ f₁ hb
        let e_am : T.edgeSet := ⟨s(a, m), ham⟩
        have hPam : P e_am := hprop f₀ e_am
          (Set.not_disjoint_iff.2 ⟨a, ha, Sym2.mem_mk_left a m⟩) hPf₀
        exact ih e_am (Sym2.mem_mk_right a m) hPam f₁ hb
    exact hwalk p ⟨s(u₀, v₀), huv₀⟩ (Sym2.mem_mk_left u₀ v₀) hPe e_end (Sym2.mem_mk_left ℓ.1 wK.1)

private lemma exists_finite_edges_const_outside_of_isTreeWithAttachedRay
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (hatt : IsTreeWithAttachedRay T) :
    ∃ (E₀ : Set T.edgeSet) (e_ray : T.edgeSet),
      E₀.Finite ∧
      ∀ x : T.edgeSet → ℝ, IsBoundedNormFixedPoint T x →
        ∀ e : T.edgeSet, e ∉ E₀ → x e = x e_ray := by
  classical
  obtain ⟨K, r, hK_fin, _, hr_deg2, huniv, hinter⟩ := (isTreeWithAttachedRay_iff T).1 hatt
  have hr0_mem : r 0 ∈ K := by
    have h0 : r 0 ∈ K ∩ Set.range r := by rw [hinter]; rfl
    exact h0.1
  let E₀ : Set T.edgeSet := {e : T.edgeSet | ∀ z ∈ e.1, z ∈ K}
  have hE₀_fin : E₀.Finite := by
    have : Finite K := hK_fin.to_subtype
    let f : K × K → Sym2 V := fun p ↦ s(p.1.1, p.2.1)
    have hsub : Subtype.val '' E₀ ⊆ Set.range f := by
      rintro _ ⟨⟨s, hs⟩, hsK, rfl⟩
      induction s using Sym2.ind with
      | _ a b => exact ⟨(⟨a, hsK a (Sym2.mem_mk_left a b)⟩,
          ⟨b, hsK b (Sym2.mem_mk_right a b)⟩), rfl⟩
    exact ((Set.finite_range f).subset hsub).of_finite_image Subtype.val_injective.injOn
  let e_ray : T.edgeSet := ⟨s(r 0, r 1), hr_deg2.isRay.2 0⟩
  refine ⟨E₀, e_ray, hE₀_fin, fun x hx e he ↦ ?_⟩
  have hne : Nonempty T.edgeSet := ⟨e_ray⟩
  have hprop := hx.fixedPoint.admissible_and_zero_on_nonPendant hT.isAcyclic
  have hinf : 0 < sInf (Set.range x) := by
    rw [hx.normalized.sInf_eq_one hne]
    exact zero_lt_one
  have hconst := edgeWeightFun_const_of_degreeTwoRay_zero_curv hT hprop.1.pos hinf hx.bddAbove
    hprop.2.2 hr_deg2.isRay (fun j _ ↦ hr_deg2.degree_eq_two j)
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    have hab : T.Adj a b := hs
    have hnot_both : ¬ (a ∈ K ∧ b ∈ K) := fun ⟨haK, hbK⟩ ↦ he fun z hz ↦ by
      simp only [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    have h_on_ray : ∀ u v : V, T.Adj u v → u ∉ K →
        ∃ k : ℕ, s(u, v) = s(r k, r (k + 1)) := by
      intro u v huv huK
      obtain ⟨k, rfl⟩ : u ∈ Set.range r := (huniv ▸ Set.mem_univ u).resolve_left huK
      have hk0 : k ≠ 0 := fun h ↦ huK (h ▸ hr0_mem)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hnbr := neighborFinset_ray_succ_eq hr_deg2.isRay m (hr_deg2.degree_eq_two (m + 1))
      have hv_mem : v ∈ T.neighborFinset (r (m + 1)) := (T.mem_neighborFinset _ _).2 huv
      rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hv_mem
      rcases hv_mem with rfl | rfl
      · exact ⟨m, Sym2.eq_swap⟩
      · exact ⟨m + 1, rfl⟩
    have hex : ∃ k : ℕ, s(a, b) = s(r k, r (k + 1)) := by
      by_cases haK : a ∈ K
      · have hbK : b ∉ K := fun hb ↦ hnot_both ⟨haK, hb⟩
        obtain ⟨k, hk⟩ := h_on_ray b a hab.symm hbK
        exact ⟨k, Sym2.eq_swap.trans hk⟩
      · exact h_on_ray a b hab haK
    obtain ⟨k, hsk⟩ := hex
    have heq : (⟨s(a, b), hab⟩ : T.edgeSet) = ⟨s(r k, r (k + 1)), hr_deg2.isRay.2 k⟩ :=
      Subtype.ext hsk
    rw [heq]
    have hck := hconst k
    rwa [T.edgeWeightFun_of_adj x (hr_deg2.isRay.2 k),
      T.edgeWeightFun_of_adj x (hr_deg2.isRay.2 0)] at hck

private lemma exists_max_of_const_outside_finite {α : Type*} {E₀ : Set α} {a₀ : α}
    (hE₀ : E₀.Finite) {f : α → ℝ} (hf : ∀ a, a ∉ E₀ → f a = f a₀) :
    ∃ e₀ : α, ∀ a : α, f a ≤ f e₀ := by
  classical
  have hfin : (Set.range f).Finite := by
    refine ((hE₀.image f).insert (f a₀)).subset ?_
    rintro _ ⟨a, rfl⟩
    by_cases ha : a ∈ E₀
    · exact Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩
    · exact Set.mem_insert_iff.2 (Or.inl (hf a ha))
  let s : Finset ℝ := hfin.toFinset
  have hs_ne : s.Nonempty := ⟨f a₀, hfin.mem_toFinset.2 ⟨a₀, rfl⟩⟩
  obtain ⟨m, hm_mem, hm_ge⟩ := Finset.exists_max_image s id hs_ne
  obtain ⟨e₀, rfl⟩ := hfin.mem_toFinset.1 hm_mem
  exact ⟨e₀, fun a ↦ hm_ge (f a) (hfin.mem_toFinset.2 ⟨a, rfl⟩)⟩

/-- Every locally finite tree `T` obtained from a finite tree by attaching a degree-two ray
admits a unique bounded normalized fixed point of `distortionMap T`. -/
theorem existsUnique_boundedNormFixedPoint_of_isTreeWithAttachedRay {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hatt : IsTreeWithAttachedRay T) :
    ∃! wStar : T.edgeSet → ℝ, IsBoundedNormFixedPoint T wStar := by
  classical
  have hfin : llyDistortion T < ⊤ := llyDistortion_lt_top_of_isTreeWithAttachedRay hT hatt
  obtain ⟨wStar, hwStar⟩ := (llyDistortion_lt_top_iff_nonempty_boundedNormFixedPoint hT).1 hfin
  obtain ⟨E₀, e_ray, hE₀_fin, hconst_out⟩ :=
    exists_finite_edges_const_outside_of_isTreeWithAttachedRay hT hatt
  refine ⟨wStar, hwStar, fun x hx ↦ ?_⟩
  suffices hle : ∀ a b : T.edgeSet → ℝ,
      IsBoundedNormFixedPoint T a → IsBoundedNormFixedPoint T b → ∀ e, a e ≤ b e by
    ext e
    exact le_antisymm (hle x wStar hx hwStar e) (hle wStar x hwStar hx e)
  intro a b ha hb
  have ha_prop := ha.fixedPoint.admissible_and_zero_on_nonPendant hT.isAcyclic
  have hb_prop := hb.fixedPoint.admissible_and_zero_on_nonPendant hT.isAcyclic
  let ratio : T.edgeSet → ℝ := fun e ↦ a e / b e
  obtain ⟨e₀, he₀_max⟩ := exists_max_of_const_outside_finite hE₀_fin (a₀ := e_ray) (f := ratio)
    fun e he ↦ by simp only [ratio, hconst_out a ha e he, hconst_out b hb e he]
  set Rat : ℝ := ratio e₀
  have ha_le_Rat : ∀ f : T.edgeSet, a f ≤ Rat * b f := fun f ↦ by
    have hb_pos : 0 < b f := lt_of_lt_of_le zero_lt_one (hb.fixedPoint.one_le f)
    exact (div_le_iff₀ hb_pos).1 (he₀_max f)
  have hRat_le_one : Rat ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨e_end, hp_end, hwalk_prop⟩ :=
      exists_pendant_reachable_edge_of_isTreeWithAttachedRay hT hatt e₀
    have hprop_step : ∀ f g : T.edgeSet,
        ¬ Disjoint (f.1 : Set V) (g.1 : Set V) → ratio f = Rat → ratio g = Rat := by
      intro f g hnd hf_eq
      by_cases hfg : f = g
      · rwa [← hfg]
      · have hf_np : IsNonPendantEdge T f := by
          rw [isNonPendantEdge_iff]
          intro hp
          have h1 : ratio f = 1 := by simp [ratio, ha_prop.2.1 f hp, hb_prop.2.1 f hp]
          linarith
        obtain ⟨u, huf, hug⟩ := Set.not_disjoint_iff.1 hnd
        rcases f with ⟨sf, hsf⟩
        obtain ⟨v, hsf_eq⟩ := Sym2.mem_iff_exists.1 huf
        subst hsf_eq
        have huv : T.Adj u v := hsf
        rcases g with ⟨sg, hsg⟩
        obtain ⟨z, hsg_eq⟩ := Sym2.mem_iff_exists.1 hug
        subst hsg_eq
        have huz : T.Adj u z := hsg
        have hzv : z ≠ v := fun h ↦ hfg (by subst h; rfl)
        have hnp_uv : IsNonPendantEdge T ⟨s(u, v), huv⟩ := hf_np
        obtain ⟨hnu, hnv⟩ := (isNonPendantEdge_mk_iff T huv).1 hnp_uv
        have ha_eq : a ⟨s(u, v), huv⟩ = Real.sqrt (compLoad T a u v * compLoad T a v u) := by
          rw [← congrFun ha.fixedPoint.map_eq ⟨s(u, v), huv⟩,
            distortionMap_of_isNonPendantEdge ha.fixedPoint.one_le huv hnp_uv]
        have hb_eq : b ⟨s(u, v), huv⟩ = Real.sqrt (compLoad T b u v * compLoad T b v u) := by
          rw [← congrFun hb.fixedPoint.map_eq ⟨s(u, v), huv⟩,
            distortionMap_of_isNonPendantEdge hb.fixedPoint.one_le huv hnp_uv]
        have hb_pos : 0 < b ⟨s(u, v), huv⟩ :=
          lt_of_lt_of_le zero_lt_one (hb.fixedPoint.one_le _)
        have ha_val : a ⟨s(u, v), huv⟩ = Rat * b ⟨s(u, v), huv⟩ :=
          (div_eq_iff hb_pos.ne').1 hf_eq
        have hbu_pos : 0 < compLoad T b u v :=
          compLoad_pos_of_not_isLeaf hb_prop.1.pos huv hnu
        have hbv_pos : 0 < compLoad T b v u :=
          compLoad_pos_of_not_isLeaf hb_prop.1.pos huv.symm hnv
        have hau_nonneg : 0 ≤ compLoad T a u v := compLoad_nonneg ha_prop.1.pos huv
        have hav_nonneg : 0 ≤ compLoad T a v u := compLoad_nonneg ha_prop.1.pos huv.symm
        have hsq_eq : compLoad T a u v * compLoad T a v u =
            (Rat * compLoad T b u v) * (Rat * compLoad T b v u) := by
          have h1 : (a ⟨s(u, v), huv⟩) ^ 2 = (Rat * b ⟨s(u, v), huv⟩) ^ 2 :=
            congrArg (· ^ 2) ha_val
          rw [ha_eq, hb_eq, mul_pow, Real.sq_sqrt (mul_nonneg hau_nonneg hav_nonneg),
            Real.sq_sqrt (mul_nonneg hbu_pos.le hbv_pos.le)] at h1
          linarith
        have hload_le (x y : V) (hxy : T.Adj x y) :
            compLoad T a x y ≤ Rat * compLoad T b x y := by
          rw [compLoad_eq_sum_erase T a hxy, compLoad_eq_sum_erase T b hxy, Finset.mul_sum]
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hxw := (T.mem_neighborFinset x w).1 (Finset.mem_of_mem_erase hw)
          rw [T.edgeWeightFun_of_adj a hxw, T.edgeWeightFun_of_adj b hxw]
          exact ha_le_Rat ⟨s(x, w), hxw⟩
        have hlu := hload_le u v huv
        have hlv := hload_le v u huv.symm
        have hRat_pos : 0 < Rat := lt_trans zero_lt_one hgt
        have heq_u : compLoad T a u v = Rat * compLoad T b u v := by
          by_contra hne_u
          have hlt_u : compLoad T a u v < Rat * compLoad T b u v := lt_of_le_of_ne hlu hne_u
          have hstrict : compLoad T a u v * compLoad T a v u <
              (Rat * compLoad T b u v) * (Rat * compLoad T b v u) := by
            nlinarith [mul_pos hRat_pos hbu_pos, mul_pos hRat_pos hbv_pos]
          linarith
        rw [compLoad_eq_sum_erase T a huv, compLoad_eq_sum_erase T b huv, Finset.mul_sum] at heq_u
        have hz_mem : z ∈ (T.neighborFinset u).erase v :=
          Finset.mem_erase.2 ⟨hzv, (T.mem_neighborFinset u z).2 huz⟩
        have hterm_eq := (Finset.sum_eq_sum_iff_of_le fun w hw ↦ by
          have hxw := (T.mem_neighborFinset u w).1 (Finset.mem_of_mem_erase hw)
          rw [T.edgeWeightFun_of_adj a hxw, T.edgeWeightFun_of_adj b hxw]
          exact ha_le_Rat ⟨s(u, w), hxw⟩).1 heq_u z hz_mem
        rw [T.edgeWeightFun_of_adj a huz, T.edgeWeightFun_of_adj b huz] at hterm_eq
        have hbz_pos : 0 < b ⟨s(u, z), huz⟩ :=
          lt_of_lt_of_le zero_lt_one (hb.fixedPoint.one_le _)
        exact (div_eq_iff hbz_pos.ne').2 hterm_eq
    have hend_eq : ratio e_end = Rat := hwalk_prop (fun f ↦ ratio f = Rat) rfl hprop_step
    have hend_one : ratio e_end = 1 := by
      simp [ratio, ha_prop.2.1 e_end hp_end, hb_prop.2.1 e_end hp_end]
    linarith
  intro e
  have hb_pos : 0 < b e := lt_of_lt_of_le zero_lt_one (hb.fixedPoint.one_le e)
  calc a e ≤ Rat * b e := ha_le_Rat e
    _ ≤ 1 * b e := mul_le_mul_of_nonneg_right hRat_le_one hb_pos.le
    _ = b e := one_mul _

/-- Every locally finite tree `T` that is either a double ray or a finite tree with an attached
degree-two ray admits a unique bounded normalized fixed point. -/
theorem existsUnique_boundedNormFixedPoint_of_class {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hclass : IsDoubleRay T ∨ IsTreeWithAttachedRay T) :
    ∃! wStar : T.edgeSet → ℝ, IsBoundedNormFixedPoint T wStar := by
  rcases hclass with hdr | hatt
  · exact existsUnique_boundedNormFixedPoint_of_isDoubleRay hdr
  · exact existsUnique_boundedNormFixedPoint_of_isTreeWithAttachedRay hT hatt

end AttachedRayUniqueness

/-! ### 4. Distortion Formula and Uniqueness of Normalized Optimal Weights -/

section OptimalWeightUniqueness

variable {V : Type*}

private lemma nonempty_edgeSet_of_class {T : SimpleGraph V} [T.LocallyFinite]
    (hclass : IsDoubleRay T ∨ IsTreeWithAttachedRay T) : Nonempty T.edgeSet := by
  rcases hclass with hdr | hatt
  · obtain ⟨φ⟩ := (isDoubleRay_iff T).1 hdr
    exact ⟨φ.mapEdgeSet.symm ⟨s(0, 1), adj_hasse_int_iff.2 (Or.inl rfl)⟩⟩
  · obtain ⟨_, r, _, _, hr_deg2, _, _⟩ := (isTreeWithAttachedRay_iff T).1 hatt
    exact ⟨⟨s(r 0, r 1), hr_deg2.isRay.2 0⟩⟩

/-- If `wStar` is the unique bounded normalized fixed point of a locally finite tree `T` with
at least one edge, then `DN_LLY(T) = ‖wStar‖_∞`. -/
theorem llyDistortion_eq_weightSupNorm_of_existsUnique {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) [Nonempty T.edgeSet] {wStar : T.edgeSet → ℝ}
    (hwStar : IsBoundedNormFixedPoint T wStar)
    (huniq : ∀ y : T.edgeSet → ℝ, IsBoundedNormFixedPoint T y → y = wStar) :
    llyDistortion T = ((weightSupNorm T wStar : ℝ) : EReal) := by
  have hfin : llyDistortion T < ⊤ :=
    (llyDistortion_lt_top_iff_nonempty_boundedNormFixedPoint hT).2 ⟨wStar, hwStar⟩
  rw [llyDistortion_eq_sInf_boundedNormFixedPoint hT hfin]
  have hset : {r : ℝ | ∃ x : T.edgeSet → ℝ,
      IsBoundedNormFixedPoint T x ∧ weightSupNorm T x = r} = {weightSupNorm T wStar} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [huniq x hx]
    · rintro rfl
      exact ⟨wStar, hwStar, rfl⟩
  rw [hset, csInf_singleton]

/-- If `wStar` is the unique bounded normalized fixed point of a locally finite tree `T` with
at least one edge, then `wStar` is an optimal weight on `T`. -/
theorem isOptimalWeight_of_isBoundedNormFixedPoint_unique {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) [Nonempty T.edgeSet] {wStar : T.edgeSet → ℝ}
    (hwStar : IsBoundedNormFixedPoint T wStar)
    (huniq : ∀ y : T.edgeSet → ℝ, IsBoundedNormFixedPoint T y → y = wStar) :
    IsOptimalWeight T wStar := by
  rw [isOptimalWeight_iff]
  refine ⟨hwStar.admissible hT.isAcyclic, ?_⟩
  rw [weightDistortion_eq_weightSupNorm hwStar.normalized hwStar.bddAbove,
    llyDistortion_eq_weightSupNorm_of_existsUnique hT hwStar huniq]

/-- In the double-ray and attached-ray regimes, the unique bounded normalized fixed point `wStar`
is the unique normalized optimal weight on `T`. -/
theorem eq_of_isNormalizedWeight_isOptimalWeight_of_class {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hclass : IsDoubleRay T ∨ IsTreeWithAttachedRay T)
    {wStar z : T.edgeSet → ℝ} (hwStar : IsBoundedNormFixedPoint T wStar)
    (hzn : IsNormalizedWeight T z) (hzo : IsOptimalWeight T z) :
    z = wStar := by
  classical
  have : Nonempty T.edgeSet := nonempty_edgeSet_of_class hclass
  obtain ⟨w₀, _, hw₀_uniq⟩ := existsUnique_boundedNormFixedPoint_of_class hT hclass
  have huniq : ∀ y : T.edgeSet → ℝ, IsBoundedNormFixedPoint T y → y = wStar := fun y hy ↦
    (hw₀_uniq y hy).trans (hw₀_uniq wStar hwStar).symm
  set D : ℝ := weightSupNorm T wStar
  have hD_eq : llyDistortion T = (D : EReal) :=
    llyDistortion_eq_weightSupNorm_of_existsUnique hT hwStar huniq
  have hz_fin : weightDistortion T z < ⊤ := by
    rw [hzo.distortion_eq, hD_eq]
    exact EReal.coe_lt_top D
  have hz_bdd : BddAbove (Set.range z) := (weightDistortion_lt_top_iff.1 hz_fin).1
  have hz_sup : sSup (Set.range z) = D := by
    have h1 := hzo.distortion_eq
    rw [weightDistortion_eq_sSup_of_normalized hzn hz_bdd, hD_eq] at h1
    exact_mod_cast h1
  have hz_le_D : ∀ e, z e ≤ D := fun e ↦ hz_sup ▸ le_csSup hz_bdd ⟨e, rfl⟩
  have hz_feas : IsDistortionFeasible T z :=
    (isDistortionFeasible_iff_admissible hT.isAcyclic (fun e ↦ hzn.one_le e)).2 hzo.admissible
  obtain ⟨xStar, _, _, hxStar_fp, hxStar_bdd, hxStar_le, hxStar_norm_imp⟩ :=
    monotone_iteration_converges hz_feas hz_bdd
  have hxStar_bnfp : IsBoundedNormFixedPoint T xStar :=
    (isBoundedNormFixedPoint_iff T xStar).2 ⟨hxStar_fp, hxStar_bdd, hxStar_norm_imp hzn⟩
  have hxStar_eq : xStar = wStar := huniq xStar hxStar_bnfp
  have hge : ∀ e, wStar e ≤ z e := fun e ↦ hxStar_eq ▸ hxStar_le e
  by_cases hD1 : D ≤ 1
  · ext e
    exact le_antisymm ((hz_le_D e).trans (hD1.trans (hwStar.fixedPoint.one_le e))) (hge e)
  · push Not at hD1
    have hatt : IsTreeWithAttachedRay T := by
      rcases hclass with hdr | hatt
      · exfalso
        have hw1 : wStar = fun _ ↦ 1 :=
          (huniq (fun _ ↦ 1) (isBoundedNormFixedPoint_const_one_of_isDoubleRay hdr)).symm
        have hD_one : D = 1 := by
          dsimp only [D]
          rw [weightSupNorm_def, hw1, Set.range_const, csSup_singleton]
        linarith
      · exact hatt
    obtain ⟨E₀, e_ray, hE₀_fin, hconst_out⟩ :=
      exists_finite_edges_const_outside_of_isTreeWithAttachedRay hT hatt
    obtain ⟨e₀, he₀_max⟩ := exists_max_of_const_outside_finite hE₀_fin (a₀ := e_ray) (f := wStar)
      (hconst_out wStar hwStar)
    have hw_e₀ : wStar e₀ = D := by
      dsimp only [D]
      rw [weightSupNorm_def]
      exact (IsGreatest.csSup_eq (s := Set.range wStar)
        ⟨⟨e₀, rfl⟩, by rintro _ ⟨a, rfl⟩; exact he₀_max a⟩).symm
    have hw_prop := hwStar.fixedPoint.admissible_and_zero_on_nonPendant hT.isAcyclic
    have hnp_e₀ : IsNonPendantEdge T e₀ := by
      rw [isNonPendantEdge_iff]
      intro hp
      have h1 : wStar e₀ = 1 := hw_prop.2.1 e₀ hp
      linarith
    by_contra hne_z
    have hex_gt : ∃ f : T.edgeSet, wStar f < z f := by
      by_contra hall
      push Not at hall
      exact hne_z (funext fun f ↦ le_antisymm (hall f) (hge f))
    obtain ⟨f, hf_gt⟩ := hex_gt
    have hprop : ∀ g₁ g₂ : T.edgeSet,
        ¬ Disjoint (g₁.1 : Set V) (g₂.1 : Set V) →
        IsNonPendantEdge T g₂ → wStar g₁ < z g₁ → wStar g₂ < z g₂ := by
      intro g₁ g₂ hnd hnp₂ hlt₁
      by_cases hg : g₁ = g₂
      · rwa [← hg]
      · obtain ⟨u, hu₁, hu₂⟩ := Set.not_disjoint_iff.1 hnd
        rcases g₁ with ⟨s₁, hs₁⟩
        obtain ⟨x, hs₁_eq⟩ := Sym2.mem_iff_exists.1 hu₁
        subst hs₁_eq
        rcases g₂ with ⟨s₂, hs₂⟩
        obtain ⟨v, hs₂_eq⟩ := Sym2.mem_iff_exists.1 hu₂
        subst hs₂_eq
        have hux : T.Adj u x := hs₁
        have huv : T.Adj u v := hs₂
        have hxv : x ≠ v := fun h ↦ hg (Subtype.ext (show s(u, x) = s(u, v) by rw [h]))
        obtain ⟨hnu, hnv⟩ := (isNonPendantEdge_mk_iff T huv).1 hnp₂
        have hlu_lt : compLoad T wStar u v < compLoad T z u v := by
          rw [compLoad_eq_sum_erase T wStar huv, compLoad_eq_sum_erase T z huv]
          refine Finset.sum_lt_sum (fun w hw ↦ ?_) ⟨x, Finset.mem_erase.2
            ⟨hxv, (T.mem_neighborFinset u x).2 hux⟩, ?_⟩
          · have huw := (T.mem_neighborFinset u w).1 (Finset.mem_of_mem_erase hw)
            rw [T.edgeWeightFun_of_adj wStar huw, T.edgeWeightFun_of_adj z huw]
            exact hge ⟨s(u, w), huw⟩
          · rw [T.edgeWeightFun_of_adj wStar hux, T.edgeWeightFun_of_adj z hux]
            exact hlt₁
        have hlv_le : compLoad T wStar v u ≤ compLoad T z v u := compLoad_mono hge huv.symm
        have hlu_pos : 0 < compLoad T wStar u v :=
          compLoad_pos_of_not_isLeaf hw_prop.1.pos huv hnu
        have hlv_pos : 0 < compLoad T wStar v u :=
          compLoad_pos_of_not_isLeaf hw_prop.1.pos huv.symm hnv
        have hw_eq : wStar ⟨s(u, v), huv⟩ =
            Real.sqrt (compLoad T wStar u v * compLoad T wStar v u) := by
          rw [← congrFun hwStar.fixedPoint.map_eq ⟨s(u, v), huv⟩,
            distortionMap_of_isNonPendantEdge hwStar.fixedPoint.one_le huv hnp₂]
        have hz_ge : Real.sqrt (compLoad T z u v * compLoad T z v u) ≤ z ⟨s(u, v), huv⟩ := by
          have h := hz_feas.map_le ⟨s(u, v), huv⟩
          rw [distortionMap_mk T z huv, max_le_iff] at h
          exact h.2
        have hmul_lt : compLoad T wStar u v * compLoad T wStar v u <
            compLoad T z u v * compLoad T z v u := by nlinarith
        rw [hw_eq]
        exact (Real.sqrt_lt_sqrt (mul_pos hlu_pos hlv_pos).le hmul_lt).trans_le hz_ge
    rcases f with ⟨sf, hsf⟩
    rcases e₀ with ⟨se₀, hse₀⟩
    induction sf using Sym2.ind with
    | _ uf vf =>
      induction se₀ using Sym2.ind with
      | _ u₀ v₀ =>
        obtain ⟨p, hp⟩ := (hT.connected uf u₀).exists_isPath
        have hwalk_gt : ∀ {a b : V} (q : T.Walk a b), q.IsPath →
            ∀ g_start : T.edgeSet, a ∈ g_start.1 → wStar g_start < z g_start →
            ∀ g_end : T.edgeSet, b ∈ g_end.1 → IsNonPendantEdge T g_end →
            wStar g_end < z g_end := by
          intro a b q
          induction q with
          | @nil a =>
            intro _ g_s ha hlt_s g_e hb hnp_e
            exact hprop g_s g_e (Set.not_disjoint_iff.2 ⟨a, ha, hb⟩) hnp_e hlt_s
          | @cons a m b ham q ih =>
            intro hqp g_s ha hlt_s g_e hb hnp_e
            let e_am : T.edgeSet := ⟨s(a, m), ham⟩
            cases q with
            | nil =>
              by_cases hge_am : g_e = e_am
              · rw [hge_am] at hnp_e ⊢
                exact hprop g_s e_am
                  (Set.not_disjoint_iff.2 ⟨a, ha, Sym2.mem_mk_left a m⟩) hnp_e hlt_s
              · by_cases hgs_am : g_s = e_am
                · exact hprop g_s g_e (Set.not_disjoint_iff.2 ⟨m,
                    hgs_am ▸ Sym2.mem_mk_right a m, hb⟩) hnp_e hlt_s
                · have hna : ¬ T.IsLeaf a := by
                    intro hla
                    rcases g_s with ⟨ss, hss⟩
                    obtain ⟨x, hss_eq⟩ := Sym2.mem_iff_exists.1 ha
                    subst hss_eq
                    have hxm : x = m := hla.eq_of_adj hss ham
                    exact hgs_am (Subtype.ext (show s(a, x) = s(a, m) by rw [hxm]))
                  have hnm : ¬ T.IsLeaf m := by
                    intro hlm
                    rcases g_e with ⟨se, hse⟩
                    obtain ⟨y, hse_eq⟩ := Sym2.mem_iff_exists.1 hb
                    subst hse_eq
                    have hya : y = a := hlm.eq_of_adj hse ham.symm
                    exact hge_am (Subtype.ext (show s(m, y) = s(a, m) by rw [hya, Sym2.eq_swap]))
                  have hnp_am : IsNonPendantEdge T e_am :=
                    (isNonPendantEdge_mk_iff T ham).2 ⟨hna, hnm⟩
                  have hlt_am := hprop g_s e_am
                    (Set.not_disjoint_iff.2 ⟨a, ha, Sym2.mem_mk_left a m⟩) hnp_am hlt_s
                  exact hprop e_am g_e
                    (Set.not_disjoint_iff.2 ⟨m, Sym2.mem_mk_right a m, hb⟩) hnp_e hlt_am
            | @cons m m₂ b hmm₂ q' =>
              have hne_am₂ : a ≠ m₂ := fun h ↦ by
                subst h
                have hnd := hqp.support_nodup
                simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                exact hnd.1 (Or.inr (Walk.start_mem_support q'))
              have hnm : ¬ T.IsLeaf m := fun hlm ↦ hne_am₂ (hlm.eq_of_adj ham.symm hmm₂)
              by_cases hgs_am : g_s = e_am
              · exact ih (Walk.IsPath.of_cons hqp) g_s
                  (hgs_am ▸ Sym2.mem_mk_right a m) hlt_s g_e hb hnp_e
              · have hna : ¬ T.IsLeaf a := by
                  intro hla
                  rcases g_s with ⟨ss, hss⟩
                  obtain ⟨x, hss_eq⟩ := Sym2.mem_iff_exists.1 ha
                  subst hss_eq
                  have hxm : x = m := hla.eq_of_adj hss ham
                  exact hgs_am (Subtype.ext (show s(a, x) = s(a, m) by rw [hxm]))
                have hnp_am : IsNonPendantEdge T e_am :=
                  (isNonPendantEdge_mk_iff T ham).2 ⟨hna, hnm⟩
                have hlt_am := hprop g_s e_am
                  (Set.not_disjoint_iff.2 ⟨a, ha, Sym2.mem_mk_left a m⟩) hnp_am hlt_s
                exact ih (Walk.IsPath.of_cons hqp) e_am
                  (Sym2.mem_mk_right a m) hlt_am g_e hb hnp_e
        have hgt_e₀ : wStar ⟨s(u₀, v₀), hse₀⟩ < z ⟨s(u₀, v₀), hse₀⟩ :=
          hwalk_gt p hp ⟨s(uf, vf), hsf⟩ (Sym2.mem_mk_left uf vf) hf_gt
            ⟨s(u₀, v₀), hse₀⟩ (Sym2.mem_mk_left u₀ v₀) hnp_e₀
        have hz_le := hz_le_D ⟨s(u₀, v₀), hse₀⟩
        linarith [hw_e₀]

/-- In the double-ray and attached-ray regimes, optimal edge weights are precisely the positive
scalar multiples of the unique bounded normalized fixed point `wStar`. -/
theorem isOptimalWeight_iff_exists_pos_smul_of_class {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hclass : IsDoubleRay T ∨ IsTreeWithAttachedRay T)
    {wStar : T.edgeSet → ℝ} (hwStar : IsBoundedNormFixedPoint T wStar) (z : T.edgeSet → ℝ) :
    IsOptimalWeight T z ↔ ∃ c : ℝ, 0 < c ∧ z = c • wStar := by
  have : Nonempty T.edgeSet := nonempty_edgeSet_of_class hclass
  obtain ⟨w₀, _, hw₀_uniq⟩ := existsUnique_boundedNormFixedPoint_of_class hT hclass
  have huniq : ∀ y : T.edgeSet → ℝ, IsBoundedNormFixedPoint T y → y = wStar := fun y hy ↦
    (hw₀_uniq y hy).trans (hw₀_uniq wStar hwStar).symm
  have hwStar_opt : IsOptimalWeight T wStar :=
    isOptimalWeight_of_isBoundedNormFixedPoint_unique hT hwStar huniq
  constructor
  · intro hzo
    have hfin_T : llyDistortion T < ⊤ :=
      (llyDistortion_lt_top_iff_nonempty_boundedNormFixedPoint hT).2 ⟨wStar, hwStar⟩
    have hfin_z : weightDistortion T z < ⊤ := hzo.distortion_eq.symm ▸ hfin_T
    obtain ⟨c, hc, hcnorm, _⟩ := exists_normalized_smul hzo.admissible.pos hfin_z
    have hco : IsOptimalWeight T (c • z) := hzo.smul hc
    have heq := eq_of_isNormalizedWeight_isOptimalWeight_of_class hT hclass hwStar hcnorm hco
    refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
    rw [← heq, inv_smul_smul₀ hc.ne']
  · rintro ⟨c, hc, rfl⟩
    exact hwStar_opt.smul hc

end OptimalWeightUniqueness

/-! ### 5. Full-Sequence Exhaustion Convergence -/

section FullExhaustionConvergence

variable {V : Type*}

/-- If a locally finite infinite tree `T` has finite distortion and a unique bounded normalized
fixed point `wStar`, then along any finite-subtree exhaustion `U`, the canonical weights
`w_{T_n}^\star` converge pointwise on `E(T)` to `wStar`. -/
theorem tendsto_canonicalTreeWeight_exhaustion_of_existsUnique {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] (hT : T.IsTree) (hfin : llyDistortion T < ⊤)
    {wStar : T.edgeSet → ℝ}
    (huniq : ∀ y : T.edgeSet → ℝ, IsBoundedNormFixedPoint T y → y = wStar)
    {U : ℕ → Set V} (hU : IsTreeExhaustion T U) (e : T.edgeSet) :
    Tendsto (fun n ↦
      @dite ℝ (∃ e_n : (T.induce (U n)).edgeSet, induceEdgeMap T (U n) e_n = e)
        (Classical.propDecidable _)
        (fun h ↦ let _ : Finite (U n) := (hU.finite n).to_subtype
          canonicalTreeWeight (T.induce (U n)) (hU.isTree n) h.choose)
        (fun _ ↦ 1)) atTop (nhds (wStar e)) := by
  let a : ℕ → ℝ := fun n ↦
    @dite ℝ (∃ e_n : (T.induce (U n)).edgeSet, induceEdgeMap T (U n) e_n = e)
      (Classical.propDecidable _)
      (fun h ↦ let _ : Finite (U n) := (hU.finite n).to_subtype
        canonicalTreeWeight (T.induce (U n)) (hU.isTree n) h.choose)
      (fun _ ↦ 1)
  change Tendsto a atTop (nhds (wStar e))
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfar⟩ := hnot
  choose next hnext_ge hnext_far using hfar
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  have hφ_strictMono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k))
      (hnext_ge (φ k + 1))
  have hφ_far : ∀ k : ℕ, ε ≤ dist (a (φ k)) (wStar e) := by
    intro k
    cases k with
    | zero => exact hnext_far 0
    | succ k => exact hnext_far (φ k + 1)
  let U' : ℕ → Set V := fun k ↦ U (φ k)
  have hU'_fin : ∀ k, (U' k).Finite := fun k ↦ hU.finite (φ k)
  have hU'_tree : ∀ k, (T.induce (U' k)).IsTree := fun k ↦ hU.isTree (φ k)
  have hU'_mono : Monotone U' := hU.monotone.comp hφ_strictMono.monotone
  have hU'_univ : ⋃ k, U' k = Set.univ := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hv : v ∈ ⋃ n, U n := by rw [hU.iUnion_eq_univ]; exact Set.mem_univ v
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hv
    exact ⟨n, hU.monotone (hφ_strictMono.id_le n) hn⟩
  obtain ⟨ψ, wInf, _, hwInf_bnfp, _, _, hconv⟩ :=
    exists_subseq_canonicalTreeWeight_tendsto_of_llyDistortion_lt_top hT hfin
      hU'_fin hU'_tree hU'_mono hU'_univ
  have hwInf_eq : wInf = wStar := huniq wInf hwInf_bnfp
  obtain ⟨_, _, hsub_tend⟩ := hconv e
  rw [hwInf_eq] at hsub_tend
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hsub_tend) ε hε
  have hlt : dist (a (φ (ψ K))) (wStar e) < ε := hK K le_rfl
  exact not_le_of_gt hlt (hφ_far (ψ K))

/-- Full-sequence pointwise convergence of canonical weights along any exhaustion for double rays
and finite trees with an attached degree-two ray. -/
theorem tendsto_canonicalTreeWeight_exhaustion_of_class {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] (hT : T.IsTree)
    (hclass : IsDoubleRay T ∨ IsTreeWithAttachedRay T)
    {wStar : T.edgeSet → ℝ} (hwStar : IsBoundedNormFixedPoint T wStar)
    {U : ℕ → Set V} (hU : IsTreeExhaustion T U) (e : T.edgeSet) :
    Tendsto (fun n ↦
      @dite ℝ (∃ e_n : (T.induce (U n)).edgeSet, induceEdgeMap T (U n) e_n = e)
        (Classical.propDecidable _)
        (fun h ↦ let _ : Finite (U n) := (hU.finite n).to_subtype
          canonicalTreeWeight (T.induce (U n)) (hU.isTree n) h.choose)
        (fun _ ↦ 1)) atTop (nhds (wStar e)) := by
  have hfin : llyDistortion T < ⊤ :=
    (llyDistortion_lt_top_iff_nonempty_boundedNormFixedPoint hT).2 ⟨wStar, hwStar⟩
  obtain ⟨w₀, _, hw₀_uniq⟩ := existsUnique_boundedNormFixedPoint_of_class hT hclass
  have huniq : ∀ y : T.edgeSet → ℝ, IsBoundedNormFixedPoint T y → y = wStar := fun y hy ↦
    (hw₀_uniq y hy).trans (hw₀_uniq wStar hwStar).symm
  exact tendsto_canonicalTreeWeight_exhaustion_of_existsUnique hT hfin huniq hU e

end FullExhaustionConvergence

end Papers.arxiv_2609_12125

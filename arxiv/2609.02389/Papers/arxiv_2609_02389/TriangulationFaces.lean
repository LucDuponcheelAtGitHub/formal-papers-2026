module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "The Class
   Edge-Reconstruction Number of a Maximal Planar Graph Is One or Two", arXiv:2609.02389 (v1),
   https://arxiv.org/abs/2609.02389. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02389.Triangulation

import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Facial Triangles, Opposite Vertices, Vertex Links, and Blocker Noncrossing

This module develops the facial structure of spherical `RotationMap`s of maximal planar graphs
(`arXiv:2609.02389v1`, under standard Lean axioms):

* Every face cycle of a finite maximal planar triangulation has length `3`
  (`minimalPeriod_facePerm_eq_three`).
* The facial opposite vertex `faceOpp M d` of a dart `d` satisfies `G.Adj (faceOpp M d) d.fst`,
  `G.Adj d.snd (faceOpp M d)`, `faceOpp M d = (M.rot⁻¹ d).snd`,
  `faceOpp M d.symm = (M.rot d).snd`, and `faceOpp M d ≠ faceOpp M d.symm` when `4 ≤ |V|`.
* The cyclic link `(linkDart M d₀, linkVert M d₀)` around a vertex `v` enumerates `G.neighborSet v`
  in cyclic order with consecutive rim adjacencies and `faceOpp` formulas.
* Crossing blocker chords in degree-`4` and degree-`5` vertex links are excluded via `K₅`
  topological minors (`not_both_crossing_chords_link_four`,
  `not_both_crossing_chords_link_five`).

## Main declarations

* `Papers.arxiv_2609_02389.mem_of_closed_dartSet`
* `Papers.arxiv_2609_02389.minimalPeriod_facePerm_eq_three`
* `Papers.arxiv_2609_02389.faceOpp`
* `Papers.arxiv_2609_02389.linkDart`, `Papers.arxiv_2609_02389.linkVert`
* `Papers.arxiv_2609_02389.not_both_crossing_chords_link_four`,
  `Papers.arxiv_2609_02389.not_both_crossing_chords_link_five`

## Source correspondence

Formalizes the facial-triangle, link, and blocker-noncrossing prerequisites used in Section 3,
Section 4, and Appendix D of `arXiv:2609.02389v1`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2609_02389

open Equiv Equiv.Perm SimpleGraph TauCeti

universe u v

section ClosedDartSet

variable {V : Type u}

/-- Any nonempty dart set on a finite connected graph that is closed under `M.rot` and dart
reversal `Dart.symm` contains every dart of `G`. -/
theorem mem_of_closed_dartSet [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (M : RotationMap G) {S : Set G.Dart} (hne : S.Nonempty)
    (hrot : ∀ d ∈ S, M.rot d ∈ S) (hsymm : ∀ d ∈ S, d.symm ∈ S)
    (d : G.Dart) : d ∈ S := by
  classical
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let K := Subgroup.closure ({M.rot, paDartSymm G} : Set (Equiv.Perm G.Dart))
  have hK : ∀ (g : Equiv.Perm G.Dart), g ∈ K → ∀ d' ∈ S, g d' ∈ S := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      intro d' hd'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hrot d' hd'
      · exact hsymm d' hd'
    | one => intro d' hd'; exact hd'
    | mul x y _ _ ihx ihy => intro d' hd'; exact ihx (y d') (ihy d' hd')
    | inv x _ ih =>
      intro d' hd'
      have hpow : ∀ n : ℕ, ∀ e ∈ S, (x ^ n) e ∈ S := by
        intro n
        induction n with
        | zero => intro e he; exact he
        | succ n ihn =>
          intro e he
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact ih _ (ihn e he)
      obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite x)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hinv : x⁻¹ = x ^ k :=
        inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hxn])
      rw [hinv]
      exact hpow k d' hd'
  obtain ⟨d₀, hd₀⟩ := hne
  have _ : MulAction.IsPretransitive K G.Dart := M.isPretransitive_of_connected hconn
  obtain ⟨⟨g, hg⟩, hgd⟩ := MulAction.exists_smul_eq K d₀ d
  rw [← hgd]
  exact hK g hg d₀ hd₀

end ClosedDartSet

section FacialTriangles

variable {V : Type u} {W : Type v}

private lemma exists_nat_pow_lt_minimalPeriod_of_sameCycle {α : Type*} [Finite α]
    {σ : Equiv.Perm α} {a b : α} (h : σ.SameCycle a b) :
    ∃ r < Function.minimalPeriod (σ : α → α) a, (σ ^ r) a = b := by
  obtain ⟨z, rfl⟩ := h
  have hper : a ∈ Function.periodicPts (σ : α → α) := σ.injective.mem_periodicPts a
  let m := Function.minimalPeriod (σ : α → α) a
  have hmpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hm : (σ ^ m) a = a := by
    have hp : (σ^[m]) a = a := Function.isPeriodicPt_minimalPeriod (σ : α → α) a
    simpa [Equiv.Perm.coe_pow] using hp
  have hzm : ∀ q : ℤ, (σ ^ (q * (m : ℤ))) a = a := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_mul, one_mul, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hm, ih]
    | pred n ih =>
      rw [sub_mul, one_mul, sub_eq_add_neg, zpow_add, zpow_neg, zpow_natCast,
        Equiv.Perm.mul_apply]
      have hinv : (σ ^ m)⁻¹ a = a := by
        have := congrArg (fun x ↦ (σ ^ m)⁻¹ x) hm
        simpa using this.symm
      rw [hinv, ih]
  let r : ℕ := (z % (m : ℤ)).toNat
  have hrm : (r : ℤ) = z % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_ne_zero.mpr hmpos.ne'))
  have hrlt : r < m := by
    have := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hmpos)
    omega
  refine ⟨r, hrlt, ?_⟩
  have hdiv : z = (z % (m : ℤ)) + (z / (m : ℤ)) * (m : ℤ) := by
    have h1 := Int.emod_add_mul_ediv z (m : ℤ)
    rw [mul_comm] at h1
    omega
  rw [← zpow_natCast, hrm]
  calc (σ ^ (z % (m : ℤ))) a
      = (σ ^ (z % (m : ℤ))) ((σ ^ ((z / (m : ℤ)) * (m : ℤ))) a) := by rw [hzm]
    _ = (σ ^ ((z % (m : ℤ)) + (z / (m : ℤ)) * (m : ℤ))) a := by
        rw [zpow_add, Equiv.Perm.mul_apply]
    _ = (σ ^ z) a := by rw [← hdiv]

private lemma faceFiber_card_eq_minimalPeriod [Finite V] {G : SimpleGraph V}
    (M : RotationMap G) (d : G.Dart) :
    Nat.card {d' : G.Dart // M.faceOf d' = M.faceOf d} =
      Function.minimalPeriod M.facePerm d := by
  classical
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let m := Function.minimalPeriod M.facePerm d
  let φ : Fin m → {d' : G.Dart // M.faceOf d' = M.faceOf d} :=
    fun i ↦ ⟨(M.facePerm^[i.1]) d, M.faceOf_facePerm_iterate i.1 d⟩
  have hinj : Function.Injective φ := by
    intro i j hij
    have hEq : (M.facePerm^[i.1]) d = (M.facePerm^[j.1]) d := congrArg Subtype.val hij
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : Function.IsPeriodicPt (M.facePerm : G.Dart → G.Dart) (j.1 - i.1) d := by
        change (M.facePerm^[j.1 - i.1]) d = d
        apply M.facePerm.injective.iterate i.1
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
        exact hEq.symm
      exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod
        (Nat.sub_pos_of_lt hlt).ne' (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt) hp
    · have hp : Function.IsPeriodicPt (M.facePerm : G.Dart → G.Dart) (i.1 - j.1) d := by
        change (M.facePerm^[i.1 - j.1]) d = d
        apply M.facePerm.injective.iterate j.1
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hgt.le]
        exact hEq
      exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod
        (Nat.sub_pos_of_lt hgt).ne' (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt) hp
  have hsurj : Function.Surjective φ := by
    rintro ⟨d', hd'⟩
    have hsc : M.facePerm.SameCycle d d' := (M.faceOf_eq_iff.mp hd').symm
    obtain ⟨r, hrlt, hr⟩ := exists_nat_pow_lt_minimalPeriod_of_sameCycle hsc
    refine ⟨⟨r, hrlt⟩, Subtype.ext ?_⟩
    simpa [φ, Equiv.Perm.coe_pow] using hr
  exact (Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)).symm.trans (Nat.card_fin m)

/-- Every face cycle in a spherical rotation map of a finite maximal planar graph has length
`3`. -/
theorem minimalPeriod_facePerm_eq_three [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    Function.minimalPeriod M.facePerm d = 3 := by
  classical
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let _ : Finite M.Face := Finite.of_surjective M.faceOf fun f ↦
    Quotient.inductionOn f fun x ↦ ⟨x, rfl⟩
  let _ : Fintype M.Face := Fintype.ofFinite M.Face
  have h2 : G.IsVertexConnected 2 := isVertexConnected_two_of_isMaximalPlanarGraph_all hG
  have hconn : G.Connected := connected_of_isMaximalPlanarGraph hG
  have _ : Nonempty G.Dart := nonempty_dart_of_isMaximalPlanarGraph hG
  have hge3 : ∀ f : M.Face, 3 ≤ Fintype.card {d' : G.Dart // M.faceOf d' = f} := by
    intro f
    obtain ⟨d', rfl⟩ := show ∃ d' : G.Dart, M.faceOf d' = f from
      Quotient.inductionOn f fun x ↦ ⟨x, rfl⟩
    rw [← Nat.card_eq_fintype_card, faceFiber_card_eq_minimalPeriod M d', ← M.faceCycle_length d']
    exact (hM.isCycle_faceCycle h2 hG.1 d').three_le_length
  have hsum : ∑ f : M.Face, Fintype.card {d' : G.Dart // M.faceOf d' = f} =
      Fintype.card G.Dart := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv M.faceOf)
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦
    let ⟨w, _, _, hvw, _⟩ := RotationMap.exists_two_neighbors_of_twoConnected h2 hG.1 v
    ⟨w, hvw⟩
  have hS := (M.isSpherical_iff_of_connected hconn).mp hM
  have hV := M.orbitCount_rot_eq_card hnoiso
  have hE := RotationMap.orbitCount_dartSymmPerm_eq_card_edgeSet G
  have hD := RotationMap.two_mul_card_edgeSet_eq_card_dart G
  have hF : orbitCount M.facePerm = Fintype.card M.Face := by
    rw [orbitCount_def, ← Nat.card_eq_fintype_card]
    rfl
  have hedge : Nat.card G.edgeSet + 6 = 3 * Nat.card V := by
    rw [Nat.card_coe_set_eq]; exact hG.2.2
  have hDF : Fintype.card G.Dart = 3 * Fintype.card M.Face := by
    have hDc : Nat.card G.Dart = Fintype.card G.Dart := Nat.card_eq_fintype_card
    omega
  have hconst : ∑ _ : M.Face, 3 = Fintype.card G.Dart := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, hDF]
  have heq : ∑ f : M.Face, Fintype.card {d' : G.Dart // M.faceOf d' = f} = ∑ _ : M.Face, 3 :=
    hsum.trans hconst.symm
  have hall : ∀ f ∈ (Finset.univ : Finset M.Face),
      3 = Fintype.card {d' : G.Dart // M.faceOf d' = f} :=
    (Finset.sum_eq_sum_iff_of_le (fun f _ ↦ hge3 f)).mp heq.symm
  have hfd := (hall (M.faceOf d) (Finset.mem_univ _)).symm
  rwa [← Nat.card_eq_fintype_card, faceFiber_card_eq_minimalPeriod M d] at hfd

/-- Every face permutation iterates to the identity in `3` steps on a maximal planar graph. -/
theorem facePerm_cube [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    M.facePerm (M.facePerm (M.facePerm d)) = d := by
  have hp : Function.minimalPeriod M.facePerm d = 3 :=
    minimalPeriod_facePerm_eq_three hG hM d
  have hpt : Function.IsPeriodicPt (M.facePerm : G.Dart → G.Dart) 3 d := by
    rw [← hp]
    exact Function.isPeriodicPt_minimalPeriod M.facePerm d
  exact hpt

/-- Inverse of `M.facePerm` agrees with `M.facePerm^[2]` on maximal planar triangulations. -/
theorem facePerm_inv_eq [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    M.facePerm⁻¹ d = M.facePerm (M.facePerm d) := by
  apply M.facePerm.injective
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  exact (facePerm_cube hG hM d).symm

/-- The third vertex of the facial triangle on the left of dart `d` (following `M.facePerm d`). -/
def faceOpp {G : SimpleGraph V} (M : RotationMap G) (d : G.Dart) : V :=
  (M.facePerm d).snd

theorem faceOpp_def {G : SimpleGraph V} (M : RotationMap G) (d : G.Dart) :
    faceOpp M d = (M.facePerm d).snd := by
  rfl

@[simp]
theorem faceOpp_apply {G : SimpleGraph V} (M : RotationMap G) (d : G.Dart) :
    faceOpp M d = (M.facePerm d).snd := by
  rfl

/-- `faceOpp M d.symm` is the target of `M.rot d`. -/
theorem faceOpp_symm_eq_rot_snd {G : SimpleGraph V} (M : RotationMap G) (d : G.Dart) :
    faceOpp M d.symm = (M.rot d).snd := by
  rw [faceOpp_apply, M.facePerm_apply, Dart.symm_symm]

/-- `faceOpp M d` is adjacent to `d.snd` in `G`. -/
theorem faceOpp_adj_snd {G : SimpleGraph V} (M : RotationMap G) (d : G.Dart) :
    G.Adj d.snd (faceOpp M d) := by
  rw [faceOpp_apply, ← M.fst_facePerm d]
  exact (M.facePerm d).adj

/-- `faceOpp M d` differs from `d.snd`. -/
theorem faceOpp_ne_snd {G : SimpleGraph V} (M : RotationMap G) (d : G.Dart) :
    faceOpp M d ≠ d.snd :=
  (faceOpp_adj_snd M d).ne.symm

/-- Second facial step `M.facePerm (M.facePerm d)` goes from `faceOpp M d` to `d.fst`. -/
theorem facePerm_sq_fst {G : SimpleGraph V} (M : RotationMap G) (d : G.Dart) :
    (M.facePerm (M.facePerm d)).fst = faceOpp M d := by
  rw [M.fst_facePerm, faceOpp_apply]

/-- Second facial step `M.facePerm (M.facePerm d)` ends at `d.fst`. -/
theorem facePerm_sq_snd [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    (M.facePerm (M.facePerm d)).snd = d.fst := by
  rw [← M.fst_facePerm (M.facePerm (M.facePerm d)), facePerm_cube hG hM d]

/-- `faceOpp M d` is adjacent to `d.fst` in a maximal planar triangulation. -/
theorem faceOpp_adj_fst [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    G.Adj (faceOpp M d) d.fst := by
  rw [← facePerm_sq_fst M d, ← facePerm_sq_snd hG hM d]
  exact (M.facePerm (M.facePerm d)).adj

/-- `faceOpp M d` differs from `d.fst` in a maximal planar triangulation. -/
theorem faceOpp_ne_fst [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    faceOpp M d ≠ d.fst :=
  (faceOpp_adj_fst hG hM d).ne

/-- `faceOpp M d` equals `(M.rot⁻¹ d).snd` in a maximal planar triangulation. -/
theorem faceOpp_eq_rot_inv_snd [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    faceOpp M d = (M.rot⁻¹ d).snd := by
  have hinv : M.rot⁻¹ d = (M.facePerm⁻¹ d).symm := by
    rw [M.rot_eq_facePerm_mul_symm, mul_inv_rev, paDartSymm_symm]
    rfl
  rw [hinv]
  change faceOpp M d = (M.facePerm⁻¹ d).fst
  rw [facePerm_inv_eq hG hM d, facePerm_sq_fst M d]

/-- Advancing one step along the facial triangle gives `faceOpp M (M.facePerm d) = d.fst`. -/
theorem faceOpp_facePerm [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    faceOpp M (M.facePerm d) = d.fst := by
  rw [faceOpp_apply, facePerm_sq_snd hG hM d]

/-- Reversing the orientation of a spherical map swaps `faceOpp` across the two faces of an
edge. -/
theorem faceOpp_reverse [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    faceOpp M.reverse d = faceOpp M d.symm := by
  rw [faceOpp_apply, M.reverse.facePerm_apply, M.reverse_rot,
    ← faceOpp_eq_rot_inv_snd hG hM d.symm]

/-- `faceOpp` commutes with graph isomorphisms. -/
theorem faceOpp_mapIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (M : RotationMap G) (d : G.Dart) :
    faceOpp (M.mapIso e) (RotationMap.isoDartEquiv e d) = e (faceOpp M d) := by
  rw [faceOpp_apply, M.mapIso_facePerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    RotationMap.isoDartEquiv_snd, faceOpp_apply]

/-- On at least `4` vertices, the two facial opposites of any dart are distinct. -/
theorem faceOpp_ne_faceOpp_symm [Finite V] {G : SimpleGraph V} (hV : 4 ≤ Nat.card V)
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical) (d : G.Dart) :
    faceOpp M d ≠ faceOpp M d.symm := by
  intro heq
  rw [faceOpp_eq_rot_inv_snd hG hM d, faceOpp_symm_eq_rot_snd M d] at heq
  have hdart : M.rot⁻¹ d = M.rot d := by
    apply Dart.ext
    apply Prod.ext
    · rw [M.fst_rot_inv, M.fst_rot]
    · exact heq
  have hsq : M.rot (M.rot d) = d := by
    rw [← hdart, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  have hsub : G.neighborSet d.fst ⊆ {d.snd, (M.rot d).snd} := by
    intro w hw
    have hsc : M.rot.SameCycle d ⟨(d.fst, w), hw⟩ := M.sameCycle_rot rfl
    let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    have hmod : ∀ k : ℕ, (M.rot ^ k) d = d ∨ (M.rot ^ k) d = M.rot d := by
      intro k
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | h
        · rw [h]; exact Or.inr rfl
        · rw [h, hsq]; exact Or.inl rfl
    rcases hmod n with h0 | h1
    · rw [h0] at hn
      exact Or.inl (congrArg (fun x : G.Dart ↦ x.snd) hn).symm
    · rw [h1] at hn
      exact Or.inr (congrArg (fun x : G.Dart ↦ x.snd) hn).symm
  have hle : (G.neighborSet d.fst).ncard ≤ ({d.snd, (M.rot d).snd} : Set V).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hle2 : ({d.snd, (M.rot d).snd} : Set V).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by simp)
  have h3 := three_le_ncard_neighborSet_of_isMaximalPlanarGraph hV hG d.fst
  omega

end FacialTriangles

section CyclicLink

variable {V : Type u}

/-- The `k`-th dart around `d₀.fst` in the cyclic vertex rotation of `M`. -/
def linkDart {G : SimpleGraph V} (M : RotationMap G) (d₀ : G.Dart) (k : ℤ) : G.Dart :=
  (M.rot ^ k) d₀

/-- The `k`-th cyclic neighbor of `d₀.fst` around `M`. -/
def linkVert {G : SimpleGraph V} (M : RotationMap G) (d₀ : G.Dart) (k : ℤ) : V :=
  (linkDart M d₀ k).snd

theorem linkDart_def {G : SimpleGraph V} (M : RotationMap G) (d₀ : G.Dart) (k : ℤ) :
    linkDart M d₀ k = (M.rot ^ k) d₀ := by
  rfl

theorem linkVert_def {G : SimpleGraph V} (M : RotationMap G) (d₀ : G.Dart) (k : ℤ) :
    linkVert M d₀ k = (linkDart M d₀ k).snd := by
  rfl

@[simp]
theorem linkDart_zero {G : SimpleGraph V} (M : RotationMap G) (d₀ : G.Dart) :
    linkDart M d₀ 0 = d₀ := by
  rw [linkDart_def, zpow_zero, Equiv.Perm.one_apply]

@[simp]
theorem linkDart_fst {G : SimpleGraph V} (M : RotationMap G) (d₀ : G.Dart) (k : ℤ) :
    (linkDart M d₀ k).fst = d₀.fst := by
  rw [linkDart_def]
  exact M.fst_rot_zpow k d₀

@[simp]
theorem linkDart_add_one {G : SimpleGraph V} (M : RotationMap G) (d₀ : G.Dart) (k : ℤ) :
    linkDart M d₀ (k + 1) = M.rot (linkDart M d₀ k) := by
  rw [linkDart_def, linkDart_def, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]

@[simp]
theorem linkDart_sub_one {G : SimpleGraph V} (M : RotationMap G) (d₀ : G.Dart) (k : ℤ) :
    linkDart M d₀ (k - 1) = M.rot⁻¹ (linkDart M d₀ k) := by
  have h := linkDart_add_one M d₀ (k - 1)
  rw [sub_add_cancel] at h
  exact Equiv.Perm.eq_inv_iff_eq.mpr h.symm

/-- Every cyclic link neighbor `linkVert M d₀ k` is adjacent to the center vertex `d₀.fst`. -/
theorem adj_linkVert {G : SimpleGraph V} (M : RotationMap G) (d₀ : G.Dart) (k : ℤ) :
    G.Adj d₀.fst (linkVert M d₀ k) := by
  rw [linkVert_def, ← linkDart_fst M d₀ k]
  exact (linkDart M d₀ k).adj

/-- `faceOpp M (linkDart M d₀ k)` is the preceding cyclic neighbor `linkVert M d₀ (k - 1)`. -/
theorem faceOpp_linkDart [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d₀ : G.Dart) (k : ℤ) :
    faceOpp M (linkDart M d₀ k) = linkVert M d₀ (k - 1) := by
  rw [faceOpp_eq_rot_inv_snd hG hM, ← linkDart_sub_one, linkVert_def]

/-- `faceOpp M (linkDart M d₀ k).symm` is the succeeding cyclic neighbor `linkVert M d₀ (k + 1)`. -/
theorem faceOpp_linkDart_symm {G : SimpleGraph V} (M : RotationMap G) (d₀ : G.Dart) (k : ℤ) :
    faceOpp M (linkDart M d₀ k).symm = linkVert M d₀ (k + 1) := by
  rw [faceOpp_symm_eq_rot_snd, ← linkDart_add_one, linkVert_def]

/-- Consecutive cyclic neighbors around a vertex are adjacent in a maximal planar triangulation. -/
theorem adj_linkVert_add_one [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) (d₀ : G.Dart) (k : ℤ) :
    G.Adj (linkVert M d₀ k) (linkVert M d₀ (k + 1)) := by
  rw [← faceOpp_linkDart_symm M d₀ k]
  exact (faceOpp_adj_fst hG hM (linkDart M d₀ k).symm).symm

/-- Minimal period of `M.rot` at `d₀` equals `(G.neighborSet d₀.fst).ncard`. -/
theorem minimalPeriod_rot_eq_ncard [Finite V] {G : SimpleGraph V} (M : RotationMap G)
    (d₀ : G.Dart) :
    Function.minimalPeriod M.rot d₀ = (G.neighborSet d₀.fst).ncard := by
  classical
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let m := Function.minimalPeriod M.rot d₀
  let φ : Fin m → G.neighborSet d₀.fst :=
    fun i ↦ ⟨((M.rot^[i.1]) d₀).snd, by
      rw [mem_neighborSet, ← M.fst_rot_zpow (i.1 : ℤ) d₀, zpow_natCast, Equiv.Perm.coe_pow]
      exact ((M.rot^[i.1]) d₀).adj⟩
  have hinj : Function.Injective φ := by
    intro i j hij
    have hsnd : ((M.rot^[i.1]) d₀).snd = ((M.rot^[j.1]) d₀).snd := congrArg Subtype.val hij
    have hfst : ((M.rot^[i.1]) d₀).fst = ((M.rot^[j.1]) d₀).fst := by
      have hi := M.fst_rot_zpow (i.1 : ℤ) d₀
      have hj := M.fst_rot_zpow (j.1 : ℤ) d₀
      simp only [zpow_natCast, Equiv.Perm.coe_pow] at hi hj
      exact hi.trans hj.symm
    have hEq : (M.rot^[i.1]) d₀ = (M.rot^[j.1]) d₀ :=
      Dart.ext _ _ (Prod.ext hfst hsnd)
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : Function.IsPeriodicPt (M.rot : G.Dart → G.Dart) (j.1 - i.1) d₀ := by
        change (M.rot^[j.1 - i.1]) d₀ = d₀
        apply M.rot.injective.iterate i.1
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
        exact hEq.symm
      exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod
        (Nat.sub_pos_of_lt hlt).ne' (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt) hp
    · have hp : Function.IsPeriodicPt (M.rot : G.Dart → G.Dart) (i.1 - j.1) d₀ := by
        change (M.rot^[i.1 - j.1]) d₀ = d₀
        apply M.rot.injective.iterate j.1
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hgt.le]
        exact hEq
      exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod
        (Nat.sub_pos_of_lt hgt).ne' (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt) hp
  have hsurj : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    have hsc : M.rot.SameCycle d₀ ⟨(d₀.fst, w), hw⟩ := M.sameCycle_rot rfl
    obtain ⟨r, hrlt, hr⟩ := exists_nat_pow_lt_minimalPeriod_of_sameCycle hsc
    refine ⟨⟨r, hrlt⟩, Subtype.ext ?_⟩
    change ((M.rot^[r]) d₀).snd = w
    have hr' : (M.rot^[r]) d₀ = ⟨(d₀.fst, w), hw⟩ := by
      simpa [Equiv.Perm.coe_pow] using hr
    rw [hr']
  have hcard := Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)
  rw [Nat.card_fin, Nat.card_coe_set_eq] at hcard
  exact hcard

/-- The cyclic link is periodic with period `(G.neighborSet d₀.fst).ncard`. -/
theorem linkDart_add_ncard [Finite V] {G : SimpleGraph V} (M : RotationMap G)
    (d₀ : G.Dart) (k : ℤ) :
    linkDart M d₀ (k + ((G.neighborSet d₀.fst).ncard : ℤ)) = linkDart M d₀ k := by
  let m := Function.minimalPeriod M.rot d₀
  have hm : m = (G.neighborSet d₀.fst).ncard := minimalPeriod_rot_eq_ncard M d₀
  have hfix : (M.rot ^ (m : ℤ)) d₀ = d₀ := by
    rw [zpow_natCast, Equiv.Perm.coe_pow]
    exact Function.isPeriodicPt_minimalPeriod M.rot d₀
  rw [← hm, linkDart_def, linkDart_def, zpow_add, Equiv.Perm.mul_apply, hfix]

/-- Periodicity of `linkVert` at `(G.neighborSet d₀.fst).ncard`. -/
theorem linkVert_add_ncard [Finite V] {G : SimpleGraph V} (M : RotationMap G)
    (d₀ : G.Dart) (k : ℤ) :
    linkVert M d₀ (k + ((G.neighborSet d₀.fst).ncard : ℤ)) = linkVert M d₀ k := by
  rw [linkVert_def, linkVert_def, linkDart_add_ncard]

/-- Modulo reduction for `linkDart` on `ℤ`. -/
theorem linkDart_emod_ncard [Finite V] {G : SimpleGraph V} (M : RotationMap G)
    (d₀ : G.Dart) (k : ℤ) :
    linkDart M d₀ (k % ((G.neighborSet d₀.fst).ncard : ℤ)) = linkDart M d₀ k := by
  let n : ℤ := (G.neighborSet d₀.fst).ncard
  have hdiv : k = k % n + n * (k / n) := by
    have := Int.emod_add_mul_ediv k n
    omega
  have hshift : ∀ (q : ℤ) (x : ℤ), linkDart M d₀ (x + n * q) = linkDart M d₀ x := by
    intro q
    induction q using Int.induction_on with
    | zero => intro x; simp
    | succ a ih =>
      intro x
      rw [show x + n * (↑a + 1) = (x + n * ↑a) + n by ring, linkDart_add_ncard, ih]
    | pred a ih =>
      intro x
      have hback : ∀ y, linkDart M d₀ (y - n) = linkDart M d₀ y := fun y ↦ by
        have h := (linkDart_add_ncard M d₀ (y - n)).symm
        change linkDart M d₀ (y - n) = linkDart M d₀ ((y - n) + n) at h
        rwa [sub_add_cancel] at h
      rw [show x + n * (-(↑a) - 1) = (x + n * (-(↑a))) - n by ring, hback, ih]
  conv_rhs => rw [hdiv]
  exact (hshift (k / n) (k % n)).symm

/-- Modulo reduction for `linkVert`. -/
theorem linkVert_emod_ncard [Finite V] {G : SimpleGraph V} (M : RotationMap G)
    (d₀ : G.Dart) (k : ℤ) :
    linkVert M d₀ (k % ((G.neighborSet d₀.fst).ncard : ℤ)) = linkVert M d₀ k := by
  rw [linkVert_def, linkVert_def, linkDart_emod_ncard]

/-- Distinct residues modulo `deg(d₀.fst)` give distinct vertices in `linkVert`. -/
theorem linkVert_inj_nat [Finite V] {G : SimpleGraph V} (M : RotationMap G)
    (d₀ : G.Dart) {i j : ℕ} (hi : i < (G.neighborSet d₀.fst).ncard)
    (hj : j < (G.neighborSet d₀.fst).ncard)
    (heq : linkVert M d₀ i = linkVert M d₀ j) : i = j := by
  rw [← minimalPeriod_rot_eq_ncard M d₀] at hi hj
  have hsnd : ((M.rot^[i]) d₀).snd = ((M.rot^[j]) d₀).snd := by
    simpa [linkVert_def, linkDart_def, zpow_natCast, Equiv.Perm.coe_pow] using heq
  have hfst : ((M.rot^[i]) d₀).fst = ((M.rot^[j]) d₀).fst := by
    have h1 := M.fst_rot_zpow (i : ℤ) d₀
    have h2 := M.fst_rot_zpow (j : ℤ) d₀
    simp only [zpow_natCast, Equiv.Perm.coe_pow] at h1 h2
    exact h1.trans h2.symm
  have hd : (M.rot^[i]) d₀ = (M.rot^[j]) d₀ := Dart.ext _ _ (Prod.ext hfst hsnd)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hp : Function.IsPeriodicPt (M.rot : G.Dart → G.Dart) (j - i) d₀ := by
      change (M.rot^[j - i]) d₀ = d₀
      apply M.rot.injective.iterate i
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
      exact hd.symm
    exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod
      (Nat.sub_pos_of_lt hlt).ne' (lt_of_le_of_lt (Nat.sub_le _ _) hj) hp
  · have hp : Function.IsPeriodicPt (M.rot : G.Dart → G.Dart) (i - j) d₀ := by
      change (M.rot^[i - j]) d₀ = d₀
      apply M.rot.injective.iterate j
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hgt.le]
      exact hd
    exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod
      (Nat.sub_pos_of_lt hgt).ne' (lt_of_le_of_lt (Nat.sub_le _ _) hi) hp

/-- Every neighbor of `d₀.fst` appears in `linkVert M d₀` within `[0, deg(d₀.fst))`. -/
theorem exists_nat_lt_linkVert_eq [Finite V] {G : SimpleGraph V} (M : RotationMap G)
    (d₀ : G.Dart) {w : V} (hw : G.Adj d₀.fst w) :
    ∃ i : ℕ, i < (G.neighborSet d₀.fst).ncard ∧ linkVert M d₀ i = w := by
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hsc : M.rot.SameCycle d₀ ⟨(d₀.fst, w), hw⟩ := M.sameCycle_rot rfl
  obtain ⟨r, hrlt, hr⟩ := exists_nat_pow_lt_minimalPeriod_of_sameCycle hsc
  rw [minimalPeriod_rot_eq_ncard M d₀] at hrlt
  refine ⟨r, hrlt, ?_⟩
  rw [linkVert_def, linkDart_def, zpow_natCast, hr]

end CyclicLink

section BlockerNoncrossing

variable {V : Type u}

/-- A degree-`4` cycle link around a vertex `v` in a Kuratowski-planar graph cannot contain both
crossing chords `s(u 0, u 2)` and `s(u 1, u 3)`. -/
theorem not_both_crossing_chords_link_four {G : SimpleGraph V} (hG : G.IsKuratowskiPlanar)
    {v : V} {u : Fin 4 → V} (hinj : Function.Injective u) (hne : ∀ i, u i ≠ v)
    (hspoke : ∀ i, G.Adj v (u i)) (hrim : ∀ i, G.Adj (u i) (u (i + 1))) :
    ¬ (G.Adj (u 0) (u 2) ∧ G.Adj (u 1) (u 3)) := by
  rintro ⟨h02, h13⟩
  let f : Fin 5 → V := ![u 0, u 1, u 2, u 3, v]
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne_ab
    fin_cases a <;> fin_cases b <;> dsimp [f] at hab
    all_goals first
      | exact hne_ab rfl
      | exact absurd (hinj hab) (by decide)
      | exact absurd hab (hne _)
      | exact absurd hab.symm (hne _)
  have hadj : ∀ a b : Fin 5, (completeGraph (Fin 5)).Adj a b → G.Adj (f a) (f b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f]
    · exact absurd rfl hab
    · exact hrim 0
    · exact h02
    · exact (hrim 3).symm
    · exact (hspoke 0).symm
    · exact (hrim 0).symm
    · exact absurd rfl hab
    · exact hrim 1
    · exact h13
    · exact (hspoke 1).symm
    · exact h02.symm
    · exact (hrim 1).symm
    · exact absurd rfl hab
    · exact hrim 2
    · exact (hspoke 2).symm
    · exact hrim 3
    · exact h13.symm
    · exact (hrim 2).symm
    · exact absurd rfl hab
    · exact (hspoke 3).symm
    · exact hspoke 0
    · exact hspoke 1
    · exact hspoke 2
    · exact hspoke 3
    · exact absurd rfl hab
  let c : Copy (completeGraph (Fin 5)) G := ⟨⟨f, hadj _ _⟩, hf_inj⟩
  exact hG.not_isTopologicalMinor_completeGraph_fin5 c.isTopologicalMinor

/-- A degree-`5` cycle link around a vertex `v` in a Kuratowski-planar graph cannot contain two
crossing chords `s(u 0, u 2)` and `s(u 1, u 3)`. -/
theorem not_both_crossing_chords_link_five {G : SimpleGraph V} (hG : G.IsKuratowskiPlanar)
    {v : V} {u : Fin 5 → V} (hinj : Function.Injective u) (hne : ∀ i, u i ≠ v)
    (hspoke : ∀ i, G.Adj v (u i)) (hrim : ∀ i, G.Adj (u i) (u (i + 1))) :
    ¬ (G.Adj (u 0) (u 2) ∧ G.Adj (u 1) (u 3)) := by
  rintro ⟨h02, h13⟩
  let f : Fin 5 → V := ![u 0, u 1, u 2, u 3, v]
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne_ab
    fin_cases a <;> fin_cases b <;> dsimp [f] at hab
    all_goals first
      | exact hne_ab rfl
      | exact absurd (hinj hab) (by decide)
      | exact absurd hab (hne _)
      | exact absurd hab.symm (hne _)
  have hu4 : ∀ a : Fin 5, f a ≠ u 4 := by
    intro a h
    fin_cases a <;> dsimp [f] at h
    · exact absurd (hinj h) (by decide)
    · exact absurd (hinj h) (by decide)
    · exact absurd (hinj h) (by decide)
    · exact absurd (hinj h) (by decide)
    · exact (hne 4).symm h
  let p03 : G.Walk (u 0) (u 3) :=
    Walk.cons (hrim 4).symm (Walk.cons (hrim 3).symm Walk.nil)
  let p30 : G.Walk (u 3) (u 0) :=
    Walk.cons (hrim 3) (Walk.cons (hrim 4) Walk.nil)
  have h03_ne : u 0 ≠ u 3 := fun h ↦ absurd (hinj h) (by decide)
  have h40_ne : u 4 ≠ u 0 := fun h ↦ absurd (hinj h) (by decide)
  have h43_ne : u 4 ≠ u 3 := fun h ↦ absurd (hinj h) (by decide)
  have hp03_path : p03.IsPath := by
    refine (Walk.IsPath.nil.cons (by simp [h43_ne])).cons ?_
    simp [h03_ne, h40_ne.symm]
  have hp30_path : p30.IsPath := by
    refine (Walk.IsPath.nil.cons (by simp [h40_ne])).cons ?_
    simp [h03_ne.symm, h43_ne.symm]
  let P : ∀ ⦃a b : Fin 5⦄, (completeGraph (Fin 5)).Adj a b → G.Walk (f a) (f b) :=
    fun a b hab ↦
      match a, b with
      | 0, 0 => absurd rfl hab
      | 0, 1 => Walk.cons (hrim 0) Walk.nil
      | 0, 2 => Walk.cons h02 Walk.nil
      | 0, 3 => p03
      | 0, 4 => Walk.cons (hspoke 0).symm Walk.nil
      | 1, 0 => Walk.cons (hrim 0).symm Walk.nil
      | 1, 1 => absurd rfl hab
      | 1, 2 => Walk.cons (hrim 1) Walk.nil
      | 1, 3 => Walk.cons h13 Walk.nil
      | 1, 4 => Walk.cons (hspoke 1).symm Walk.nil
      | 2, 0 => Walk.cons h02.symm Walk.nil
      | 2, 1 => Walk.cons (hrim 1).symm Walk.nil
      | 2, 2 => absurd rfl hab
      | 2, 3 => Walk.cons (hrim 2) Walk.nil
      | 2, 4 => Walk.cons (hspoke 2).symm Walk.nil
      | 3, 0 => p30
      | 3, 1 => Walk.cons h13.symm Walk.nil
      | 3, 2 => Walk.cons (hrim 2).symm Walk.nil
      | 3, 3 => absurd rfl hab
      | 3, 4 => Walk.cons (hspoke 3).symm Walk.nil
      | 4, 0 => Walk.cons (hspoke 0) Walk.nil
      | 4, 1 => Walk.cons (hspoke 1) Walk.nil
      | 4, 2 => Walk.cons (hspoke 2) Walk.nil
      | 4, 3 => Walk.cons (hspoke 3) Walk.nil
      | 4, 4 => absurd rfl hab
  have hpath : ∀ ⦃a b : Fin 5⦄ (h : (completeGraph (Fin 5)).Adj a b), (P h).IsPath := by
    intro a b h
    have hne_f : f a ≠ f b := hf_inj.ne h
    fin_cases a <;> fin_cases b
    all_goals first
      | exact absurd rfl h
      | exact hp03_path
      | exact hp30_path
      | exact (Walk.IsPath.nil.cons (by simpa using hne_f))
  have hP_sup : ∀ ⦃a b : Fin 5⦄ (h : (completeGraph (Fin 5)).Adj a b) (z : V),
      z ∈ (P h).support → z = f a ∨ z = f b ∨ (z = u 4 ∧ s(a, b) = s(0, 3)) := by
    intro a b h z hz
    fin_cases a <;> fin_cases b
    all_goals dsimp [P, p03, p30, f] at hz ⊢
    all_goals first
      | exact absurd rfl h
      | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hz;
         rcases hz with rfl | rfl | rfl <;> simp [Sym2.eq_swap])
  have havoid : ∀ ⦃a b : Fin 5⦄ (h : (completeGraph (Fin 5)).Adj a b) (w : Fin 5),
      f w ∈ (P h).support → w = a ∨ w = b := by
    intro a b h w hw
    rcases hP_sup h (f w) hw with ha | hb | ⟨hu, _⟩
    · exact Or.inl (hf_inj ha)
    · exact Or.inr (hf_inj hb)
    · exact absurd hu (hu4 w)
  have hdisj : ∀ ⦃a₁ b₁ a₂ b₂ : Fin 5⦄
      (h₁ : (completeGraph (Fin 5)).Adj a₁ b₁) (h₂ : (completeGraph (Fin 5)).Adj a₂ b₂),
      s(a₁, b₁) ≠ s(a₂, b₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
        (z = f a₁ ∨ z = f b₁) ∧ (z = f a₂ ∨ z = f b₂) := by
    intro a₁ b₁ a₂ b₂ h₁ h₂ hne_e z hz₁ hz₂
    rcases hP_sup h₁ z hz₁ with h1a | h1b | ⟨hz1u, he1⟩ <;>
      rcases hP_sup h₂ z hz₂ with h2a | h2b | ⟨hzu, he2⟩
    · exact ⟨Or.inl h1a, Or.inl h2a⟩
    · exact ⟨Or.inl h1a, Or.inr h2b⟩
    · exact absurd hzu (h1a ▸ hu4 a₁)
    · exact ⟨Or.inr h1b, Or.inl h2a⟩
    · exact ⟨Or.inr h1b, Or.inr h2b⟩
    · exact absurd hzu (h1b ▸ hu4 b₁)
    · exact absurd (hz1u.symm.trans h2a).symm (hu4 a₂)
    · exact absurd (hz1u.symm.trans h2b).symm (hu4 b₂)
    · exact absurd (he1.trans he2.symm) hne_e
  have hmodel : IsTopologicalMinorModel (completeGraph (Fin 5)) G f :=
    IsTopologicalMinorModel.of_unsymmetrized hf_inj P hpath havoid hdisj
  exact hG.not_isTopologicalMinor_completeGraph_fin5 ⟨f, hmodel⟩

end BlockerNoncrossing

end Papers.arxiv_2609_02389

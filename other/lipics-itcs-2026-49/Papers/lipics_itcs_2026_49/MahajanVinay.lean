module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anakin Dey and Zeyu Guo, "Debordering Closure
   Results in Determinantal and Pfaffian Ideals", lipics-itcs-2026-49, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.49. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.lipics_itcs_2026_49.ABP
public import Papers.lipics_itcs_2026_49.ClowSeq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_49.ClowSeqPerm

/-!
# Mahajan–Vinay Determinant Algebraic Branching Program

This file constructs the Mahajan–Vinay layered algebraic branching program `mahajanVinayABP`
computing the `t × t` symbolic determinant `det_t(Y)` over any commutative ring `F` using at most
`max 2 (t ^ 3)` vertices (`2 + (t - 1) * t * (t + 1) / 2 ≤ t ^ 3` for all `t ≥ 2`, and `2`
vertices for `t = 1`).
-/

public section

namespace Papers.lipics_itcs_2026_49

open Finset MvPolynomial Matrix

universe u

/-! ### The Mahajan–Vinay layered ABP -/

/-- State space of each intermediate layer `1, ..., t - 1`: pairs `(h, u)` with `h ≤ u < t`. -/
def mvStates (t : ℕ) : Finset (Fin t × Fin t) :=
  Finset.univ.filter fun p : Fin t × Fin t ↦ p.1 ≤ p.2

theorem card_mvStates (t : ℕ) : (mvStates t).card = t * (t + 1) / 2 := by
  have hsum : (mvStates t).card = ∑ u : Fin t, (u.val + 1) := by
    have heq : mvStates t = Finset.univ.biUnion fun u : Fin t ↦
        (Finset.univ.filter fun h : Fin t ↦ h ≤ u).map
          ⟨fun h ↦ (h, u), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      ext ⟨h, u⟩
      simp only [mvStates, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · intro hle; exact ⟨u, h, hle, rfl⟩
      · rintro ⟨u', h', hle, heq⟩; cases heq; exact hle
    rw [heq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.card_map]
      have hbij : (Finset.univ.filter fun h : Fin t ↦ h ≤ u).image Fin.val =
          Finset.range (u.val + 1) := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
          Fin.le_def]
        constructor
        · rintro ⟨h, hle, rfl⟩; omega
        · intro hk; exact ⟨⟨k, by omega⟩, show k ≤ u.val by omega, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
    · intro u₁ _ u₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_map] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, h2⟩ := hp₂
      exact hne (Prod.mk.inj h2).2.symm
  rw [hsum, Fin.sum_univ_eq_sum_range (fun k ↦ k + 1) t]
  clear hsum
  induction t with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hdvd : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
    have hdvd' : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
    have h2 : 2 * (m * (m + 1) / 2 + (m + 1)) = 2 * ((m + 1) * (m + 2) / 2) := by
      rw [mul_add, Nat.mul_div_cancel' hdvd, Nat.mul_div_cancel' hdvd']; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h2

/-- Equivalence indexing `mvStates t` by `Fin (t * (t + 1) / 2)`. -/
@[expose] noncomputable def mvStateEquiv (t : ℕ) :
    {p : Fin t × Fin t // p.1 ≤ p.2} ≃ Fin (t * (t + 1) / 2) :=
  (Equiv.subtypeEquivRight (fun p ↦ by simp [mvStates])).trans
    ((mvStates t).equivFinOfCardEq (card_mvStates t))

/-- Vertex count bound: for `t ≥ 2`, `2 + (t - 1) * (t * (t + 1) / 2) ≤ t ^ 3`. -/
theorem mv_vertex_bound {t : ℕ} (ht : 2 ≤ t) :
    2 + (t - 1) * (t * (t + 1) / 2) ≤ t ^ 3 := by
  have hdvd : 2 ∣ t * (t + 1) := (Nat.even_mul_succ_self t).two_dvd
  have h2 : 2 * (2 + (t - 1) * (t * (t + 1) / 2)) ≤ 2 * t ^ 3 := by
    have hmul : 2 * ((t - 1) * (t * (t + 1) / 2)) = (t - 1) * (t * (t + 1)) := by
      rw [← mul_assoc, mul_comm 2 (t - 1), mul_assoc, Nat.mul_div_cancel' hdvd]
    rw [mul_add, hmul]
    have h1 : t = (t - 1) + 1 := by omega
    set k := t - 1
    have hk : 1 ≤ k := by omega
    rw [h1]
    have h2 : 1 ≤ k * k := by nlinarith
    have h3 : 1 ≤ k * k * k := by nlinarith
    nlinarith
  omega

/-- Auxiliary layered ABP for `t ≥ 2` implementing the Mahajan–Vinay clow-sequence automaton. -/
@[expose] noncomputable def mahajanVinayABPGtOne (F : Type u) [CommRing F] (t : ℕ) (ht : 2 ≤ t) :
    LayeredABP F (t * t) where
  depth := t
  width k := if k.val = 0 ∨ k.val = t then 1 else t * (t + 1) / 2
  width_zero := by simp
  width_last := by simp
  linWeight k u v := fun idx ↦
    let ij := finProdFinEquiv.symm idx
    if hk0 : k.val = 0 then
      have hk1 : ¬ (k.succ.val = 0 ∨ k.succ.val = t) := by simp only [Fin.val_succ]; omega
      let pv := (mvStateEquiv t).symm (v.cast (by simp only [hk1, ↓reduceIte]))
      let h := pv.1.1
      let w := pv.1.2
      if h < w then
        if ij = (h, w) then 1 else 0
      else
        if ij.1 = ij.2 ∧ ij.1 < h then -1 else 0
    else if hklast : k.val + 1 = t then
      have hku : ¬ (k.castSucc.val = 0 ∨ k.castSucc.val = t) := by
        simp only [Fin.val_castSucc]; omega
      let pu := (mvStateEquiv t).symm (u.cast (by simp only [hku, ↓reduceIte]))
      if ij = (pu.1.2, pu.1.1) then (-1 : F) ^ (t + 1) else 0
    else
      have hku : ¬ (k.castSucc.val = 0 ∨ k.castSucc.val = t) := by
        simp only [Fin.val_castSucc]; omega
      have hkv : ¬ (k.succ.val = 0 ∨ k.succ.val = t) := by simp only [Fin.val_succ]; omega
      let pu := (mvStateEquiv t).symm (u.cast (by simp only [hku, ↓reduceIte]))
      let pv := (mvStateEquiv t).symm (v.cast (by simp only [hkv, ↓reduceIte]))
      if pv.1.1 = pu.1.1 ∧ pu.1.1 < pv.1.2 then
        if ij = (pu.1.2, pv.1.2) then 1 else 0
      else if pu.1.1 < pv.1.1 ∧ pv.1.1 = pv.1.2 then
        if ij = (pu.1.2, pu.1.1) then -1 else 0
      else 0
  constWeight _ _ _ := 0

/-- 1 × 1 determinant ABP on 2 vertices (depth 1). -/
@[expose] noncomputable def mahajanVinayABPOne (F : Type u) [CommRing F] :
    LayeredABP F (1 * 1) where
  depth := 1
  width _ := 1
  width_zero := rfl
  width_last := rfl
  linWeight _ _ _ _ := 1
  constWeight _ _ _ := 0

theorem numVertices_mahajanVinayABPOne (F : Type u) [CommRing F] :
    (mahajanVinayABPOne F).numVertices = 2 := by
  change ∑ _k : Fin 2, 1 = 2
  simp

theorem computePoly_mahajanVinayABPOne (F : Type u) [CommRing F] :
    (mahajanVinayABPOne F).computePoly = (genericDetMatrix F 1).det := by
  rw [LayeredABP.computePoly_eq]
  have h1 : Fin.last (mahajanVinayABPOne F).depth =
      (⟨0, by change 0 < 1; omega⟩ : Fin (mahajanVinayABPOne F).depth).succ :=
    rfl
  rw [h1, (mahajanVinayABPOne F).pathPoly_succ]
  let v0 : Fin ((mahajanVinayABPOne F).width
      (⟨0, by change 0 < 1; omega⟩ : Fin (mahajanVinayABPOne F).depth).succ) :=
    ⟨0, by simp [mahajanVinayABPOne]⟩
  change (∑ u : Fin ((mahajanVinayABPOne F).width 0),
      (mahajanVinayABPOne F).pathPoly 0 u *
        (mahajanVinayABPOne F).edgePoly ⟨0, by change 0 < 1; omega⟩ u v0) =
    (genericDetMatrix F 1).det
  simp_rw [LayeredABP.pathPoly_zero, one_mul]
  change (∑ u : Fin 1, (mahajanVinayABPOne F).edgePoly ⟨0, by change 0 < 1; omega⟩ u v0) =
    (genericDetMatrix F 1).det
  rw [Fin.sum_univ_one]
  change MvPolynomial.C (0 : F) + ∑ x : Fin (1 * 1), MvPolynomial.C (1 : F) * MvPolynomial.X x =
    (genericDetMatrix F 1).det
  rw [map_zero, zero_add, Finset.sum_eq_single (0 : Fin (1 * 1))]
  · simp only [map_one, one_mul, Matrix.det_fin_one, genericDetMatrix_apply]
    exact congrArg MvPolynomial.X (by decide)
  · intro b _ hb
    exact absurd (Fin.ext (by simp)) hb
  · intro h; exact absurd (Finset.mem_univ _) h

theorem numVertices_mahajanVinayABPGtOne (F : Type u) [CommRing F] {t : ℕ} (ht : 2 ≤ t) :
    (mahajanVinayABPGtOne F t ht).numVertices = 2 + (t - 1) * (t * (t + 1) / 2) := by
  change ∑ k : Fin (t + 1), (if k.val = 0 ∨ k.val = t then 1 else t * (t + 1) / 2) =
    2 + (t - 1) * (t * (t + 1) / 2)
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k = 0 ∨ k = t then 1 else t * (t + 1) / 2) (t + 1)]
  rw [Finset.sum_range_succ]
  have hsplit : ∑ k ∈ Finset.range t, (if k = 0 ∨ k = t then 1 else t * (t + 1) / 2) =
      1 + (t - 1) * (t * (t + 1) / 2) := by
    have hr : Finset.range t = Finset.range ((t - 1) + 1) := congrArg Finset.range (by omega)
    rw [hr, Finset.sum_range_succ']
    simp only [true_or, ↓reduceIte]
    have hcongr : ∀ k ∈ Finset.range (t - 1),
        (if k + 1 = 0 ∨ k + 1 = t then 1 else t * (t + 1) / 2) = t * (t + 1) / 2 := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hne : ¬ (k + 1 = 0 ∨ k + 1 = t) := by omega
      simp only [hne, ↓reduceIte]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, add_comm]
  rw [hsplit]
  simp only [or_true, ↓reduceIte]
  omega

/-! ### Path polynomial of `mahajanVinayABPGtOne` equals clow-sequence determinant sum -/

private def openEdgeProd {R : Type*} [CommRing R] {t : ℕ} (Y : Matrix (Fin t) (Fin t) R) :
    Fin t → List (Fin t) → R
  | _, [] => 1
  | h, v :: rest => Y h v * openEdgeProd Y v rest

private theorem openEdgeProd_append_singleton {R : Type*} [CommRing R] {t : ℕ}
    (Y : Matrix (Fin t) (Fin t) R) (h w : Fin t) (l : List (Fin t)) :
    openEdgeProd Y h (l ++ [w]) =
      openEdgeProd Y h l * Y ((h :: l).getLast (List.cons_ne_nil _ _)) w := by
  induction l generalizing h with
  | nil => simp [openEdgeProd]
  | cons v rest ih =>
    simp only [List.cons_append, openEdgeProd, ih v, List.getLast_cons (List.cons_ne_nil v rest),
      mul_assoc]

private theorem openEdgeProd_mul_close {R : Type*} [CommRing R] {t : ℕ}
    (Y : Matrix (Fin t) (Fin t) R) (c : Clow t) :
    openEdgeProd Y c.head c.tail * Y (c.verts.getLast (List.cons_ne_nil _ _)) c.head =
      edgeListProd Y c.edges := by
  have hgen : ∀ (a b : Fin t) (tl : List (Fin t)),
      openEdgeProd Y a tl * Y ((a :: tl).getLast (List.cons_ne_nil _ _)) b =
        edgeListProd Y ((a :: tl).zip (tl ++ [b])) := by
    intro a b tl
    induction tl generalizing a with
    | nil => simp [openEdgeProd, edgeListProd_eq]
    | cons v rest ih =>
      simp only [openEdgeProd, List.getLast_cons (List.cons_ne_nil v rest), mul_assoc, ih v,
        List.cons_append, List.zip_cons_cons, edgeListProd_eq, List.map_cons, List.prod_cons]
  exact hgen c.head c.head c.tail

private theorem ClowSeqLen.clows_ne_nil {t L : ℕ} (hL : 0 < L) (cs : ClowSeqLen t L) :
    cs.clows ≠ [] := by
  intro h
  have := cs.sum_len
  simp [h] at this
  omega

private def ClowSeqLen.lastClow {t L : ℕ} (hL : 0 < L) (cs : ClowSeqLen t L) : Clow t :=
  cs.clows.getLast (cs.clows_ne_nil hL)

private def ClowSeqLen.lastHead {t L : ℕ} (hL : 0 < L) (cs : ClowSeqLen t L) : Fin t :=
  (cs.lastClow hL).head

private def ClowSeqLen.lastVert {t L : ℕ} (hL : 0 < L) (cs : ClowSeqLen t L) : Fin t :=
  (cs.lastClow hL).verts.getLast (List.cons_ne_nil _ _)

private theorem ClowSeqLen.lastHead_le_lastVert {t L : ℕ} (hL : 0 < L) (cs : ClowSeqLen t L) :
    cs.lastHead hL ≤ cs.lastVert hL := by
  simp only [ClowSeqLen.lastHead, ClowSeqLen.lastVert]
  have hmem : (cs.lastClow hL).verts.getLast (List.cons_ne_nil _ _) ∈ (cs.lastClow hL).verts :=
    List.getLast_mem _
  simp only [Clow.verts_eq, List.mem_cons] at hmem
  rcases hmem with h | h
  · exact le_of_eq h.symm
  · exact ((cs.lastClow hL).head_lt _ h).le

private def ClowSeqLen.openWeight {R : Type*} [CommRing R] {t L : ℕ} (hL : 0 < L)
    (Y : Matrix (Fin t) (Fin t) R) (cs : ClowSeqLen t L) : R :=
  (cs.clows.dropLast.map (Clow.signedWeight Y)).prod *
    openEdgeProd Y (cs.lastClow hL).head (cs.lastClow hL).tail

private theorem ClowSeqLen.openWeight_mul_close {R : Type*} [CommRing R] {t : ℕ} (ht : 0 < t)
    (Y : Matrix (Fin t) (Fin t) R) (cs : ClowSeq t) :
    cs.openWeight ht Y * ((-1 : R) ^ (t + 1) * Y (cs.lastVert ht) (cs.lastHead ht)) =
      cs.weight Y := by
  rw [cs.weight_eq_prod Y, ClowSeqLen.openWeight]
  have hdecomp : cs.clows = cs.clows.dropLast ++ [cs.lastClow ht] :=
    (List.dropLast_append_getLast (cs.clows_ne_nil ht)).symm
  conv_rhs => rw [hdecomp, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, Clow.signedWeight_eq]
  rw [← openEdgeProd_mul_close Y (cs.lastClow ht), pow_succ]
  simp only [ClowSeqLen.lastVert, ClowSeqLen.lastHead]
  ring

private theorem edgePoly_mahajanVinay_layer0 (F : Type u) [CommRing F] {t : ℕ} (ht : 2 ≤ t)
    (v : Fin ((mahajanVinayABPGtOne F t ht).width (⟨0, by omega⟩ : Fin t).succ)) :
    let P := mahajanVinayABPGtOne F t ht
    let Y := genericDetMatrix F t
    let hk1 : ¬ ((⟨0, by omega⟩ : Fin t).succ.val = 0 ∨ (⟨0, by omega⟩ : Fin t).succ.val = t) := by
      simp only [Fin.val_succ]; omega
    let pv := (mvStateEquiv t).symm (v.cast (by simp only [mahajanVinayABPGtOne, hk1, ↓reduceIte]))
    P.edgePoly ⟨0, by change 0 < t; omega⟩
      ⟨0, by simp [P, mahajanVinayABPGtOne]⟩ v =
      if pv.1.1 < pv.1.2 then Y pv.1.1 pv.1.2
      else ∑ h₀ ∈ Finset.univ.filter (fun h₀ : Fin t ↦ h₀ < pv.1.1), (-Y h₀ h₀) := by
  intro P Y hk1 pv
  refine (LayeredABP.edgePoly_eq P ⟨0, by change 0 < t; omega⟩
    ⟨0, by simp [P, mahajanVinayABPGtOne]⟩ v).trans ?_
  simp only [P, mahajanVinayABPGtOne, map_zero, zero_add]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, ↓reduceDIte]
  change (∑ x : Fin t × Fin t,
    MvPolynomial.C (if pv.1.1 < pv.1.2 then if x = (pv.1.1, pv.1.2) then 1 else 0
      else if x.1 = x.2 ∧ x.1 < pv.1.1 then -1 else 0) *
      MvPolynomial.X (finProdFinEquiv x)) = _
  by_cases hlt : pv.1.1 < pv.1.2
  · simp only [hlt, ↓reduceIte]
    rw [Finset.sum_eq_single pv.1]
    · simp [Y, genericDetMatrix_apply]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ pv.1) h
  · simp only [hlt, ↓reduceIte]
    have hbij : (Finset.univ.filter fun p : Fin t × Fin t ↦ p.1 = p.2 ∧ p.1 < pv.1.1) =
        (Finset.univ.filter fun h₀ : Fin t ↦ h₀ < pv.1.1).image (fun h₀ ↦ (h₀, h₀)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨a, h, rfl, rfl⟩
      · rintro ⟨h₀, h, rfl, rfl⟩; exact ⟨rfl, h⟩
    have hcongr : (∑ p : Fin t × Fin t,
        MvPolynomial.C (if p.1 = p.2 ∧ p.1 < pv.1.1 then (-1 : F) else 0) *
          MvPolynomial.X (finProdFinEquiv p)) =
        ∑ p : Fin t × Fin t, if p.1 = p.2 ∧ p.1 < pv.1.1 then -Y p.1 p.2 else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs with h
      · simp [Y, genericDetMatrix_apply]
      · simp
    rw [hcongr]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin t × Fin t ↦ p.1 = p.2 ∧ p.1 < pv.1.1)]
    have hzero : ∑ p ∈ Finset.univ.filter (fun p : Fin t × Fin t ↦ ¬ (p.1 = p.2 ∧ p.1 < pv.1.1)),
        (if p.1 = p.2 ∧ p.1 < pv.1.1 then -Y p.1 p.2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [Finset.mem_filter] at hp
      simp [hp.2]
    rw [hzero, add_zero, hbij, Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).1)]
    refine Finset.sum_congr rfl fun h₀ hh₀ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh₀
    simp [hh₀]

private lemma clow_eq_of_eq {t : ℕ} {c₁ c₂ : Clow t}
    (h₁ : c₁.head = c₂.head) (h₂ : c₁.tail = c₂.tail) : c₁ = c₂ := by
  cases c₁; cases c₂; simp_all

private theorem edgePoly_mahajanVinay_mid (F : Type u) [CommRing F] {t : ℕ} (ht : 2 ≤ t)
    {k : Fin t} (hk0 : k.val ≠ 0) (hklast : k.val + 1 ≠ t)
    (u : Fin ((mahajanVinayABPGtOne F t ht).width k.castSucc))
    (v : Fin ((mahajanVinayABPGtOne F t ht).width k.succ)) :
    let P := mahajanVinayABPGtOne F t ht
    let Y := genericDetMatrix F t
    let hku : ¬ (k.castSucc.val = 0 ∨ k.castSucc.val = t) := by
      simp only [Fin.val_castSucc]; omega
    let hkv : ¬ (k.succ.val = 0 ∨ k.succ.val = t) := by
      simp only [Fin.val_succ]; omega
    let pu := (mvStateEquiv t).symm (u.cast (by simp only [mahajanVinayABPGtOne, hku, ↓reduceIte]))
    let pv := (mvStateEquiv t).symm (v.cast (by simp only [mahajanVinayABPGtOne, hkv, ↓reduceIte]))
    P.edgePoly k u v =
      if pv.1.1 = pu.1.1 ∧ pu.1.1 < pv.1.2 then Y pu.1.2 pv.1.2
      else if pu.1.1 < pv.1.1 ∧ pv.1.1 = pv.1.2 then -Y pu.1.2 pu.1.1
      else 0 := by
  intro P Y hku hkv pu pv
  refine (LayeredABP.edgePoly_eq P k u v).trans ?_
  simp only [P, mahajanVinayABPGtOne, map_zero, zero_add]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, hk0, hklast, ↓reduceDIte]
  have hbase : ∀ a : Fin t × Fin t, (∑ x : Fin t × Fin t,
      MvPolynomial.C (if x = a then (1 : F) else 0) * MvPolynomial.X (finProdFinEquiv x)) =
      Y a.1 a.2 := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp [Y, genericDetMatrix_apply]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hneg : ∀ a : Fin t × Fin t, (∑ x : Fin t × Fin t,
      MvPolynomial.C (if x = a then (-1 : F) else 0) * MvPolynomial.X (finProdFinEquiv x)) =
      -Y a.1 a.2 := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp [Y, genericDetMatrix_apply]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  change (∑ x : Fin t × Fin t,
    MvPolynomial.C (if pv.1.1 = pu.1.1 ∧ pu.1.1 < pv.1.2 then
        if x = (pu.1.2, pv.1.2) then (1 : F) else 0
      else if pu.1.1 < pv.1.1 ∧ pv.1.1 = pv.1.2 then
        if x = (pu.1.2, pu.1.1) then -1 else 0
      else 0) * MvPolynomial.X (finProdFinEquiv x)) = _
  by_cases h1 : pv.1.1 = pu.1.1 ∧ pu.1.1 < pv.1.2
  · have hcongr : (∑ x : Fin t × Fin t,
        MvPolynomial.C (if pv.1.1 = pu.1.1 ∧ pu.1.1 < pv.1.2 then
            if x = (pu.1.2, pv.1.2) then (1 : F) else 0
          else if pu.1.1 < pv.1.1 ∧ pv.1.1 = pv.1.2 then
            if x = (pu.1.2, pu.1.1) then -1 else 0
          else 0) * MvPolynomial.X (finProdFinEquiv x)) =
        ∑ x : Fin t × Fin t,
          MvPolynomial.C (if x = (pu.1.2, pv.1.2) then (1 : F) else 0) *
            MvPolynomial.X (finProdFinEquiv x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> rfl
    rw [hcongr, hbase (pu.1.2, pv.1.2)]
    split_ifs
    rfl
  · by_cases h2 : pu.1.1 < pv.1.1 ∧ pv.1.1 = pv.1.2
    · have hcongr : (∑ x : Fin t × Fin t,
          MvPolynomial.C (if pv.1.1 = pu.1.1 ∧ pu.1.1 < pv.1.2 then
              if x = (pu.1.2, pv.1.2) then (1 : F) else 0
            else if pu.1.1 < pv.1.1 ∧ pv.1.1 = pv.1.2 then
              if x = (pu.1.2, pu.1.1) then -1 else 0
            else 0) * MvPolynomial.X (finProdFinEquiv x)) =
          ∑ x : Fin t × Fin t,
            MvPolynomial.C (if x = (pu.1.2, pu.1.1) then (-1 : F) else 0) *
              MvPolynomial.X (finProdFinEquiv x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> rfl
      rw [hcongr, hneg (pu.1.2, pu.1.1)]
      split_ifs
      rfl
    · have hcongr : (∑ x : Fin t × Fin t,
          MvPolynomial.C (if pv.1.1 = pu.1.1 ∧ pu.1.1 < pv.1.2 then
              if x = (pu.1.2, pv.1.2) then (1 : F) else 0
            else if pu.1.1 < pv.1.1 ∧ pv.1.1 = pv.1.2 then
              if x = (pu.1.2, pu.1.1) then -1 else 0
            else 0) * MvPolynomial.X (finProdFinEquiv x)) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        split_ifs
        simp
      rw [hcongr]
      split_ifs
      rfl

private theorem edgePoly_mahajanVinay_last (F : Type u) [CommRing F] {t : ℕ} (ht : 2 ≤ t)
    (u : Fin ((mahajanVinayABPGtOne F t ht).width (⟨t - 1, by omega⟩ : Fin t).castSucc)) :
    let P := mahajanVinayABPGtOne F t ht
    let Y := genericDetMatrix F t
    let k : Fin t := ⟨t - 1, by omega⟩
    let pu := (mvStateEquiv t).symm (u.cast (by
      simp only [mahajanVinayABPGtOne, Fin.val_castSucc]
      have : ¬ (t - 1 = 0 ∨ t - 1 = t) := by omega
      simp only [this, ↓reduceIte]))
    P.edgePoly k u ⟨0, by
      have hk1 : k.succ.val = 0 ∨ k.succ.val = t := Or.inr (by simp [k]; omega)
      simp only [P, mahajanVinayABPGtOne, hk1, ↓reduceIte]; omega⟩ =
      (-1 : MvPolynomial (Fin (t * t)) F) ^ (t + 1) * Y pu.1.2 pu.1.1 := by
  intro P Y k pu
  refine (LayeredABP.edgePoly_eq P k u _).trans ?_
  simp only [P, mahajanVinayABPGtOne, map_zero, zero_add]
  rw [← Equiv.sum_comp finProdFinEquiv]
  have hk0 : k.val ≠ 0 := by simp only [k]; omega
  have hklast : k.val + 1 = t := by simp only [k]; omega
  simp only [Equiv.symm_apply_apply, hk0, hklast, ↓reduceDIte]
  change (∑ x : Fin t × Fin t,
    MvPolynomial.C (if x = (pu.1.2, pu.1.1) then (-1 : F) ^ (t + 1) else 0) *
      MvPolynomial.X (finProdFinEquiv x)) = _
  rw [Finset.sum_eq_single (pu.1.2, pu.1.1)]
  · simp [Y, genericDetMatrix_apply]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Inductive path-polynomial invariant for `mahajanVinayABPGtOne`: at intermediate layer
`1 ≤ k < t` and vertex `(h, w)`, `pathPoly` equals the sum of `openWeight` over all length-`k + 1`
clow sequences whose last clow has head `h` and last vertex `w`. -/
private theorem pathPoly_mahajanVinayABPGtOne (F : Type u) [CommRing F] {t : ℕ} (ht : 2 ≤ t) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkt : k < t)
      (v : Fin ((mahajanVinayABPGtOne F t ht).width ⟨k, by change k < t + 1; omega⟩)),
      let P := mahajanVinayABPGtOne F t ht
      let Y := genericDetMatrix F t
      let hkv : ¬ (k = 0 ∨ k = t) := by omega
      let pv := (mvStateEquiv t).symm (v.cast (by simp only [mahajanVinayABPGtOne, hkv,
        ↓reduceIte]))
      P.pathPoly ⟨k, by change k < t + 1; omega⟩ v =
        ∑ cs ∈ Finset.univ.filter (fun cs : ClowSeqLen t (k + 1) ↦
            cs.lastHead (Nat.succ_pos k) = pv.1.1 ∧ cs.lastVert (Nat.succ_pos k) = pv.1.2),
          cs.openWeight (Nat.succ_pos k) Y := by
  intro k
  induction k with
  | zero => intro hk1; omega
  | succ m ih =>
    intro _ hmt v P Y hkv pv
    by_cases hm0 : m = 0
    · -- Base case: layer 1 (m = 0)
      subst hm0
      change P.pathPoly ((⟨0, by change 0 < t; omega⟩ : Fin P.depth).succ) v = _
      rw [P.pathPoly_succ]
      rw [Finset.sum_eq_single (⟨0, by simp [P, mahajanVinayABPGtOne]⟩ :
        Fin (P.width (⟨0, by change 0 < t; omega⟩ : Fin P.depth).castSucc))]
      · have hp0 : P.pathPoly (⟨0, by change 0 < t; omega⟩ : Fin P.depth).castSucc
            ⟨0, by simp [P, mahajanVinayABPGtOne]⟩ = 1 := P.pathPoly_zero _
        rw [hp0, one_mul, edgePoly_mahajanVinay_layer0 F ht v]
        split_ifs with hlt
        · -- Single clow [⟨h, [w], _⟩] of length 2
          let c0 : Clow t := ⟨pv.1.1, [pv.1.2], fun x hx ↦ by
            rw [List.mem_singleton] at hx; exact hx ▸ hlt⟩
          let cs0 : ClowSeqLen t 2 := ⟨[c0], by simp, by simp [c0, Clow.len_eq]⟩
          rw [Finset.sum_eq_single cs0]
          · simp [Y, pv, cs0, c0, ClowSeqLen.openWeight, ClowSeqLen.lastClow, openEdgeProd]
            rfl
          · intro cs hcs hne
            exfalso; apply hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
            have hdecomp : cs.clows = cs.clows.dropLast ++ [cs.lastClow (Nat.succ_pos 1)] :=
              (List.dropLast_append_getLast (cs.clows_ne_nil (Nat.succ_pos 1))).symm
            have hlen_sum := cs.sum_len
            rw [hdecomp, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton] at hlen_sum
            -- Since lastHead < lastVert, lastClow.tail ≠ [], so lastClow.len ≥ 2!
            have htl_ne : (cs.lastClow (Nat.succ_pos 1)).tail ≠ [] := by
              intro hemp
              have : cs.lastVert (Nat.succ_pos 1) = cs.lastHead (Nat.succ_pos 1) := by
                simp [ClowSeqLen.lastVert, ClowSeqLen.lastHead, Clow.verts_eq, hemp]
              rw [hcs.1, hcs.2] at this
              exact ne_of_lt hlt this.symm
            have hlast_ge2 : 2 ≤ (cs.lastClow (Nat.succ_pos 1)).len := by
              simp only [Clow.len_eq]
              cases ht_eq : (cs.lastClow (Nat.succ_pos 1)).tail with
              | nil => exact absurd ht_eq htl_ne
              | cons _ _ => simp
            have hdrop_nil : cs.clows.dropLast = [] := by
              cases hdl : cs.clows.dropLast with
              | nil => rfl
              | cons d _ =>
                rw [hdl, List.map_cons, List.sum_cons] at hlen_sum
                have : 1 ≤ d.len := by simp [Clow.len_eq]
                omega
            have htl_len : (cs.lastClow (Nat.succ_pos 1)).tail.length = 1 := by
              rw [hdrop_nil] at hlen_sum
              simp only [List.map_nil, List.sum_nil, zero_add, Clow.len_eq] at hlen_sum
              omega
            cases ht_eq : (cs.lastClow (Nat.succ_pos 1)).tail with
            | nil => exact absurd ht_eq htl_ne
            | cons w' ws =>
              rw [ht_eq] at htl_len
              have hws : ws = [] := List.eq_nil_of_length_eq_zero (by simpa using htl_len)
              subst hws
              have hw' : w' = pv.1.2 := by
                have := hcs.2
                simpa [ClowSeqLen.lastVert, Clow.verts_eq, ht_eq] using this
              subst hw'
              have hlast_eq : cs.lastClow (Nat.succ_pos 1) = c0 := by
                cases hlc : cs.lastClow (Nat.succ_pos 1) with
                | mk hd tl _ =>
                  have hhd : hd = pv.1.1 := by simpa [ClowSeqLen.lastHead, hlc] using hcs.1
                  have htl' : tl = [pv.1.2] := by simpa [hlc] using ht_eq
                  subst hhd; subst htl'; rfl
              cases cs; simp only [ClowSeqLen.mk.injEq, cs0]
              simpa [hdrop_nil, hlast_eq] using hdecomp
          · intro hnot
            exfalso; apply hnot
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            simp only [cs0, c0, ClowSeqLen.lastHead, ClowSeqLen.lastVert, ClowSeqLen.lastClow,
              Clow.verts_eq]
            exact ⟨rfl, rfl⟩
        · -- Two 1-clows [⟨h₀, [], _⟩, ⟨h, [], _⟩] with h₀ < h = w
          have hhw : pv.1.1 = pv.1.2 := le_antisymm pv.2 (not_lt.1 hlt)
          refine Finset.sum_bij
            (fun h₀ hh₀ ↦
              ⟨[⟨h₀, [], fun _ h ↦ absurd h List.not_mem_nil⟩,
                ⟨pv.1.1, [], fun _ h ↦ absurd h List.not_mem_nil⟩],
                by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh₀
                  simp only [List.map_cons, List.map_nil]
                  exact List.pairwise_cons.2 ⟨fun x hx ↦ by
                    rw [List.mem_singleton] at hx; exact hx ▸ hh₀, List.pairwise_singleton _ _⟩,
                by simp [Clow.len_eq]⟩)
            ?_ ?_ ?_ ?_
          · intro h₀ _
            simp [ClowSeqLen.lastHead, ClowSeqLen.lastVert, ClowSeqLen.lastClow, Clow.verts_eq, hhw]
          · intro h₁ _ h₂ _ heq
            have := congrArg
              (fun cs : ClowSeqLen t 2 ↦ (cs.clows.head (cs.clows_ne_nil (Nat.succ_pos 1))).head)
              heq
            simpa using this
          · intro cs hcs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
            have hdecomp := (List.dropLast_append_getLast (cs.clows_ne_nil (Nat.succ_pos 1))).symm
            -- Since lastHead = lastVert, lastClow.tail = [] (otherwise lastVert > lastHead)!
            have htl_nil : (cs.lastClow (Nat.succ_pos 1)).tail = [] := by
              by_contra hne
              have hmem : cs.lastVert (Nat.succ_pos 1) ∈ (cs.lastClow (Nat.succ_pos 1)).tail := by
                simp only [ClowSeqLen.lastVert, Clow.verts_eq]
                rw [List.getLast_cons hne]
                exact List.getLast_mem hne
              have hlt' : cs.lastHead (Nat.succ_pos 1) < cs.lastVert (Nat.succ_pos 1) :=
                (cs.lastClow (Nat.succ_pos 1)).head_lt _ hmem
              rw [hcs.1, hcs.2, hhw] at hlt'
              exact lt_irrefl _ hlt'
            have hlen_sum := cs.sum_len
            rw [hdecomp, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
              at hlen_sum
            have hlast_len : (cs.lastClow (Nat.succ_pos 1)).len = 1 := by
              simp [Clow.len_eq, htl_nil]
            change (List.map Clow.len cs.clows.dropLast).sum +
              (cs.lastClow (Nat.succ_pos 1)).len = _ at hlen_sum
            rw [hlast_len] at hlen_sum
            -- So cs.clows.dropLast has sum_len = 1, hence is a single 1-clow [d]!
            cases hdl : cs.clows.dropLast with
            | nil => simp [hdl] at hlen_sum
            | cons d ds =>
              rw [hdl, List.map_cons, List.sum_cons] at hlen_sum
              have hd_ge1 : 1 ≤ d.len := by simp [Clow.len_eq]
              have hds_nil : ds = [] := by
                cases ds with
                | nil => rfl
                | cons e _ =>
                  simp only [List.map_cons, List.sum_cons] at hlen_sum
                  have : 1 ≤ e.len := by simp [Clow.len_eq]
                  omega
              subst hds_nil
              have hd_tl : d.tail = [] := by
                simp only [List.map_nil, List.sum_nil, add_zero, Clow.len_eq] at hlen_sum
                exact List.eq_nil_of_length_eq_zero (by omega)
              have hd_lt : d.head < pv.1.1 := by
                have hp := cs.heads_strict
                rw [hdecomp, hdl] at hp
                simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                  List.pairwise_cons, List.mem_singleton, forall_eq] at hp
                exact hcs.1 ▸ hp.1
              refine ⟨d.head, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hd_lt⟩, ?_⟩
              have hd_eq : d = ⟨d.head, [], fun _ h ↦ absurd h List.not_mem_nil⟩ := by
                cases d; simp only [Clow.mk.injEq, true_and]; exact hd_tl
              have hl_eq : cs.lastClow (Nat.succ_pos 1) =
                  ⟨pv.1.1, [], fun _ h ↦ absurd h List.not_mem_nil⟩ := by
                cases hlc : cs.lastClow (Nat.succ_pos 1) with
                | mk hd tl _ =>
                  have hhd : hd = pv.1.1 := by simpa [ClowSeqLen.lastHead, hlc] using hcs.1
                  have htl' : tl = [] := by simpa [hlc] using htl_nil
                  subst hhd; subst htl'; rfl
              cases cs
              simp only [ClowSeqLen.mk.injEq]
              simp only [ClowSeqLen.lastClow] at hl_eq
              dsimp only at hdecomp hdl hl_eq
              rw [hdecomp, hdl, hd_eq, hl_eq]
              rfl
          · intro h₀ _
            simp [Y, ClowSeqLen.openWeight, ClowSeqLen.lastClow, Clow.signedWeight_eq,
              Clow.edges_eq, Clow.verts_eq, cycleEdges_cons, edgeListProd_eq, openEdgeProd]
      · intro u _ hu
        exfalso; apply hu
        apply Fin.ext
        have hu0 : u.val < 1 := by
          have hlt' := u.isLt
          change u.val < (if (0 : ℕ) = 0 ∨ 0 = t then 1 else t * (t + 1) / 2) at hlt'
          simp only [true_or, ↓reduceIte] at hlt'
          exact hlt'
        change u.val = 0
        omega
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- Inductive step: m ≥ 1, layer m → m + 1
      have hm1 : 1 ≤ m := by omega
      have hmt' : m < t := by omega
      let k : Fin P.depth := ⟨m, by change m < t; omega⟩
      change P.pathPoly k.succ v = _
      rw [P.pathPoly_succ]
      have hk0 : k.val ≠ 0 := by simp only [k]; omega
      have hklast : k.val + 1 ≠ t := by simp only [k]; omega
      have hku : ¬ (m = 0 ∨ m = t) := by omega
      let eU : Fin (P.width k.castSucc) ≃ {p : Fin t × Fin t // p.1 ≤ p.2} :=
        (finCongr (by
          simp only [P, mahajanVinayABPGtOne, k, Fin.val_castSucc, hku, ↓reduceIte])).trans
          (mvStateEquiv t).symm
      -- Rewrite each summand using IH and edgePoly_mahajanVinay_mid, substituting (eU u) → cs
      have hstep_sum :
          ∑ u : Fin (P.width k.castSucc), P.pathPoly k.castSucc u * P.edgePoly k u v =
          ∑ u : Fin (P.width k.castSucc),
            (∑ cs ∈ Finset.univ.filter (fun cs : ClowSeqLen t (m + 1) ↦
                cs.lastHead (Nat.succ_pos m) = (eU u).1.1 ∧
                cs.lastVert (Nat.succ_pos m) = (eU u).1.2),
              cs.openWeight (Nat.succ_pos m) Y *
                (if pv.1.1 = cs.lastHead (Nat.succ_pos m) ∧
                    cs.lastHead (Nat.succ_pos m) < pv.1.2 then
                  Y (cs.lastVert (Nat.succ_pos m)) pv.1.2
                 else if cs.lastHead (Nat.succ_pos m) < pv.1.1 ∧ pv.1.1 = pv.1.2 then
                  -Y (cs.lastVert (Nat.succ_pos m)) (cs.lastHead (Nat.succ_pos m))
                 else 0)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hpath := ih hm1 hmt' u
        have hedge := edgePoly_mahajanVinay_mid F ht (k := k) hk0 hklast u v
        have hmul : P.pathPoly k.castSucc u * P.edgePoly k u v =
            (∑ cs ∈ Finset.univ.filter (fun cs : ClowSeqLen t (m + 1) ↦
                let pv_u := (mvStateEquiv t).symm (u.cast (by
                  simp only [P, mahajanVinayABPGtOne, k, Fin.val_castSucc, hku, ↓reduceIte]))
                cs.lastHead (Nat.succ_pos m) = pv_u.1.1 ∧
                cs.lastVert (Nat.succ_pos m) = pv_u.1.2),
              cs.openWeight (Nat.succ_pos m) Y) *
              (let pu := (mvStateEquiv t).symm (u.cast (by
                simp only [P, mahajanVinayABPGtOne, k, Fin.val_castSucc, hku, ↓reduceIte]))
               if pv.1.1 = pu.1.1 ∧ pu.1.1 < pv.1.2 then Y pu.1.2 pv.1.2
               else if pu.1.1 < pv.1.1 ∧ pv.1.1 = pv.1.2 then -Y pu.1.2 pu.1.1
               else 0) :=
          congrArg₂ (· * ·) hpath hedge
        rw [hmul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun cs hcs ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
        have hu1 : ((mvStateEquiv t).symm (u.cast (by
            simp only [P, mahajanVinayABPGtOne, k, Fin.val_castSucc, hku, ↓reduceIte]))).1.1 =
            cs.lastHead (Nat.succ_pos m) := hcs.1.symm
        have hu2 : ((mvStateEquiv t).symm (u.cast (by
            simp only [P, mahajanVinayABPGtOne, k, Fin.val_castSucc, hku, ↓reduceIte]))).1.2 =
            cs.lastVert (Nat.succ_pos m) := hcs.2.symm
        simp only [hu1, hu2]
      rw [hstep_sum]
      have hbiUnion :
          Finset.univ.biUnion (fun u : Fin (P.width k.castSucc) ↦
            Finset.univ.filter (fun cs : ClowSeqLen t (m + 1) ↦
              cs.lastHead (Nat.succ_pos m) = (eU u).1.1 ∧
              cs.lastVert (Nat.succ_pos m) = (eU u).1.2)) = Finset.univ := by
        ext cs
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true]
        refine ⟨eU.symm ⟨(cs.lastHead (Nat.succ_pos m), cs.lastVert (Nat.succ_pos m)),
          cs.lastHead_le_lastVert (Nat.succ_pos m)⟩, ?_⟩
        simp
      rw [← Finset.sum_biUnion, hbiUnion]
      · by_cases hlt : pv.1.1 < pv.1.2
        · -- Continue current clow: append pv.1.2 to lastClow.tail
          have hne_hw : pv.1.1 ≠ pv.1.2 := ne_of_lt hlt
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun cs : ClowSeqLen t (m + 1) ↦ cs.lastHead (Nat.succ_pos m) = pv.1.1)]
          have hzero : ∑ cs ∈ Finset.univ.filter
              (fun cs : ClowSeqLen t (m + 1) ↦ ¬ cs.lastHead (Nat.succ_pos m) = pv.1.1),
              cs.openWeight (Nat.succ_pos m) Y *
                (if pv.1.1 = cs.lastHead (Nat.succ_pos m) ∧
                    cs.lastHead (Nat.succ_pos m) < pv.1.2 then
                  Y (cs.lastVert (Nat.succ_pos m)) pv.1.2
                 else if cs.lastHead (Nat.succ_pos m) < pv.1.1 ∧ pv.1.1 = pv.1.2 then
                  -Y (cs.lastVert (Nat.succ_pos m)) (cs.lastHead (Nat.succ_pos m))
                 else 0) = 0 := by
            refine Finset.sum_eq_zero fun cs hcs ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
            have : pv.1.1 ≠ cs.lastHead (Nat.succ_pos m) := Ne.symm hcs
            simp [this, hne_hw]
          rw [hzero, add_zero]
          refine Finset.sum_bij
            (fun cs hcs ↦
              have hhd : (cs.lastClow (Nat.succ_pos m)).head = pv.1.1 := by
                simpa [ClowSeqLen.lastHead] using (Finset.mem_filter.1 hcs).2
              let c := cs.lastClow (Nat.succ_pos m)
              let c' : Clow t := ⟨c.head, c.tail ++ [pv.1.2], fun v hv ↦ by
                simp only [List.mem_append, List.mem_singleton] at hv
                rcases hv with h1 | rfl
                · exact c.head_lt v h1
                · exact hhd.symm ▸ hlt⟩
              ⟨cs.clows.dropLast ++ [c'], by
                have hheads : (cs.clows.dropLast ++ [c']).map Clow.head =
                    cs.clows.map Clow.head := by
                  have hd := List.dropLast_append_getLast (cs.clows_ne_nil (Nat.succ_pos m))
                  conv_rhs => rw [← hd]
                  simp [c', c, ClowSeqLen.lastClow]
                rw [hheads]; exact cs.heads_strict, by
                have hsum := cs.sum_len
                have hd := List.dropLast_append_getLast (cs.clows_ne_nil (Nat.succ_pos m))
                rw [← hd, List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton] at hsum
                simp only [List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton, c', c, ClowSeqLen.lastClow, Clow.len_eq,
                  List.length_append, List.length_singleton]
                simp only [Clow.len_eq] at hsum
                omega⟩)
            ?_ ?_ ?_ ?_
          · intro cs hcs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs ⊢
            simp only [ClowSeqLen.lastHead, ClowSeqLen.lastVert, ClowSeqLen.lastClow,
              Clow.verts_eq, List.getLast_append_singleton, ← List.cons_append]
            exact ⟨hcs, trivial⟩
          · intro cs₁ _ cs₂ _ heq
            have hcl : cs₁.clows.dropLast ++ [⟨(cs₁.lastClow (Nat.succ_pos m)).head,
                (cs₁.lastClow (Nat.succ_pos m)).tail ++ [pv.1.2], _⟩] =
                cs₂.clows.dropLast ++ [⟨(cs₂.lastClow (Nat.succ_pos m)).head,
                (cs₂.lastClow (Nat.succ_pos m)).tail ++ [pv.1.2], _⟩] :=
              congrArg ClowSeqLen.clows heq
            have hsplit := List.append_inj_right' hcl rfl
            have hdrop := List.append_inj_left' hcl rfl
            simp only [List.cons.injEq, and_true, Clow.mk.injEq] at hsplit
            have htl : (cs₁.lastClow (Nat.succ_pos m)).tail =
                (cs₂.lastClow (Nat.succ_pos m)).tail :=
              List.append_inj_left' hsplit.2 rfl
            have hlast : cs₁.lastClow (Nat.succ_pos m) = cs₂.lastClow (Nat.succ_pos m) := by
              cases h1 : cs₁.lastClow (Nat.succ_pos m)
              cases h2 : cs₂.lastClow (Nat.succ_pos m)
              rw [h1, h2] at hsplit htl
              simp only [Clow.mk.injEq]
              exact ⟨hsplit.1, htl⟩
            have hcl_eq : cs₁.clows = cs₂.clows := by
              rw [← List.dropLast_append_getLast (cs₁.clows_ne_nil (Nat.succ_pos m)),
                ← List.dropLast_append_getLast (cs₂.clows_ne_nil (Nat.succ_pos m))]
              exact congrArg₂ (· ++ ·) hdrop (congrArg (fun x ↦ [x]) hlast)
            cases cs₁; cases cs₂; simp only [ClowSeqLen.mk.injEq]; exact hcl_eq
          · intro cs' hcs'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs'
            let c' := cs'.lastClow (Nat.succ_pos (m + 1))
            have htl_ne : c'.tail ≠ [] := by
              intro hemp
              have : cs'.lastVert (Nat.succ_pos (m + 1)) = cs'.lastHead (Nat.succ_pos (m + 1)) := by
                simp [ClowSeqLen.lastVert, ClowSeqLen.lastHead, c', Clow.verts_eq, hemp]
              rw [hcs'.1, hcs'.2] at this
              exact ne_of_lt hlt this.symm
            have hlast_w : c'.tail.getLast htl_ne = pv.1.2 := by
              have := hcs'.2
              simp only [ClowSeqLen.lastVert, c', Clow.verts_eq, List.getLast_cons htl_ne] at this
              exact this
            let c : Clow t := ⟨c'.head, c'.tail.dropLast, fun v hv ↦
              c'.head_lt v (List.mem_of_mem_dropLast hv)⟩
            let cs : ClowSeqLen t (m + 1) := ⟨cs'.clows.dropLast ++ [c], by
              have hheads : (cs'.clows.dropLast ++ [c]).map Clow.head =
                  cs'.clows.map Clow.head := by
                have hd := List.dropLast_append_getLast (cs'.clows_ne_nil (Nat.succ_pos (m + 1)))
                conv_rhs => rw [← hd]
                simp [c, c', ClowSeqLen.lastClow]
              rw [hheads]; exact cs'.heads_strict, by
              have hsum := cs'.sum_len
              have hd := List.dropLast_append_getLast (cs'.clows_ne_nil (Nat.succ_pos (m + 1)))
              rw [← hd, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton] at hsum
              have hlen_tl : c'.tail.dropLast.length + 1 = c'.tail.length := by
                have := congrArg List.length (List.dropLast_append_getLast htl_ne)
                simp only [List.length_append, List.length_singleton] at this
                exact this
              simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
                c, c', ClowSeqLen.lastClow, Clow.len_eq]
              simp only [c', ClowSeqLen.lastClow, Clow.len_eq] at hsum hlen_tl
              omega⟩
            refine ⟨cs, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              simpa [cs, ClowSeqLen.lastHead, ClowSeqLen.lastClow, c, c'] using hcs'.1
            have hd := List.dropLast_append_getLast (cs'.clows_ne_nil (Nat.succ_pos (m + 1)))
            have htl_eq : c.tail ++ [pv.1.2] = c'.tail := by
              rw [← hlast_w]; exact List.dropLast_append_getLast htl_ne
            cases cs'
            simp only [ClowSeqLen.mk.injEq]
            dsimp only at hd htl_eq
            conv_rhs => rw [← hd]
            simp only [cs, ClowSeqLen.lastClow,
              List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
              List.dropLast_singleton, List.append_nil, List.getLast_append_singleton]
            congr 1; congr 1
            exact clow_eq_of_eq rfl (by simpa [c, c', ClowSeqLen.lastClow] using htl_eq)
          · intro cs hcs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
            have hcond : pv.1.1 = cs.lastHead (Nat.succ_pos m) ∧
                cs.lastHead (Nat.succ_pos m) < pv.1.2 := ⟨hcs.symm, hcs.symm ▸ hlt⟩
            simp only [hcond, and_self, ↓reduceIte, ClowSeqLen.openWeight, ClowSeqLen.lastClow,
              List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
              List.append_nil, List.getLast_append_singleton,
              openEdgeProd_append_singleton, ClowSeqLen.lastVert, Clow.verts_eq, mul_assoc]
        · -- Close current clow and open a new 1-clow at pv.1.1 = pv.1.2
          have hhw : pv.1.1 = pv.1.2 := le_antisymm pv.2 (not_lt.1 hlt)
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun cs : ClowSeqLen t (m + 1) ↦ cs.lastHead (Nat.succ_pos m) < pv.1.1)]
          have hzero : ∑ cs ∈ Finset.univ.filter
              (fun cs : ClowSeqLen t (m + 1) ↦ ¬ cs.lastHead (Nat.succ_pos m) < pv.1.1),
              cs.openWeight (Nat.succ_pos m) Y *
                (if pv.1.1 = cs.lastHead (Nat.succ_pos m) ∧
                    cs.lastHead (Nat.succ_pos m) < pv.1.2 then
                  Y (cs.lastVert (Nat.succ_pos m)) pv.1.2
                 else if cs.lastHead (Nat.succ_pos m) < pv.1.1 ∧ pv.1.1 = pv.1.2 then
                  -Y (cs.lastVert (Nat.succ_pos m)) (cs.lastHead (Nat.succ_pos m))
                 else 0) = 0 := by
            refine Finset.sum_eq_zero fun cs hcs ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
            have h1 : ¬ (pv.1.1 = cs.lastHead (Nat.succ_pos m) ∧
                cs.lastHead (Nat.succ_pos m) < pv.1.2) := by
              rintro ⟨heq, hlt'⟩; rw [← heq, hhw] at hlt'; exact lt_irrefl _ hlt'
            simp [h1, hcs]
          rw [hzero, add_zero]
          refine Finset.sum_bij
            (fun cs hcs ↦
              have hlt_hd : cs.lastHead (Nat.succ_pos m) < pv.1.1 := (Finset.mem_filter.1 hcs).2
              let c_new : Clow t := ⟨pv.1.1, [], fun _ h ↦ absurd h List.not_mem_nil⟩
              ⟨cs.clows ++ [c_new], by
                rw [List.map_append, List.map_singleton, List.pairwise_append]
                refine ⟨cs.heads_strict, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
                rw [List.mem_singleton] at hb; subst hb
                -- Every head in cs.clows is ≤ cs.lastHead < pv.1.1!
                have ha_le : a ≤ cs.lastHead (Nat.succ_pos m) := by
                  have hd := List.dropLast_append_getLast (cs.clows_ne_nil (Nat.succ_pos m))
                  have hpw := cs.heads_strict
                  rw [← hd, List.map_append, List.map_singleton, List.pairwise_append] at hpw
                  rw [← hd, List.map_append, List.map_singleton, List.mem_append,
                    List.mem_singleton] at ha
                  rcases ha with ha1 | rfl
                  · exact (hpw.2.2 a ha1 _ List.mem_cons_self).le
                  · exact le_rfl
                exact lt_of_le_of_lt ha_le hlt_hd, by
                simp [List.map_append, List.sum_append, cs.sum_len, c_new, Clow.len_eq]⟩)
            ?_ ?_ ?_ ?_
          · intro cs _
            simp [ClowSeqLen.lastHead, ClowSeqLen.lastVert, ClowSeqLen.lastClow, Clow.verts_eq, hhw]
          · intro cs₁ _ cs₂ _ heq
            have hcl := congrArg ClowSeqLen.clows heq
            have hcl_eq := List.append_inj_left' hcl rfl
            cases cs₁; cases cs₂; simp only [ClowSeqLen.mk.injEq]; exact hcl_eq
          · intro cs' hcs'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs'
            have htl_nil : (cs'.lastClow (Nat.succ_pos (m + 1))).tail = [] := by
              by_contra hne
              have hmem : cs'.lastVert (Nat.succ_pos (m + 1)) ∈
                  (cs'.lastClow (Nat.succ_pos (m + 1))).tail := by
                simp only [ClowSeqLen.lastVert, Clow.verts_eq]
                rw [List.getLast_cons hne]; exact List.getLast_mem hne
              have hlt' : cs'.lastHead (Nat.succ_pos (m + 1)) <
                  cs'.lastVert (Nat.succ_pos (m + 1)) :=
                (cs'.lastClow (Nat.succ_pos (m + 1))).head_lt _ hmem
              rw [hcs'.1, hcs'.2, hhw] at hlt'
              exact lt_irrefl _ hlt'
            have hdecomp := List.dropLast_append_getLast (cs'.clows_ne_nil (Nat.succ_pos (m + 1)))
            have hsum_drop : (cs'.clows.dropLast.map Clow.len).sum = m + 1 := by
              have hsum := cs'.sum_len
              rw [← hdecomp, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton] at hsum
              have hlast_len : (cs'.lastClow (Nat.succ_pos (m + 1))).len = 1 := by
                simp [Clow.len_eq, htl_nil]
              simp only [ClowSeqLen.lastClow] at hlast_len
              omega
            have hpw_drop : (cs'.clows.dropLast.map Clow.head).Pairwise (· < ·) := by
              have hpw := cs'.heads_strict
              rw [← hdecomp, List.map_append, List.pairwise_append] at hpw
              exact hpw.1
            let cs : ClowSeqLen t (m + 1) := ⟨cs'.clows.dropLast, hpw_drop, hsum_drop⟩
            have hlt_last : cs.lastHead (Nat.succ_pos m) < pv.1.1 := by
              have hpw := cs'.heads_strict
              rw [← hdecomp, List.map_append, List.map_singleton, List.pairwise_append] at hpw
              have hmem : cs.lastHead (Nat.succ_pos m) ∈ cs'.clows.dropLast.map Clow.head :=
                List.mem_map.2 ⟨cs.lastClow (Nat.succ_pos m), List.getLast_mem _, rfl⟩
              have := hpw.2.2 _ hmem _ List.mem_cons_self
              simpa [ClowSeqLen.lastHead, ClowSeqLen.lastClow] using hcs'.1 ▸ this
            refine ⟨cs, by simp [hlt_last], ?_⟩
            cases cs'
            simp only [ClowSeqLen.mk.injEq]
            dsimp only at hdecomp
            conv_rhs => rw [← hdecomp]
            congr 1; congr 1
            cases hlc : List.getLast _ _ with
            | mk hd tl _ =>
              have hhd : hd = pv.1.1 := by
                simpa [ClowSeqLen.lastHead, ClowSeqLen.lastClow, hlc] using hcs'.1
              have htl' : tl = [] := by
                simpa [ClowSeqLen.lastClow, hlc] using htl_nil
              subst hhd; subst htl'; rfl
          · intro cs hcs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
            have h1 : ¬ (pv.1.1 = cs.lastHead (Nat.succ_pos m) ∧
                cs.lastHead (Nat.succ_pos m) < pv.1.2) := by
              rintro ⟨heq, hlt'⟩; rw [← heq, hhw] at hlt'; exact lt_irrefl _ hlt'
            have h2 : cs.lastHead (Nat.succ_pos m) < pv.1.1 ∧ pv.1.1 = pv.1.2 := ⟨hcs, hhw⟩
            split_ifs
            simp only [ClowSeqLen.openWeight, ClowSeqLen.lastClow,
              List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
              List.append_nil, List.getLast_append_singleton, openEdgeProd, mul_one]
            have hprod : (cs.clows.map fun c ↦ c.signedWeight Y).prod =
                (cs.clows.dropLast.map fun c ↦ c.signedWeight Y).prod *
                  (cs.lastClow (Nat.succ_pos m)).signedWeight Y := by
              have hd := List.dropLast_append_getLast (cs.clows_ne_nil (Nat.succ_pos m))
              conv_lhs => rw [← hd, List.map_append, List.prod_append, List.map_singleton,
                List.prod_singleton]
              rfl
            rw [hprod, Clow.signedWeight_eq,
              ← openEdgeProd_mul_close Y (cs.lastClow (Nat.succ_pos m))]
            simp only [ClowSeqLen.lastVert, ClowSeqLen.lastHead, ClowSeqLen.lastClow]
            ring
      · intro u₁ _ u₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro cs h₁ h₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        apply hne
        apply eU.injective
        apply Subtype.ext
        exact Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2)

private theorem pathPoly_eq_of_eq {F : Type u} [CommRing F] {ℓ : ℕ}
    (P : LayeredABP F ℓ) {i j : Fin (P.depth + 1)} (hij : i = j)
    (u : Fin (P.width i)) (v : Fin (P.width j)) (huv : u.val = v.val) :
    P.pathPoly i u = P.pathPoly j v := by
  subst hij
  congr
  exact Fin.ext huv

private theorem sum_clowSeqLen_eq {R : Type*} [CommRing R] {t L₁ L₂ : ℕ}
    (h : L₁ = L₂) (h1 : 0 < L₁) (h2 : 0 < L₂)
    (f : ∀ {L}, 0 < L → ClowSeqLen t L → R) :
    ∑ cs : ClowSeqLen t L₁, f h1 cs = ∑ cs : ClowSeqLen t L₂, f h2 cs := by
  subst h
  rfl

/-- **Mahajan–Vinay ABP correctness (`t ≥ 2`)**: the layered ABP `mahajanVinayABPGtOne F t ht`
computes the symbolic `t × t` determinant `(genericDetMatrix F t).det`. -/
theorem computePoly_mahajanVinayABPGtOne (F : Type u) [CommRing F] {t : ℕ} (ht : 2 ≤ t) :
    (mahajanVinayABPGtOne F t ht).computePoly = (genericDetMatrix F t).det := by
  let Y := genericDetMatrix F t
  rw [LayeredABP.computePoly_eq]
  let klast : Fin (mahajanVinayABPGtOne F t ht).depth := ⟨t - 1, by change t - 1 < t; omega⟩
  have hk1 : klast.succ.val = 0 ∨ klast.succ.val = t := Or.inr (by
    simp only [klast, Fin.val_succ]; omega)
  have hlast : Fin.last (mahajanVinayABPGtOne F t ht).depth = klast.succ := by
    apply Fin.ext; change t = (t - 1) + 1; omega
  have hsink_lt : 0 < (mahajanVinayABPGtOne F t ht).width klast.succ := by
    change 0 < (if klast.succ.val = 0 ∨ klast.succ.val = t then 1 else t * (t + 1) / 2)
    simp only [hk1, ↓reduceIte]; omega
  have hsink_eq : (mahajanVinayABPGtOne F t ht).pathPoly
        (Fin.last (mahajanVinayABPGtOne F t ht).depth)
        ⟨0, by rw [(mahajanVinayABPGtOne F t ht).width_last]; exact Nat.zero_lt_one⟩ =
      (mahajanVinayABPGtOne F t ht).pathPoly klast.succ ⟨0, hsink_lt⟩ :=
    pathPoly_eq_of_eq (mahajanVinayABPGtOne F t ht) hlast _ _ rfl
  change (mahajanVinayABPGtOne F t ht).pathPoly
      (Fin.last (mahajanVinayABPGtOne F t ht).depth)
      ⟨0, by rw [(mahajanVinayABPGtOne F t ht).width_last]; exact Nat.zero_lt_one⟩ = Y.det
  rw [hsink_eq, (mahajanVinayABPGtOne F t ht).pathPoly_succ]
  rw [← sum_clowSeq_weight_eq_det Y]
  have hku : ¬ (t - 1 = 0 ∨ t - 1 = t) := by omega
  have hsum_eq :
      ∑ u : Fin ((mahajanVinayABPGtOne F t ht).width klast.castSucc),
        (mahajanVinayABPGtOne F t ht).pathPoly klast.castSucc u *
          (mahajanVinayABPGtOne F t ht).edgePoly klast u ⟨0, hsink_lt⟩ =
      ∑ u : Fin ((mahajanVinayABPGtOne F t ht).width ⟨t - 1, by change t - 1 < t + 1; omega⟩),
        (∑ cs ∈ Finset.univ.filter (fun cs : ClowSeqLen t ((t - 1) + 1) ↦
            let pu := (mvStateEquiv t).symm (u.cast (by
              simp only [mahajanVinayABPGtOne, hku, ↓reduceIte]))
            cs.lastHead (Nat.succ_pos (t - 1)) = pu.1.1 ∧
            cs.lastVert (Nat.succ_pos (t - 1)) = pu.1.2),
          cs.openWeight (Nat.succ_pos (t - 1)) Y *
            ((-1 : MvPolynomial (Fin (t * t)) F) ^ (t + 1) *
              Y (cs.lastVert (Nat.succ_pos (t - 1))) (cs.lastHead (Nat.succ_pos (t - 1))))) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hpath := pathPoly_mahajanVinayABPGtOne F ht (t - 1) (by omega) (by omega) u
    have hedge := edgePoly_mahajanVinay_last F ht u
    have hmul : (mahajanVinayABPGtOne F t ht).pathPoly klast.castSucc u *
        (mahajanVinayABPGtOne F t ht).edgePoly klast u ⟨0, hsink_lt⟩ =
        (∑ cs ∈ Finset.univ.filter (fun cs : ClowSeqLen t ((t - 1) + 1) ↦
            let pu := (mvStateEquiv t).symm (u.cast (by
              simp only [mahajanVinayABPGtOne, klast, Fin.val_castSucc, hku, ↓reduceIte]))
            cs.lastHead (Nat.succ_pos (t - 1)) = pu.1.1 ∧
            cs.lastVert (Nat.succ_pos (t - 1)) = pu.1.2),
          cs.openWeight (Nat.succ_pos (t - 1)) Y) *
          ((-1 : MvPolynomial (Fin (t * t)) F) ^ (t + 1) *
            Y ((mvStateEquiv t).symm (u.cast (by
              simp only [mahajanVinayABPGtOne, klast, Fin.val_castSucc, hku, ↓reduceIte]))).1.2
              ((mvStateEquiv t).symm (u.cast (by
              simp only [mahajanVinayABPGtOne, klast, Fin.val_castSucc, hku, ↓reduceIte]))).1.1) :=
      congrArg₂ (· * ·) hpath hedge
    rw [hmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun cs hcs ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
    rw [hcs.1, hcs.2]
  rw [hsum_eq]
  have ht_eq : (t - 1) + 1 = t := by omega
  let eU : Fin ((mahajanVinayABPGtOne F t ht).width ⟨t - 1, by change t - 1 < t + 1; omega⟩) ≃
      {p : Fin t × Fin t // p.1 ≤ p.2} :=
    (finCongr (by simp only [mahajanVinayABPGtOne, hku, ↓reduceIte])).trans
      (mvStateEquiv t).symm
  rw [← Finset.sum_biUnion]
  · have hbiUnion :
        Finset.univ.biUnion
          (fun u : Fin ((mahajanVinayABPGtOne F t ht).width
              ⟨t - 1, by change t - 1 < t + 1; omega⟩) ↦
            Finset.univ.filter (fun cs : ClowSeqLen t ((t - 1) + 1) ↦
              let pu := (mvStateEquiv t).symm (u.cast (by
                simp only [mahajanVinayABPGtOne, hku, ↓reduceIte]))
              cs.lastHead (Nat.succ_pos (t - 1)) = pu.1.1 ∧
              cs.lastVert (Nat.succ_pos (t - 1)) = pu.1.2)) = Finset.univ := by
      ext cs
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true]
      refine ⟨eU.symm ⟨(cs.lastHead (Nat.succ_pos _), cs.lastVert (Nat.succ_pos _)),
        cs.lastHead_le_lastVert (Nat.succ_pos _)⟩, ?_⟩
      have hpu : (mvStateEquiv t).symm ((eU.symm ⟨(cs.lastHead (Nat.succ_pos _),
          cs.lastVert (Nat.succ_pos _)), cs.lastHead_le_lastVert (Nat.succ_pos _)⟩).cast (by
            simp only [mahajanVinayABPGtOne, hku, ↓reduceIte])) =
          ⟨(cs.lastHead (Nat.succ_pos _), cs.lastVert (Nat.succ_pos _)),
            cs.lastHead_le_lastVert (Nat.succ_pos _)⟩ := by
        exact eU.apply_symm_apply _
      simp [hpu]
    rw [hbiUnion]
    have hsum_cast := sum_clowSeqLen_eq (t := t) ht_eq (Nat.succ_pos (t - 1)) (by omega)
      (fun hL cs ↦ cs.openWeight hL Y *
        ((-1 : MvPolynomial (Fin (t * t)) F) ^ (t + 1) *
          Y (cs.lastVert hL) (cs.lastHead hL)))
    rw [hsum_cast]
    refine Finset.sum_congr rfl fun cs _ ↦ ?_
    exact cs.openWeight_mul_close (by omega) Y
  · intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro cs h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    apply hne
    apply eU.injective
    apply Subtype.ext
    exact Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2)

/-- **Unified Mahajan–Vinay layered ABP** for any `t ≥ 1`: computes `(genericDetMatrix F t).det`
with `numVertices ≤ max 2 (t ^ 3)` (and `≤ t ^ 3` whenever `t ≥ 2`). -/
noncomputable def mahajanVinayABP (F : Type u) [CommRing F] :
    (t : ℕ) → (ht : 1 ≤ t) → LayeredABP F (t * t)
  | 0, ht => absurd ht (by omega)
  | 1, _ => mahajanVinayABPOne F
  | k + 2, _ => mahajanVinayABPGtOne F (k + 2) (by omega)

theorem computePoly_mahajanVinayABP (F : Type u) [CommRing F] (t : ℕ) (ht : 1 ≤ t) :
    (mahajanVinayABP F t ht).computePoly = (genericDetMatrix F t).det := by
  match t, ht with
  | 1, _ => exact computePoly_mahajanVinayABPOne F
  | k + 2, _ => exact computePoly_mahajanVinayABPGtOne F (by omega)

theorem numVertices_mahajanVinayABP_le (F : Type u) [CommRing F] (t : ℕ) (ht : 1 ≤ t) :
    (mahajanVinayABP F t ht).numVertices ≤ max 2 (t ^ 3) := by
  match t, ht with
  | 1, _ =>
    rw [mahajanVinayABP, numVertices_mahajanVinayABPOne]
    omega
  | k + 2, _ =>
    rw [mahajanVinayABP, numVertices_mahajanVinayABPGtOne]
    exact le_trans (mv_vertex_bound (by omega)) (le_max_right _ _)

theorem numVertices_mahajanVinayABP_le_cube (F : Type u) [CommRing F] {t : ℕ} (ht : 2 ≤ t) :
    (mahajanVinayABP F t (by omega)).numVertices ≤ t ^ 3 := by
  match t, ht with
  | k + 2, _ =>
    rw [mahajanVinayABP, numVertices_mahajanVinayABPGtOne]
    exact mv_vertex_bound (by omega)

attribute [nolint defsWithUnderscore]
  mahajanVinayABP mahajanVinayABPGtOne mahajanVinayABPOne mvStateEquiv mvStates

end Papers.lipics_itcs_2026_49

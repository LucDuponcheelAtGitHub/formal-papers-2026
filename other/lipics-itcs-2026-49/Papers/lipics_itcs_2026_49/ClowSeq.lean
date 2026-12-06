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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Clow Sequences and Mahajan–Vinay Sign-Reversing Involution

This file defines clows (`Clow t`), clow sequences (`ClowSeqLen t L`, `ClowSeq t`), their finite
enumeration, and the Mahajan–Vinay sign-reversing, edge-multiset-preserving involution on
non-cycle-cover clow sequences (`sum_nonCycleCover_weight_eq_zero`).
-/

public section

namespace Papers.lipics_itcs_2026_49

open Finset MvPolynomial Matrix

universe u

/-! ### Generic `t × t` matrix over `MvPolynomial (Fin (t * t)) F` -/

/-- The generic `t × t` matrix of variables `Y_{i,j} = X (finProdFinEquiv (i, j))` over `F`. -/
@[expose] noncomputable def genericDetMatrix (F : Type u) [CommSemiring F] (t : ℕ) :
    Matrix (Fin t) (Fin t) (MvPolynomial (Fin (t * t)) F) :=
  Matrix.of fun i j ↦ MvPolynomial.X (finProdFinEquiv (i, j))

theorem genericDetMatrix_apply (F : Type u) [CommSemiring F] (t : ℕ) (i j : Fin t) :
    genericDetMatrix F t i j = MvPolynomial.X (finProdFinEquiv (i, j)) := rfl

/-! ### Clows and clow sequences -/

/-- A clow (closed ordered walk) on `Fin t`: a head vertex `head` together with a list `tail`
of strictly larger vertices `> head`. -/
structure Clow (t : ℕ) where
  /-- Minimum (starting and ending) vertex of the clow. -/
  head : Fin t
  /-- Subsequent vertices visited before returning to `head`. -/
  tail : List (Fin t)
  /-- Every vertex in `tail` is strictly greater than `head`. -/
  head_lt : ∀ v ∈ tail, head < v
deriving DecidableEq

/-- All vertices of a clow in visit order: `head :: tail`. -/
@[expose] def Clow.verts {t : ℕ} (c : Clow t) : List (Fin t) := c.head :: c.tail

theorem Clow.verts_eq {t : ℕ} (c : Clow t) : c.verts = c.head :: c.tail := rfl

/-- Length (number of edges) of a clow. -/
@[expose] def Clow.len {t : ℕ} (c : Clow t) : ℕ := c.tail.length + 1

theorem Clow.len_eq {t : ℕ} (c : Clow t) : c.len = c.tail.length + 1 := rfl

/-- Directed edges traversed along a closed walk `vs`. -/
@[expose] def cycleEdges {α : Type*} : List α → List (α × α)
  | [] => []
  | a :: rest => (a :: rest).zip (rest ++ [a])

theorem cycleEdges_nil {α : Type*} : cycleEdges ([] : List α) = [] := rfl

theorem cycleEdges_cons {α : Type*} (a : α) (rest : List α) :
    cycleEdges (a :: rest) = (a :: rest).zip (rest ++ [a]) := rfl

/-- Directed edges traversed by a clow as a list of pairs `(u, v)`. -/
@[expose] def Clow.edges {t : ℕ} (c : Clow t) : List (Fin t × Fin t) :=
  cycleEdges c.verts

theorem Clow.edges_eq {t : ℕ} (c : Clow t) : c.edges = cycleEdges c.verts := rfl

theorem Clow.length_edges {t : ℕ} (c : Clow t) : c.edges.length = c.len := by
  simp [c.edges_eq, c.verts_eq, cycleEdges, c.len_eq]

/-- Product of matrix entries along a list of edges. -/
@[expose] def edgeListProd {R : Type*} [CommRing R] {t : ℕ} (Y : Matrix (Fin t) (Fin t) R)
    (es : List (Fin t × Fin t)) : R :=
  (es.map fun e ↦ Y e.1 e.2).prod

theorem edgeListProd_eq {R : Type*} [CommRing R] {t : ℕ} (Y : Matrix (Fin t) (Fin t) R)
    (es : List (Fin t × Fin t)) :
    edgeListProd Y es = (es.map fun e ↦ Y e.1 e.2).prod := rfl

theorem edgeListProd_eq_of_perm {R : Type*} [CommRing R] {t : ℕ} (Y : Matrix (Fin t) (Fin t) R)
    {es₁ es₂ : List (Fin t × Fin t)} (h : es₁.Perm es₂) :
    edgeListProd Y es₁ = edgeListProd Y es₂ :=
  (h.map _).prod_eq

theorem edgeListProd_append {R : Type*} [CommRing R] {t : ℕ} (Y : Matrix (Fin t) (Fin t) R)
    (es₁ es₂ : List (Fin t × Fin t)) :
    edgeListProd Y (es₁ ++ es₂) = edgeListProd Y es₁ * edgeListProd Y es₂ := by
  simp [edgeListProd]

/-- Product of matrix entries along the edges of a clow, negated (`-∏ e ∈ c.edges, Y e.1 e.2`). -/
@[expose] def Clow.signedWeight {R : Type*} [CommRing R] {t : ℕ} (Y : Matrix (Fin t) (Fin t) R)
    (c : Clow t) : R :=
  -(edgeListProd Y c.edges)

theorem Clow.signedWeight_eq {R : Type*} [CommRing R] {t : ℕ} (Y : Matrix (Fin t) (Fin t) R)
    (c : Clow t) : c.signedWeight Y = -(edgeListProd Y c.edges) := rfl

/-- A clow sequence of total length `L` on `Fin t`: a list of clows with strictly increasing heads
whose lengths sum to `L`. -/
structure ClowSeqLen (t L : ℕ) where
  /-- List of clows in strictly increasing order of heads. -/
  clows : List (Clow t)
  /-- Heads are strictly increasing. -/
  heads_strict : (clows.map Clow.head).Pairwise (· < ·)
  /-- Sum of clow lengths equals `L`. -/
  sum_len : (clows.map Clow.len).sum = L
deriving DecidableEq

/-- A clow sequence of total length `t` on `Fin t`. -/
abbrev ClowSeq (t : ℕ) := ClowSeqLen t t

/-- All directed edges of a clow sequence. -/
@[expose] def ClowSeqLen.edges {t L : ℕ} (cs : ClowSeqLen t L) : List (Fin t × Fin t) :=
  cs.clows.flatMap Clow.edges

theorem ClowSeqLen.edges_eq {t L : ℕ} (cs : ClowSeqLen t L) :
    cs.edges = cs.clows.flatMap Clow.edges := rfl

/-- All visited vertices of a clow sequence (with multiplicity). -/
@[expose] def ClowSeqLen.verts {t L : ℕ} (cs : ClowSeqLen t L) : List (Fin t) :=
  cs.clows.flatMap Clow.verts

theorem ClowSeqLen.verts_eq {t L : ℕ} (cs : ClowSeqLen t L) :
    cs.verts = cs.clows.flatMap Clow.verts := rfl

theorem ClowSeqLen.length_verts {t L : ℕ} (cs : ClowSeqLen t L) : cs.verts.length = L := by
  rw [ClowSeqLen.verts, List.length_flatMap]
  refine (congrArg List.sum (List.map_congr_left fun c _ ↦ by simp [Clow.verts, Clow.len])).trans
    cs.sum_len

/-- Signed weight of a clow sequence: `(-1)^(t + cs.clows.length) * ∏ e ∈ cs.edges, Y e.1 e.2`. -/
@[expose] def ClowSeq.weight {R : Type*} [CommRing R] {t : ℕ} (Y : Matrix (Fin t) (Fin t) R)
    (cs : ClowSeq t) : R :=
  (-1 : R) ^ (t + cs.clows.length) * edgeListProd Y cs.edges

theorem ClowSeq.weight_eq {R : Type*} [CommRing R] {t : ℕ} (Y : Matrix (Fin t) (Fin t) R)
    (cs : ClowSeq t) :
    cs.weight Y = (-1 : R) ^ (t + cs.clows.length) * edgeListProd Y cs.edges := rfl

theorem ClowSeq.weight_eq_prod {R : Type*} [CommRing R] {t : ℕ} (Y : Matrix (Fin t) (Fin t) R)
    (cs : ClowSeq t) :
    cs.weight Y = (-1 : R) ^ t * (cs.clows.map (Clow.signedWeight Y)).prod := by
  rw [ClowSeq.weight, pow_add, mul_assoc]
  congr 1
  simp only [ClowSeqLen.edges, edgeListProd, List.map_flatMap]
  induction cs.clows with
  | nil => simp
  | cons c l ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, List.flatMap_cons, List.prod_append,
      Clow.signedWeight, edgeListProd, pow_succ]
    rw [← ih]
    ring

/-! ### Finite-type instance for `ClowSeqLen t L` -/

/-- Encoding of `ClowSeqLen t L` as a sequence of `(head, vertex)` pairs of length `L`. -/
def clowSeqLenToCode {t L : ℕ} (cs : ClowSeqLen t L) :
    Fin L → (Fin t × Fin t) := fun k ↦
  let hlist : List (Fin t) := cs.clows.flatMap fun c ↦ List.replicate c.len c.head
  have hlen_h : hlist.length = L := by
    rw [List.length_flatMap]
    exact (congrArg List.sum (List.map_congr_left fun c _ ↦ by simp)).trans cs.sum_len
  (hlist[k.val]'(hlen_h.symm ▸ k.isLt), cs.verts[k.val]'(cs.length_verts.symm ▸ k.isLt))

theorem clowSeqLenToCode_injective {t L : ℕ} :
    Function.Injective (clowSeqLenToCode (t := t) (L := L)) := by
  intro cs₁ cs₂ h
  have hpair_eq :
      (cs₁.clows.flatMap fun c ↦ c.verts.map fun v ↦ (c.head, v)) =
      (cs₂.clows.flatMap fun c ↦ c.verts.map fun v ↦ (c.head, v)) := by
    have hlen : ∀ cs : ClowSeqLen t L,
        (cs.clows.flatMap fun c ↦ c.verts.map fun v ↦ (c.head, v)).length = L := by
      intro cs
      rw [List.length_flatMap]
      exact (congrArg List.sum (List.map_congr_left fun c _ ↦ by simp [Clow.verts, Clow.len])).trans
        cs.sum_len
    apply List.ext_getElem (by rw [hlen, hlen])
    intro i hi₁ hi₂
    have hi : i < L := by rwa [hlen] at hi₁
    have hget : ∀ (cs : ClowSeqLen t L)
        (hi' : i < (cs.clows.flatMap fun c ↦ c.verts.map fun v ↦ (c.head, v)).length),
        (cs.clows.flatMap fun c ↦ c.verts.map fun v ↦ (c.head, v))[i]'hi' =
          clowSeqLenToCode cs ⟨i, hi⟩ := by
      intro cs hi'
      have hzip : (cs.clows.flatMap fun c ↦ List.replicate c.len c.head).zip cs.verts =
          cs.clows.flatMap fun c ↦ c.verts.map fun v ↦ (c.head, v) := by
        rw [ClowSeqLen.verts]
        induction cs.clows with
        | nil => rfl
        | cons c l ih =>
          simp only [List.flatMap_cons]
          have hlen_c : (List.replicate c.len c.head).length = c.verts.length := by
            simp [Clow.verts, Clow.len]
          rw [List.zip_append hlen_c, ih]
          congr 1
          have hrep : ∀ (x : Fin t) (vs : List (Fin t)),
              (List.replicate vs.length x).zip vs = vs.map fun v ↦ (x, v) := by
            intro x vs
            induction vs with
            | nil => rfl
            | cons v vs ihv => simp [List.replicate_succ, ihv]
          have hlen_c' : c.len = c.verts.length := by simp [Clow.verts, Clow.len]
          rw [hlen_c', hrep]
      have hget_zip := List.getElem_of_eq hzip.symm hi'
      rw [hget_zip, List.getElem_zip]
      rfl
    rw [hget cs₁ hi₁, hget cs₂ hi₂]
    exact congrFun h ⟨i, hi⟩
  have hrec : ∀ (l₁ l₂ : List (Clow t)),
      (l₁.map Clow.head).Pairwise (· < ·) →
      (l₂.map Clow.head).Pairwise (· < ·) →
      (l₁.flatMap fun c ↦ c.verts.map fun v ↦ (c.head, v)) =
      (l₂.flatMap fun c ↦ c.verts.map fun v ↦ (c.head, v)) →
      l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ hflat
      cases l₂ with
      | nil => rfl
      | cons c₂ _ => simp [Clow.verts] at hflat
    | cons c₁ t₁ ih =>
      intro l₂ hp₁ hp₂ hflat
      cases l₂ with
      | nil => simp [Clow.verts] at hflat
      | cons c₂ t₂ =>
        simp only [List.map_cons, List.pairwise_cons] at hp₁ hp₂
        simp only [List.flatMap_cons, Clow.verts, List.map_cons, List.cons_append,
          List.cons.injEq] at hflat
        obtain ⟨hh, hrest⟩ := hflat
        have hhead : c₁.head = c₂.head := (Prod.mk.inj hh).1
        have hsplit_eq : ∀ (a : Fin t) (xs ys : List (Fin t)) (R₁ R₂ : List (Fin t × Fin t)),
            (∀ p ∈ R₁, a < p.1) → (∀ p ∈ R₂, a < p.1) →
            (xs.map fun v ↦ (a, v)) ++ R₁ = (ys.map fun v ↦ (a, v)) ++ R₂ →
            xs = ys ∧ R₁ = R₂ := by
          intro a xs
          induction xs with
          | nil =>
            intro ys R₁ R₂ hR₁ hR₂ heq
            cases ys with
            | nil => exact ⟨rfl, heq⟩
            | cons y ys' =>
              simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at heq
              have hmem : (a, y) ∈ R₁ := heq ▸ List.mem_cons_self
              exact absurd (hR₁ (a, y) hmem) (lt_irrefl a)
          | cons x xs' ihx =>
            intro ys R₁ R₂ hR₁ hR₂ heq
            cases ys with
            | nil =>
              simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at heq
              have hmem : (a, x) ∈ R₂ := heq.symm ▸ List.mem_cons_self
              exact absurd (hR₂ (a, x) hmem) (lt_irrefl a)
            | cons y ys' =>
              simp only [List.map_cons, List.cons_append, List.cons.injEq, Prod.mk.injEq] at heq
              obtain ⟨⟨_, hxy⟩, htail⟩ := heq
              obtain ⟨hxs, hR⟩ := ihx ys' R₁ R₂ hR₁ hR₂ htail
              exact ⟨by rw [hxy, hxs], hR⟩
        have hgt₁ : ∀ p ∈ t₁.flatMap (fun c ↦ c.verts.map fun v ↦ (c.head, v)), c₁.head < p.1 := by
          intro p hp
          simp only [List.mem_flatMap, List.mem_map] at hp
          obtain ⟨c, hc, _, _, rfl⟩ := hp
          exact hp₁.1 c.head (List.mem_map_of_mem hc)
        have hgt₂ : ∀ p ∈ t₂.flatMap (fun c ↦ c.verts.map fun v ↦ (c.head, v)), c₁.head < p.1 := by
          intro p hp
          simp only [List.mem_flatMap, List.mem_map] at hp
          obtain ⟨c, hc, _, _, rfl⟩ := hp
          exact hhead ▸ hp₂.1 c.head (List.mem_map_of_mem hc)
        rw [← hhead] at hrest
        obtain ⟨htail, hR⟩ := hsplit_eq c₁.head c₁.tail c₂.tail _ _ hgt₁ hgt₂ hrest
        have hc_eq : c₁ = c₂ := by
          cases c₁; cases c₂
          simp only [Clow.mk.injEq]
          exact ⟨hhead, htail⟩
        rw [hc_eq, ih t₂ hp₁.2 hp₂.2 hR]
  cases cs₁; cases cs₂
  simp only [ClowSeqLen.mk.injEq]
  exact hrec _ _ ‹_› ‹_› hpair_eq

noncomputable instance ClowSeqLen.instFintype (t L : ℕ) : Fintype (ClowSeqLen t L) :=
  Fintype.ofInjective clowSeqLenToCode clowSeqLenToCode_injective

/-! ### Cycle rotation and cycle-edge permutation helpers -/

/-- Rotate a list `vs` so that the first occurrence of `w` moves to the front. -/
private def rotTo {α : Type*} [DecidableEq α] (w : α) (vs : List α) : List α :=
  vs.dropWhile (fun x ↦ decide (x ≠ w)) ++ vs.takeWhile (fun x ↦ decide (x ≠ w))

private theorem rotTo_perm {α : Type*} [DecidableEq α] (w : α) (vs : List α) :
    (rotTo w vs).Perm vs := by
  unfold rotTo
  exact (List.perm_append_comm).trans (by rw [List.takeWhile_append_dropWhile])

private theorem takeWhile_ne_append_cons {α : Type*} [DecidableEq α] {w : α} {A B : List α}
    (hw : w ∉ A) :
    (A ++ w :: B).takeWhile (fun x ↦ decide (x ≠ w)) = A := by
  induction A with
  | nil => simp
  | cons a A' ih =>
    have ha : a ≠ w := fun h ↦ hw (h ▸ List.mem_cons_self)
    have hw' : w ∉ A' := fun h ↦ hw (List.mem_cons_of_mem a h)
    simp only [List.cons_append, List.takeWhile_cons, decide_eq_true ha, ↓reduceIte, ih hw']

private theorem dropWhile_ne_append_cons {α : Type*} [DecidableEq α] {w : α} {A B : List α}
    (hw : w ∉ A) :
    (A ++ w :: B).dropWhile (fun x ↦ decide (x ≠ w)) = w :: B := by
  induction A with
  | nil => simp
  | cons a A' ih =>
    have ha : a ≠ w := fun h ↦ hw (h ▸ List.mem_cons_self)
    have hw' : w ∉ A' := fun h ↦ hw (List.mem_cons_of_mem a h)
    simp only [List.cons_append, List.dropWhile_cons, decide_eq_true ha, ↓reduceIte, ih hw']

private theorem rotTo_eq_of_split {α : Type*} [DecidableEq α] {w : α} {A B : List α}
    (hw : w ∉ A) :
    rotTo w (A ++ w :: B) = w :: (B ++ A) := by
  unfold rotTo
  rw [dropWhile_ne_append_cons hw, takeWhile_ne_append_cons hw, List.cons_append]

private theorem rotTo_cons_self {α : Type*} [DecidableEq α] (w : α) (B : List α) :
    rotTo w (w :: B) = w :: B := by
  simpa using rotTo_eq_of_split (A := []) (B := B) List.not_mem_nil

private theorem rotTo_rotTo_of_nodup {α : Type*} [DecidableEq α] {vs : List α}
    (hnd : vs.Nodup) {w₁ w₂ : α} (hw₁ : w₁ ∈ vs) (hw₂ : w₂ ∈ vs) :
    rotTo w₂ (rotTo w₁ vs) = rotTo w₂ vs := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hw₁
  have hndAB : (A ++ w₁ :: B).Nodup := hnd
  rw [List.nodup_append] at hndAB
  obtain ⟨hndA, hndB, hdisj⟩ := hndAB
  rw [List.nodup_cons] at hndB
  have hw₁A : w₁ ∉ A := fun h ↦ hdisj w₁ h w₁ List.mem_cons_self rfl
  rw [rotTo_eq_of_split hw₁A]
  simp only [List.mem_append, List.mem_cons] at hw₂
  rcases hw₂ with hw₂A | rfl | hw₂B
  · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hw₂A
    rw [List.nodup_append] at hndA
    have hw₂A₁ : w₂ ∉ A₁ := fun h ↦ hndA.2.2 w₂ h w₂ List.mem_cons_self rfl
    have hw₂B : w₂ ∉ w₁ :: B := fun h ↦ hdisj w₂ hw₂A w₂ h rfl
    have hnot : w₂ ∉ (w₁ :: B) ++ A₁ := by
      rw [List.mem_append]; exact fun h ↦ Or.elim h hw₂B hw₂A₁
    have h1 : w₁ :: (B ++ (A₁ ++ w₂ :: A₂)) = ((w₁ :: B) ++ A₁) ++ w₂ :: A₂ := by simp
    have h2 : (A₁ ++ w₂ :: A₂) ++ w₁ :: B = A₁ ++ w₂ :: (A₂ ++ w₁ :: B) := by simp
    rw [h1, rotTo_eq_of_split hnot, h2, rotTo_eq_of_split hw₂A₁]
    simp
  · rw [rotTo_cons_self, rotTo_eq_of_split hw₁A]
  · obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hw₂B
    rw [List.nodup_append] at hndB
    have hw₂B₁ : w₂ ∉ B₁ := fun h ↦ hndB.2.2.2 w₂ h w₂ List.mem_cons_self rfl
    have hw₂ne : w₂ ≠ w₁ := fun h ↦ hndB.1 (h ▸ hw₂B)
    have hw₂A : w₂ ∉ A := fun h ↦ hdisj w₂ h w₂ (List.mem_cons_of_mem w₁ hw₂B) rfl
    have h1 : w₁ :: ((B₁ ++ w₂ :: B₂) ++ A) = (w₁ :: B₁) ++ w₂ :: (B₂ ++ A) := by simp
    have h2 : A ++ w₁ :: (B₁ ++ w₂ :: B₂) = (A ++ w₁ :: B₁) ++ w₂ :: B₂ := by simp
    have hnot1 : w₂ ∉ w₁ :: B₁ := by simp [hw₂ne, hw₂B₁]
    have hnot2 : w₂ ∉ A ++ w₁ :: B₁ := by simp [hw₂A, hw₂ne, hw₂B₁]
    rw [h1, rotTo_eq_of_split hnot1, h2, rotTo_eq_of_split hnot2]
    simp

private theorem cycleEdges_append_comm {α : Type*} (A B : List α) :
    (cycleEdges (A ++ B)).Perm (cycleEdges (B ++ A)) := by
  cases A with
  | nil => simp
  | cons a A' =>
    cases B with
    | nil => simp
    | cons b B' =>
      have h1 : cycleEdges ((a :: A') ++ (b :: B')) =
          (a :: A').zip (A' ++ [b]) ++ (b :: B').zip (B' ++ [a]) := by
        simp only [List.cons_append, cycleEdges]
        have hlen : (a :: A').length = (A' ++ [b]).length := by simp
        have hL : (a :: A') ++ (b :: B') = a :: (A' ++ b :: B') := rfl
        have hR : (A' ++ [b]) ++ (B' ++ [a]) = (A' ++ b :: B') ++ [a] := by simp
        rw [← hL, ← hR, List.zip_append hlen]
      have h2 : cycleEdges ((b :: B') ++ (a :: A')) =
          (b :: B').zip (B' ++ [a]) ++ (a :: A').zip (A' ++ [b]) := by
        simp only [List.cons_append, cycleEdges]
        have hlen : (b :: B').length = (B' ++ [a]).length := by simp
        have hL : (b :: B') ++ (a :: A') = b :: (B' ++ a :: A') := rfl
        have hR : (B' ++ [a]) ++ (A' ++ [b]) = (B' ++ a :: A') ++ [b] := by simp
        rw [← hL, ← hR, List.zip_append hlen]
      rw [h1, h2]
      exact List.perm_append_comm

private theorem cycleEdges_rotTo_perm {α : Type*} [DecidableEq α] (w : α) (vs : List α) :
    (cycleEdges (rotTo w vs)).Perm (cycleEdges vs) := by
  unfold rotTo
  refine (cycleEdges_append_comm _ _).trans ?_
  rw [List.takeWhile_append_dropWhile]

/-- Splicing a closed walk `w :: R` into a walk at an occurrence of `w` preserves the multiset
of directed edges! -/
private theorem cycleEdges_splice_perm {α : Type*} (h w : α) (P R Q : List α) :
    (cycleEdges (h :: (P ++ (w :: R) ++ (w :: Q)))).Perm
      (cycleEdges (h :: (P ++ (w :: Q))) ++ cycleEdges (w :: R)) := by
  have h1 : cycleEdges (h :: (P ++ (w :: R) ++ (w :: Q))) =
      (h :: P).zip (P ++ [w]) ++ ((w :: R).zip (R ++ [w]) ++ (w :: Q).zip (Q ++ [h])) := by
    have hlen₁ : (h :: P).length = (P ++ [w]).length := by simp
    have hlen₂ : (w :: R).length = (R ++ [w]).length := by simp
    have hL : h :: (P ++ (w :: R) ++ (w :: Q)) = (h :: P) ++ ((w :: R) ++ (w :: Q)) := by simp
    have hR : (P ++ (w :: R) ++ (w :: Q)) ++ [h] =
        (P ++ [w]) ++ ((R ++ [w]) ++ (Q ++ [h])) := by simp
    simp only [cycleEdges]
    rw [hL, hR, List.zip_append hlen₁, List.zip_append hlen₂]
  have h2 : cycleEdges (h :: (P ++ (w :: Q))) =
      (h :: P).zip (P ++ [w]) ++ (w :: Q).zip (Q ++ [h]) := by
    have hlen₁ : (h :: P).length = (P ++ [w]).length := by simp
    have hL : h :: (P ++ (w :: Q)) = (h :: P) ++ (w :: Q) := by simp
    have hR : (P ++ (w :: Q)) ++ [h] = (P ++ [w]) ++ (Q ++ [h]) := by simp
    simp only [cycleEdges]
    rw [hL, hR, List.zip_append hlen₁]
  rw [h1, h2]
  simp only [cycleEdges]
  exact (List.Perm.append_left _ List.perm_append_comm).trans (by rw [List.append_assoc])

/-- Minimum element of a nonempty list in `Fin t`. -/
private def listMin {t : ℕ} : (vs : List (Fin t)) → vs ≠ [] → Fin t
  | [x], _ => x
  | x :: y :: rest, _ => min x (listMin (y :: rest) (List.cons_ne_nil _ _))

private theorem listMin_mem {t : ℕ} : ∀ (vs : List (Fin t)) (hne : vs ≠ []),
    listMin vs hne ∈ vs
  | [], hne => absurd rfl hne
  | [x], _ => List.mem_singleton_self x
  | x :: y :: rest, _ => by
    simp only [listMin]
    rcases min_cases x (listMin (y :: rest) (List.cons_ne_nil _ _)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact List.mem_cons_self
    · rw [h]; exact List.mem_cons_of_mem x (listMin_mem (y :: rest) (List.cons_ne_nil _ _))

private theorem listMin_le {t : ℕ} : ∀ (vs : List (Fin t)) (hne : vs ≠ []) (v : Fin t),
    v ∈ vs → listMin vs hne ≤ v
  | [], hne, _, _ => absurd rfl hne
  | [x], _, v, hv => by
    rw [List.mem_singleton] at hv; subst hv; exact le_rfl
  | x :: y :: rest, _, v, hv => by
    simp only [listMin]
    rcases List.mem_cons.1 hv with rfl | hv'
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (listMin_le (y :: rest) (List.cons_ne_nil _ _) v hv')

/-- Construct a simple-cycle `Clow t` from a nonempty nodup list of vertices `vs` by rotating it
to start at its minimum element. -/
private def mkCycleClow {t : ℕ} (vs : List (Fin t)) (hne : vs ≠ []) (hnd : vs.Nodup) : Clow t :=
  let m := listMin vs hne
  let r := rotTo m vs
  have hm : m ∈ vs := listMin_mem vs hne
  have hr_eq : ∃ tail, r = m :: tail := by
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hm
    have hnd' : (A ++ m :: B).Nodup := hAB ▸ hnd
    rw [List.nodup_append] at hnd'
    have hmA : m ∉ A := fun h ↦ hnd'.2.2 m h m List.mem_cons_self rfl
    exact ⟨B ++ A, by simp only [r, hAB, rotTo_eq_of_split hmA]⟩
  ⟨m, r.tail, by
    intro v hv
    have hrnd : r.Nodup := (rotTo_perm m vs).nodup_iff.2 hnd
    obtain ⟨tail, htail⟩ := hr_eq
    rw [htail] at hrnd hv
    simp only [List.tail_cons] at hv
    have hne_mv : v ≠ m := fun h ↦ (List.nodup_cons.1 hrnd).1 (h ▸ hv)
    have hv_r : v ∈ r := by rw [htail]; exact List.mem_cons_of_mem m hv
    have hv_vs : v ∈ vs := (rotTo_perm m vs).mem_iff.1 hv_r
    exact lt_of_le_of_ne (listMin_le vs hne v hv_vs) hne_mv.symm⟩

private theorem mkCycleClow_verts {t : ℕ} (vs : List (Fin t)) (hne : vs ≠ []) (hnd : vs.Nodup) :
    (mkCycleClow vs hne hnd).verts = rotTo (listMin vs hne) vs := by
  set m := listMin vs hne
  have hm : m ∈ vs := listMin_mem vs hne
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hm
  have hnd' : (A ++ m :: B).Nodup := hAB ▸ hnd
  rw [List.nodup_append] at hnd'
  have hmA : m ∉ A := fun h ↦ hnd'.2.2 _ h _ List.mem_cons_self rfl
  have hrot : rotTo m vs = m :: (B ++ A) := by rw [hAB, rotTo_eq_of_split hmA]
  simp only [mkCycleClow, Clow.verts, m, hrot, List.tail_cons]

private theorem mkCycleClow_of_clow {t : ℕ} (c : Clow t) (w : Fin t) (hw : w ∈ c.verts)
    (hnd : c.verts.Nodup) :
    mkCycleClow (rotTo w c.verts)
      (by
        intro h
        have hlen := (rotTo_perm w c.verts).length_eq
        rw [h] at hlen
        simp [Clow.verts] at hlen)
      ((rotTo_perm w c.verts).nodup_iff.2 hnd) = c := by
  set vs := rotTo w c.verts
  have hne : vs ≠ [] := by
    intro h
    have hlen := (rotTo_perm w c.verts).length_eq
    rw [show rotTo w c.verts = [] from h] at hlen
    simp [Clow.verts] at hlen
  have hnd_vs : vs.Nodup := (rotTo_perm w c.verts).nodup_iff.2 hnd
  have hmin : listMin vs hne = c.head := by
    apply le_antisymm
    · exact listMin_le vs hne c.head ((rotTo_perm w c.verts).mem_iff.2 (by simp [Clow.verts]))
    · have hmem : listMin vs hne ∈ c.verts :=
        (rotTo_perm w c.verts).mem_iff.1 (listMin_mem vs hne)
      simp only [Clow.verts, List.mem_cons] at hmem
      rcases hmem with h | h
      · exact le_of_eq h.symm
      · exact (c.head_lt _ h).le
  have hverts : (mkCycleClow vs hne hnd_vs).verts = c.verts := by
    rw [mkCycleClow_verts, hmin]
    have h1 := rotTo_rotTo_of_nodup hnd hw (by simp [Clow.verts] : c.head ∈ c.verts)
    rw [h1]
    exact rotTo_cons_self c.head c.tail
  cases c with
  | mk h tl hlt =>
    cases hmk_eq : mkCycleClow vs hne hnd_vs with
    | mk h' tl' hlt' =>
      rw [hmk_eq] at hverts
      simp only [Clow.verts, List.cons.injEq] at hverts
      rcases hverts with ⟨rfl, rfl⟩
      rfl

/-! ### Sorted list insertion & removal of clows -/

private def insertClow {t : ℕ} (c : Clow t) : List (Clow t) → List (Clow t)
  | [] => [c]
  | d :: rest => if c.head < d.head then c :: d :: rest else d :: insertClow c rest

private theorem insertClow_perm {t : ℕ} (c : Clow t) (l : List (Clow t)) :
    (insertClow c l).Perm (c :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons d rest ih =>
    simp only [insertClow]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons d ih).trans (List.Perm.swap c d rest)

private theorem insertClow_heads_strict {t : ℕ} {c : Clow t} {l : List (Clow t)}
    (hl : (l.map Clow.head).Pairwise (· < ·)) (hdisj : ∀ d ∈ l, c.head ≠ d.head) :
    ((insertClow c l).map Clow.head).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertClow]
  | cons d rest ih =>
    simp only [List.map_cons, List.pairwise_cons] at hl
    simp only [insertClow]
    split_ifs with hlt
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, hl.1, hl.2⟩
      intro x hx
      simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨e, he, rfl⟩
      · exact hlt
      · exact lt_trans hlt (hl.1 e.head (List.mem_map_of_mem he))
    · simp only [List.map_cons, List.pairwise_cons]
      have hgt : d.head < c.head :=
        lt_of_le_of_ne (not_lt.1 hlt) (hdisj d List.mem_cons_self).symm
      refine ⟨?_, ih hl.2 (fun e he ↦ hdisj e (List.mem_cons_of_mem d he))⟩
      intro x hx
      have hx' : x ∈ (c :: rest).map Clow.head :=
        ((insertClow_perm c rest).map Clow.head).mem_iff.1 hx
      simp only [List.map_cons, List.mem_cons] at hx'
      rcases hx' with rfl | hxr
      · exact hgt
      · exact hl.1 x hxr

private def removeClowWith {t : ℕ} (w : Fin t) : List (Clow t) → Option (Clow t × List (Clow t))
  | [] => none
  | d :: rest =>
    if w ∈ d.verts then some (d, rest)
    else (removeClowWith w rest).map fun p ↦ (p.1, d :: p.2)

private theorem removeClowWith_mem {t : ℕ} {w : Fin t} :
    ∀ {l : List (Clow t)} {p : Clow t × List (Clow t)},
      removeClowWith w l = some p → p.1 ∈ l
  | [], _, h => by simp [removeClowWith] at h
  | a :: as, p, h => by
    simp only [removeClowWith] at h
    split_ifs at h with hwa
    · simp only [Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · cases hopt : removeClowWith w as with
      | none => simp [hopt] at h
      | some q =>
        simp only [hopt, Option.map_some, Option.some.injEq] at h
        subst h
        exact List.mem_cons_of_mem a (removeClowWith_mem (p := q) hopt)

private theorem removeClowWith_some_of_mem {t : ℕ} {w : Fin t} {l : List (Clow t)}
    (hw : w ∈ l.flatMap Clow.verts) :
    ∃ d rest', removeClowWith w l = some (d, rest') ∧
      w ∈ d.verts ∧ l.Perm (d :: rest') ∧
      ((l.map Clow.head).Pairwise (· < ·) → (rest'.map Clow.head).Pairwise (· < ·)) := by
  induction l with
  | nil => simp at hw
  | cons c rest ih =>
    simp only [List.flatMap_cons, List.mem_append] at hw
    by_cases hwc : w ∈ c.verts
    · refine ⟨c, rest, by simp [removeClowWith, hwc], hwc, List.Perm.refl _, fun h ↦ ?_⟩
      simp only [List.map_cons, List.pairwise_cons] at h
      exact h.2
    · have hwrest : w ∈ rest.flatMap Clow.verts := hw.resolve_left hwc
      obtain ⟨d, rest', hrem, hwd, hperm, hpw⟩ := ih hwrest
      refine ⟨d, c :: rest', by simp [removeClowWith, hwc, hrem], hwd,
        (List.Perm.cons c hperm).trans (List.Perm.swap d c rest'), fun h ↦ ?_⟩
      simp only [List.map_cons, List.pairwise_cons] at h ⊢
      refine ⟨fun x hx ↦ h.1 x ?_, hpw h.2⟩
      exact (hperm.map Clow.head).mem_iff.2 (List.mem_cons_of_mem d.head hx)

private theorem removeClowWith_insertClow {t : ℕ} {w : Fin t} {c : Clow t} {l : List (Clow t)}
    (hwc : w ∈ c.verts) (hwl : w ∉ l.flatMap Clow.verts) :
    removeClowWith w (insertClow c l) = some (c, l) := by
  induction l with
  | nil => simp [insertClow, removeClowWith, hwc]
  | cons d rest ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at hwl
    simp only [insertClow]
    split_ifs
    · simp [removeClowWith, hwc]
    · simp [removeClowWith, hwl.1, ih hwl.2]

private theorem insertClow_removeClowWith {t : ℕ} {w : Fin t} {l : List (Clow t)}
    (hl : (l.map Clow.head).Pairwise (· < ·))
    {d : Clow t} {rest' : List (Clow t)}
    (hrem : removeClowWith w l = some (d, rest')) :
    insertClow d rest' = l := by
  induction l generalizing rest' with
  | nil => simp [removeClowWith] at hrem
  | cons c rest ih =>
    simp only [List.map_cons, List.pairwise_cons] at hl
    simp only [removeClowWith] at hrem
    split_ifs at hrem with hwc
    · simp only [Option.some.injEq, Prod.mk.injEq] at hrem
      obtain ⟨rfl, rfl⟩ := hrem
      cases rest with
      | nil => rfl
      | cons e rest₂ =>
        simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at hl
        simp [insertClow, hl.1.1]
    · cases hopt : removeClowWith w rest with
      | none => simp [hopt] at hrem
      | some p =>
        simp only [hopt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrem
        obtain ⟨rfl, rfl⟩ := hrem
        have hp_mem : p.1 ∈ rest := removeClowWith_mem hopt
        have hlt : c.head < p.1.head := hl.1 p.1.head (List.mem_map_of_mem hp_mem)
        have hnotlt : ¬ p.1.head < c.head := not_lt.2 hlt.le
        simp only [insertClow, hnotlt, ↓reduceIte]
        rw [ih hl.2 hopt]

/-! ### First-event scanner and sign-reversing involution on non-cycle-cover clow sequences -/

/-- Outcome of scanning `c.tail` from left to right against `restVerts`:
- `hitSelf pre₁ w pre₂ rem'`: first duplicate is `w ∈ pre` with `pre = pre₁ ++ w :: pre₂`
- `hitRest pre w rem'`: first duplicate is `w ∈ restVerts` with `w ∉ pre`
- `noEvent`: `c.tail` has no duplicates and is disjoint from `restVerts` -/
private inductive FirstEventResult (t : ℕ) where
  | hitSelf (pre₁ : List (Fin t)) (w : Fin t) (pre₂ rem' : List (Fin t))
  | hitRest (pre : List (Fin t)) (w : Fin t) (rem' : List (Fin t))
  | noEvent

private def scanFirstEvent {t : ℕ} (restVerts : List (Fin t)) :
    List (Fin t) → List (Fin t) → FirstEventResult t
  | _, [] => .noEvent
  | pre, w :: rem' =>
    if w ∈ pre then
      .hitSelf (pre.takeWhile (fun x ↦ decide (x ≠ w))) w
        (pre.dropWhile (fun x ↦ decide (x ≠ w))).tail rem'
    else if w ∈ restVerts then
      .hitRest pre w rem'
    else
      scanFirstEvent restVerts (pre ++ [w]) rem'

private theorem scanFirstEvent_append_prefix {t : ℕ} {restVerts : List (Fin t)} :
    ∀ (A pre rem : List (Fin t)),
      (pre ++ A).Nodup → (∀ x ∈ A, x ∉ restVerts) →
      scanFirstEvent restVerts pre (A ++ rem) = scanFirstEvent restVerts (pre ++ A) rem := by
  intro A
  induction A with
  | nil => intro pre rem _ _; simp
  | cons a A' ih =>
    intro pre rem hnd hdisj
    have ha_pre : a ∉ pre := by
      rw [List.nodup_append] at hnd
      exact fun h ↦ hnd.2.2 a h a List.mem_cons_self rfl
    have ha_rest : a ∉ restVerts := hdisj a List.mem_cons_self
    simp only [List.cons_append, scanFirstEvent, ha_pre, ha_rest, ↓reduceIte]
    have hnd' : ((pre ++ [a]) ++ A').Nodup := by simpa [List.append_assoc] using hnd
    have hdisj' : ∀ x ∈ A', x ∉ restVerts := fun x hx ↦ hdisj x (List.mem_cons_of_mem a hx)
    simpa [List.append_assoc] using ih (pre ++ [a]) rem hnd' hdisj'

private theorem takeWhile_dropWhile_eq_of_mem_nodup {α : Type*} [DecidableEq α] {pre : List α}
    {w : α} (hnd : pre.Nodup) (hw : w ∈ pre) :
    pre = pre.takeWhile (fun x ↦ decide (x ≠ w)) ++
      w :: (pre.dropWhile (fun x ↦ decide (x ≠ w))).tail ∧
    w ∉ pre.takeWhile (fun x ↦ decide (x ≠ w)) := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hw
  rw [List.nodup_append] at hnd
  have hwA : w ∉ A := fun h ↦ hnd.2.2 w h w List.mem_cons_self rfl
  rw [takeWhile_ne_append_cons hwA, dropWhile_ne_append_cons hwA]
  exact ⟨rfl, hwA⟩

private theorem scanFirstEvent_spec {t : ℕ} {restVerts : List (Fin t)} :
    ∀ (pre rem : List (Fin t)),
      pre.Nodup → (∀ x ∈ pre, x ∉ restVerts) →
      match scanFirstEvent restVerts pre rem with
      | .hitSelf pre₁ w pre₂ rem' =>
        pre ++ rem = pre₁ ++ (w :: pre₂) ++ (w :: rem') ∧
        (pre₁ ++ (w :: pre₂)).Nodup ∧
        (∀ x ∈ pre₁ ++ (w :: pre₂), x ∉ restVerts)
      | .hitRest pre' w rem' =>
        pre ++ rem = pre' ++ (w :: rem') ∧
        pre'.Nodup ∧ w ∉ pre' ∧ w ∈ restVerts ∧
        (∀ x ∈ pre', x ∉ restVerts)
      | .noEvent =>
        (pre ++ rem).Nodup ∧ ∀ x ∈ pre ++ rem, x ∉ restVerts := by
  intro pre rem
  induction rem generalizing pre with
  | nil =>
    intro hnd hdisj
    simpa [scanFirstEvent] using ⟨hnd, hdisj⟩
  | cons w rem' ih =>
    intro hnd hdisj
    simp only [scanFirstEvent]
    split_ifs with hwpre hwrest
    · obtain ⟨hsplit, _⟩ := takeWhile_dropWhile_eq_of_mem_nodup hnd hwpre
      refine ⟨?_, by rw [← hsplit]; exact hnd, by rw [← hsplit]; exact hdisj⟩
      conv_lhs => rw [hsplit]
    · exact ⟨rfl, hnd, hwpre, hwrest, hdisj⟩
    · have hnd' : (pre ++ [w]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton w, fun a ha b hb heq ↦ by
          rw [List.mem_singleton] at hb; subst hb; subst heq; exact hwpre ha⟩
      have hdisj' : ∀ x ∈ pre ++ [w], x ∉ restVerts := by
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hdisj x hx
        · exact hwrest
      have hrec := ih (pre ++ [w]) hnd' hdisj'
      simpa [List.append_assoc] using hrec

/-- Local involution step on `(c, rest)` when `rest` is a simple-cycle suffix and `c :: rest` is
not a cycle cover. -/
private def stepInvol {t : ℕ} (c : Clow t) (rest : List (Clow t)) : List (Clow t) :=
  let restVerts := rest.flatMap Clow.verts
  match scanFirstEvent restVerts [] c.tail with
  | .hitSelf pre₁ w pre₂ rem' =>
    if h : (w :: pre₂).Nodup ∧ (∀ v ∈ pre₁ ++ (w :: rem'), c.head < v) then
      let c_new := mkCycleClow (w :: pre₂) (List.cons_ne_nil _ _) h.1
      let c' : Clow t := ⟨c.head, pre₁ ++ (w :: rem'), h.2⟩
      c' :: insertClow c_new rest
    else c :: rest
  | .hitRest pre w rem' =>
    match removeClowWith w rest with
    | none => c :: rest
    | some (cj, rest') =>
      if h : ∀ v ∈ pre ++ rotTo w cj.verts ++ (w :: rem'), c.head < v then
        let c' : Clow t := ⟨c.head, pre ++ rotTo w cj.verts ++ (w :: rem'), h⟩
        c' :: rest'
      else c :: rest
  | .noEvent => c :: rest

/-- Structural specification of `stepInvol` on valid non-cycle-cover `(c, rest)` with
simple-cycle suffix `rest`. -/
private theorem stepInvol_properties {t : ℕ} (c : Clow t) (rest : List (Clow t))
    (hstrict : ((c :: rest).map Clow.head).Pairwise (· < ·))
    (hrest_nd : (rest.flatMap Clow.verts).Nodup)
    (hnot_nd : ¬ ((c :: rest).flatMap Clow.verts).Nodup) :
    let out := stepInvol c rest
    (∃ c' rest', out = c' :: rest' ∧
      c'.head = c.head ∧
      (out.map Clow.head).Pairwise (· < ·) ∧
      (rest'.flatMap Clow.verts).Nodup ∧
      ¬ (out.flatMap Clow.verts).Nodup ∧
      (out.map Clow.len).sum = ((c :: rest).map Clow.len).sum ∧
      (out.flatMap Clow.edges).Perm ((c :: rest).flatMap Clow.edges) ∧
      (out.length + 1 = (c :: rest).length ∨ (c :: rest).length + 1 = out.length) ∧
      stepInvol c' rest' = c :: rest) := by
  simp only [List.map_cons, List.pairwise_cons] at hstrict
  set restVerts := rest.flatMap Clow.verts
  have hc_head_lt_rest : ∀ v ∈ restVerts, c.head < v := by
    intro v hv
    simp only [restVerts, List.mem_flatMap] at hv
    obtain ⟨d, hd, hvd⟩ := hv
    have hcd : c.head < d.head := hstrict.1 d.head (List.mem_map_of_mem hd)
    simp only [Clow.verts, List.mem_cons] at hvd
    rcases hvd with rfl | hvt
    · exact hcd
    · exact lt_trans hcd (d.head_lt v hvt)
  have hspec := scanFirstEvent_spec (restVerts := restVerts) [] c.tail List.nodup_nil
    (fun _ h ↦ absurd h List.not_mem_nil)
  cases hscan : scanFirstEvent restVerts [] c.tail with
  | noEvent =>
    rw [hscan] at hspec
    simp only [List.nil_append] at hspec
    exfalso
    apply hnot_nd
    simp only [List.flatMap_cons, Clow.verts, List.cons_append, List.nodup_cons, List.nodup_append]
    refine ⟨?_, hspec.1, hrest_nd, fun a ha b hb heq ↦ hspec.2 a ha (heq ▸ hb)⟩
    intro hmem
    simp only [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact lt_irrefl c.head (c.head_lt c.head h1)
    · exact lt_irrefl c.head (hc_head_lt_rest c.head h2)
  | hitSelf pre₁ w pre₂ rem' =>
    rw [hscan] at hspec
    simp only [List.nil_append] at hspec
    obtain ⟨htail_eq, hnd_pre, hdisj_pre⟩ := hspec
    have hnd_cyc : (w :: pre₂).Nodup := (List.nodup_append.1 hnd_pre).2.1
    have hlt_short : ∀ v ∈ pre₁ ++ (w :: rem'), c.head < v := by
      intro v hv
      apply c.head_lt v
      rw [htail_eq]
      simp only [List.mem_append, List.mem_cons] at hv ⊢
      rcases hv with h | rfl | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
    let c_new := mkCycleClow (w :: pre₂) (List.cons_ne_nil _ _) hnd_cyc
    let c' : Clow t := ⟨c.head, pre₁ ++ (w :: rem'), hlt_short⟩
    let rest' := insertClow c_new rest
    have hout_eq : stepInvol c rest = c' :: rest' := by
      simp only [stepInvol, restVerts, hscan, c_new, c', rest']
      split_ifs with h
      · rfl
      · exact absurd ⟨hnd_cyc, hlt_short⟩ h
    have hcnew_perm : c_new.verts.Perm (w :: pre₂) := by
      rw [mkCycleClow_verts]
      exact rotTo_perm _ _
    have hcnew_head_mem : c_new.head ∈ w :: pre₂ :=
      hcnew_perm.mem_iff.1 (by simp [Clow.verts])
    have hcnew_head_gt : c.head < c_new.head := by
      apply c.head_lt
      rw [htail_eq]
      exact List.mem_append_left _ (List.mem_append_right _ hcnew_head_mem)
    have hcnew_head_ne : ∀ d ∈ rest, c_new.head ≠ d.head := by
      intro d hd heq
      have hd_mem : c_new.head ∈ restVerts :=
        List.mem_flatMap.2 ⟨d, hd, heq ▸ (by simp [Clow.verts])⟩
      exact hdisj_pre c_new.head (List.mem_append_right pre₁ hcnew_head_mem) hd_mem
    have hrest'_strict : (rest'.map Clow.head).Pairwise (· < ·) :=
      insertClow_heads_strict hstrict.2 hcnew_head_ne
    have hout_strict : ((c' :: rest').map Clow.head).Pairwise (· < ·) := by
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, hrest'_strict⟩
      intro x hx
      have hx' := ((insertClow_perm c_new rest).map Clow.head).mem_iff.1 hx
      simp only [List.map_cons, List.mem_cons] at hx'
      rcases hx' with rfl | hxr
      · exact hcnew_head_gt
      · exact hstrict.1 x hxr
    have hrest'_verts_perm : (rest'.flatMap Clow.verts).Perm ((w :: pre₂) ++ restVerts) := by
      have h1 : (rest'.flatMap Clow.verts).Perm ((c_new :: rest).flatMap Clow.verts) :=
        (insertClow_perm c_new rest).flatMap (fun _ _ ↦ List.Perm.refl _)
      exact h1.trans (by
        simp only [List.flatMap_cons]
        exact hcnew_perm.append (List.Perm.refl _))
    have hrest'_nd : (rest'.flatMap Clow.verts).Nodup := by
      rw [hrest'_verts_perm.nodup_iff, List.nodup_append]
      exact ⟨hnd_cyc, hrest_nd, fun a ha b hb heq ↦
        hdisj_pre a (List.mem_append_right pre₁ ha) (heq ▸ hb)⟩
    have hout_not_nd : ¬ ((c' :: rest').flatMap Clow.verts).Nodup := by
      intro hnd_all
      simp only [List.flatMap_cons, List.nodup_append] at hnd_all
      have hw1 : w ∈ c'.verts := by simp [c', Clow.verts]
      have hw2 : w ∈ rest'.flatMap Clow.verts :=
        hrest'_verts_perm.mem_iff.2 (List.mem_append_left restVerts List.mem_cons_self)
      exact hnd_all.2.2 w hw1 w hw2 rfl
    have hsum_len : ((c' :: rest').map Clow.len).sum = ((c :: rest).map Clow.len).sum := by
      have hperm_len : (rest'.map Clow.len).Perm ((c_new :: rest).map Clow.len) :=
        (insertClow_perm c_new rest).map Clow.len
      rw [List.map_cons, List.sum_cons, hperm_len.sum_eq]
      have hcnew_len : c_new.len = (w :: pre₂).length := by
        have := hcnew_perm.length_eq
        simp only [Clow.verts, List.length_cons] at this
        simp only [Clow.len, List.length_cons] at this ⊢
        omega
      have htail_len : c.tail.length = pre₁.length + (w :: pre₂).length + (w :: rem').length := by
        rw [htail_eq]; simp only [List.length_append, List.length_cons]
      simp only [List.map_cons, List.sum_cons, Clow.len, c', List.length_append, List.length_cons]
        at hcnew_len htail_len ⊢
      omega
    have hedges_perm : ((c' :: rest').flatMap Clow.edges).Perm ((c :: rest).flatMap Clow.edges)
      := by
      have h1 : (rest'.flatMap Clow.edges).Perm ((c_new :: rest).flatMap Clow.edges) :=
        (insertClow_perm c_new rest).flatMap (fun _ _ ↦ List.Perm.refl _)
      have h2 : c_new.edges.Perm (cycleEdges (w :: pre₂)) := by
        rw [Clow.edges, mkCycleClow_verts]
        exact cycleEdges_rotTo_perm _ _
      simp only [List.flatMap_cons]
      refine (List.Perm.append_left _ h1).trans ?_
      simp only [List.flatMap_cons, ← List.append_assoc]
      refine (List.Perm.append_right _ (List.Perm.append_left _ h2)).trans ?_
      refine List.Perm.append_right _ ?_
      simp only [Clow.edges, Clow.verts, c', htail_eq]
      exact (cycleEdges_splice_perm c.head w pre₁ pre₂ rem').symm
    have hback : stepInvol c' rest' = c :: rest := by
      set restVerts' := rest'.flatMap Clow.verts
      have hpre₁_nd : pre₁.Nodup := (List.nodup_append.1 hnd_pre).1
      have hpre₁_disj : ∀ x ∈ pre₁, x ∉ restVerts' := by
        intro x hx hx'
        rw [hrest'_verts_perm.mem_iff, List.mem_append] at hx'
        rcases hx' with hxcyc | hxrest
        · exact (List.nodup_append.1 hnd_pre).2.2 x hx x hxcyc rfl
        · exact hdisj_pre x (List.mem_append_left _ hx) hxrest
      have hw_not_pre₁ : w ∉ pre₁ := fun h ↦
        (List.nodup_append.1 hnd_pre).2.2 w h w List.mem_cons_self rfl
      have hw_in_rest' : w ∈ restVerts' :=
        hrest'_verts_perm.mem_iff.2 (List.mem_append_left restVerts List.mem_cons_self)
      have hscan' : scanFirstEvent restVerts' [] c'.tail = .hitRest pre₁ w rem' := by
        change scanFirstEvent restVerts' [] (pre₁ ++ w :: rem') = .hitRest pre₁ w rem'
        rw [scanFirstEvent_append_prefix pre₁ [] (w :: rem') (by simpa using hpre₁_nd) hpre₁_disj]
        simp [scanFirstEvent, hw_not_pre₁, hw_in_rest']
      have hw_cnew : w ∈ c_new.verts := hcnew_perm.mem_iff.2 List.mem_cons_self
      have hw_not_rest : w ∉ rest.flatMap Clow.verts :=
        hdisj_pre w (List.mem_append_right pre₁ List.mem_cons_self)
      have hrem' : removeClowWith w rest' = some (c_new, rest) :=
        removeClowWith_insertClow hw_cnew hw_not_rest
      have hrot_back : rotTo w c_new.verts = w :: pre₂ := by
        rw [mkCycleClow_verts]
        have h1 := rotTo_rotTo_of_nodup hnd_cyc (listMin_mem (w :: pre₂) (List.cons_ne_nil _ _))
          List.mem_cons_self
        rw [h1, rotTo_cons_self]
      have hback_tail : pre₁ ++ rotTo w c_new.verts ++ (w :: rem') = c.tail := by
        rw [hrot_back, ← htail_eq]
      have hlt_back : ∀ v ∈ pre₁ ++ rotTo w c_new.verts ++ (w :: rem'), c'.head < v := by
        rw [hback_tail]; exact c.head_lt
      simp only [stepInvol, restVerts', hscan', hrem']
      split_ifs
      · congr 1
        cases c; simp only [c', Clow.mk.injEq, true_and]; exact hback_tail
    rw [hout_eq]
    refine ⟨c', rest', rfl, rfl, hout_strict, hrest'_nd, hout_not_nd, hsum_len, hedges_perm,
      Or.inr (by simp [rest', (insertClow_perm c_new rest).length_eq]), hback⟩
  | hitRest pre w rem' =>
    rw [hscan] at hspec
    simp only [List.nil_append] at hspec
    obtain ⟨htail_eq, hnd_pre, hw_not_pre, hw_in_rest, hdisj_pre⟩ := hspec
    obtain ⟨cj, rest', hrem, hw_cj, hperm_rest, hpw_rest'⟩ :=
      removeClowWith_some_of_mem hw_in_rest
    have hrest'_strict : (rest'.map Clow.head).Pairwise (· < ·) := hpw_rest' hstrict.2
    have hrest_verts_perm : restVerts.Perm (cj.verts ++ rest'.flatMap Clow.verts) := by
      have h1 : restVerts.Perm ((cj :: rest').flatMap Clow.verts) :=
        hperm_rest.flatMap (fun _ _ ↦ List.Perm.refl _)
      simpa [List.flatMap_cons] using h1
    have hnd_cj_rest' : (cj.verts ++ rest'.flatMap Clow.verts).Nodup :=
      hrest_verts_perm.nodup_iff.1 hrest_nd
    have hnd_cj : cj.verts.Nodup := (List.nodup_append.1 hnd_cj_rest').1
    have hrest'_nd : (rest'.flatMap Clow.verts).Nodup := (List.nodup_append.1 hnd_cj_rest').2.1
    have hdisj_cj_rest' : ∀ a ∈ cj.verts, ∀ b ∈ rest'.flatMap Clow.verts, a ≠ b :=
      (List.nodup_append.1 hnd_cj_rest').2.2
    have hrot_eq : ∃ R, rotTo w cj.verts = w :: R := by
      obtain ⟨A, B, hAB⟩ := List.append_of_mem hw_cj
      have hnd' : (A ++ w :: B).Nodup := hAB ▸ hnd_cj
      rw [List.nodup_append] at hnd'
      have hwA : w ∉ A := fun h ↦ hnd'.2.2 w h w List.mem_cons_self rfl
      exact ⟨B ++ A, by rw [hAB, rotTo_eq_of_split hwA]⟩
    obtain ⟨R, hR⟩ := hrot_eq
    have hlt_long : ∀ v ∈ pre ++ rotTo w cj.verts ++ (w :: rem'), c.head < v := by
      intro v hv
      simp only [List.mem_append] at hv
      rcases hv with (hvpre | hvrot) | hvrem
      · exact c.head_lt v (htail_eq ▸ List.mem_append_left _ hvpre)
      · have hvcj : v ∈ cj.verts := (rotTo_perm w cj.verts).mem_iff.1 hvrot
        exact hc_head_lt_rest v (hrest_verts_perm.mem_iff.2 (List.mem_append_left _ hvcj))
      · exact c.head_lt v (htail_eq ▸ List.mem_append_right _ hvrem)
    let c' : Clow t := ⟨c.head, pre ++ rotTo w cj.verts ++ (w :: rem'), hlt_long⟩
    have hout_eq : stepInvol c rest = c' :: rest' := by
      simp only [stepInvol, restVerts, hscan, hrem, c']
      split_ifs
      · rfl
    have hout_strict : ((c' :: rest').map Clow.head).Pairwise (· < ·) := by
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun x hx ↦ hstrict.1 x ?_, hrest'_strict⟩
      exact (hperm_rest.map Clow.head).mem_iff.2 (List.mem_cons_of_mem cj.head hx)
    have hout_not_nd : ¬ ((c' :: rest').flatMap Clow.verts).Nodup := by
      intro hnd_all
      simp only [List.flatMap_cons, Clow.verts, List.cons_append, List.nodup_cons] at hnd_all
      have hnd_tail : (pre ++ (w :: R) ++ (w :: rem')).Nodup := by
        have := (List.nodup_append.1 hnd_all.2).1
        simpa [c', hR] using this
      rw [List.nodup_append] at hnd_tail
      exact hnd_tail.2.2 w (List.mem_append_right pre List.mem_cons_self) w List.mem_cons_self rfl
    have hsum_len : ((c' :: rest').map Clow.len).sum = ((c :: rest).map Clow.len).sum := by
      have hperm_len : (rest.map Clow.len).Perm ((cj :: rest').map Clow.len) :=
        hperm_rest.map Clow.len
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hperm_len.sum_eq]
      have hrot_len : (rotTo w cj.verts).length = cj.len := by
        rw [(rotTo_perm w cj.verts).length_eq]; simp [Clow.verts, Clow.len]
      have htail_len : c.tail.length = pre.length + (w :: rem').length := by
        rw [htail_eq]; simp
      simp only [List.map_cons, List.sum_cons, Clow.len, c', List.length_append, List.length_cons]
        at hrot_len htail_len ⊢
      omega
    have hedges_perm : ((c' :: rest').flatMap Clow.edges).Perm ((c :: rest).flatMap Clow.edges)
      := by
      have h1 : (rest.flatMap Clow.edges).Perm ((cj :: rest').flatMap Clow.edges) :=
        hperm_rest.flatMap (fun _ _ ↦ List.Perm.refl _)
      have h2 : (cycleEdges (w :: R)).Perm cj.edges := by
        rw [← hR, Clow.edges]
        exact cycleEdges_rotTo_perm w cj.verts
      simp only [List.flatMap_cons]
      refine List.Perm.trans ?_ (List.Perm.append_left _ h1.symm)
      simp only [List.flatMap_cons, ← List.append_assoc]
      refine List.Perm.trans ?_ (List.Perm.append_right _ (List.Perm.append_left _ h2))
      refine List.Perm.append_right _ ?_
      simp only [Clow.edges, Clow.verts, c', htail_eq]
      rw [show rotTo w (cj.head :: cj.tail) = w :: R from hR]
      exact cycleEdges_splice_perm c.head w pre R rem'
    have hback : stepInvol c' rest' = c :: rest := by
      set restVerts' := rest'.flatMap Clow.verts
      have hnd_rot : (w :: R).Nodup := by
        rw [← hR]; exact (rotTo_perm w cj.verts).nodup_iff.2 hnd_cj
      have hpre_rot_nd : (pre ++ (w :: R)).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd_pre, hnd_rot, fun a ha b hb heq ↦ ?_⟩
        have hb_cj : b ∈ cj.verts := (rotTo_perm w cj.verts).mem_iff.1 (hR.symm ▸ hb)
        exact hdisj_pre a ha (hrest_verts_perm.mem_iff.2 (List.mem_append_left _ (heq ▸ hb_cj)))
      have hpre_rot_disj : ∀ x ∈ pre ++ (w :: R), x ∉ restVerts' := by
        intro x hx hx'
        simp only [List.mem_append] at hx
        rcases hx with hxpre | hxrot
        · exact hdisj_pre x hxpre (hrest_verts_perm.mem_iff.2 (List.mem_append_right _ hx'))
        · have hxcj : x ∈ cj.verts := (rotTo_perm w cj.verts).mem_iff.1 (hR.symm ▸ hxrot)
          exact hdisj_cj_rest' x hxcj x hx' rfl
      have htake_pre : (pre ++ w :: R).takeWhile (fun x ↦ decide (x ≠ w)) = pre :=
        takeWhile_ne_append_cons hw_not_pre
      have hdrop_R : (pre ++ w :: R).dropWhile (fun x ↦ decide (x ≠ w)) = w :: R :=
        dropWhile_ne_append_cons hw_not_pre
      have hscan' : scanFirstEvent restVerts' [] c'.tail = .hitSelf pre w R rem' := by
        change scanFirstEvent restVerts' [] ((pre ++ rotTo w cj.verts) ++ w :: rem') =
          .hitSelf pre w R rem'
        rw [hR, scanFirstEvent_append_prefix (pre ++ w :: R) [] (w :: rem')
          (by simpa using hpre_rot_nd) hpre_rot_disj]
        simp only [List.nil_append, scanFirstEvent, List.mem_append, List.mem_cons, true_or,
          or_true, ↓reduceIte, htake_pre, hdrop_R, List.tail_cons]
      have hmk_cj : mkCycleClow (w :: R) (List.cons_ne_nil _ _) hnd_rot = cj := by
        have haux : ∀ (l : List (Fin t)) (hne : l ≠ []) (hnd : l.Nodup),
            l = rotTo w cj.verts → mkCycleClow l hne hnd = cj := by
          rintro _ _ _ rfl
          exact mkCycleClow_of_clow cj w hw_cj hnd_cj
        exact haux (w :: R) (List.cons_ne_nil _ _) hnd_rot hR.symm
      have hins_rest : insertClow cj rest' = rest :=
        insertClow_removeClowWith hstrict.2 hrem
      have hlt_short : ∀ v ∈ pre ++ (w :: rem'), c'.head < v := by
        rw [← htail_eq]; exact c.head_lt
      simp only [stepInvol, restVerts', hscan']
      split_ifs with h
      · rw [hmk_cj, hins_rest]
        congr 1
        cases c; simp only [c', Clow.mk.injEq, true_and]; exact htail_eq.symm
      · exact absurd ⟨hnd_rot, hlt_short⟩ h
    rw [hout_eq]
    refine ⟨c', rest', rfl, rfl, hout_strict, hrest'_nd, hout_not_nd, hsum_len, hedges_perm,
      Or.inl (by simp [hperm_rest.length_eq]), hback⟩

/-- Recursive sign-reversing involution on lists of clows. -/
private def involList {t : ℕ} : List (Clow t) → List (Clow t)
  | [] => []
  | c :: rest =>
    if (rest.flatMap Clow.verts).Nodup then
      if ((c :: rest).flatMap Clow.verts).Nodup then c :: rest
      else stepInvol c rest
    else
      c :: involList rest

private theorem involList_properties {t : ℕ} :
    ∀ (l : List (Clow t)),
      (l.map Clow.head).Pairwise (· < ·) →
      ¬ (l.flatMap Clow.verts).Nodup →
      let l' := involList l
      (l'.map Clow.head).Pairwise (· < ·) ∧
      ¬ (l'.flatMap Clow.verts).Nodup ∧
      (∀ c ∈ l, ∀ x : Fin t, (∀ d ∈ l, x < d.head) → ∀ d' ∈ l', x < d'.head) ∧
      (l'.map Clow.len).sum = (l.map Clow.len).sum ∧
      (l'.flatMap Clow.edges).Perm (l.flatMap Clow.edges) ∧
      (l'.length + 1 = l.length ∨ l.length + 1 = l'.length) ∧
      involList l' = l := by
  intro l
  induction l with
  | nil => intro _ hnd; exact absurd List.nodup_nil hnd
  | cons c rest ih =>
    intro hstrict hnd
    by_cases hrest_nd : (rest.flatMap Clow.verts).Nodup
    · simp only [involList, hrest_nd, hnd, ↓reduceIte]
      obtain ⟨c', rest', hout, hhead_eq, hstrict', hrest'_nd, hnd', hsum, hedges, hlen, hback⟩ :=
        stepInvol_properties c rest hstrict hrest_nd hnd
      rw [hout] at hstrict' hnd' hsum hedges hlen ⊢
      refine ⟨hstrict', hnd', ?_, hsum, hedges, hlen, ?_⟩
      · intro _ _ x hx d' hd'
        simp only [List.mem_cons] at hd'
        rcases hd' with hd_eq | hd'
        · rw [hd_eq, hhead_eq]; exact hx c List.mem_cons_self
        · simp only [List.map_cons, List.pairwise_cons] at hstrict'
          exact lt_trans (hhead_eq ▸ hx c List.mem_cons_self)
            (hstrict'.1 d'.head (List.mem_map_of_mem hd'))
      · simp only [involList, hrest'_nd, hnd', ↓reduceIte, hback]
    · simp only [involList, hrest_nd, ↓reduceIte]
      simp only [List.map_cons, List.pairwise_cons] at hstrict
      obtain ⟨hstrict', hnd', hhead_gt, hsum, hedges, hlen, hback⟩ := ih hstrict.2 hrest_nd
      have hrest_nonempty : rest ≠ [] := by
        intro h; rw [h] at hrest_nd; exact hrest_nd List.nodup_nil
      obtain ⟨r₀, hr₀⟩ := List.exists_mem_of_ne_nil rest hrest_nonempty
      have hc_lt_inv : ∀ d' ∈ involList rest, c.head < d'.head :=
        hhead_gt r₀ hr₀ c.head (fun d hd ↦ hstrict.1 d.head (List.mem_map_of_mem hd))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨fun x hx ↦ ?_, hstrict'⟩
        rw [List.mem_map] at hx
        obtain ⟨d', hd', rfl⟩ := hx
        exact hc_lt_inv d' hd'
      · intro hnd_all
        simp only [List.flatMap_cons, List.nodup_append] at hnd_all
        exact hnd' hnd_all.2.1
      · intro _ _ x hx d' hd'
        simp only [List.mem_cons] at hd'
        rcases hd' with hd_eq | hd'
        · rw [hd_eq]; exact hx c List.mem_cons_self
        · exact lt_trans (hx c List.mem_cons_self) (hc_lt_inv d' hd')
      · simp only [List.map_cons, List.sum_cons, hsum]
      · simp only [List.flatMap_cons]
        exact List.Perm.append_left _ hedges
      · simp only [List.length_cons]; omega
      · simp only [hnd', ↓reduceIte, hback]

/-! ### Cycle-cover clow sequences and `∑ cs, cs.weight Y = Y.det` -/

/-- A clow sequence is a cycle cover iff its vertex list has no duplicates (hence visits every
vertex of `Fin t` exactly once). -/
@[expose] def ClowSeq.IsCycleCover {t : ℕ} (cs : ClowSeq t) : Prop :=
  cs.verts.Nodup

instance ClowSeq.instDecidableIsCycleCover {t : ℕ} (cs : ClowSeq t) :
    Decidable cs.IsCycleCover :=
  List.nodupDecidable _

/-- The sum of weights of all non-cycle-cover clow sequences vanishes identically. -/
theorem sum_nonCycleCover_weight_eq_zero {R : Type*} [CommRing R] {t : ℕ}
    (Y : Matrix (Fin t) (Fin t) R) :
    ∑ cs ∈ Finset.univ.filter (fun cs : ClowSeq t ↦ ¬ cs.IsCycleCover), cs.weight Y = 0 := by
  let S := Finset.univ.filter (fun cs : ClowSeq t ↦ ¬ cs.IsCycleCover)
  let f : (cs : ClowSeq t) → cs ∈ S → ClowSeq t := fun cs hcs ↦
    have hnot : ¬ (cs.clows.flatMap Clow.verts).Nodup := by
      simpa [S, ClowSeq.IsCycleCover, ClowSeqLen.verts] using (Finset.mem_filter.1 hcs).2
    let hp := involList_properties cs.clows cs.heads_strict hnot
    ⟨involList cs.clows, hp.1, hp.2.2.2.1.trans cs.sum_len⟩
  refine Finset.sum_involution f ?_ ?_ ?_ ?_
  · intro cs hcs
    have hnot : ¬ (cs.clows.flatMap Clow.verts).Nodup := by
      simpa [S, ClowSeq.IsCycleCover, ClowSeqLen.verts] using (Finset.mem_filter.1 hcs).2
    have hp := involList_properties cs.clows cs.heads_strict hnot
    simp only [ClowSeq.weight, f, ClowSeqLen.edges]
    rw [edgeListProd_eq_of_perm Y hp.2.2.2.2.1]
    rcases hp.2.2.2.2.2.1 with hlen | hlen
    · have h1 : t + cs.clows.length = (t + (involList cs.clows).length) + 1 := by omega
      rw [h1, pow_succ]
      ring
    · have h1 : t + (involList cs.clows).length = (t + cs.clows.length) + 1 := by omega
      rw [h1, pow_succ]
      ring
  · intro cs hcs _
    have hnot : ¬ (cs.clows.flatMap Clow.verts).Nodup := by
      simpa [S, ClowSeq.IsCycleCover, ClowSeqLen.verts] using (Finset.mem_filter.1 hcs).2
    have hp := involList_properties cs.clows cs.heads_strict hnot
    intro heq
    have hlen_eq : (involList cs.clows).length = cs.clows.length :=
      congrArg (fun x : ClowSeq t ↦ x.clows.length) heq
    omega
  · intro cs hcs
    have hnot : ¬ (cs.clows.flatMap Clow.verts).Nodup := by
      simpa [S, ClowSeq.IsCycleCover, ClowSeqLen.verts] using (Finset.mem_filter.1 hcs).2
    have hp := involList_properties cs.clows cs.heads_strict hnot
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.2.1⟩
  · intro cs hcs
    have hnot : ¬ (cs.clows.flatMap Clow.verts).Nodup := by
      simpa [S, ClowSeq.IsCycleCover, ClowSeqLen.verts] using (Finset.mem_filter.1 hcs).2
    have hp := involList_properties cs.clows cs.heads_strict hnot
    cases cs
    simp only [f, ClowSeqLen.mk.injEq]
    exact hp.2.2.2.2.2.2


attribute [nolint defsWithUnderscore]
  Clow.edges Clow.head Clow.len Clow.signedWeight Clow.tail Clow.verts ClowSeq ClowSeq.IsCycleCover
  ClowSeq.instDecidableIsCycleCover ClowSeq.weight ClowSeqLen.clows ClowSeqLen.edges
  ClowSeqLen.instFintype ClowSeqLen.verts clowSeqLenToCode cycleEdges edgeListProd genericDetMatrix
  instDecidableEqClow instDecidableEqClow.decEq instDecidableEqClowSeqLen
  instDecidableEqClowSeqLen.decEq

end Papers.lipics_itcs_2026_49

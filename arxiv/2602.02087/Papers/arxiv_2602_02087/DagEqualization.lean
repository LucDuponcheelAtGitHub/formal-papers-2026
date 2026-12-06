module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Kontogiannis, Vasilis Pollatos,
   Panayotis Mertikopoulos, Ioannis Panageas, "Efficient Swap Regret Minimization in
   Combinatorial Bandits", arXiv:2602.02087 (v1), https://arxiv.org/abs/2602.02087. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.BarycentricSpanner
public import PaperLib.Optimization.Combinatorial.Hungarian
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Papers.arxiv_2602_02087.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# DAG Path-Length Equalization for `Swap-ComBCP`

This module formalizes the György–Linder–Lugosi–Ottucsák DAG path-length equalization construction
used in Section 6 and Appendix H.1 of Kontogiannis, Pollatos, Mertikopoulos, and Panageas,
*Efficient Swap Regret Minimization in Combinatorial Bandits* (`arXiv:2602.02087v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_02087.IsDirectedWalk`, `Papers.arxiv_2602_02087.dagPaths`: directed
  walks and $s$–$t$ paths in a topologically ordered finite DAG.
- `Papers.arxiv_2602_02087.EqualizedVertex`, `Papers.arxiv_2602_02087.equalizedEdges`,
  `Papers.arxiv_2602_02087.equalizedWaitEdges`, `Papers.arxiv_2602_02087.equalizedPaths`:
  equalized DAG adding at most $(K - 2)(V - 2) + 1$ vertices and wait edges.
- `Papers.arxiv_2602_02087.dagToEqualizedPathEquiv`,
  `Papers.arxiv_2602_02087.isUniformCombActionSet_equalizedPathActions`,
  `Papers.arxiv_2602_02087.dotProduct_equalizedPathVector`: weight-preserving bijection between
  original $s$–$t$ paths and uniform length-$K$ equalized paths.

## Source correspondence

- `6-Applications.tex:9–16`, `appendix.tex:1014`:
  `EqualizedVertex`, `card_equalizedVertex_le`, `card_equalizedWaitEdges_le`,
  `dagToEqualizedPathEquiv`, `isUniformCombActionSet_equalizedPathActions`,
  `dotProduct_equalizedPathVector`.

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_02087

/-! ### 5. DAG Path-Length Equalization -/

/-- Inductive predicate characterizing directed walks `p` from `u` to `w` in edge set `E`. -/
inductive IsDirectedWalk {V : Type*} (E : Finset (V × V)) : V → V → List (V × V) → Prop
  | nil (v : V) : IsDirectedWalk E v v []
  | cons {u v w : V} {e : V × V} {t : List (V × V)}
      (he : e ∈ E) (h1 : e.1 = u) (h2 : e.2 = v) (ht : IsDirectedWalk E v w t) :
      IsDirectedWalk E u w (e :: t)

private theorem isDirectedWalk_mem {V : Type*} {E : Finset (V × V)} :
    ∀ {u w : V} {p : List (V × V)}, IsDirectedWalk E u w p → ∀ a ∈ p, a ∈ E
  | _, _, _, .nil _, _, ha => by simp at ha
  | _, _, _, .cons he _ _ ht, a, ha =>
      (List.mem_cons.mp ha).elim (fun h ↦ h ▸ he) (isDirectedWalk_mem ht a)

/-- In a topologically ordered DAG (`∀ e ∈ E, e.1 < e.2`), vertex indices strictly increase along
any walk, so `u.1 + p.length ≤ w.1`. -/
theorem isDirectedWalk_lt {V : ℕ} {E : Finset (Fin V × Fin V)} (hDAG : ∀ e ∈ E, e.1 < e.2) :
    ∀ {u w : Fin V} {p : List (Fin V × Fin V)},
      IsDirectedWalk E u w p → u.1 + p.length ≤ w.1
  | _, _, _, .nil _ => Nat.le_refl _
  | _, _, _, .cons he h1 h2 ht => by
      have hlt := hDAG _ he; rw [h1, h2] at hlt
      have ih := isDirectedWalk_lt hDAG ht; simp only [List.length_cons]; omega

/-- Any directed walk in a topologically ordered DAG has no duplicate edges. -/
theorem isDirectedWalk_nodup {V : ℕ} {E : Finset (Fin V × Fin V)} (hDAG : ∀ e ∈ E, e.1 < e.2) :
    ∀ {u w : Fin V} {p : List (Fin V × Fin V)}, IsDirectedWalk E u w p → p.Nodup
  | _, _, _, .nil _ => List.nodup_nil
  | _, _, _, .cons (e := e) he _ h2 ht => by
      rw [List.nodup_cons]; refine ⟨fun hmem ↦ ?_, isDirectedWalk_nodup hDAG ht⟩
      have hsub : ∀ {x y : Fin V} {s : List (Fin V × Fin V)},
          IsDirectedWalk E x y s → ∀ a ∈ s, x.1 ≤ a.1 := by
        intro x y s hs; induction hs with
        | nil _ => intro _ ha; simp at ha
        | cons he' h1' h2' _ ihs =>
            intro a ha; rcases List.mem_cons.mp ha with rfl | ha
            · rw [h1']
            · have := hDAG _ he'; rw [h1', h2'] at this; exact le_trans this.le (ihs a ha)
      have hlt := hDAG _ he; have hle := hsub ht e hmem; rw [← h2] at hle; omega

private def allWalksUpTo {α : Type*} [DecidableEq α] (S : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => insert [] ((S.product (allWalksUpTo S n)).image fun x ↦ x.1 :: x.2)
private theorem mem_allWalksUpTo {α : Type*} [DecidableEq α] {S : Finset α} :
    ∀ {n : ℕ} {l : List α}, (∀ a ∈ l, a ∈ S) → l.length ≤ n → l ∈ allWalksUpTo S n
  | 0, [], _, _ | _ + 1, [], _, _ => by simp [allWalksUpTo]
  | 0, _ :: _, _, h => by simp at h
  | n + 1, a :: t, hm, hl => by
      simp only [allWalksUpTo, Finset.mem_insert, Finset.mem_image]
      exact Or.inr ⟨(a, t), Finset.mem_product.mpr ⟨hm a (by simp),
        mem_allWalksUpTo (fun x hx ↦ hm x (by simp [hx])) (by simp at hl; omega)⟩, rfl⟩

/-- Finite set of all `0`-to-`(V - 1)` directed paths in a topologically ordered DAG on `Fin V`.
-/
@[nolint defsWithUnderscore]
noncomputable def dagPaths {V : ℕ} (hV : 2 ≤ V) (E : Finset (Fin V × Fin V)) :
    Finset (List (Fin V × Fin V)) := by
  classical
  exact (allWalksUpTo E V).filter fun p ↦ IsDirectedWalk E ⟨0, by omega⟩ ⟨V - 1, by omega⟩ p
theorem mem_dagPaths_iff {V : ℕ} (hV : 2 ≤ V) (E : Finset (Fin V × Fin V))
    (hDAG : ∀ e ∈ E, e.1 < e.2) {p : List (Fin V × Fin V)} :
    p ∈ dagPaths hV E ↔ IsDirectedWalk E ⟨0, by omega⟩ ⟨V - 1, by omega⟩ p := by
  classical simp only [dagPaths, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun hp ↦ ⟨mem_allWalksUpTo (isDirectedWalk_mem hp) ?_, hp⟩⟩
  have hlt := isDirectedWalk_lt hDAG hp; simp at hlt; omega

/-- Vertex type of the György–Linder–Lugosi–Ottucsák length-equalized DAG of target length `K`. -/
inductive EqualizedVertex (V K : ℕ) : Type
  | src | snk
  | layered (v ℓ : ℕ) (hv1 : 1 ≤ v) (hv2 : v + 2 ≤ V) (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ + 1 ≤ K)
      (hℓv : ℓ ≤ v)
  | wait (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ + 1 ≤ K)

@[nolint defsWithUnderscore]
instance instDecidableEqEqualizedVertex (V K : ℕ) : DecidableEq (EqualizedVertex V K)
  | .src, .src => isTrue rfl
  | .snk, .snk => isTrue rfl
  | .layered v₁ ℓ₁ _ _ _ _ _, .layered v₂ ℓ₂ _ _ _ _ _ =>
      if h : v₁ = v₂ ∧ ℓ₁ = ℓ₂ then isTrue (by cases h.1; cases h.2; rfl)
      else isFalse fun heq ↦ by cases heq; exact h ⟨rfl, rfl⟩
  | .wait ℓ₁ _ _, .wait ℓ₂ _ _ =>
      if h : ℓ₁ = ℓ₂ then isTrue (by cases h; rfl)
      else isFalse fun heq ↦ by cases heq; exact h rfl
  | .src, .snk | .src, .layered _ _ _ _ _ _ _ | .src, .wait _ _ _
  | .snk, .src | .snk, .layered _ _ _ _ _ _ _ | .snk, .wait _ _ _
  | .layered _ _ _ _ _ _ _, .src | .layered _ _ _ _ _ _ _, .snk
  | .layered _ _ _ _ _ _ _, .wait _ _ _
  | .wait _ _ _, .src | .wait _ _ _, .snk
  | .wait _ _ _, .layered _ _ _ _ _ _ _ => isFalse fun h ↦ by cases h

/-- Layer index (`0` for `src`, `ℓ` for internal/wait nodes, `K` for `snk`) of an equalized
vertex. -/
@[nolint defsWithUnderscore]
def equalizedVertexLayer {V : ℕ} (K : ℕ) : EqualizedVertex V K → ℕ
  | .src => 0
  | .snk => K
  | .layered _ ℓ _ _ _ _ _ | .wait ℓ _ _ => ℓ

@[nolint defsWithUnderscore]
instance instFintypeEqualizedVertex (V K : ℕ) : Fintype (EqualizedVertex V K) :=
  let srcs : Finset (EqualizedVertex V K) := {.src, .snk}
  let lays : Finset (EqualizedVertex V K) :=
    ((Finset.Ico 1 (V - 1)).product (Finset.Ico 1 K)).attach.image fun p ↦
      if h : 1 ≤ p.1.1 ∧ p.1.1 + 2 ≤ V ∧ 1 ≤ p.1.2 ∧ p.1.2 + 1 ≤ K ∧ p.1.2 ≤ p.1.1 then
        .layered p.1.1 p.1.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 else .src
  let waits : Finset (EqualizedVertex V K) := (Finset.Ico 1 K).attach.image fun p ↦
    if h : 1 ≤ p.1 ∧ p.1 + 1 ≤ K then .wait p.1 h.1 h.2 else .src
  Fintype.mk (srcs ∪ lays ∪ waits) fun x ↦ by
    cases x with
    | src | snk => simp [srcs]
    | layered v ℓ hv1 hv2 hℓ1 hℓK hℓv =>
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists, lays]
        refine Or.inl (Or.inr ⟨(v, ℓ), Finset.mem_product.mpr
          ⟨Finset.mem_Ico.mpr ⟨hv1, by omega⟩, Finset.mem_Ico.mpr ⟨hℓ1, by omega⟩⟩, ?_⟩)
        simp [hv1, hv2, hℓ1, hℓK, hℓv]
    | wait ℓ hℓ1 hℓK =>
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists, waits]
        refine Or.inr ⟨ℓ, Finset.mem_Ico.mpr ⟨hℓ1, by omega⟩, ?_⟩; simp [hℓ1, hℓK]

/-- György–Linder–Lugosi–Ottucsák vertex bound: `EqualizedVertex V K` has at most
`V + (K - 2) * (V - 2) + 1` vertices when `3 ≤ V` and `2 ≤ K`. -/
theorem card_equalizedVertex_le {V K : ℕ} (hV : 3 ≤ V) (hK : 2 ≤ K) :
    Fintype.card (EqualizedVertex V K) ≤ V + (K - 2) * (V - 2) + 1 := by
  let S₀ : Finset (EqualizedVertex V K) := {.src, .snk}
  let S₁ : Finset (EqualizedVertex V K) := (Finset.Ico 1 (V - 1)).attach.image fun v ↦
    .layered v.1 1 (Finset.mem_Ico.mp v.2).1 (by have := (Finset.mem_Ico.mp v.2).2; omega)
      le_rfl hK (Finset.mem_Ico.mp v.2).1
  let S₂ : Finset (EqualizedVertex V K) :=
    ((Finset.Ico 2 (V - 1)) ×ˢ (Finset.Ico 2 K)).attach.image fun p ↦
      if h : 1 ≤ p.1.1 ∧ p.1.1 + 2 ≤ V ∧ 1 ≤ p.1.2 ∧ p.1.2 + 1 ≤ K ∧ p.1.2 ≤ p.1.1 then
        .layered p.1.1 p.1.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 else .src
  let S₃ : Finset (EqualizedVertex V K) := (Finset.Ico 1 K).attach.image fun ℓ ↦
    .wait ℓ.1 (Finset.mem_Ico.mp ℓ.2).1 (by have := (Finset.mem_Ico.mp ℓ.2).2; omega)
  have hcov : (Finset.univ : Finset (EqualizedVertex V K)) ⊆ S₀ ∪ S₁ ∪ S₂ ∪ S₃ := by
    intro x _; cases x with
    | src | snk => simp [S₀]
    | layered v ℓ hv1 hv2 hℓ1 hℓK hℓv =>
        by_cases h1 : ℓ = 1
        · subst h1; simp only [Finset.mem_union, S₁, Finset.mem_image, Finset.mem_attach,
            true_and, Subtype.exists]
          exact Or.inl (Or.inl (Or.inr ⟨v, Finset.mem_Ico.mpr ⟨hv1, by omega⟩, rfl⟩))
        · simp only [Finset.mem_union, S₂, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists]
          refine Or.inl (Or.inr ⟨(v, ℓ), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr
            ⟨by omega, by omega⟩, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, ?_⟩)
          simp [hv1, hv2, hℓ1, hℓK, hℓv]
    | wait ℓ hℓ1 hℓK =>
        simp only [Finset.mem_union, S₃, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists]
        exact Or.inr ⟨ℓ, Finset.mem_Ico.mpr ⟨hℓ1, by omega⟩, rfl⟩
  have h0 : S₀.card ≤ 2 := Finset.card_le_two
  have h1 : S₁.card ≤ V - 2 :=
    Finset.card_image_le.trans <| by rw [Finset.card_attach, Nat.card_Ico]; omega
  have h2 : S₂.card ≤ (V - 3) * (K - 2) := Finset.card_image_le.trans <| by
    rw [Finset.card_attach, Finset.card_product, Nat.card_Ico, Nat.card_Ico,
      show V - 1 - 2 = V - 3 by omega]
  have h3 : S₃.card ≤ K - 1 :=
    Finset.card_image_le.trans <| by rw [Finset.card_attach, Nat.card_Ico]
  have hle : Fintype.card (EqualizedVertex V K) ≤ S₀.card + S₁.card + S₂.card + S₃.card := by
    have hA := Finset.card_union_le (S₀ ∪ S₁ ∪ S₂) S₃
    have hB := Finset.card_union_le (S₀ ∪ S₁) S₂; have hC := Finset.card_union_le S₀ S₁
    exact (Finset.card_le_card hcov).trans (by omega)
  have hmul : (V - 3 + 1) * (K - 2) = (V - 3) * (K - 2) + (K - 2) := Nat.add_one_mul _ _
  rw [← show V - 2 = V - 3 + 1 by omega, Nat.mul_comm] at hmul; omega

/-- For `V = 2, K = 1` (single edge `(0, 1)`), zero internal or wait vertices are added. -/
theorem card_equalizedVertex_two_one : Fintype.card (EqualizedVertex 2 1) = 2 := by
  have huniv : (Finset.univ : Finset (EqualizedVertex 2 1)) = {.src, .snk} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases x with
    | src => exact Or.inl rfl | snk => exact Or.inr rfl
    | layered _ _ _ _ _ _ _ | wait _ _ _ => omega
  change (Finset.univ : Finset (EqualizedVertex 2 1)).card = 2
  rw [huniv, Finset.card_pair (by decide)]

private def origVertex {V K : ℕ} (hV : 2 ≤ V) : EqualizedVertex V K → Fin V
  | .src => ⟨0, by omega⟩
  | .layered v _ _ hv2 _ _ _ => ⟨v, by omega⟩
  | .wait _ _ _ | .snk => ⟨V - 1, by omega⟩
private theorem equalizedVertex_ext_layer_orig {V K : ℕ} (hV : 2 ≤ V) (hK : 1 ≤ K)
    {a b : EqualizedVertex V K} (hl : equalizedVertexLayer K a = equalizedVertexLayer K b)
    (hv : origVertex hV a = origVertex hV b) : a = b := by
  cases a <;> cases b <;> first
    | rfl | (simp [equalizedVertexLayer] at hl; omega)
    | (simp only [origVertex, Fin.ext_iff] at hv; omega)
    | (simp only [equalizedVertexLayer] at hl; simp only [origVertex, Fin.ext_iff] at hv
       subst hv hl; rfl)
    | (simp only [equalizedVertexLayer] at hl; subst hl; rfl)

/-- Recovers the underlying original DAG edge `(u, v)` from an equalized-DAG edge, returning
`none` on added zero-weight wait edges. -/
@[nolint defsWithUnderscore]
def origEdgeOfEqualized {V K : ℕ} (hV : 2 ≤ V)
    (e : EqualizedVertex V K × EqualizedVertex V K) : Option (Fin V × Fin V) :=
  if origVertex hV e.1 < origVertex hV e.2 then some (origVertex hV e.1, origVertex hV e.2)
  else none

/-- Boolean predicate recognizing the added zero-weight wait-chain edges
(`wait ℓ → wait (ℓ + 1)` and `wait (K - 1) → snk`). -/
@[nolint defsWithUnderscore]
def isEqualizedWaitEdgeB (V K : ℕ) : EqualizedVertex V K × EqualizedVertex V K → Bool
  | (.wait ℓ _ _, .wait ℓ' _ _) => decide (ℓ' = ℓ + 1)
  | (.wait ℓ _ _, .snk) => decide (ℓ + 1 = K)
  | _ => false

/-- Finset of added zero-weight wait edges in the equalized DAG. -/
@[nolint defsWithUnderscore]
def equalizedWaitEdges (V K : ℕ) : Finset (EqualizedVertex V K × EqualizedVertex V K) :=
  Finset.univ.filter fun e ↦ isEqualizedWaitEdgeB V K e = true

theorem card_equalizedWaitEdges {V K : ℕ} (hK : 2 ≤ K) :
    (equalizedWaitEdges V K).card = K - 1 := by
  let f : Fin (K - 1) → EqualizedVertex V K × EqualizedVertex V K := fun j ↦
    if hj : j.1 + 1 < K - 1 then
      (.wait (j.1 + 1) (by omega) (by omega), .wait (j.1 + 2) (by omega) (by omega))
    else (.wait (j.1 + 1) (by omega) (by omega), .snk)
  have hfinj : Function.Injective f := by
    intro a b hab; dsimp only [f] at hab
    split_ifs at hab <;> simp only [Prod.mk.injEq, EqualizedVertex.wait.injEq] at hab
    · exact Fin.ext (by omega)
    · exact absurd hab.2 (by simp)
    · exact absurd hab.2 (by simp)
    · exact Fin.ext (by omega)
  have himg : equalizedWaitEdges V K = Finset.univ.image f := by
    ext ⟨a, b⟩; simp only [equalizedWaitEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · cases a with
      | wait ℓ hℓ1 hℓK => cases b with
        | wait ℓ' _ _ =>
            simp only [isEqualizedWaitEdgeB, decide_eq_true_eq] at h
            refine ⟨⟨ℓ - 1, by omega⟩, ?_⟩
            have hj : (⟨ℓ - 1, by omega⟩ : Fin (K - 1)).1 + 1 < K - 1 := by dsimp; omega
            simp [f, hj, h]; omega
        | snk =>
            simp only [isEqualizedWaitEdgeB, decide_eq_true_eq] at h
            refine ⟨⟨ℓ - 1, by omega⟩, ?_⟩
            have hj : ¬ ((⟨ℓ - 1, by omega⟩ : Fin (K - 1)).1 + 1 < K - 1) := by dsimp; omega
            simp [f, hj]; omega
        | src | layered => simp [isEqualizedWaitEdgeB] at h
      | _ => simp [isEqualizedWaitEdgeB] at h
    · dsimp only [f] at hj; split_ifs at hj
      · rw [← hj]; simp [isEqualizedWaitEdgeB]
      · rw [← hj]; simp only [isEqualizedWaitEdgeB, decide_eq_true_eq]; have := j.2; omega
  rw [himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

theorem card_equalizedWaitEdges_le {V K : ℕ} (hV : 3 ≤ V) (hK : 2 ≤ K) :
    (equalizedWaitEdges V K).card ≤ (K - 2) * (V - 2) + 1 := by
  rw [card_equalizedWaitEdges hK]
  have hle : 1 * (K - 2) ≤ (V - 2) * (K - 2) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_comm]; omega

/-- Edge set of the length-equalized DAG of target path length `K`. -/
@[nolint defsWithUnderscore]
def equalizedEdges {V : ℕ} (hV : 2 ≤ V) (K : ℕ) (E : Finset (Fin V × Fin V)) :
    Finset (EqualizedVertex V K × EqualizedVertex V K) :=
  Finset.univ.filter fun e ↦
    equalizedVertexLayer K e.2 = equalizedVertexLayer K e.1 + 1 ∧
      (isEqualizedWaitEdgeB V K e = true ∨
        (origVertex hV e.1 ≠ ⟨V - 1, by omega⟩ ∧ (origVertex hV e.1, origVertex hV e.2) ∈ E))

/-- Edge weight induced on the equalized DAG: original edges retain `w`, wait edges get `0`. -/
@[nolint defsWithUnderscore]
def equalizedEdgeWeight {V K : ℕ} (hV : 2 ≤ V) (w : Fin V × Fin V → ℝ)
    (e : EqualizedVertex V K × EqualizedVertex V K) : ℝ :=
  match origEdgeOfEqualized hV e with | some orig => w orig | none => 0

private theorem origVertex_wait_edge {V K : ℕ} (hV : 2 ≤ V)
    {e : EqualizedVertex V K × EqualizedVertex V K} (hw : isEqualizedWaitEdgeB V K e = true) :
    origVertex hV e.1 = ⟨V - 1, by omega⟩ ∧ origVertex hV e.2 = ⟨V - 1, by omega⟩ := by
  rcases e with ⟨a, b⟩
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | (simp [isEqualizedWaitEdgeB] at hw)

theorem equalizedEdgeWeight_wait {V K : ℕ} (hV : 2 ≤ V) (w : Fin V × Fin V → ℝ)
    {e : EqualizedVertex V K × EqualizedVertex V K} (he : isEqualizedWaitEdgeB V K e = true) :
    equalizedEdgeWeight hV w e = 0 := by
  have h := origVertex_wait_edge hV he; simp [equalizedEdgeWeight, origEdgeOfEqualized, h.1, h.2]

/-- Finset of all `src`-to-`snk` paths in the equalized DAG. -/
@[nolint defsWithUnderscore]
noncomputable def equalizedPaths {V : ℕ} (hV : 2 ≤ V) (K : ℕ) (E : Finset (Fin V × Fin V)) :
    Finset (List (EqualizedVertex V K × EqualizedVertex V K)) := by
  classical exact (allWalksUpTo (equalizedEdges hV K E) K).filter fun q ↦
    IsDirectedWalk (equalizedEdges hV K E) .src .snk q

private theorem isDirectedWalk_equalized_layer {V K : ℕ} (hV : 2 ≤ V)
    (E : Finset (Fin V × Fin V)) :
    ∀ {a b : EqualizedVertex V K} {q : List (EqualizedVertex V K × EqualizedVertex V K)},
      IsDirectedWalk (equalizedEdges hV K E) a b q →
        equalizedVertexLayer K a + q.length = equalizedVertexLayer K b
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons he h1 h2 ht => by
      have hl := ((Finset.mem_filter.mp he).2).1
      have ih := isDirectedWalk_equalized_layer hV E ht
      rw [h1, h2] at hl; simp only [List.length_cons]; omega

theorem mem_equalizedPaths_iff {V : ℕ} (hV : 2 ≤ V) (K : ℕ) (E : Finset (Fin V × Fin V))
    {q : List (EqualizedVertex V K × EqualizedVertex V K)} :
    q ∈ equalizedPaths hV K E ↔ IsDirectedWalk (equalizedEdges hV K E) .src .snk q := by
  classical simp only [equalizedPaths, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun hq ↦ ⟨mem_allWalksUpTo (isDirectedWalk_mem hq) ?_, hq⟩⟩
  have hl := isDirectedWalk_equalized_layer hV E hq; simp [equalizedVertexLayer] at hl; omega

/-- Every `src`-to-`snk` path in the equalized DAG has exact length `K`. -/
theorem equalizedPath_length_eq {V : ℕ} (hV : 2 ≤ V) (K : ℕ) (E : Finset (Fin V × Fin V))
    {q : List (EqualizedVertex V K × EqualizedVertex V K)} (hq : q ∈ equalizedPaths hV K E) :
    q.length = K := by
  simpa [equalizedVertexLayer] using
    isDirectedWalk_equalized_layer hV E ((mem_equalizedPaths_iff hV K E).mp hq)

/-- Every `src`-to-`snk` path in the equalized DAG has no repeated edges. -/
theorem equalizedPath_nodup {V : ℕ} (hV : 2 ≤ V) (K : ℕ) (E : Finset (Fin V × Fin V))
    {q : List (EqualizedVertex V K × EqualizedVertex V K)} (hq : q ∈ equalizedPaths hV K E) :
    q.Nodup := by
  have hgen : ∀ {u w : EqualizedVertex V K} {s : List _},
      IsDirectedWalk (equalizedEdges hV K E) u w s → s.Nodup := by
    intro u w s h; induction h with
    | nil _ => exact List.nodup_nil
    | @cons u v w e t he h1 h2 ht ih =>
        rw [List.nodup_cons]; refine ⟨fun hmem ↦ ?_, ih⟩
        have hsub : ∀ {x y : EqualizedVertex V K} {r : List _},
            IsDirectedWalk (equalizedEdges hV K E) x y r →
              ∀ a ∈ r, equalizedVertexLayer K x ≤ equalizedVertexLayer K a.1 := by
          intro x y r hs; induction hs with
          | nil _ => intro _ ha; simp at ha
          | cons he' h1' h2' _ ihs =>
              intro a ha; rcases List.mem_cons.mp ha with rfl | ha
              · rw [h1']
              · have hl' := ((Finset.mem_filter.mp he').2).1
                rw [h1', h2'] at hl'; exact le_trans (by omega) (ihs a ha)
        have hl := ((Finset.mem_filter.mp he).2).1
        have hle := hsub ht e hmem; rw [← h2] at hle; omega
  exact hgen ((mem_equalizedPaths_iff hV K E).mp hq)

theorem sum_equalizedEdgeWeight_map {V K : ℕ} (hV : 2 ≤ V) (w : Fin V × Fin V → ℝ)
    (q : List (EqualizedVertex V K × EqualizedVertex V K)) :
    (q.map (equalizedEdgeWeight hV w)).sum =
      ((q.filterMap (origEdgeOfEqualized hV)).map w).sum := by
  induction q with
  | nil => simp
  | cons e t ih =>
      simp only [List.map_cons, equalizedEdgeWeight]
      cases h : origEdgeOfEqualized hV e with
      | none => simp [List.filterMap_cons_none h, ih]
      | some orig => simp [List.filterMap_cons_some h, ih]

private def equalizedNode (V K u ℓ : ℕ) : EqualizedVertex V K :=
  if u = 0 then .src
  else if h : 1 ≤ u ∧ u + 2 ≤ V ∧ 1 ≤ ℓ ∧ ℓ + 1 ≤ K ∧ ℓ ≤ u then
    .layered u ℓ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  else if h : 1 ≤ ℓ ∧ ℓ + 1 ≤ K then .wait ℓ h.1 h.2 else .snk
private def equalizedWaitChain (V K : ℕ) :
    ℕ → ℕ → List (EqualizedVertex V K × EqualizedVertex V K)
  | _, 0 => []
  | ℓ, m + 1 =>
      if h : 1 ≤ ℓ ∧ ℓ + 1 ≤ K then
        (.wait ℓ h.1 h.2, if hv : ℓ + 2 ≤ K then .wait (ℓ + 1) (by omega) hv else .snk) ::
          equalizedWaitChain V K (ℓ + 1) m else []
private def toEqualizedWalk (V K : ℕ) :
    ℕ → List (Fin V × Fin V) → List (EqualizedVertex V K × EqualizedVertex V K)
  | ℓ, [] => equalizedWaitChain V K ℓ (K - ℓ)
  | ℓ, e :: t => (equalizedNode V K e.1.1 ℓ, equalizedNode V K e.2.1 (ℓ + 1)) ::
      toEqualizedWalk V K (ℓ + 1) t

private theorem equalizedWaitChain_spec {V K : ℕ} (hV : 2 ≤ V) (E : Finset (Fin V × Fin V)) :
    ∀ (m ℓ : ℕ) (hℓ1 : 1 ≤ ℓ), ℓ + m = K →
      IsDirectedWalk (equalizedEdges hV K E)
        (if h : ℓ + 1 ≤ K then .wait ℓ hℓ1 h else .snk) .snk (equalizedWaitChain V K ℓ m) ∧
      List.filterMap (origEdgeOfEqualized hV) (equalizedWaitChain V K ℓ m) = []
  | 0, ℓ, _, hℓm => by
      have hk : ¬ (ℓ + 1 ≤ K) := by omega
      simp [hk, equalizedWaitChain, IsDirectedWalk.nil]
  | m + 1, ℓ, hℓ1, hℓm => by
      have hℓK : ℓ + 1 ≤ K := by omega
      have ih := equalizedWaitChain_spec hV E m (ℓ + 1) (by omega) (by omega : ℓ + 1 + m = K)
      simp only [equalizedWaitChain, hℓ1, hℓK, and_self, ↓reduceDIte]
      refine ⟨IsDirectedWalk.cons ?_ rfl rfl ?_, ?_⟩
      · simp only [equalizedEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hv
        · exact ⟨by simp [equalizedVertexLayer], Or.inl (by simp [isEqualizedWaitEdgeB])⟩
        · exact ⟨by simp [equalizedVertexLayer]; omega,
            Or.inl (by simp [isEqualizedWaitEdgeB]; omega)⟩
      · simpa [show ℓ + 1 + 1 ≤ K ↔ ℓ + 2 ≤ K by omega] using ih.1
      · have hnone : origEdgeOfEqualized hV (.wait ℓ hℓ1 hℓK,
            if hv : ℓ + 2 ≤ K then .wait (ℓ + 1) (by omega) hv else .snk) = none := by
          split_ifs <;> simp [origEdgeOfEqualized, origVertex]
        rw [List.filterMap_cons_none hnone, ih.2]

private theorem origVertex_equalizedNode {V K u ℓ : ℕ} (hV : 2 ≤ V) (hu : u < V)
    (hx : u = 0 ∧ ℓ = 0 ∨ 1 ≤ u ∧ u + 2 ≤ V ∧ 1 ≤ ℓ ∧ ℓ + 1 ≤ K ∧ ℓ ≤ u) :
    origVertex hV (equalizedNode V K u ℓ) = ⟨u, hu⟩ ∧
      equalizedVertexLayer K (equalizedNode V K u ℓ) = ℓ := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨hu1, hu2, hℓ1, hℓK, hℓu⟩
  · simp [equalizedNode, origVertex, equalizedVertexLayer]
  · simp [equalizedNode, show u ≠ 0 by omega, hu1, hu2, hℓ1, hℓK, hℓu,
      origVertex, equalizedVertexLayer]

private theorem toEqualizedWalk_spec {V K : ℕ} (hV : 2 ≤ V) (hK : 2 ≤ K)
    {E : Finset (Fin V × Fin V)} (hDAG : ∀ e ∈ E, e.1 < e.2) :
    ∀ {p : List (Fin V × Fin V)} {u ℓ : ℕ} (hu : u < V),
      IsDirectedWalk E ⟨u, hu⟩ ⟨V - 1, by omega⟩ p → ℓ + p.length ≤ K →
      (u = 0 ∧ ℓ = 0 ∨ 1 ≤ u ∧ u + 2 ≤ V ∧ 1 ≤ ℓ ∧ ℓ + 1 ≤ K ∧ ℓ ≤ u) →
      IsDirectedWalk (equalizedEdges hV K E) (equalizedNode V K u ℓ) .snk
        (toEqualizedWalk V K ℓ p) ∧
      List.filterMap (origEdgeOfEqualized hV) (toEqualizedWalk V K ℓ p) = p
  | [], _, _, _, hp, _, hx => by
      cases hp; rcases hx with ⟨h0, _⟩ | ⟨_, hu2, _, _, _⟩ <;> simp_all <;> omega
  | [e], u, ℓ, hu, hp, hlen, hx => by
      cases hp with
      | cons he h1 h2 ht =>
          cases ht; have hℓK : ℓ + 1 ≤ K := by simp only [List.length_singleton] at hlen; omega
          have hwait := equalizedWaitChain_spec hV E (K - (ℓ + 1)) (ℓ + 1) (by omega)
            (Nat.add_sub_of_le hℓK)
          have hnode2 : equalizedNode V K e.2.1 (ℓ + 1) =
              if h : ℓ + 1 + 1 ≤ K then .wait (ℓ + 1) (by omega) h else .snk := by
            rw [h2]; dsimp [Fin.val]; simp only [equalizedNode]
            have hnot : ¬ (1 ≤ V - 1 ∧ (V - 1) + 2 ≤ V ∧ 1 ≤ ℓ + 1 ∧ (ℓ + 1) + 1 ≤ K ∧
                ℓ + 1 ≤ V - 1) := by omega
            simp only [show V - 1 ≠ 0 by omega, ↓reduceIte, hnot, ↓reduceDIte]
            split_ifs with h1' h2' <;> first | rfl | omega
          obtain ⟨horig1, hlay1⟩ := origVertex_equalizedNode hV hu hx
          have horig2 : origVertex hV (equalizedNode V K e.2.1 (ℓ + 1)) = e.2 := by
            rw [hnode2]; split_ifs <;> exact Fin.ext (by simp [origVertex, h2])
          have hlay2 : equalizedVertexLayer K (equalizedNode V K e.2.1 (ℓ + 1)) = ℓ + 1 := by
            rw [hnode2]; split_ifs <;> simp [equalizedVertexLayer]; omega
          have hedge : (equalizedNode V K u ℓ, equalizedNode V K e.2.1 (ℓ + 1)) ∈
              equalizedEdges hV K E := by
            simp only [equalizedEdges, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by rw [hlay1, hlay2], Or.inr ⟨?_, ?_⟩⟩
            · rw [horig1]; intro hEq; have := Fin.ext_iff.mp hEq
              have hlt := hDAG _ he; rw [h1, h2] at hlt; simp at hlt this; omega
            · rw [horig1, horig2, ← h1]; exact he
          have horig_e : origEdgeOfEqualized hV
              (equalizedNode V K u ℓ, equalizedNode V K e.2.1 (ℓ + 1)) = some e := by
            rw [origEdgeOfEqualized, horig1, horig2, ← h1]; simp [hDAG _ he]
          simp only [toEqualizedWalk, h1]
          refine ⟨IsDirectedWalk.cons hedge rfl rfl (by rw [hnode2]; exact hwait.1), ?_⟩
          rw [List.filterMap_cons_some horig_e]; exact congrArg (e :: ·) hwait.2
  | e :: f :: t, u, ℓ, hu, hp, hlen, hx => by
      cases hp with
      | @cons _ _ _ _ _ he h1 h2 ht =>
          have hv_lt : e.2.1 < V - 1 := by
            have hlt := isDirectedWalk_lt hDAG ht; rw [← h2] at hlt
            simp only [List.length_cons] at hlt; omega
          have hlt_e := hDAG _ he; rw [h1] at hlt_e
          have hcn : 1 ≤ e.2.1 ∧ e.2.1 + 2 ≤ V ∧ 1 ≤ ℓ + 1 ∧ (ℓ + 1) + 1 ≤ K ∧
              ℓ + 1 ≤ e.2.1 := by
            simp only [List.length_cons] at hlen; refine ⟨?_, by omega, by omega, by omega, ?_⟩
            · change u < e.2.1 at hlt_e; omega
            · rcases hx with ⟨_, rfl⟩ | ⟨_, _, _, _, hℓu⟩ <;> change u < e.2.1 at hlt_e <;> omega
          have ih := toEqualizedWalk_spec hV hK hDAG e.2.2 (by simpa [← h2] using ht)
            (by simp only [List.length_cons] at hlen ⊢; omega) (Or.inr hcn)
          have hnode2 : equalizedNode V K e.2.1 (ℓ + 1) =
              .layered e.2.1 (ℓ + 1) hcn.1 hcn.2.1 hcn.2.2.1 hcn.2.2.2.1 hcn.2.2.2.2 := by
            simp [equalizedNode, show e.2.1 ≠ 0 by omega, hcn]
          obtain ⟨horig1, hlay1⟩ := origVertex_equalizedNode hV hu hx
          have horig2 : origVertex hV (equalizedNode V K e.2.1 (ℓ + 1)) = e.2 := by
            rw [hnode2]; exact Fin.ext (by simp [origVertex])
          have hlay2 : equalizedVertexLayer K (equalizedNode V K e.2.1 (ℓ + 1)) = ℓ + 1 := by
            rw [hnode2]; rfl
          have hf1 : f.1 = e.2 := by cases ht with | cons _ h1' _ _ => exact h1'.trans h2.symm
          simp only [toEqualizedWalk, h1]
          refine ⟨IsDirectedWalk.cons ?_ rfl (by rw [← hf1]) ih.1, ?_⟩
          · simp only [equalizedEdges, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by rw [hlay1, hlay2], Or.inr ⟨?_, ?_⟩⟩
            · rw [horig1]; intro hEq; have := Fin.ext_iff.mp hEq; dsimp at this; omega
            · rw [horig1, horig2, ← h1]; exact he
          · have horig_e : origEdgeOfEqualized hV
                (equalizedNode V K u ℓ, equalizedNode V K e.2.1 (ℓ + 1)) = some e := by
              rw [origEdgeOfEqualized, horig1, horig2, ← h1]; simp [hDAG _ he]
            rw [List.filterMap_cons_some horig_e]; congr 1
            simpa [toEqualizedWalk, hf1] using ih.2

private theorem fromEqualizedWalk_spec {V K : ℕ} (hV : 2 ≤ V)
    {E : Finset (Fin V × Fin V)} (hDAG : ∀ e ∈ E, e.1 < e.2) :
    ∀ {a : EqualizedVertex V K} {q : List (EqualizedVertex V K × EqualizedVertex V K)},
      IsDirectedWalk (equalizedEdges hV K E) a .snk q →
      IsDirectedWalk E (origVertex hV a) ⟨V - 1, by omega⟩
        (List.filterMap (origEdgeOfEqualized hV) q)
  | _, _, .nil _ => by simp [origVertex, IsDirectedWalk.nil]
  | _, _, .cons (e := e) he h1 h2 ht => by
      have ih := fromEqualizedWalk_spec hV hDAG ht
      rcases ((Finset.mem_filter.mp he).2).2 with hw | ⟨_, ho⟩
      · obtain ⟨ha, hb⟩ := origVertex_wait_edge hV hw
        have horig_eq : origVertex hV e.1 = origVertex hV e.2 := ha.trans hb.symm
        have hnone : origEdgeOfEqualized hV e = none := by simp [origEdgeOfEqualized, horig_eq]
        rw [List.filterMap_cons_none hnone, ← h1, horig_eq, h2]; exact ih
      · have hs : origEdgeOfEqualized hV e = some (origVertex hV e.1, origVertex hV e.2) := by
          simp [origEdgeOfEqualized, hDAG _ ho]
        rw [List.filterMap_cons_some hs]
        exact IsDirectedWalk.cons ho (by simp [h1]) (by simp [h2]) ih

private theorem fromEqualizedWalk_inj {V K : ℕ} (hV : 2 ≤ V) (hK : 1 ≤ K)
    {E : Finset (Fin V × Fin V)} (hDAG : ∀ e ∈ E, e.1 < e.2) :
    ∀ {a : EqualizedVertex V K} {q₁ q₂ : List (EqualizedVertex V K × EqualizedVertex V K)},
      IsDirectedWalk (equalizedEdges hV K E) a .snk q₁ →
      IsDirectedWalk (equalizedEdges hV K E) a .snk q₂ →
      List.filterMap (origEdgeOfEqualized hV) q₁ = List.filterMap (origEdgeOfEqualized hV) q₂ →
      q₁ = q₂
  | _, _, _, .nil _, .nil _, _ => rfl
  | _, _, _, .nil _, .cons he' h1' h2' ht', _ | _, _, _, .cons he' h1' h2' ht', .nil _, _ => by
      have hl1 := ((Finset.mem_filter.mp he').2).1
      have hl2 := isDirectedWalk_equalized_layer hV E ht'
      rw [h1', h2'] at hl1; simp only [equalizedVertexLayer] at hl1 hl2; omega
  | _, e₁ :: t₁, e₂ :: t₂, .cons he₁ h1₁ h2₁ ht₁, .cons he₂ h1₂ h2₂ ht₂, hfm => by
      have hl1 := ((Finset.mem_filter.mp he₁).2).1; have hl2 := ((Finset.mem_filter.mp he₂).2).1
      have hlay : equalizedVertexLayer K e₁.2 = equalizedVertexLayer K e₂.2 := by
        rw [hl1, hl2, h1₁, h1₂]
      have horig_eq : origVertex hV e₁.2 = origVertex hV e₂.2 := by
        rcases ((Finset.mem_filter.mp he₁).2).2 with hw₁ | ⟨hna₁, ho₁⟩ <;>
          rcases ((Finset.mem_filter.mp he₂).2).2 with hw₂ | ⟨hna₂, ho₂⟩
        · exact (origVertex_wait_edge hV hw₁).2.trans (origVertex_wait_edge hV hw₂).2.symm
        · exact absurd (h1₂.symm ▸ h1₁ ▸ (origVertex_wait_edge hV hw₁).1) hna₂
        · exact absurd (h1₁.symm ▸ h1₂ ▸ (origVertex_wait_edge hV hw₂).1) hna₁
        · have hs₁ : origEdgeOfEqualized hV e₁ = some (origVertex hV e₁.1, origVertex hV e₁.2) :=
            by simp [origEdgeOfEqualized, hDAG _ ho₁]
          have hs₂ : origEdgeOfEqualized hV e₂ = some (origVertex hV e₂.1, origVertex hV e₂.2) :=
            by simp [origEdgeOfEqualized, hDAG _ ho₂]
          rw [List.filterMap_cons_some hs₁, List.filterMap_cons_some hs₂] at hfm
          exact congrArg Prod.snd (List.cons.inj hfm).1
      have he_eq : e₁ = e₂ :=
        Prod.ext (h1₁.trans h1₂.symm) (equalizedVertex_ext_layer_orig hV hK hlay horig_eq)
      subst he_eq
      have hfm_tail : List.filterMap (origEdgeOfEqualized hV) t₁ =
          List.filterMap (origEdgeOfEqualized hV) t₂ := by
        rcases ((Finset.mem_filter.mp he₁).2).2 with hw | ⟨_, ho⟩
        · obtain ⟨ha, hb⟩ := origVertex_wait_edge hV hw
          have hnone : origEdgeOfEqualized hV e₁ = none := by
            simp [origEdgeOfEqualized, ha.trans hb.symm]
          simpa [List.filterMap_cons_none hnone] using hfm
        · have hs : origEdgeOfEqualized hV e₁ = some (origVertex hV e₁.1, origVertex hV e₁.2) :=
            by simp [origEdgeOfEqualized, hDAG _ ho]
          rw [List.filterMap_cons_some hs, List.filterMap_cons_some hs] at hfm
          exact (List.cons.inj hfm).2
      rw [fromEqualizedWalk_inj hV hK hDAG (h2₁ ▸ ht₁) (h2₂ ▸ ht₂) hfm_tail]

/-- Explicit weight-preserving bijection between `0`-to-`(V - 1)` paths in the original DAG `E`
and `src`-to-`snk` paths (all of length `K`) in the equalized DAG. -/
@[nolint defsWithUnderscore]
noncomputable def dagToEqualizedPathEquiv {V K : ℕ} (hV : 2 ≤ V) (hK : 2 ≤ K)
    {E : Finset (Fin V × Fin V)} (hDAG : ∀ e ∈ E, e.1 < e.2)
    (hmax : ∀ p ∈ dagPaths hV E, p.length ≤ K) : dagPaths hV E ≃ equalizedPaths hV K E where
  toFun p := ⟨toEqualizedWalk V K 0 p.1, by
    rw [mem_equalizedPaths_iff]
    exact (toEqualizedWalk_spec hV hK hDAG (by omega) ((mem_dagPaths_iff hV E hDAG).mp p.2)
      (by simpa using hmax p.1 p.2) (Or.inl ⟨rfl, rfl⟩)).1⟩
  invFun q := ⟨List.filterMap (origEdgeOfEqualized hV) q.1, by
    rw [mem_dagPaths_iff hV E hDAG]
    exact fromEqualizedWalk_spec hV hDAG ((mem_equalizedPaths_iff hV K E).mp q.2)⟩
  left_inv p := by
    ext1; exact (toEqualizedWalk_spec hV hK hDAG (by omega) ((mem_dagPaths_iff hV E hDAG).mp p.2)
      (by simpa using hmax p.1 p.2) (Or.inl ⟨rfl, rfl⟩)).2
  right_inv q := by
    ext1; have hq_walk := (mem_equalizedPaths_iff hV K E).mp q.2
    have hfm_walk := fromEqualizedWalk_spec hV hDAG hq_walk
    have hto := toEqualizedWalk_spec hV hK hDAG (by omega) hfm_walk
      (by simpa using hmax _ ((mem_dagPaths_iff hV E hDAG).mpr hfm_walk)) (Or.inl ⟨rfl, rfl⟩)
    exact fromEqualizedWalk_inj hV (by omega) hDAG hto.1 hq_walk hto.2

/-- Binary edge-incidence vector in `ℝ^d` of a path `q` in the equalized DAG under
`eEquiv : Fin d ≃ equalizedEdges hV K E`. -/
@[nolint defsWithUnderscore]
def equalizedPathVector {V K d : ℕ} {hV : 2 ≤ V} {E : Finset (Fin V × Fin V)}
    (eEquiv : Fin d ≃ equalizedEdges hV K E)
    (q : List (EqualizedVertex V K × EqualizedVertex V K)) (i : Fin d) : ℝ :=
  if (eEquiv i).1 ∈ q then 1 else 0
theorem equalizedPathVector_def {V K d : ℕ} {hV : 2 ≤ V} {E : Finset (Fin V × Fin V)}
    (eEquiv : Fin d ≃ equalizedEdges hV K E)
    (q : List (EqualizedVertex V K × EqualizedVertex V K)) :
    equalizedPathVector eEquiv q = fun i ↦ if (eEquiv i).1 ∈ q then 1 else 0 := by
  ext i; unfold equalizedPathVector; rfl
@[simp] theorem equalizedPathVector_apply {V K d : ℕ} {hV : 2 ≤ V} {E : Finset (Fin V × Fin V)}
    (eEquiv : Fin d ≃ equalizedEdges hV K E)
    (q : List (EqualizedVertex V K × EqualizedVertex V K)) (i : Fin d) :
    equalizedPathVector eEquiv q i = if (eEquiv i).1 ∈ q then 1 else 0 := by
  unfold equalizedPathVector; rfl

/-- Combinatorial action set of `src`-to-`snk` path incidence vectors in the equalized DAG. -/
@[nolint defsWithUnderscore]
noncomputable def equalizedPathActions {V K d : ℕ} (hV : 2 ≤ V) (E : Finset (Fin V × Fin V))
    (eEquiv : Fin d ≃ equalizedEdges hV K E) : Finset (Fin d → ℝ) := by
  classical exact (equalizedPaths hV K E).image (equalizedPathVector eEquiv)

private theorem sum_equalizedPathVector_fn {V K d : ℕ} (hV : 2 ≤ V) (E : Finset (Fin V × Fin V))
    (eEquiv : Fin d ≃ equalizedEdges hV K E) (f : EqualizedVertex V K × EqualizedVertex V K → ℝ)
    {q : List (EqualizedVertex V K × EqualizedVertex V K)} (hq : q ∈ equalizedPaths hV K E) :
    (∑ i : Fin d, f (eEquiv i).1 * equalizedPathVector eEquiv q i) = (q.map f).sum := by
  simp only [equalizedPathVector_apply]
  rw [Equiv.sum_comp eEquiv (fun e : equalizedEdges hV K E ↦ f e.1 * if e.1 ∈ q then 1 else 0)]
  change ∑ e ∈ (equalizedEdges hV K E).attach,
    (fun x ↦ f x * if x ∈ q then (1 : ℝ) else 0) e.1 = _
  rw [Finset.sum_attach (equalizedEdges hV K E) (fun x ↦ f x * if x ∈ q then (1 : ℝ) else 0)]
  simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hfilt : (equalizedEdges hV K E).filter (· ∈ q) = q.toFinset := by
    ext e; simp only [Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
    exact fun heq ↦ isDirectedWalk_mem ((mem_equalizedPaths_iff hV K E).mp hq) e heq
  rw [hfilt, List.sum_toFinset f (equalizedPath_nodup hV K E hq)]

/-- Whenever `1 ≤ K` and `(equalizedPaths hV K E).Nonempty`, `equalizedPathActions hV E eEquiv` is
a uniform combinatorial action set of size `K`. -/
theorem isUniformCombActionSet_equalizedPathActions {V K d : ℕ} (hV : 2 ≤ V) (hK : 1 ≤ K)
    (E : Finset (Fin V × Fin V)) (eEquiv : Fin d ≃ equalizedEdges hV K E)
    (hne : (equalizedPaths hV K E).Nonempty) :
    IsUniformCombActionSet K (equalizedPathActions hV E eEquiv) := by
  rw [isUniformCombActionSet_iff]; rcases hne with ⟨q₀, hq₀⟩
  have hKd : K ≤ d := by
    have hsub : q₀.toFinset ⊆ equalizedEdges hV K E := fun e he ↦
      isDirectedWalk_mem ((mem_equalizedPaths_iff hV K E).mp hq₀) e (List.mem_toFinset.mp he)
    calc K = q₀.length := (equalizedPath_length_eq hV K E hq₀).symm
      _ = q₀.toFinset.card := (List.toFinset_card_of_nodup (equalizedPath_nodup hV K E hq₀)).symm
      _ ≤ (equalizedEdges hV K E).card := Finset.card_le_card hsub
      _ = Fintype.card (equalizedEdges hV K E) := (Fintype.card_coe _).symm
      _ = d := by simpa using Fintype.card_congr eEquiv.symm
  refine ⟨⟨equalizedPathVector eEquiv q₀,
      by classical exact Finset.mem_image_of_mem _ hq₀⟩, hK, hKd, fun M hM ↦ ?_⟩
  classical rcases Finset.mem_image.mp hM with ⟨q, hq, rfl⟩
  refine ⟨isBinaryVector_iff.mpr fun i ↦ by
    simp only [equalizedPathVector_apply]; split_ifs <;> simp, ?_⟩
  have hs := sum_equalizedPathVector_fn hV E eEquiv (fun _ ↦ (1 : ℝ)) hq
  simp only [one_mul, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one,
    equalizedPath_length_eq hV K E hq] at hs; exact hs

/-- Weight-preservation identity: the linear reward of `equalizedPathVector eEquiv q` under
`equalizedEdgeWeight hV w` equals the total original-edge weight along
`q.filterMap (origEdgeOfEqualized hV)`. -/
theorem dotProduct_equalizedPathVector {V K d : ℕ} (hV : 2 ≤ V) (E : Finset (Fin V × Fin V))
    (eEquiv : Fin d ≃ equalizedEdges hV K E) (w : Fin V × Fin V → ℝ)
    {q : List (EqualizedVertex V K × EqualizedVertex V K)} (hq : q ∈ equalizedPaths hV K E) :
    dotProduct (fun i ↦ equalizedEdgeWeight hV w (eEquiv i).1) (equalizedPathVector eEquiv q) =
      ((q.filterMap (origEdgeOfEqualized hV)).map w).sum := by
  simpa [dotProduct] using
    (sum_equalizedPathVector_fn hV E eEquiv (equalizedEdgeWeight hV w) hq).trans
      (sum_equalizedEdgeWeight_map hV w q)

section

private noncomputable def pickBetterWalk {V K : ℕ}
    (w : EqualizedVertex V K × EqualizedVertex V K → ℝ)
    (a b : Option (List (EqualizedVertex V K × EqualizedVertex V K))) :
    Option (List (EqualizedVertex V K × EqualizedVertex V K)) :=
  match a, b with
  | none, y => y
  | x, none => x
  | some p, some q => by classical exact if (p.map w).sum ≤ (q.map w).sum then some q else some p

private theorem pickBetterWalk_left {V K : ℕ}
    (w : EqualizedVertex V K × EqualizedVertex V K → ℝ)
    {a : Option (List (EqualizedVertex V K × EqualizedVertex V K))}
    (b : Option (List (EqualizedVertex V K × EqualizedVertex V K)))
    {p : List (EqualizedVertex V K × EqualizedVertex V K)} (ha : a = some p) :
    ∃ q, pickBetterWalk w a b = some q ∧ (p.map w).sum ≤ (q.map w).sum := by
  subst ha
  rcases b with _ | q
  · exact ⟨p, rfl, le_rfl⟩
  · dsimp only [pickBetterWalk]
    split_ifs with h
    · exact ⟨q, rfl, h⟩
    · exact ⟨p, rfl, le_rfl⟩

private theorem pickBetterWalk_right {V K : ℕ}
    (w : EqualizedVertex V K × EqualizedVertex V K → ℝ)
    (a : Option (List (EqualizedVertex V K × EqualizedVertex V K)))
    {b : Option (List (EqualizedVertex V K × EqualizedVertex V K))}
    {q : List (EqualizedVertex V K × EqualizedVertex V K)} (hb : b = some q) :
    ∃ qBest, pickBetterWalk w a b = some qBest ∧ (q.map w).sum ≤ (qBest.map w).sum := by
  subst hb
  rcases a with _ | p
  · exact ⟨q, rfl, le_rfl⟩
  · dsimp only [pickBetterWalk]
    split_ifs with h
    · exact ⟨q, rfl, le_rfl⟩
    · exact ⟨p, rfl, (lt_of_not_ge h).le⟩

private theorem pickBetterWalk_prop {V K : ℕ}
    (w : EqualizedVertex V K × EqualizedVertex V K → ℝ)
    {P : List (EqualizedVertex V K × EqualizedVertex V K) → Prop}
    {a b : Option (List (EqualizedVertex V K × EqualizedVertex V K))}
    (ha : ∀ p, a = some p → P p) (hb : ∀ q, b = some q → P q)
    {r : List (EqualizedVertex V K × EqualizedVertex V K)} (hr : pickBetterWalk w a b = some r) :
    P r := by
  rcases a with _ | p <;> rcases b with _ | q <;> dsimp only [pickBetterWalk] at hr
  · contradiction
  · cases Option.some.inj hr; exact hb _ rfl
  · cases Option.some.inj hr; exact ha _ rfl
  · split_ifs at hr
    · cases Option.some.inj hr; exact hb _ rfl
    · cases Option.some.inj hr; exact ha _ rfl

private noncomputable def dpWalkStep {V K d : ℕ} {hV : 2 ≤ V} {E : Finset (Fin V × Fin V)}
    (eEquiv : Fin d ≃ equalizedEdges hV K E)
    (w : EqualizedVertex V K × EqualizedVertex V K → ℝ)
    (sub : EqualizedVertex V K → Option (List (EqualizedVertex V K × EqualizedVertex V K)))
    (u : EqualizedVertex V K)
    (acc : Option (List (EqualizedVertex V K × EqualizedVertex V K))) (i : Fin d) :
    Option (List (EqualizedVertex V K × EqualizedVertex V K)) := by
  classical
  let e := (eEquiv i).1
  exact if e.1 = u then pickBetterWalk w acc ((sub e.2).map (e :: ·)) else acc

private noncomputable def dpWalk {V K d : ℕ} {hV : 2 ≤ V} {E : Finset (Fin V × Fin V)}
    (eEquiv : Fin d ≃ equalizedEdges hV K E)
    (w : EqualizedVertex V K × EqualizedVertex V K → ℝ) :
    ℕ → EqualizedVertex V K → Option (List (EqualizedVertex V K × EqualizedVertex V K))
  | 0, u => by classical exact if u = .snk then some [] else none
  | r + 1, u => (List.finRange d).foldl (dpWalkStep eEquiv w (dpWalk eEquiv w r) u) none

private theorem foldl_dpWalkStep_sound {V K d : ℕ} {hV : 2 ≤ V} {E : Finset (Fin V × Fin V)}
    (eEquiv : Fin d ≃ equalizedEdges hV K E)
    (w : EqualizedVertex V K × EqualizedVertex V K → ℝ)
    (sub : EqualizedVertex V K → Option (List (EqualizedVertex V K × EqualizedVertex V K)))
    (hsub : ∀ v t, sub v = some t → IsDirectedWalk (equalizedEdges hV K E) v .snk t)
    (u : EqualizedVertex V K) :
    ∀ (xs : List (Fin d)) (init : Option (List (EqualizedVertex V K × EqualizedVertex V K))),
      (∀ p, init = some p → IsDirectedWalk (equalizedEdges hV K E) u .snk p) →
      ∀ q, xs.foldl (dpWalkStep eEquiv w sub u) init = some q →
        IsDirectedWalk (equalizedEdges hV K E) u .snk q
  | [], init, hinit, q, hq => hinit q hq
  | i :: tail, init, hinit, q, hq => by
      refine foldl_dpWalkStep_sound eEquiv w sub hsub u tail (dpWalkStep eEquiv w sub u init i)
        (fun p hp ↦ ?_) q hq
      dsimp only [dpWalkStep] at hp
      split_ifs at hp with h1
      · refine pickBetterWalk_prop w hinit (fun cand hcand ↦ ?_) hp
        rcases Option.map_eq_some_iff.mp hcand with ⟨t, ht, rfl⟩
        exact IsDirectedWalk.cons (eEquiv i).2 h1 rfl (hsub (eEquiv i).1.2 t ht)
      · exact hinit p hp

private theorem dpWalk_sound {V K d : ℕ} {hV : 2 ≤ V} {E : Finset (Fin V × Fin V)}
    (eEquiv : Fin d ≃ equalizedEdges hV K E)
    (w : EqualizedVertex V K × EqualizedVertex V K → ℝ) :
    ∀ (r : ℕ) (u : EqualizedVertex V K)
      {q : List (EqualizedVertex V K × EqualizedVertex V K)},
      dpWalk eEquiv w r u = some q → IsDirectedWalk (equalizedEdges hV K E) u .snk q
  | 0, u, q, hq => by
      dsimp only [dpWalk] at hq
      split_ifs at hq with hu
      · cases Option.some.inj hq; subst hu; exact IsDirectedWalk.nil EqualizedVertex.snk
  | r + 1, u, q, hq =>
      foldl_dpWalkStep_sound eEquiv w (dpWalk eEquiv w r)
        (fun v _ ht ↦ dpWalk_sound eEquiv w r v ht) u (List.finRange d) none
        (fun _ h ↦ by simp at h) q hq

private theorem foldl_dpWalkStep_mono {V K d : ℕ} {hV : 2 ≤ V} {E : Finset (Fin V × Fin V)}
    (eEquiv : Fin d ≃ equalizedEdges hV K E)
    (w : EqualizedVertex V K × EqualizedVertex V K → ℝ)
    (sub : EqualizedVertex V K → Option (List (EqualizedVertex V K × EqualizedVertex V K)))
    (u : EqualizedVertex V K) :
    ∀ (xs : List (Fin d)) {init : Option (List (EqualizedVertex V K × EqualizedVertex V K))}
      {p : List (EqualizedVertex V K × EqualizedVertex V K)}, init = some p →
      ∃ q, xs.foldl (dpWalkStep eEquiv w sub u) init = some q ∧ (p.map w).sum ≤ (q.map w).sum
  | [], _, p, hp => ⟨p, hp, le_rfl⟩
  | i :: tail, init, p, hp => by
      have hstep : ∃ p', dpWalkStep eEquiv w sub u init i = some p' ∧
          (p.map w).sum ≤ (p'.map w).sum := by
        dsimp only [dpWalkStep]
        split_ifs
        · exact pickBetterWalk_left w _ hp
        · exact ⟨p, hp, le_rfl⟩
      rcases hstep with ⟨p', hp', hsum₁⟩
      rcases foldl_dpWalkStep_mono eEquiv w sub u tail hp' with ⟨q, hq, hsum₂⟩
      exact ⟨q, hq, hsum₁.trans hsum₂⟩

private theorem foldl_dpWalkStep_mem {V K d : ℕ} {hV : 2 ≤ V} {E : Finset (Fin V × Fin V)}
    (eEquiv : Fin d ≃ equalizedEdges hV K E)
    (w : EqualizedVertex V K × EqualizedVertex V K → ℝ)
    (sub : EqualizedVertex V K → Option (List (EqualizedVertex V K × EqualizedVertex V K)))
    (u : EqualizedVertex V K) :
    ∀ (xs : List (Fin d)) (init : Option (List (EqualizedVertex V K × EqualizedVertex V K)))
      {i₀ : Fin d}, i₀ ∈ xs → (eEquiv i₀).1.1 = u →
      ∀ {t : List (EqualizedVertex V K × EqualizedVertex V K)},
      sub (eEquiv i₀).1.2 = some t →
      ∃ qBest, xs.foldl (dpWalkStep eEquiv w sub u) init = some qBest ∧
        (((eEquiv i₀).1 :: t).map w).sum ≤ (qBest.map w).sum
  | [], _, _, hi₀, _, _, _ => by simp at hi₀
  | i :: tail, init, i₀, hi₀, hu, t, ht => by
      rcases List.mem_cons.mp hi₀ with rfl | htail
      · have hcand : dpWalkStep eEquiv w sub u init i₀ =
            pickBetterWalk w init (some ((eEquiv i₀).1 :: t)) := by
          simp [dpWalkStep, hu, ht]
        obtain ⟨p', hp', hsum₁⟩ := pickBetterWalk_right w init (b := some ((eEquiv i₀).1 :: t)) rfl
        have hp'' : dpWalkStep eEquiv w sub u init i₀ = some p' := hcand.trans hp'
        rcases foldl_dpWalkStep_mono eEquiv w sub u tail hp'' with ⟨qBest, hqBest, hsum₂⟩
        exact ⟨qBest, hqBest, hsum₁.trans hsum₂⟩
      · exact foldl_dpWalkStep_mem eEquiv w sub u tail (dpWalkStep eEquiv w sub u init i)
          htail hu ht

private theorem dpWalk_ge {V K d : ℕ} {hV : 2 ≤ V} {E : Finset (Fin V × Fin V)}
    (eEquiv : Fin d ≃ equalizedEdges hV K E)
    (w : EqualizedVertex V K × EqualizedVertex V K → ℝ) :
    ∀ {u : EqualizedVertex V K} {q : List (EqualizedVertex V K × EqualizedVertex V K)},
      IsDirectedWalk (equalizedEdges hV K E) u .snk q →
      ∃ qBest, dpWalk eEquiv w q.length u = some qBest ∧ (q.map w).sum ≤ (qBest.map w).sum
  | _, _, .nil _ => ⟨[], by simp [dpWalk], le_rfl⟩
  | u, _, .cons (e := e) (t := t) he h1 h2 ht => by
      rcases dpWalk_ge eEquiv w ht with ⟨tBest, htBest, hsum_t⟩
      let i₀ : Fin d := eEquiv.symm ⟨e, he⟩
      have he_eq : (eEquiv i₀).1 = e := congrArg Subtype.val (eEquiv.apply_symm_apply ⟨e, he⟩)
      have hu : (eEquiv i₀).1.1 = u := by rw [he_eq, h1]
      have ht_sub : dpWalk eEquiv w t.length (eEquiv i₀).1.2 = some tBest := by
        rwa [he_eq, h2]
      rcases foldl_dpWalkStep_mem eEquiv w (dpWalk eEquiv w t.length) u
          (List.finRange d) none (List.mem_finRange i₀) hu ht_sub with ⟨qBest, hqBest, hsum_q⟩
      refine ⟨qBest, ?_, ?_⟩
      · simpa [dpWalk, List.length_cons] using hqBest
      · have hle : ((e :: t).map w).sum ≤ ((e :: tBest).map w).sum := by
          simp only [List.map_cons, List.sum_cons]
          linarith
        exact hle.trans (by simpa [he_eq] using hsum_q)

end

/-- Linear maximization oracle on `equalizedPathActions hV E eEquiv` via backward dynamic
programming over layers `0..K` in the equalized DAG (`appendix.tex:1014`). -/
@[nolint defsWithUnderscore]
noncomputable def equalizedPathLinearMaxOracle {V K d : ℕ} (hV : 2 ≤ V)
    (E : Finset (Fin V × Fin V)) (eEquiv : Fin d ≃ equalizedEdges hV K E)
    (hne : (equalizedPaths hV K E).Nonempty) :
    Optimization.LinearMaxOracle d (equalizedPathActions hV E eEquiv : Set (Fin d → ℝ)) where
  maximizer c :=
    let w : EqualizedVertex V K × EqualizedVertex V K → ℝ := fun e ↦
      if he : e ∈ equalizedEdges hV K E then c (eEquiv.symm ⟨e, he⟩) else 0
    equalizedPathVector eEquiv ((dpWalk eEquiv w K .src).getD [])
  maximizer_mem c := by
    classical
    rcases hne with ⟨q₀, hq₀⟩
    have hq₀_walk := (mem_equalizedPaths_iff hV K E).mp hq₀
    let w : EqualizedVertex V K × EqualizedVertex V K → ℝ := fun e ↦
      if he : e ∈ equalizedEdges hV K E then c (eEquiv.symm ⟨e, he⟩) else 0
    obtain ⟨qBest, hdp, _⟩ := dpWalk_ge eEquiv w hq₀_walk
    rw [equalizedPath_length_eq hV K E hq₀] at hdp
    change equalizedPathVector eEquiv ((dpWalk eEquiv w K .src).getD []) ∈
      (equalizedPathActions hV E eEquiv : Set (Fin d → ℝ))
    rw [hdp, Option.getD_some, Finset.mem_coe, equalizedPathActions]
    exact Finset.mem_image_of_mem _
      ((mem_equalizedPaths_iff hV K E).mpr (dpWalk_sound eEquiv w K .src hdp))
  maximizer_spec c x hx := by
    classical
    rw [Finset.mem_coe, equalizedPathActions, Finset.mem_image] at hx
    rcases hx with ⟨q, hq, rfl⟩
    let w : EqualizedVertex V K × EqualizedVertex V K → ℝ := fun e ↦
      if he : e ∈ equalizedEdges hV K E then c (eEquiv.symm ⟨e, he⟩) else 0
    obtain ⟨qBest, hdp, hsum_le⟩ := dpWalk_ge eEquiv w ((mem_equalizedPaths_iff hV K E).mp hq)
    rw [equalizedPath_length_eq hV K E hq] at hdp
    have hqBest_mem : qBest ∈ equalizedPaths hV K E :=
      (mem_equalizedPaths_iff hV K E).mpr (dpWalk_sound eEquiv w K .src hdp)
    have hdot : ∀ q' ∈ equalizedPaths hV K E,
        dotProduct c (equalizedPathVector eEquiv q') = (q'.map w).sum := fun q' hq' ↦ by
      have hw : ∀ i : Fin d, c i = w (eEquiv i).1 := fun i ↦ by
        dsimp only [w]
        simp [(eEquiv i).2]
      simp only [dotProduct]
      rw [Finset.sum_congr rfl fun i _ ↦ by rw [hw i]]
      exact sum_equalizedPathVector_fn hV E eEquiv w hq'
    change dotProduct c (equalizedPathVector eEquiv q) ≤
      dotProduct c (equalizedPathVector eEquiv ((dpWalk eEquiv w K .src).getD []))
    rw [hdp, Option.getD_some, hdot q hq, hdot qBest hqBest_mem]
    exact hsum_le

end Papers.arxiv_2602_02087

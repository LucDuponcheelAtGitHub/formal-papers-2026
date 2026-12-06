module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Patrick Schmitteckert,
   "Non-isomorphic graphs have distinct vertex-Ramsey classes", arXiv:2610.03704,
   https://arxiv.org/abs/2610.03704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BlockOrder
public import Papers.arxiv_2610_03704.Defs
import PaperLib.Combinatorics.GirthRamseyTheory.InducedVertexRamsey
import Papers.arxiv_2610_03704.HypergraphConstruction

/-!
# Connected Induced Vertex-Ramsey Separation via Iterated Attachment Graphs

This module formalizes the connected case of the induced vertex-Ramsey separation proof from
`Vertex-Ramsey-ArXiv-v1.tex` (`arXiv:2610.03704v1`) under standard
Lean axioms: for every integer `k ≥ 2` and any two non-isomorphic finite nonempty connected
simple graphs `H₁` and `H₂`, there exists a finite nonempty graph `G` separating their `k`-color
induced vertex-Ramsey properties, so `ℛ_{ind}^k(H₁) ≠ ℛ_{ind}^k(H₂)`.

Following the paper's proof:
1. After handling the `1`-vertex case via `K₁`, both `H₁` and `H₂` are connected graphs on at
   least two vertices. Orienting `(H₁, H₂)` lexicographically by `(blockOrder, Nat.card)` ensures
   `H₂ ∈ Forb(H₁)` (`not_isIndContained_of_blockOrder_lt_or_eq`).
2. Removing a block-transversal independent set `I` of `H₂` yields a nonempty induced subgraph
   `F = H₂[Iᶜ]` with `F.blockOrder < H₂.blockOrder ≤ H₁.blockOrder`.
3. A finite nonempty base host `A ∈ Forb(H₁) ∩ ℛ_{ind}^k(F)` is constructed either as an edgeless
   pigeonhole graph when `F = ⊥` or via the high-girth hypergraph copy-placement construction when
   `F ≠ ⊥` (`exists_fin_isInducedVertexRamsey_not_isIndContained`).
4. Starting from `A₁ = H₂`, the recursive attachment sequence `A_r` (`iteratedAttachmentGraph`)
   attaches pairwise disjoint copies of the previous stage across all pairs `(φ, u)` of induced
   embeddings `φ : F ↪g A` and vertices `u ∈ I`, joining each fiber to the `φ`-images of the
   `H₂`-neighbors of `u` in `Iᶜ`. Induction on `r` establishes
   `A_r ∈ ℛ_{ind}^r(H₂) \ ℛ_{ind}^r(H₁)` for all `1 ≤ r ≤ k`.

## Main declarations

- `Papers.arxiv_2610_03704.not_isIndContained_of_blockOrder_lt_or_eq`: lexicographic
  `(blockOrder, Nat.card)` tie-breaker certifying `¬ H₁ ⊴ H₂` for non-isomorphic finite graphs.
- `Papers.arxiv_2610_03704.isInducedVertexRamsey_bot_fin`,
  `Papers.arxiv_2610_03704.exists_fin_isInducedVertexRamsey_not_isIndContained`:
  edgeless pigeonhole base host and general base host `A ∈ Forb(H₁) ∩ ℛ_{ind}^k(F)`.
- `Papers.arxiv_2610_03704.iteratedAttachmentVertex`,
  `Papers.arxiv_2610_03704.iteratedAttachmentGraph`: recursive vertex types and attachment
  graphs `A_r`.
- `Papers.arxiv_2610_03704.not_isInducedVertexRamsey_iteratedAttachmentGraph`,
  `Papers.arxiv_2610_03704.isInducedVertexRamsey_iteratedAttachmentGraph`: inductive
  non-membership for `H₁` and membership for `H₂` across `1 ≤ r ≤ k`.
- `Papers.arxiv_2610_03704.exists_fin_inducedVertexRamsey_ne_of_connected`,
  `Papers.arxiv_2610_03704.inducedVertexRamseyClass_ne_of_connected`: connected induced
  vertex-Ramsey separation on `Fin m` (`0 < m`) and at the class level.

## Source correspondence

- `Vertex-Ramsey-ArXiv-v1.tex` (`arXiv:2610.03704v1`):
  - Section 3 (lines 213–228): `K₁` reduction, block-order orientation
    `not_isIndContained_of_blockOrder_lt_or_eq`, and independent-set deletion `F = H₂ - I`.
  - Section 3, Figure 1 (lines 230–312) and lines 315–332: base host
    `A ∈ Forb(H₁) ∩ ℛ_{ind}^k(F)`, recursive attachment sequence `A_r`
    (`iteratedAttachmentVertex`, `iteratedAttachmentGraph`), inductive Ramsey separation, and
    `exists_fin_inducedVertexRamsey_ne_of_connected`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_03704

open SimpleGraph

universe u v

/-! ### 1. Lexicographic Block-Order Tie-Breaker and Base Host `A ∈ Forb(H₁) ∩ ℛ_{ind}^k(F)` -/

section BaseHost

/-- If `H₁` and `H₂` are non-isomorphic finite simple graphs and `(H₂.blockOrder, Nat.card W₂)` is
lexicographically at most `(H₁.blockOrder, Nat.card W₁)`, then `H₁` is not an induced subgraph of
`H₂`. -/
theorem not_isIndContained_of_blockOrder_lt_or_eq {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (hiso : ¬ Nonempty (H₁ ≃g H₂))
    (hord : H₂.blockOrder < H₁.blockOrder ∨
      (H₂.blockOrder = H₁.blockOrder ∧ Nat.card W₂ ≤ Nat.card W₁)) :
    ¬ H₁ ⊴ H₂ := by
  intro h₁₂
  have hβ : H₁.blockOrder ≤ H₂.blockOrder := h₁₂.blockOrder_le
  rcases hord with hlt | ⟨_, hcard_le⟩
  · omega
  · cases nonempty_fintype W₁
    cases nonempty_fintype W₂
    obtain ⟨f⟩ := h₁₂
    have hle₁ : Fintype.card W₁ ≤ Fintype.card W₂ := Fintype.card_le_of_injective f f.injective
    have hle₂ : Fintype.card W₂ ≤ Fintype.card W₁ := by
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_le
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, le_antisymm hle₁ hle₂⟩
    exact hiso ⟨⟨Equiv.ofBijective f hbij, fun {_ _} ↦ f.map_adj_iff⟩⟩

private lemma exists_adj_of_connected_of_one_lt_card {W : Type*} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 1 < Nat.card W) :
    ∃ u v : W, H.Adj u v := by
  cases nonempty_fintype W
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card hcard
  obtain ⟨p⟩ := hconn.preconnected u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ => exact ⟨u, w, hadj⟩

private lemma ne_bot_of_connected_of_one_lt_card {W : Type*} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 1 < Nat.card W) :
    H ≠ ⊥ := by
  obtain ⟨u, v, hadj⟩ := exists_adj_of_connected_of_one_lt_card hconn hcard
  intro hbot
  rw [hbot] at hadj
  exact hadj

/-- An edgeless graph on `k * (|W_F| - 1) + 1` vertices is `k`-color induced vertex-Ramsey for the
edgeless graph on any finite nonempty vertex type `W_F`. -/
theorem isInducedVertexRamsey_bot_fin (k : ℕ) (W_F : Type*) [Finite W_F] [Nonempty W_F] :
    (⊥ : SimpleGraph (Fin (k * (Nat.card W_F - 1) + 1))).IsInducedVertexRamsey
      (fun _ : Fin k ↦ (⊥ : SimpleGraph W_F)) := by
  rw [isInducedVertexRamsey_bot_iff_compl, compl_bot]
  apply isVertexRamsey_top_of_sum_lt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.card_fin]
  omega

/-- Given `2 ≤ k`, a finite connected graph `H₁` on at least two vertices, and a finite nonempty
graph `F` with `F.blockOrder < H₁.blockOrder`, there exists a finite nonempty graph
`A : SimpleGraph (Fin m₀)` (`0 < m₀`) that is `k`-color induced vertex-Ramsey for `F` and contains
no induced copy of `H₁`. -/
theorem exists_fin_isInducedVertexRamsey_not_isIndContained
    {k : ℕ} (hk : 2 ≤ k) {W₁ W_F : Type*} [Finite W₁] [Finite W_F] [Nonempty W_F]
    (H₁ : SimpleGraph W₁) (F : SimpleGraph W_F)
    (hconn₁ : H₁.Connected) (hcard₁ : 1 < Nat.card W₁) (hβ : F.blockOrder < H₁.blockOrder) :
    ∃ (m₀ : ℕ) (A : SimpleGraph (Fin m₀)),
      0 < m₀ ∧ A.IsInducedVertexRamsey (fun _ : Fin k ↦ F) ∧ ¬ H₁ ⊴ A := by
  classical
  have : Nonempty W₁ := hconn₁.nonempty
  obtain ⟨u₀, v₀, hadj₀⟩ := exists_adj_of_connected_of_one_lt_card hconn₁ hcard₁
  by_cases hF : F = ⊥
  · subst hF
    let m₀ := k * (Nat.card W_F - 1) + 1
    refine ⟨m₀, ⊥, by omega, isInducedVertexRamsey_bot_fin k W_F, ?_⟩
    rintro ⟨f⟩
    exact f.map_adj_iff.mpr hadj₀
  · have hβ₂ : 2 ≤ H₁.blockOrder := H₁.two_le_blockOrder_of_adj hadj₀
    obtain ⟨m₀, A, hm₀, hRA, -, hnotA⟩ :=
      exists_fin_isInducedVertexRamsey_and_not_isContained_of_blockOrder_lt
        (by omega : 1 ≤ k) H₁ F hβ₂ hβ
    exact ⟨m₀, A, hm₀, hRA, hnotA⟩

end BaseHost

/-! ### 2. Recursive Iterated Attachment Graphs -/

section IteratedAttachment

/-- Vertex type of the `r`-th iterated attachment graph (with index `0` representing `A₁ = H₂` and
index `r + 1` representing `A_{r + 2}`): starting from `W₂`, each successor stage takes the
disjoint sum of `V_A` with a copy of the previous stage for every pair `(φ, u)` consisting of an
induced embedding `φ : F ↪g A` and a vertex `u ∈ I`. -/
@[expose, nolint defsWithUnderscore]
def iteratedAttachmentVertex (W₂ : Type u) (I : Set W₂) (V_A : Type u)
    (F : SimpleGraph ↑(Iᶜ : Set W₂)) (A : SimpleGraph V_A) : ℕ → Type u
  | 0 => W₂
  | r + 1 => V_A ⊕ ((F ↪g A) × I × iteratedAttachmentVertex W₂ I V_A F A r)

/-- Base vertex type of `iteratedAttachmentVertex`. -/
theorem iteratedAttachmentVertex_zero (W₂ : Type u) (I : Set W₂) (V_A : Type u)
    (F : SimpleGraph ↑(Iᶜ : Set W₂)) (A : SimpleGraph V_A) :
    iteratedAttachmentVertex W₂ I V_A F A 0 = W₂ := by rfl

/-- Step vertex type of `iteratedAttachmentVertex`. -/
theorem iteratedAttachmentVertex_succ (W₂ : Type u) (I : Set W₂) (V_A : Type u)
    (F : SimpleGraph ↑(Iᶜ : Set W₂)) (A : SimpleGraph V_A) (r : ℕ) :
    iteratedAttachmentVertex W₂ I V_A F A (r + 1) =
      (V_A ⊕ ((F ↪g A) × I × iteratedAttachmentVertex W₂ I V_A F A r)) := by rfl

/-- Fintype instance for `iteratedAttachmentVertex`. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instFintypeIteratedAttachmentVertex {W₂ V_A : Type u}
    {I : Set W₂} {F : SimpleGraph ↑(Iᶜ : Set W₂)} {A : SimpleGraph V_A}
    [Fintype W₂] [Fintype V_A] :
    ∀ r : ℕ, Fintype (iteratedAttachmentVertex W₂ I V_A F A r)
  | 0 => inferInstanceAs (Fintype W₂)
  | r + 1 => by
    classical
    let _ : Fintype (iteratedAttachmentVertex W₂ I V_A F A r) :=
      instFintypeIteratedAttachmentVertex r
    let _ : Fintype (F ↪g A) :=
      Fintype.ofInjective (fun φ : F ↪g A ↦ (φ : ↑(Iᶜ : Set W₂) → V_A)) DFunLike.coe_injective
    exact inferInstanceAs (Fintype (V_A ⊕ ((F ↪g A) × I × _)))

/-- Finiteness instance for `iteratedAttachmentVertex`. -/
scoped instance instFiniteIteratedAttachmentVertex {W₂ V_A : Type u} {I : Set W₂}
    {F : SimpleGraph ↑(Iᶜ : Set W₂)} {A : SimpleGraph V_A} [Finite W₂] [Finite V_A] (r : ℕ) :
    Finite (iteratedAttachmentVertex W₂ I V_A F A r) := by
  cases nonempty_fintype W₂
  cases nonempty_fintype V_A
  exact Finite.of_fintype _

/-- Nonemptiness instance for `iteratedAttachmentVertex`. -/
scoped instance instNonemptyIteratedAttachmentVertex {W₂ V_A : Type u} {I : Set W₂}
    {F : SimpleGraph ↑(Iᶜ : Set W₂)} {A : SimpleGraph V_A} [Nonempty W₂] [Nonempty V_A] :
    ∀ r : ℕ, Nonempty (iteratedAttachmentVertex W₂ I V_A F A r)
  | 0 => inferInstanceAs (Nonempty W₂)
  | _ + 1 => ⟨.inl (Classical.arbitrary V_A)⟩

/-- Recursive graph sequence `A_{r + 1}` built from `H₂`, an independent set `I ⊆ V(H₂)` with
`F = H₂.induce Iᶜ`, and a base host `A`: stage `0` is `H₂`, and stage `r + 1` places `A` on the
left summand, pairwise disjoint copies of stage `r` on the `(φ, u)` fibers, and joins every vertex
of fiber `(φ, u)` to `φ w` whenever `w ∈ Iᶜ` is adjacent to `u` in `H₂`. -/
@[nolint defsWithUnderscore]
def iteratedAttachmentGraph {W₂ V_A : Type u} (H₂ : SimpleGraph W₂) (I : Set W₂)
    (A : SimpleGraph V_A) :
    ∀ r : ℕ, SimpleGraph (iteratedAttachmentVertex W₂ I V_A (H₂.induce Iᶜ) A r)
  | 0 => H₂
  | r + 1 =>
    { Adj := fun v₁ v₂ ↦ match v₁, v₂ with
        | .inl a₁, .inl a₂ => A.Adj a₁ a₂
        | .inr ⟨φ₁, u₁, x₁⟩, .inr ⟨φ₂, u₂, x₂⟩ =>
            φ₁ = φ₂ ∧ u₁ = u₂ ∧ (iteratedAttachmentGraph H₂ I A r).Adj x₁ x₂
        | .inl a, .inr ⟨φ, u, _⟩ => ∃ w : ↑(Iᶜ : Set W₂), φ w = a ∧ H₂.Adj u.1 w.1
        | .inr ⟨φ, u, _⟩, .inl a => ∃ w : ↑(Iᶜ : Set W₂), φ w = a ∧ H₂.Adj u.1 w.1
      symm := ⟨fun v₁ v₂ h ↦ by
        rcases v₁ with a₁ | ⟨φ₁, u₁, x₁⟩ <;> rcases v₂ with a₂ | ⟨φ₂, u₂, x₂⟩
        · exact h.symm
        · exact h
        · exact h
        · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
      loopless := ⟨fun v h ↦ by
        rcases v with a | ⟨_, _, _⟩
        · exact h.ne rfl
        · exact h.2.2.ne rfl⟩ }

@[simp]
theorem iteratedAttachmentGraph_zero {W₂ V_A : Type u} (H₂ : SimpleGraph W₂) (I : Set W₂)
    (A : SimpleGraph V_A) :
    iteratedAttachmentGraph H₂ I A 0 = H₂ := by rfl

@[simp, grind =]
theorem iteratedAttachmentGraph_succ_adj_inl_inl {W₂ V_A : Type u} (H₂ : SimpleGraph W₂)
    (I : Set W₂) (A : SimpleGraph V_A) (r : ℕ) (a₁ a₂ : V_A) :
    (iteratedAttachmentGraph H₂ I A (r + 1)).Adj (.inl a₁) (.inl a₂) ↔ A.Adj a₁ a₂ := by rfl

@[simp, grind =]
theorem iteratedAttachmentGraph_succ_adj_inr_inr {W₂ V_A : Type u} (H₂ : SimpleGraph W₂)
    (I : Set W₂) (A : SimpleGraph V_A) (r : ℕ)
    (p₁ p₂ : (H₂.induce Iᶜ ↪g A) × I × iteratedAttachmentVertex W₂ I V_A (H₂.induce Iᶜ) A r) :
    (iteratedAttachmentGraph H₂ I A (r + 1)).Adj (.inr p₁) (.inr p₂) ↔
      p₁.1 = p₂.1 ∧ p₁.2.1 = p₂.2.1 ∧
        (iteratedAttachmentGraph H₂ I A r).Adj p₁.2.2 p₂.2.2 := by rfl

@[simp, grind =]
theorem iteratedAttachmentGraph_succ_adj_inl_inr {W₂ V_A : Type u} (H₂ : SimpleGraph W₂)
    (I : Set W₂) (A : SimpleGraph V_A) (r : ℕ) (a : V_A)
    (p : (H₂.induce Iᶜ ↪g A) × I × iteratedAttachmentVertex W₂ I V_A (H₂.induce Iᶜ) A r) :
    (iteratedAttachmentGraph H₂ I A (r + 1)).Adj (.inl a) (.inr p) ↔
      ∃ w : ↑(Iᶜ : Set W₂), p.1 w = a ∧ H₂.Adj p.2.1.1 w.1 := by rfl

@[simp, grind =]
theorem iteratedAttachmentGraph_succ_adj_inr_inl {W₂ V_A : Type u} (H₂ : SimpleGraph W₂)
    (I : Set W₂) (A : SimpleGraph V_A) (r : ℕ)
    (p : (H₂.induce Iᶜ ↪g A) × I × iteratedAttachmentVertex W₂ I V_A (H₂.induce Iᶜ) A r)
    (a : V_A) :
    (iteratedAttachmentGraph H₂ I A (r + 1)).Adj (.inr p) (.inl a) ↔
      ∃ w : ↑(Iᶜ : Set W₂), p.1 w = a ∧ H₂.Adj p.2.1.1 w.1 := by rfl

private def fiberEmbedding {W₂ V_A : Type u} (H₂ : SimpleGraph W₂) (I : Set W₂)
    (A : SimpleGraph V_A) (r : ℕ) (φ : H₂.induce Iᶜ ↪g A) (u : I) :
    iteratedAttachmentGraph H₂ I A r ↪g iteratedAttachmentGraph H₂ I A (r + 1) where
  toFun x := (.inr ⟨φ, u, x⟩ : iteratedAttachmentVertex W₂ I V_A (H₂.induce Iᶜ) A (r + 1))
  inj' _ _ h := by
    have h' := Sum.inr.inj h
    exact (Prod.ext_iff.mp (Prod.ext_iff.mp h').2).2
  map_rel_iff' := by
    intro x₁ x₂
    exact (iteratedAttachmentGraph_succ_adj_inr_inr H₂ I A r ⟨φ, u, x₁⟩ ⟨φ, u, x₂⟩).trans
      (by simp)

private lemma fiber_eq_of_walk {W₁ : Type*} {W₂ V_A : Type u} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {I : Set W₂} {A : SimpleGraph V_A} {r : ℕ}
    (f : H₁ ↪g iteratedAttachmentGraph H₂ I A (r + 1))
    (p : W₁ → (H₂.induce Iᶜ ↪g A) × I × iteratedAttachmentVertex W₂ I V_A (H₂.induce Iᶜ) A r)
    (hp : ∀ w, f w = .inr (p w)) {w₁ w₂ : W₁} (q : H₁.Walk w₁ w₂) :
    (p w₁).1 = (p w₂).1 ∧ (p w₁).2.1 = (p w₂).2.1 := by
  induction q with
  | nil => exact ⟨rfl, rfl⟩
  | @cons a b _ hadj _ ih =>
    have hadj' : (iteratedAttachmentGraph H₂ I A (r + 1)).Adj (f a) (f b) :=
      f.map_adj_iff.mpr hadj
    rw [hp a, hp b, iteratedAttachmentGraph_succ_adj_inr_inr] at hadj'
    exact ⟨hadj'.1.trans ih.1, hadj'.2.1.trans ih.2⟩

/-- If `H₁` is connected and neither `A` nor `H₂` contains an induced copy of `H₁`, then for every
`r : ℕ`, `iteratedAttachmentGraph H₂ I A r` is not `(r + 1)`-color induced vertex-Ramsey for
`H₁`. -/
theorem not_isInducedVertexRamsey_iteratedAttachmentGraph {W₁ : Type*} {W₂ V_A : Type u}
    {H₁ : SimpleGraph W₁} (H₂ : SimpleGraph W₂) (I : Set W₂) (A : SimpleGraph V_A)
    (hconn₁ : H₁.Connected) (hnotA : ¬ H₁ ⊴ A) (hnotH₂ : ¬ H₁ ⊴ H₂) :
    ∀ r : ℕ,
      ¬ (iteratedAttachmentGraph H₂ I A r).IsInducedVertexRamsey (fun _ : Fin (r + 1) ↦ H₁)
  | 0 => not_isInducedVertexRamsey_of_not_isIndContained (le_refl 1) H₂ H₁ hnotH₂
  | r + 1 => by
    have ih := not_isInducedVertexRamsey_iteratedAttachmentGraph H₂ I A hconn₁ hnotA hnotH₂ r
    rw [isInducedVertexRamsey_iff] at ih
    push Not at ih
    obtain ⟨c_r, hc_r⟩ := ih
    rw [isInducedVertexRamsey_iff]
    intro hR
    let c : iteratedAttachmentVertex W₂ I V_A (H₂.induce Iᶜ) A (r + 1) → Fin (r + 2) := fun
      | .inl _ => 0
      | .inr p => (c_r p.2.2).succ
    obtain ⟨i, f, hf⟩ := hR c
    induction i using Fin.cases with
    | zero =>
      have hinl : ∀ w : W₁, ∃ a : V_A, f w = .inl a := by
        intro w
        have hcw : c (f w) = 0 := hf w
        rcases hfw : f w with a | p
        · exact ⟨a, rfl⟩
        · rw [hfw] at hcw
          exact absurd hcw (Fin.succ_ne_zero _)
      let g_fun : W₁ → V_A := fun w ↦ (hinl w).choose
      have hg : ∀ w : W₁, f w = .inl (g_fun w) := fun w ↦ (hinl w).choose_spec
      let g : H₁ ↪g A :=
        { toFun := g_fun
          inj' := fun u v huv ↦
            f.injective ((hg u).trans (congrArg _ huv |>.trans (hg v).symm))
          map_rel_iff' := fun {u v} ↦ by
            change A.Adj (g_fun u) (g_fun v) ↔ H₁.Adj u v
            have hadj_iff := f.map_adj_iff (v := u) (w := v)
            rw [hg u, hg v, iteratedAttachmentGraph_succ_adj_inl_inl] at hadj_iff
            exact hadj_iff }
      exact hnotA ⟨g⟩
    | succ j =>
      have hinr : ∀ w : W₁,
          ∃ p : (H₂.induce Iᶜ ↪g A) × I × iteratedAttachmentVertex W₂ I V_A (H₂.induce Iᶜ) A r,
            f w = .inr p ∧ c_r p.2.2 = j := by
        intro w
        have hcw : c (f w) = j.succ := hf w
        rcases hfw : f w with a | p
        · rw [hfw] at hcw
          exact absurd hcw.symm (Fin.succ_ne_zero j)
        · rw [hfw] at hcw
          exact ⟨p, rfl, Fin.succ_injective _ hcw⟩
      let p : W₁ →
          (H₂.induce Iᶜ ↪g A) × I × iteratedAttachmentVertex W₂ I V_A (H₂.induce Iᶜ) A r :=
        fun w ↦ (hinr w).choose
      have hp : ∀ w : W₁, f w = .inr (p w) := fun w ↦ (hinr w).choose_spec.1
      have hcol : ∀ w : W₁, c_r (p w).2.2 = j := fun w ↦ (hinr w).choose_spec.2
      obtain ⟨w₀⟩ := hconn₁.nonempty
      let φ₀ := (p w₀).1
      let u₀ := (p w₀).2.1
      have hfib : ∀ w : W₁, (p w).1 = φ₀ ∧ (p w).2.1 = u₀ := by
        intro w
        obtain ⟨q⟩ := hconn₁.preconnected w₀ w
        have hq := fiber_eq_of_walk f p hp q
        exact ⟨hq.1.symm, hq.2.symm⟩
      have hfp : ∀ w : W₁, f w = .inr ⟨φ₀, u₀, (p w).2.2⟩ := by
        intro w
        rw [hp w]
        rcases hpw : p w with ⟨φ, u, x⟩
        have hw := hfib w
        rw [hpw] at hw
        dsimp only at hw ⊢
        rw [hw.1, hw.2]
      let g : H₁ ↪g iteratedAttachmentGraph H₂ I A r :=
        { toFun := fun w ↦ (p w).2.2
          inj' := fun u v huv ↦ by
            dsimp only at huv
            exact f.injective ((hfp u).trans
              (congrArg (fun z ↦
                (.inr ⟨φ₀, u₀, z⟩ : iteratedAttachmentVertex W₂ I V_A (H₂.induce Iᶜ) A (r + 1)))
                huv |>.trans (hfp v).symm))
          map_rel_iff' := fun {u v} ↦ by
            change (iteratedAttachmentGraph H₂ I A r).Adj (p u).2.2 (p v).2.2 ↔ H₁.Adj u v
            have hadj_iff := f.map_adj_iff (v := u) (w := v)
            rw [hfp u, hfp v, iteratedAttachmentGraph_succ_adj_inr_inr] at hadj_iff
            simpa using hadj_iff }
      obtain ⟨w₁, hw₁⟩ := hc_r j g
      exact hw₁ (hcol w₁)

private def shrinkColor {r : ℕ} (i₀ i : Fin (r + 2)) (hne : i ≠ i₀) : Fin (r + 1) :=
  if hlt : i.1 < i₀.1 then
    ⟨i.1, by have := i₀.2; omega⟩
  else
    ⟨i.1 - 1, by have := i.2; have : i.1 ≠ i₀.1 := fun h ↦ hne (Fin.ext h); omega⟩

private lemma shrinkColor_injective {r : ℕ} (i₀ : Fin (r + 2)) {a b : Fin (r + 2)}
    (ha : a ≠ i₀) (hb : b ≠ i₀) (h : shrinkColor i₀ a ha = shrinkColor i₀ b hb) :
    a = b := by
  have hval := congrArg Fin.val h
  dsimp only [shrinkColor] at hval
  have := a.2
  have := b.2
  have := i₀.2
  have ha' : a.1 ≠ i₀.1 := fun heq ↦ ha (Fin.ext heq)
  have hb' : b.1 ≠ i₀.1 := fun heq ↦ hb (Fin.ext heq)
  split_ifs at hval with ha_lt hb_lt <;> simp only at hval <;> exact Fin.ext (by omega)

/-- If `I` is an independent set in `H₂` and `A` is `k`-color induced vertex-Ramsey for
`H₂.induce Iᶜ`, then for every `r : ℕ` with `r + 1 ≤ k`, `iteratedAttachmentGraph H₂ I A r` is
`(r + 1)`-color induced vertex-Ramsey for `H₂`. -/
theorem isInducedVertexRamsey_iteratedAttachmentGraph {W₂ V_A : Type u} {k : ℕ}
    (H₂ : SimpleGraph W₂) {I : Set W₂} (hI : H₂.IsIndepSet I) (A : SimpleGraph V_A)
    (hRA : A.IsInducedVertexRamsey (fun _ : Fin k ↦ H₂.induce Iᶜ)) :
    ∀ {r : ℕ}, r + 1 ≤ k →
      (iteratedAttachmentGraph H₂ I A r).IsInducedVertexRamsey (fun _ : Fin (r + 1) ↦ H₂)
  | 0, _ => isInducedVertexRamsey_one_self H₂
  | r + 1, hrk => by
    classical
    have ih := isInducedVertexRamsey_iteratedAttachmentGraph H₂ hI A hRA (by omega : r + 1 ≤ k)
    let F := H₂.induce Iᶜ
    let V_r := iteratedAttachmentVertex W₂ I V_A F A r
    rw [isInducedVertexRamsey_iff]
    intro c
    by_cases hmiss : ∃ (φ : F ↪g A) (u : I) (i₀ : Fin (r + 2)), ∀ x : V_r, c (.inr ⟨φ, u, x⟩) ≠ i₀
    · obtain ⟨φ, u, i₀, hne⟩ := hmiss
      let c' : V_r → Fin (r + 1) := fun x ↦ shrinkColor i₀ (c (.inr ⟨φ, u, x⟩)) (hne x)
      obtain ⟨j, g, hg⟩ := isInducedVertexRamsey_iff.mp ih c'
      by_cases hneW₂ : Nonempty W₂
      · obtain ⟨w₀⟩ := hneW₂
        let f := (fiberEmbedding H₂ I A r φ u).comp g
        refine ⟨c (f w₀), f, fun w ↦ ?_⟩
        have hgw : shrinkColor i₀ (c (.inr ⟨φ, u, g w⟩)) (hne (g w)) =
            shrinkColor i₀ (c (.inr ⟨φ, u, g w₀⟩)) (hne (g w₀)) :=
          (hg w).trans (hg w₀).symm
        exact shrinkColor_injective i₀ (hne (g w)) (hne (g w₀)) hgw
      · have : IsEmpty W₂ := not_nonempty_iff.mp hneW₂
        exact ⟨0, ⟨⟨isEmptyElim, fun x ↦ isEmptyElim x⟩, fun {x} ↦ isEmptyElim x⟩,
          fun x ↦ isEmptyElim x⟩
    · push Not at hmiss
      have hRA' : A.IsInducedVertexRamsey (fun _ : Fin (r + 2) ↦ F) := by
        by_cases hneF : Nonempty ↑(Iᶜ : Set W₂)
        · exact isInducedVertexRamsey_of_le hrk hRA
        · have : IsEmpty ↑(Iᶜ : Set W₂) := not_nonempty_iff.mp hneF
          rw [isInducedVertexRamsey_iff]
          intro _
          exact ⟨0, ⟨⟨isEmptyElim, fun x ↦ isEmptyElim x⟩, fun {x} ↦ isEmptyElim x⟩,
            fun x ↦ isEmptyElim x⟩
      obtain ⟨i₀, φ₀, hφ₀⟩ := isInducedVertexRamsey_iff.mp hRA' (fun a ↦ c (.inl a))
      let x_sel : I → V_r := fun u ↦ (hmiss φ₀ u i₀).choose
      have hx_col : ∀ u : I, c (.inr ⟨φ₀, u, x_sel u⟩) = i₀ :=
        fun u ↦ (hmiss φ₀ u i₀).choose_spec
      let ψ : W₂ → iteratedAttachmentVertex W₂ I V_A F A (r + 1) := fun w ↦
        if hw : w ∈ I then
          (.inr ⟨φ₀, ⟨w, hw⟩, x_sel ⟨w, hw⟩⟩ : iteratedAttachmentVertex W₂ I V_A F A (r + 1))
        else
          (.inl (φ₀ ⟨w, hw⟩) : iteratedAttachmentVertex W₂ I V_A F A (r + 1))
      have hψ_inj : Function.Injective ψ := by
        intro w₁ w₂ h
        by_cases hw₁ : w₁ ∈ I <;> by_cases hw₂ : w₂ ∈ I <;>
          simp only [ψ, hw₁, hw₂, ↓reduceDIte] at h
        · have h' := (Prod.ext_iff.mp (Prod.ext_iff.mp (Sum.inr.inj h)).2).1
          exact congrArg Subtype.val h'
        · exact nomatch h
        · exact nomatch h
        · exact congrArg Subtype.val (φ₀.injective (Sum.inl.inj h))
      have hψ_adj : ∀ {w₁ w₂ : W₂},
          (iteratedAttachmentGraph H₂ I A (r + 1)).Adj (ψ w₁) (ψ w₂) ↔ H₂.Adj w₁ w₂ := by
        intro w₁ w₂
        by_cases hw₁ : w₁ ∈ I <;> by_cases hw₂ : w₂ ∈ I <;>
          simp only [ψ, hw₁, hw₂, ↓reduceDIte]
        · rw [iteratedAttachmentGraph_succ_adj_inr_inr]
          refine ⟨fun ⟨_, hu_eq, hadj⟩ ↦ ?_, fun hadj ↦ ?_⟩
          · dsimp only at hu_eq hadj
            rw [hu_eq] at hadj
            exact False.elim (hadj.ne rfl)
          · exact False.elim (hI hw₁ hw₂ hadj.ne hadj)
        · rw [iteratedAttachmentGraph_succ_adj_inr_inl]
          refine ⟨fun ⟨w, hw_eq, hadj⟩ ↦ ?_, fun hadj ↦ ⟨⟨w₂, hw₂⟩, rfl, hadj⟩⟩
          have hw_sub : w = ⟨w₂, hw₂⟩ := φ₀.injective hw_eq
          simpa [hw_sub] using hadj
        · rw [iteratedAttachmentGraph_succ_adj_inl_inr]
          refine ⟨fun ⟨w, hw_eq, hadj⟩ ↦ ?_, fun hadj ↦ ⟨⟨w₁, hw₁⟩, rfl, hadj.symm⟩⟩
          have hw_sub : w = ⟨w₁, hw₁⟩ := φ₀.injective hw_eq
          have hadj' : H₂.Adj w₂ w₁ := by simpa [hw_sub] using hadj
          exact hadj'.symm
        · rw [iteratedAttachmentGraph_succ_adj_inl_inl]
          exact φ₀.map_adj_iff
      refine ⟨i₀, ⟨⟨ψ, hψ_inj⟩, hψ_adj⟩, fun w ↦ ?_⟩
      change c (ψ w) = i₀
      by_cases hw : w ∈ I <;> simp only [ψ, hw, ↓reduceDIte]
      · exact hx_col ⟨w, hw⟩
      · exact hφ₀ ⟨w, hw⟩

end IteratedAttachment

/-! ### 3. Connected Induced Vertex-Ramsey Separation -/

section ConnectedSeparation

private lemma exists_fin_sep_of_connected_ord {k : ℕ} (hk : 2 ≤ k)
    {W₁ : Type*} {W₂ : Type u} [Finite W₁] [Finite W₂] [Nonempty W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (hconn₁ : H₁.Connected) (hconn₂ : H₂.Connected)
    (hcard₁ : 1 < Nat.card W₁) (hcard₂ : 1 < Nat.card W₂) (hiso : ¬ Nonempty (H₁ ≃g H₂))
    (hord : H₂.blockOrder < H₁.blockOrder ∨
      (H₂.blockOrder = H₁.blockOrder ∧ Nat.card W₂ ≤ Nat.card W₁)) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)), 0 < m ∧
      ¬ G.IsInducedVertexRamsey (fun _ : Fin k ↦ H₁) ∧
      G.IsInducedVertexRamsey (fun _ : Fin k ↦ H₂) := by
  cases nonempty_fintype W₂
  have hnotH₂ : ¬ H₁ ⊴ H₂ := not_isIndContained_of_blockOrder_lt_or_eq hiso hord
  have hne₂ : H₂ ≠ ⊥ := ne_bot_of_connected_of_one_lt_card hconn₂ hcard₂
  obtain ⟨I, hI, hIc, hβF_lt⟩ := H₂.exists_isIndepSet_blockOrder_induce_compl_lt hconn₂ hne₂
  have : Nonempty ↑(Iᶜ : Set W₂) := hIc.to_subtype
  have hβ_lt : (H₂.induce Iᶜ).blockOrder < H₁.blockOrder :=
    lt_of_lt_of_le hβF_lt (by rcases hord with h | ⟨h, -⟩ <;> omega)
  obtain ⟨m₀, A₀, hm₀, hRA₀, hnotA₀⟩ :=
    exists_fin_isInducedVertexRamsey_not_isIndContained hk H₁ (H₂.induce Iᶜ) hconn₁ hcard₁ hβ_lt
  let V_A : Type u := ULift.{u} (Fin m₀)
  let A : SimpleGraph V_A := A₀.comap ULift.down
  have : Nonempty V_A := ⟨ULift.up ⟨0, hm₀⟩⟩
  have hRA : A.IsInducedVertexRamsey (fun _ : Fin k ↦ H₂.induce Iᶜ) :=
    (uliftIso A₀).isInducedVertexRamsey_iff.mpr hRA₀
  have hnotA : ¬ H₁ ⊴ A := fun ⟨f⟩ ↦ hnotA₀ ⟨(uliftIso A₀).toEmbedding.comp f⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
  let G₀ := iteratedAttachmentGraph H₂ I A r
  let V := iteratedAttachmentVertex W₂ I V_A (H₂.induce Iᶜ) A r
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let hisoG : G₀.comap e ≃g G₀ := Iso.comap e G₀
  refine ⟨Fintype.card V, G₀.comap e, Fintype.card_pos, ?_, ?_⟩
  · rw [hisoG.isInducedVertexRamsey_iff]
    exact not_isInducedVertexRamsey_iteratedAttachmentGraph H₂ I A hconn₁ hnotA hnotH₂ r
  · rw [hisoG.isInducedVertexRamsey_iff]
    exact isInducedVertexRamsey_iteratedAttachmentGraph H₂ hI A hRA (le_refl (r + 1))

/-- For every integer `k ≥ 2` and any two non-isomorphic finite nonempty connected graphs `H₁` and
`H₂`, there exists a finite nonempty graph `G : SimpleGraph (Fin m)` (`0 < m`) separating the
`k`-color induced vertex-Ramsey properties for `H₁` and `H₂`. -/
theorem exists_fin_inducedVertexRamsey_ne_of_connected {k : ℕ} (hk : 2 ≤ k)
    {W₁ W₂ : Type*} [Finite W₁] [Nonempty W₁] [Finite W₂] [Nonempty W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (hconn₁ : H₁.Connected) (hconn₂ : H₂.Connected) (hiso : ¬ Nonempty (H₁ ≃g H₂)) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)), 0 < m ∧
      ¬ (G.IsInducedVertexRamsey (fun _ : Fin k ↦ H₁) ↔
        G.IsInducedVertexRamsey (fun _ : Fin k ↦ H₂)) := by
  have hpos₁ : 0 < Nat.card W₁ := Nat.card_pos
  have hpos₂ : 0 < Nat.card W₂ := Nat.card_pos
  rcases (by omega : Nat.card W₁ = 1 ∨ 1 < Nat.card W₁) with h1 | h1
  · rcases ( by omega : Nat.card W₂ = 1 ∨ 1 < Nat.card W₂ ) with h2 | h2
    · exfalso
      cases nonempty_fintype W₁
      cases nonempty_fintype W₂
      rw [Nat.card_eq_fintype_card] at h1 h2
      have hsub₁ : Subsingleton W₁ := Fintype.card_le_one_iff_subsingleton.mp h1.le
      let e : W₁ ≃ W₂ := Fintype.equivOfCardEq (h1.trans h2.symm)
      refine hiso ⟨⟨e, fun {u v} ↦ ?_⟩⟩
      have huv : u = v := Subsingleton.elim u v
      subst huv
      simp
    · refine ⟨1, ⊤, Nat.zero_lt_one, fun hiff ↦ ?_⟩
      exact not_isInducedVertexRamsey_top_fin_one_of_one_lt_card (by omega : 1 ≤ k) H₂ h2
        (hiff.mp (isInducedVertexRamsey_top_fin_one_of_card_eq_one H₁ h1))
  · rcases ( by omega : Nat.card W₂ = 1 ∨ 1 < Nat.card W₂ ) with h2 | h2
    · refine ⟨1, ⊤, Nat.zero_lt_one, fun hiff ↦ ?_⟩
      exact not_isInducedVertexRamsey_top_fin_one_of_one_lt_card (by omega : 1 ≤ k) H₁ h1
        (hiff.mpr (isInducedVertexRamsey_top_fin_one_of_card_eq_one H₂ h2))
    · by_cases hord : H₂.blockOrder < H₁.blockOrder ∨
          (H₂.blockOrder = H₁.blockOrder ∧ Nat.card W₂ ≤ Nat.card W₁)
      · obtain ⟨m, G, hm, hnot₁, h₂⟩ :=
          exists_fin_sep_of_connected_ord hk H₁ H₂ hconn₁ hconn₂ h1 h2 hiso hord
        exact ⟨m, G, hm, fun hiff ↦ hnot₁ (hiff.mpr h₂)⟩
      · have hord' : H₁.blockOrder < H₂.blockOrder ∨
            (H₁.blockOrder = H₂.blockOrder ∧ Nat.card W₁ ≤ Nat.card W₂) := by omega
        have hiso' : ¬ Nonempty (H₂ ≃g H₁) := fun ⟨e⟩ ↦ hiso ⟨e.symm⟩
        obtain ⟨m, G, hm, hnot₂, h₁⟩ :=
          exists_fin_sep_of_connected_ord hk H₂ H₁ hconn₂ hconn₁ h2 h1 hiso' hord'
        exact ⟨m, G, hm, fun hiff ↦ hnot₂ (hiff.mp h₁)⟩

/-- Any two non-isomorphic finite nonempty connected graphs have distinct `k`-color induced
vertex-Ramsey classes and distinct finite `k`-color induced vertex-Ramsey classes for every
`k ≥ 2`. -/
theorem inducedVertexRamseyClass_ne_of_connected {k : ℕ} (hk : 2 ≤ k)
    {W₁ W₂ : Type*} [Finite W₁] [Nonempty W₁] [Finite W₂] [Nonempty W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (hconn₁ : H₁.Connected) (hconn₂ : H₂.Connected) (hiso : ¬ Nonempty (H₁ ≃g H₂)) :
    inducedVertexRamseyClass.{v} k H₁ ≠ inducedVertexRamseyClass.{v} k H₂ ∧
      finiteInducedVertexRamseyClass.{v} k H₁ ≠ finiteInducedVertexRamseyClass.{v} k H₂ := by
  obtain ⟨m, G, hm, hsep⟩ :=
    exists_fin_inducedVertexRamsey_ne_of_connected hk H₁ H₂ hconn₁ hconn₂ hiso
  exact inducedVertexRamseyClass_ne_of_fin_witness hm G hsep

/-- Concrete instantiation: for every `k ≥ 2`, the `3`-vertex path `P₃` and the `3`-vertex cycle
`C₃` have distinct `k`-color induced vertex-Ramsey classes and distinct finite `k`-color induced
vertex-Ramsey classes. -/
theorem inducedVertexRamseyClass_ne_pathGraph_cycleGraph_three {k : ℕ} (hk : 2 ≤ k) :
    inducedVertexRamseyClass.{v} k (pathGraph 3) ≠
      inducedVertexRamseyClass.{v} k (cycleGraph 3) ∧
    finiteInducedVertexRamseyClass.{v} k (pathGraph 3) ≠
      finiteInducedVertexRamseyClass.{v} k (cycleGraph 3) := by
  refine inducedVertexRamseyClass_ne_of_connected hk (pathGraph 3) (cycleGraph 3)
    (connected_pathGraph_add_one 2) connected_cycleGraph_add_one ?_
  rintro ⟨e⟩
  have h := e.blockOrder_eq
  rw [blockOrder_pathGraph_three, blockOrder_cycleGraph_three] at h
  omega

end ConnectedSeparation

end Papers.arxiv_2610_03704

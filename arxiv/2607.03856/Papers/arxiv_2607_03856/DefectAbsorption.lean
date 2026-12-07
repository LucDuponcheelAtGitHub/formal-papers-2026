module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zian Chen, Jinghua Deng, "The exact
   generalized Turán number for \(C_6\) in \(C_8\)-free graphs", arXiv:2607.03856,
   https://arxiv.org/abs/2607.03856. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2607_03856.TerminalCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Defect Absorption for `C_6` in `C_8`-Free Graphs

This module formalizes Lemmas 3.2, 3.3, and 3.4 (`lem:one-defect`, `lem:several-defects`, and
`lem:absorption`) of Zian Chen and Jinghua Deng, "The exact generalized Turán number for $C_6$
in $C_8$-free graphs" (`arXiv:2607.03856`), bounding six-cycles meeting the defect set $Q$ and
deducing $\mathrm{N}(C_6, G) < R(n)$ whenever $1 \le |Q| \le \delta_0 |M|$.

## Main declarations

* `Papers.arxiv_2607_03856.one_defect_cycleGraph_six_le`: Lemma 3.2 (`lem:one-defect`).
* `Papers.arxiv_2607_03856.exists_several_defects_cycleGraph_six_le`: Lemma 3.3
  (`lem:several-defects`).
* `Papers.arxiv_2607_03856.exists_defect_absorption_lt_benchmarkC6Count`: Lemma 3.4
  (`lem:absorption`).

## Source correspondence

Corresponds to Section 3 (Lemmas 3.2, 3.3, and 3.4; `lem:one-defect` through `lem:absorption`) of
`Count_C6_full_rewrite_v8.tex` (`arXiv:2607.03856`). Verified under
the standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03856

open SimpleGraph Finset

/-! ### 3. Shared Subgraph Copy Bounds and Lemma 3.2 (`lem:one-defect`) -/

section SharedSubgraphBounds

private lemma fin6_neg_two : -(2 : Fin 6) = 4 := by decide
private lemma fin6_neg_four : -(4 : Fin 6) = 2 := by decide
private lemma fin6_add_two_ne (k : Fin 6) : k + 1 + 1 ≠ k := by revert k; decide

private lemma sym2_cycle_eq_imp {V : Type*} {x : Fin 6 → V} (hx : Function.Injective x)
    {i j : Fin 6} (h : s(x i, x (i + 1)) = s(x j, x (j + 1))) : i = j := by
  simp only [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hx h1
  · have hi1 : i = j + 1 := hx h1; have hi2 : i + 1 = j := hx h2
    rw [hi1] at hi2; exact absurd hi2 (fin6_add_two_ne j)

private lemma card_fin6_vertex_edge_balance (P : Fin 6 → Prop) [DecidablePred P] :
    2 * #(Finset.univ.filter P) + #(Finset.univ.filter fun i : Fin 6 ↦ ¬P i ∧ ¬P (i + 1)) =
      6 + #(Finset.univ.filter fun i : Fin 6 ↦ P i ∧ P (i + 1)) := by
  have hshift : ∑ i : Fin 6, (if P (i + 1) then 1 else 0) =
      ∑ i : Fin 6, (if P i then 1 else 0) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 6)) fun i ↦ if P i then 1 else 0
  have hs1 : ∑ i : Fin 6, ((if P i then 1 else 0) + (if P (i + 1) then 1 else 0)) =
      2 * #(Finset.univ.filter P) := by
    rw [Finset.sum_add_distrib, hshift, ← Finset.card_filter, two_mul]
  have hs2 : ∑ i : Fin 6, (((if P i then 1 else 0) + (if P (i + 1) then 1 else 0)) +
      (if ¬P i ∧ ¬P (i + 1) then 1 else 0)) =
      ∑ i : Fin 6, (1 + (if P i ∧ P (i + 1) then 1 else 0)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases h1 : P i <;> by_cases h2 : P (i + 1) <;> simp [h1, h2]
  rw [Finset.sum_add_distrib, hs1, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    ← Finset.card_filter, ← Finset.card_filter] at hs2
  exact hs2

private lemma six_mul_choose_three_eq (m : ℕ) :
    6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  rw [show (6 : ℕ) = Nat.factorial 3 by decide, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]; ring

private lemma not_free_cycleGraph_eight_of_tuple {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V)
    (hdist : ({v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇} : Finset V).card = 8)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (h45 : G.Adj v₄ v₅) (h56 : G.Adj v₅ v₆) (h67 : G.Adj v₆ v₇) (h70 : G.Adj v₇ v₀) :
    ¬ (cycleGraph 8).Free G := by
  let v : Fin 8 → V := ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇]
  have himg_eq : (Finset.univ : Finset (Fin 8)).image v =
      {v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇} := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [v], ?_⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]
  have hinj : Function.Injective v := fun i j hij ↦
    Finset.card_image_iff.mp (himg_eq ▸ hdist) (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hadj : ∀ i : Fin 8, G.Adj (v i) (v (i + 1)) := fun i ↦ by fin_cases i <;> assumption
  intro hfree; apply hfree
  refine ⟨⟨⟨v, fun {a b} hab ↦ ?_⟩, hinj⟩⟩
  rcases cycleGraph_adj.mp hab with h | h
  · have ha : a = b + 1 := by rw [add_comm]; exact eq_add_of_sub_eq h
    subst ha; exact (hadj b).symm
  · have hb : b = a + 1 := by rw [add_comm]; exact eq_add_of_sub_eq h
    subst hb; exact hadj a

private lemma card_eight_of_pairwise_ne {V : Type*} [DecidableEq V]
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆) (h07 : v₀ ≠ v₇)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h16 : v₁ ≠ v₆) (h17 : v₁ ≠ v₇)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆) (h27 : v₂ ≠ v₇)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆) (h37 : v₃ ≠ v₇)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h47 : v₄ ≠ v₇)
    (h56 : v₅ ≠ v₆) (h57 : v₅ ≠ v₇) (h67 : v₆ ≠ v₇) :
    ({v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇} : Finset V).card = 8 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; tauto

private lemma labelledCopyCount_cycleGraph_six_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).labelledCopyCount (cycleGraph 6) =
      #(Finset.univ.filter fun x : Fin 6 → V ↦
        (∀ i, x i ∈ S) ∧ Function.Injective x ∧ (∀ i : Fin 6, G.Adj (x i) (x (i + 1)))) := by
  classical
  rw [labelledCopyCount, ← @Nat.card_eq_fintype_card]
  have heq : Copy (cycleGraph 6) (G.induce (S : Set V)) ≃
      {x : Fin 6 → V //
        (∀ i, x i ∈ S) ∧ Function.Injective x ∧ (∀ i : Fin 6, G.Adj (x i) (x (i + 1)))} :=
    { toFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2,
        Subtype.val_injective.comp f.injective, fun i ↦
        f.toHom.map_adj (cycleGraph_adj.mpr (Or.inr (by simp)))⟩
      invFun := fun x ↦
        ⟨⟨fun i ↦ ⟨x.1 i, x.2.1 i⟩, fun {a b} hab ↦ by
            rcases cycleGraph_adj.mp hab with h | h
            · have ha : a = b + 1 := by rw [add_comm]; exact eq_add_of_sub_eq h
              subst ha; exact (x.2.2.2 b).symm
            · have hb : b = a + 1 := by rw [add_comm]; exact eq_add_of_sub_eq h
              subst hb; exact x.2.2.2 a⟩,
          fun i j hij ↦ x.2.2.1 (congrArg Subtype.val hij)⟩
      left_inv := fun _ ↦ by ext _; rfl
      right_inv := fun _ ↦ by ext _; rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

private noncomputable def sixCycleSubgraphs {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset G.Subgraph :=
  let _ : Fintype G.Subgraph := Fintype.ofFinite G.Subgraph
  @Finset.filter _ (fun H : G.Subgraph ↦ Nonempty (cycleGraph 6 ≃g H.coe))
    (Classical.decPred _) Finset.univ

private lemma mem_sixCycleSubgraphs {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} : H ∈ sixCycleSubgraphs G ↔ Nonempty (cycleGraph 6 ≃g H.coe) := by
  classical
  simp [sixCycleSubgraphs]

private lemma copyCount_cycleGraph_six_eq_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.copyCount (cycleGraph 6) = #(sixCycleSubgraphs G) := by
  classical
  rw [SimpleGraph.copyCount]
  congr 1
  ext H
  simp [mem_sixCycleSubgraphs]

private lemma eq_insert_of_subset_card_succ {α : Type*} [DecidableEq α]
    {S T : Finset α} {w : α} (hsub : S ⊆ T) (hwT : w ∈ T) (hwS : w ∉ S)
    (hcard : #T = #S + 1) : T = insert w S :=
  (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hwT, hsub⟩)
    (by rw [Finset.card_insert_of_notMem hwS]; omega)).symm

private lemma subgraph_eq_of_iso_verts_eq {V : Type*} {G : SimpleGraph V}
    {H₁ H₂ : G.Subgraph} (e₁ : cycleGraph 6 ≃g H₁.coe) (e₂ : cycleGraph 6 ≃g H₂.coe)
    (hverts : ∀ i : Fin 6, (e₁ i).1 = (e₂ i).1) : H₁ = H₂ := by
  ext u v
  · refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · let i := e₁.symm ⟨u, hu⟩
      have hi : (e₁ i).1 = u := by simp [i]
      rw [← hi, hverts i]; exact (e₂ i).2
    · let i := e₂.symm ⟨u, hu⟩
      have hi : (e₂ i).1 = u := by simp [i]
      rw [← hi, ← hverts i]; exact (e₁ i).2
  · refine ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩
    · let i := e₁.symm ⟨u, H₁.edge_vert huv⟩
      let j := e₁.symm ⟨v, H₁.edge_vert huv.symm⟩
      have hadj_2 : H₂.Adj (e₂ i).1 (e₂ j).1 :=
        (e₂.map_rel_iff.mpr (e₁.map_rel_iff.mp (by
          change H₁.Adj (e₁ i).1 (e₁ j).1; simpa [i, j] using huv))).coe
      rw [← hverts i, ← hverts j] at hadj_2; simpa [i, j] using hadj_2
    · let i := e₂.symm ⟨u, H₂.edge_vert huv⟩
      let j := e₂.symm ⟨v, H₂.edge_vert huv.symm⟩
      have hadj_1 : H₁.Adj (e₁ i).1 (e₁ j).1 :=
        (e₁.map_rel_iff.mpr (e₂.map_rel_iff.mp (by
          change H₂.Adj (e₂ i).1 (e₂ j).1; simpa [i, j] using huv))).coe
      rw [hverts i, hverts j] at hadj_1; simpa [i, j] using hadj_1

private def dihCycleSixIso {V : Type*} {H : SimpleGraph V}
    (e : cycleGraph 6 ≃g H) (k : Fin 6) (dir : Bool) : cycleGraph 6 ≃g H :=
  { toFun := fun i ↦ e ((if dir then -i else i) + k)
    invFun := fun x ↦ let d := e.symm x - k; if dir then -d else d
    left_inv := fun i ↦ by cases dir <;> simp
    right_inv := fun x ↦ by cases dir <;> simp
    map_rel_iff' := by
      intro a b
      simp only [Equiv.coe_fn_mk]; rw [e.map_rel_iff]
      cases dir <;>
        (simp only [↓reduceIte, cycleGraph_adj, add_sub_add_right_eq_sub]; revert a b; decide) }

private lemma card_subgraph_cycleGraph_six_subset_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Finset V) (ℱ : Finset G.Subgraph)
    (hℱ : ∀ H ∈ ℱ, Nonempty (cycleGraph 6 ≃g H.coe) ∧ H.verts ⊆ (S : Set V)) :
    #ℱ ≤ (G.induce (S : Set V)).copyCount (cycleGraph 6) := by
  classical
  cases nonempty_fintype V
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 12)
  rw [twelve_mul_copyCount_cycleGraph_six_eq_labelledCopyCount,
    labelledCopyCount_cycleGraph_six_induce]
  let D := (Finset.univ : Finset (Fin 6)) ×ˢ (Finset.univ : Finset Bool)
  have hcard_prod : #((ℱ ×ˢ D).attach) = 12 * #ℱ := by
    rw [Finset.card_attach, Finset.card_product, Finset.card_product, Finset.card_univ,
      Finset.card_univ, Fintype.card_fin, Fintype.card_bool]; ring
  rw [← hcard_prod]
  refine Finset.card_le_card_of_injOn
    (fun p i ↦ (dihCycleSixIso
      (hℱ p.1.1 (Finset.mem_product.mp p.2).1).1.some p.1.2.1 p.1.2.2 i).1) ?_ ?_
  · intro p _
    let hp1 := (Finset.mem_product.mp p.2).1
    let e' := dihCycleSixIso (hℱ p.1.1 hp1).1.some p.1.2.1 p.1.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (hℱ p.1.1 hp1).2 (e' i).2,
      Subtype.val_injective.comp e'.injective,
      fun i ↦ p.1.1.adj_sub ((e'.map_rel_iff.mpr (cycleGraph_adj.mpr (Or.inr (by simp)))).coe)⟩
  · intro p₁ _ p₂ _ heq
    have h1 : p₁.1.1 ∈ ℱ := (Finset.mem_product.mp p₁.2).1
    have hH_eq : p₁.1.1 = p₂.1.1 := subgraph_eq_of_iso_verts_eq _ _ fun i ↦ congrFun heq i
    rcases p₁ with ⟨⟨H₁, k₁, d₁⟩, hp₁⟩; rcases p₂ with ⟨⟨H₂, k₂, d₂⟩, hp₂⟩
    dsimp only at hH_eq heq; subst hH_eq
    have hinj := (hℱ H₁ h1).1.some.injective
    have hidx : ∀ i : Fin 6, (if d₁ then -i else i) + k₁ = (if d₂ then -i else i) + k₂ :=
      fun i ↦ hinj (Subtype.ext (by simpa [dihCycleSixIso] using congrFun heq i))
    have h0 := hidx 0; have h1' := hidx 1
    simp only [neg_zero, ite_self, zero_add] at h0; subst h0
    have h_fin : ∀ (a b : Bool) (x : Fin 6),
        (if a then -(1 : Fin 6) else 1) + x = (if b then -(1 : Fin 6) else 1) + x → a = b := by
      decide
    have hkd : d₁ = d₂ := h_fin d₁ d₂ k₁ h1'; subst hkd; rfl

private lemma card_subgraph_cycleGraph_six_subset_six_le {V : Type*} [Finite V]
    (G : SimpleGraph V) {S : Finset V} (hS : #S = 6) (ℱ : Finset G.Subgraph)
    (hℱ : ∀ H ∈ ℱ, Nonempty (cycleGraph 6 ≃g H.coe) ∧ H.verts ⊆ (S : Set V)) :
    #ℱ ≤ 60 := by
  classical
  cases nonempty_fintype V
  have hle := card_subgraph_cycleGraph_six_subset_le G S ℱ hℱ
  have h12 := twelve_mul_copyCount_cycleGraph_six_eq_labelledCopyCount (G.induce (S : Set V))
  rw [labelledCopyCount_cycleGraph_six_induce] at h12
  let Φ := Finset.univ.filter fun x : Fin 6 → V ↦
    (∀ i, x i ∈ S) ∧ Function.Injective x ∧ (∀ i : Fin 6, G.Adj (x i) (x (i + 1)))
  have hle_emb : #Φ ≤ Fintype.card (Fin 6 ↪ ↑S) := by
    rw [← Finset.card_attach, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn
      (fun x ↦ ⟨fun i ↦ ⟨x.1 i, (Finset.mem_filter.mp x.2).2.1 i⟩,
        fun i j hij ↦ (Finset.mem_filter.mp x.2).2.2.1 (congrArg Subtype.val hij)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ _ x₂ _ heq ↦ Subtype.ext (funext fun i ↦
        congrArg Subtype.val (DFunLike.congr_fun heq i)))
  rw [Fintype.card_embedding_eq, Fintype.card_coe, hS, Fintype.card_fin] at hle_emb
  have hdesc : (6 : ℕ).descFactorial 6 = 720 := by decide
  change _ = #Φ at h12; omega

end SharedSubgraphBounds

section LemmaOneDefect

private lemma choose_three_two : Nat.choose 3 2 = 3 := by decide

private lemma bipartite_cycleSix_even_odd {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} {A B : Finset V} (hdisj : Disjoint A B)
    (hsub : H.verts ⊆ (A ∪ B : Set V))
    (halt : ∀ u w, H.Adj u w → (u ∈ A ↔ w ∈ B))
    (e : cycleGraph 6 ≃g H.coe) (h0B : (e 0).1 ∈ B) :
    (e 1).1 ∈ A ∧ (e 2).1 ∈ B ∧ (e 3).1 ∈ A ∧ (e 4).1 ∈ B ∧ (e 5).1 ∈ A := by
  have hadj : ∀ i : Fin 6, H.Adj (e i).1 (e (i + 1)).1 := fun i ↦
    (e.map_rel_iff.mpr (cycleGraph_adj.mpr (Or.inr (by simp)))).coe
  have stepA : ∀ i : Fin 6, (e i).1 ∈ B → (e (i + 1)).1 ∈ A := fun i hiB ↦ by
    rcases hsub (e (i + 1)).2 with hA | hB
    · exact hA
    · exact False.elim (Finset.disjoint_left.mp hdisj ((halt _ _ (hadj i)).mpr hB) hiB)
  have h1 := stepA 0 h0B; have h2 := (halt _ _ (hadj 1)).mp h1
  have h3 := stepA 2 h2; have h4 := (halt _ _ (hadj 3)).mp h3
  exact ⟨h1, h2, h3, h4, stepA 4 h4⟩

private lemma exists_unique_edge_or_default {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset V} (hM2 : 2 ≤ #M)
    (hM_edge : #(G.induce (M : Set V)).edgeFinset ≤ 1) :
    ∃ xM yM, xM ∈ M ∧ yM ∈ M ∧ xM ≠ yM ∧
      ∀ u w, u ∈ M → w ∈ M → G.Adj u w → s(u, w) = s(xM, yM) := by
  classical
  by_cases hemp : (G.induce (M : Set V)).edgeFinset = ∅
  · obtain ⟨xM, hxM⟩ := Finset.card_pos.mp (by omega : 0 < #M)
    obtain ⟨yM, hyM⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hxM]; omega : 0 < #(M.erase xM))
    refine ⟨xM, yM, hxM, (Finset.mem_erase.mp hyM).2, (Finset.mem_erase.mp hyM).1.symm,
      fun u w hu hw hadj ↦ ?_⟩
    have hmem : s(⟨u, hu⟩, ⟨w, hw⟩) ∈ (G.induce (M : Set V)).edgeFinset :=
      mem_edgeFinset.mpr (show (G.induce (M : Set V)).Adj ⟨u, hu⟩ ⟨w, hw⟩ from hadj)
    rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty _)
  · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    induction e using Sym2.ind with
    | _ a b =>
      refine ⟨a.1, b.1, a.2, b.2, G.ne_of_adj (mem_edgeFinset.mp he), fun u w hu hw huw ↦ ?_⟩
      have hmem : s(⟨u, hu⟩, ⟨w, hw⟩) ∈ (G.induce (M : Set V)).edgeFinset :=
        mem_edgeFinset.mpr (show (G.induce (M : Set V)).Adj ⟨u, hu⟩ ⟨w, hw⟩ from huw)
      have heq := Finset.card_le_one.mp hM_edge _ hmem _ he
      simp only [Sym2.eq_iff, Subtype.ext_iff] at heq ⊢; exact heq

private lemma exists_unique_neighbor_or_default {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset V} (hM1 : 1 ≤ #M) (v : V)
    (hvM_le : #(G.neighborFinset v ∩ M) ≤ 1) :
    ∃ zM, zM ∈ M ∧ ∀ u ∈ M, G.Adj v u → u = zM := by
  classical
  by_cases hemp : G.neighborFinset v ∩ M = ∅
  · obtain ⟨zM, hzM⟩ := Finset.card_pos.mp hM1
    refine ⟨zM, hzM, fun u hu hadj ↦ ?_⟩
    have hmem : u ∈ G.neighborFinset v ∩ M :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr hadj, hu⟩
    rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty _)
  · obtain ⟨zM, hzM⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    exact ⟨zM, (Finset.mem_inter.mp hzM).2, fun u hu hadj ↦
      Finset.card_le_one.mp hvM_le u
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr hadj, hu⟩) zM hzM⟩

/-- Lemma 3.2 (`lem:one-defect`): if $G$ is $C_8$-free, $|A| = 3$, $|M| \ge 5$, and $v \in Q$,
then the number of copies of $C_6$ containing $v$ and no other vertex of $Q$ is at most
$|M|(|M| - 1) + 300|M|$. -/
theorem one_defect_cycleGraph_six_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    {A : Finset V} (hA : #A = 3) (hM : 5 ≤ #(tripleCommonNeighbors G A))
    {v : V} (hv : v ∈ defectVertices G A) :
    #(@Finset.filter _ (fun H : G.Subgraph ↦ Nonempty (cycleGraph 6 ≃g H.coe) ∧
        v ∈ H.verts ∧ H.verts ∩ (defectVertices G A : Set V) = {v})
      (Classical.decPred _) Finset.univ) ≤
      #(tripleCommonNeighbors G A) * (#(tripleCommonNeighbors G A) - 1) +
        300 * #(tripleCommonNeighbors G A) := by
  classical
  obtain ⟨M, hM_eq⟩ : ∃ M, M = tripleCommonNeighbors G A := ⟨_, rfl⟩
  obtain ⟨Q, hQ_eq⟩ : ∃ Q, Q = defectVertices G A := ⟨_, rfl⟩
  rw [← hM_eq] at hM ⊢; rw [← hQ_eq] at hv ⊢
  have hv_mem : v ∉ A ∧ v ∉ M := by
    have hv' : v ∈ defectVertices G A := hQ_eq ▸ hv
    rwa [mem_defectVertices, ← hM_eq] at hv'
  have hdisjAM : Disjoint A M := hM_eq ▸ disjoint_tripleCommonNeighbors G A
  have hM_edge := hM_eq ▸ card_edgeFinset_induce_tripleCommonNeighbors_le_one hfree hA (hM_eq ▸ hM)
  have hvM_le := hM_eq ▸
    card_neighborFinset_inter_tripleCommonNeighbors_le_one hfree hA (hM_eq ▸ hM) (hQ_eq ▸ hv)
  let B : Finset V := insert v M
  have hv_not_M : v ∉ M := hv_mem.2
  have hdisjAB : Disjoint A B := Finset.disjoint_insert_right.mpr ⟨hv_mem.1, hdisjAM⟩
  let ℱ := Finset.univ.filter fun H : G.Subgraph ↦
    Nonempty (cycleGraph 6 ≃g H.coe) ∧ v ∈ H.verts ∧ H.verts ∩ (Q : Set V) = {v}
  have hverts_sub_AB : ∀ H ∈ ℱ, H.verts ⊆ (A ∪ B : Set V) := by
    intro H hH w hw
    rcases (Finset.mem_filter.mp hH).2 with ⟨_, _, hHQ⟩
    by_cases hwA : w ∈ A
    · exact Set.mem_union_left _ hwA
    · by_cases hwM : w ∈ M
      · exact Set.mem_union_right _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hwM))
      · have hwQ : w ∈ Q := by rw [hQ_eq, mem_defectVertices, ← hM_eq]; exact ⟨hwA, hwM⟩
        have hwv : w ∈ ({v} : Set V) := hHQ ▸ ⟨hw, hwQ⟩
        rw [Set.mem_singleton_iff] at hwv; rw [hwv]
        exact Set.mem_union_right _ (Finset.mem_coe.mpr (Finset.mem_insert_self v M))
  let ℱ_alt := ℱ.filter fun H ↦ ∀ u w, H.Adj u w → (u ∈ A ↔ w ∈ B)
  let ℱ_edge := ℱ.filter fun H ↦ ¬ ∀ u w, H.Adj u w → (u ∈ A ↔ w ∈ B)
  have hℱ_split : #ℱ = #ℱ_alt + #ℱ_edge := (Finset.card_filter_add_card_filter_not _).symm
  have h_alt_le : #ℱ_alt ≤ #M * (#M - 1) := by
    have hvA_le2 : #(G.neighborFinset v ∩ A) ≤ 2 := by
      have hlt : #(G.neighborFinset v ∩ A) < #A :=
        Finset.card_lt_card ⟨Finset.inter_subset_right, fun hsubA ↦ hv_mem.2 (by
          rw [hM_eq, mem_tripleCommonNeighbors]
          exact fun u huA ↦
            ((G.mem_neighborFinset v u).mp (Finset.mem_inter.mp (hsubA huA)).1).symm)⟩
      omega
    have h_alt_nb : ∀ H ∈ ℱ_alt, ∃ e : cycleGraph 6 ≃g H.coe,
        (e 0).1 = v ∧ (e 1).1 ∈ G.neighborFinset v ∩ A ∧ (e 5).1 ∈ G.neighborFinset v ∩ A ∧
        (e 2).1 ∈ M ∧ (e 4).1 ∈ M ∧ (e 3).1 ∈ A ∧ (e 1).1 ≠ (e 5).1 ∧ (e 2).1 ≠ (e 4).1 := by
      intro H hH_alt
      obtain ⟨hH, halt⟩ := Finset.mem_filter.mp hH_alt
      obtain ⟨⟨e₀⟩, hvH, _⟩ := (Finset.mem_filter.mp hH).2
      let e₁ := dihCycleSixIso e₀ (e₀.symm ⟨v, hvH⟩) false
      have he1_0 : (e₁ 0).1 = v := by simp [e₁, dihCycleSixIso]
      obtain ⟨h1A, h2B, h3A, h4B, h5A⟩ := bipartite_cycleSix_even_odd hdisjAB
        (hverts_sub_AB H hH) halt e₁ (he1_0 ▸ Finset.mem_insert_self v M)
      have hinj : Function.Injective (fun i : Fin 6 ↦ (e₁ i).1) :=
        Subtype.val_injective.comp e₁.injective
      have hstep : ∀ i : Fin 6, H.Adj (e₁ i).1 (e₁ (i + 1)).1 := fun i ↦
        (e₁.map_rel_iff.mpr (cycleGraph_adj.mpr (Or.inr (by simp)))).coe
      refine ⟨e₁, he1_0,
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v _).mpr (he1_0 ▸ H.adj_sub (hstep 0)), h1A⟩,
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v _).mpr
          (he1_0 ▸ (H.adj_sub (hstep 5)).symm), h5A⟩,
        (Finset.mem_insert.mp h2B).resolve_left
          (fun h ↦ absurd (hinj (h.trans he1_0.symm)) (by simp)),
        (Finset.mem_insert.mp h4B).resolve_left
          (fun h ↦ absurd (hinj (h.trans he1_0.symm)) (by simp)),
        h3A, fun h ↦ absurd (hinj h) (by simp), fun h ↦ absurd (hinj h) (by simp)⟩
    by_cases hvA_card : #(G.neighborFinset v ∩ A) = 2
    · rcases Finset.card_eq_two.mp hvA_card with ⟨a₁, a₂, ha12, hvA_eq⟩
      have hsubA : ({a₁, a₂} : Finset V) ⊆ A := fun x hx ↦ (Finset.mem_inter.mp (hvA_eq ▸ hx)).2
      obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_sdiff_of_subset hsubA, hA, Finset.card_pair ha12] : #(A \ {a₁, a₂}) = 1)
      have h_canon : ∀ H ∈ ℱ_alt, ∃ e : cycleGraph 6 ≃g H.coe,
          (e 0).1 = v ∧ (e 1).1 = a₁ ∧ (e 2).1 ∈ M ∧
          (e 3).1 = a₀ ∧ (e 4).1 ∈ M ∧ (e 5).1 = a₂ ∧ (e 2).1 ≠ (e 4).1 := by
        intro H hH
        obtain ⟨e₁, p0, p1, p5, p2M, p4M, p3A, p15, p24⟩ := h_alt_nb H hH
        rw [hvA_eq, Finset.mem_insert, Finset.mem_singleton] at p1 p5
        have hinj := Subtype.val_injective.comp e₁.injective
        have h3_eq : (e₁ 3).1 = a₀ := by
          have hnot12 : (e₁ 3).1 ∉ ({a₁, a₂} : Finset V) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            rcases p1 with h1 | h1 <;> rcases p5 with h5 | h5
            · exact absurd (h1.trans h5.symm) p15
            · exact ⟨fun h ↦ absurd (hinj (h.trans h1.symm)) (by simp),
                fun h ↦ absurd (hinj (h.trans h5.symm)) (by simp)⟩
            · exact ⟨fun h ↦ absurd (hinj (h.trans h5.symm)) (by simp),
                fun h ↦ absurd (hinj (h.trans h1.symm)) (by simp)⟩
            · exact absurd (h1.trans h5.symm) p15
          have : (e₁ 3).1 ∈ A \ {a₁, a₂} := Finset.mem_sdiff.mpr ⟨p3A, hnot12⟩
          rwa [ha₀_eq, Finset.mem_singleton] at this
        rcases p1 with h1 | h1
        · exact ⟨e₁, p0, h1, p2M, h3_eq, p4M, p5.resolve_left fun h5 ↦ p15 (h1.trans h5.symm), p24⟩
        · let e₂ := dihCycleSixIso e₁ 0 true
          have he2 : ∀ i : Fin 6, (e₂ i).1 = (e₁ (-i)).1 := fun i ↦ by
            dsimp [e₂, dihCycleSixIso]; rw [add_zero]
          exact ⟨e₂, (he2 0).trans p0,
            (he2 1).trans (p5.resolve_right fun h5 ↦ p15 (h1.trans h5.symm)),
            by rw [he2 2, fin6_neg_two]; exact p4M, (he2 3).trans h3_eq,
            by rw [he2 4, fin6_neg_four]; exact p2M, (he2 5).trans h1,
            by rw [he2 2, he2 4, fin6_neg_two, fin6_neg_four]; exact p24.symm⟩
      choose e_of he_spec using h_canon
      have hcard_off : #M.offDiag = #M * (#M - 1) := by
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
      rw [← hcard_off, ← Finset.card_attach]
      refine Finset.card_le_card_of_injOn
        (fun H ↦ ((e_of H.1 H.2 2).1, (e_of H.1 H.2 4).1))
        (fun H _ ↦ by
          rcases he_spec H.1 H.2 with ⟨_, _, h2M, _, h4M, _, h24⟩
          exact Finset.mem_offDiag.mpr ⟨h2M, h4M, h24⟩) ?_
      intro H₁ _ H₂ _ hp
      rcases he_spec H₁.1 H₁.2 with ⟨p0₁, p1₁, _, p3₁, _, p5₁, _⟩
      rcases he_spec H₂.1 H₂.2 with ⟨p0₂, p1₂, _, p3₂, _, p5₂, _⟩
      apply Subtype.ext
      refine subgraph_eq_of_iso_verts_eq (e_of H₁.1 H₁.2) (e_of H₂.1 H₂.2) fun i ↦ ?_
      fin_cases i
      exacts [p0₁.trans p0₂.symm, p1₁.trans p1₂.symm, (Prod.mk.inj hp).1,
        p3₁.trans p3₂.symm, (Prod.mk.inj hp).2, p5₁.trans p5₂.symm]
    · have hemp : ℱ_alt = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun H hH ↦ by
        obtain ⟨_, _, p1, p5, _, _, _, p15, _⟩ := h_alt_nb H hH
        have hle := Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨p1, Finset.singleton_subset_iff.mpr p5⟩)
        rw [Finset.card_pair p15] at hle; omega
      simp [hemp]
  have h_edge_le : #ℱ_edge ≤ 300 * #M := by
    obtain ⟨xM, yM, hxM, hyM, hxyM, hM_uniq⟩ := exists_unique_edge_or_default (by omega) hM_edge
    obtain ⟨zM, hzM, hz_uniq⟩ := exists_unique_neighbor_or_default (by omega) v hvM_le
    let 𝒮₁ : Finset (Finset V) :=
      {A ∪ {v, xM, yM}} ∪ ((M.erase zM).image fun w ↦ A ∪ {v, zM, w})
    let 𝒮₂ : Finset (Finset V) :=
      (A.powersetCard 2).biUnion fun A' ↦
        {A' ∪ {v, zM, xM, yM}} ∪ ((M \ {xM, yM}).image fun w ↦ A' ∪ {v, xM, yM, w})
    let 𝒮 : Finset (Finset V) := 𝒮₁ ∪ 𝒮₂
    have h𝒮₁_card : #𝒮₁ ≤ #M :=
      (Finset.card_union_le _ _).trans ((Nat.add_le_add_left Finset.card_image_le _).trans
        (by rw [Finset.card_singleton, Finset.card_erase_of_mem hzM]; omega))
    have h𝒮₂_card : #𝒮₂ ≤ 3 * #M := by
      have hpair_sub : ({xM, yM} : Finset V) ⊆ M :=
        Finset.insert_subset_iff.mpr ⟨hxM, Finset.singleton_subset_iff.mpr hyM⟩
      calc #𝒮₂ ≤ ∑ A' ∈ A.powersetCard 2,
              #({A' ∪ {v, zM, xM, yM}} ∪ ((M \ {xM, yM}).image fun w ↦ A' ∪ {v, xM, yM, w})) :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ A.powersetCard 2, #M := Finset.sum_le_sum fun A' _ ↦
            (Finset.card_union_le _ _).trans ((Nat.add_le_add_left Finset.card_image_le _).trans (by
              rw [Finset.card_singleton, Finset.card_sdiff_of_subset hpair_sub,
                Finset.card_pair hxyM]; omega))
        _ = 3 * #M := by
            rw [Finset.sum_const, Finset.card_powersetCard, hA, choose_three_two, smul_eq_mul]
    have h𝒮_card : #𝒮 ≤ 5 * #M := (Finset.card_union_le _ _).trans (by omega)
    have h_cover : ∀ H ∈ ℱ_edge, ∃ S ∈ 𝒮, #S = 6 ∧ H.verts ⊆ (S : Set V) := by
      intro H hH_edge
      obtain ⟨hH, hnot_alt⟩ := Finset.mem_filter.mp hH_edge
      obtain ⟨⟨e⟩, hvH, _⟩ := (Finset.mem_filter.mp hH).2
      let V_H : Finset V := (Finset.univ : Finset (Fin 6)).image fun i ↦ (e i).1
      have hinj : Function.Injective (fun i : Fin 6 ↦ (e i).1) :=
        Subtype.val_injective.comp e.injective
      have hVH_card : #V_H = 6 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hVH_verts : ∀ u, u ∈ V_H ↔ u ∈ H.verts := fun u ↦ by
        simp only [V_H, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hu ↦ ⟨e.symm ⟨u, hu⟩, by simp⟩⟩
      have hVH_sub : V_H ⊆ A ∪ B := fun u hu ↦ by
        rcases hverts_sub_AB H hH ((hVH_verts u).mp hu) with hA' | hB'
        · exact Finset.mem_union_left _ hA'
        · exact Finset.mem_union_right _ hB'
      have hVH_split : #(V_H ∩ A) + #(V_H ∩ B) = 6 := by
        have hunion : (V_H ∩ A) ∪ (V_H ∩ B) = V_H := by
          rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hVH_sub]
        rw [← Finset.card_union_of_disjoint
          (hdisjAB.mono Finset.inter_subset_right Finset.inter_subset_right), hunion, hVH_card]
      have hb_ge3 : 3 ≤ #(V_H ∩ B) := by
        have hle3 : #(V_H ∩ A) ≤ 3 := hA ▸ Finset.card_le_card Finset.inter_subset_right
        omega
      have hB_edge_cases : ∀ u w, H.Adj u w → u ∈ B → w ∈ B →
          s(u, w) = s(xM, yM) ∨ s(u, w) = s(v, zM) := by
        intro u w huw huB hwB
        have hadjG : G.Adj u w := H.adj_sub huw
        rcases Finset.mem_insert.mp huB with hu_eq | huM <;>
          rcases Finset.mem_insert.mp hwB with hw_eq | hwM
        · rw [hu_eq, hw_eq] at hadjG; exact absurd hadjG (G.loopless.irrefl v)
        · rw [hu_eq] at hadjG ⊢; exact Or.inr (by rw [hz_uniq w hwM hadjG])
        · rw [hw_eq] at hadjG ⊢; exact Or.inr (by rw [hz_uniq u huM hadjG.symm, Sym2.eq_swap])
        · exact Or.inl (hM_uniq u w huM hwM hadjG)
      let E_B := Finset.univ.filter fun i : Fin 6 ↦ (e i).1 ∈ B ∧ (e (i + 1)).1 ∈ B
      let E_A := Finset.univ.filter fun i : Fin 6 ↦ (e i).1 ∈ A ∧ (e (i + 1)).1 ∈ A
      have hstep_adj : ∀ i : Fin 6, H.Adj (e i).1 (e (i + 1)).1 := fun i ↦
        (e.map_rel_iff.mpr (cycleGraph_adj.mpr (Or.inr (by simp)))).coe
      have hnotB_iff_A : ∀ i : Fin 6, (e i).1 ∉ B ↔ (e i).1 ∈ A := fun i ↦ by
        rcases Finset.mem_union.mp (hVH_sub (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          with hA' | hB'
        · exact ⟨fun _ ↦ hA', fun _ ↦ Finset.disjoint_left.mp hdisjAB hA'⟩
        · exact ⟨fun h ↦ absurd hB' h, fun h ↦ absurd hB' (Finset.disjoint_left.mp hdisjAB h)⟩
      have hbal : 2 * #(V_H ∩ B) + #E_A = 6 + #E_B := by
        have hcard_VB : #(Finset.univ.filter fun i : Fin 6 ↦ (e i).1 ∈ B) = #(V_H ∩ B) :=
          Finset.card_bij (fun i _ ↦ (e i).1)
            (fun i hi ↦ Finset.mem_inter.mpr
              ⟨(hVH_verts _).mpr (e i).2, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h ↦ hinj h)
            (fun u hu ↦ by
              obtain ⟨huV, huB⟩ := Finset.mem_inter.mp hu
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huV
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩, rfl⟩)
        have hbal0 := card_fin6_vertex_edge_balance (fun i : Fin 6 ↦ (e i).1 ∈ B)
        have hEA_eq :
            (Finset.univ.filter fun i : Fin 6 ↦ (e i).1 ∉ B ∧ (e (i + 1)).1 ∉ B) = E_A := by
          ext i; simp only [E_A, Finset.mem_filter, Finset.mem_univ, true_and, hnotB_iff_A]
        rw [hcard_VB, hEA_eq] at hbal0; exact hbal0
      have hk_le2 : #E_B ≤ 2 :=
        (Finset.card_le_card_of_injOn (fun i ↦ s((e i).1, (e (i + 1)).1))
          (fun i hi ↦ by
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
            rcases hB_edge_cases _ _ (hstep_adj i) h1 h2 with h | h
            · exact Finset.mem_insert.mpr (Or.inl h)
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
          (fun _ _ _ _ heq ↦ sym2_cycle_eq_imp hinj heq)).trans
          ((Finset.card_insert_le s(xM, yM) {s(v, zM)}).trans (by simp))
      have hk_ge1 : 1 ≤ #E_B := by
        by_contra! hk0; have hl0 : #E_A = 0 := by omega
        apply hnot_alt; intro u w huw
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ((hVH_verts u).mpr (H.edge_vert huw))
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ((hVH_verts w).mpr (H.edge_vert huw.symm))
        have step_iff : ∀ k : Fin 6, (e k).1 ∈ A ↔ (e (k + 1)).1 ∈ B := fun k ↦ by
          by_cases hkB : (e k).1 ∈ B
          · refine ⟨fun h ↦ absurd hkB (Finset.disjoint_left.mp hdisjAB h), fun hk1B ↦ ?_⟩
            have hkEB : k ∈ E_B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkB, hk1B⟩
            rw [Finset.card_eq_zero.mp (by omega : #E_B = 0)] at hkEB
            exact False.elim (Finset.notMem_empty k hkEB)
          · have hkA := (hnotB_iff_A k).mp hkB
            refine ⟨fun _ ↦ by_contra fun hk1B ↦ ?_, fun _ ↦ hkA⟩
            have hkEA : k ∈ E_A :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkA, (hnotB_iff_A (k + 1)).mp hk1B⟩
            rw [Finset.card_eq_zero.mp hl0] at hkEA; exact Finset.notMem_empty k hkEA
        rcases cycleGraph_adj.mp (e.map_rel_iff.mp huw) with h | h
        · have hi : i = j + 1 := by rw [add_comm]; exact eq_add_of_sub_eq h
          subst hi
          exact ⟨fun h1 ↦ by_contra fun h2 ↦ Finset.disjoint_left.mp hdisjAB h1
              ((step_iff j).mp ((hnotB_iff_A j).mp h2)),
            fun h2 ↦ (hnotB_iff_A (j + 1)).mp fun hB ↦
              Finset.disjoint_left.mp hdisjAB ((step_iff j).mpr hB) h2⟩
        · have hj : j = i + 1 := by rw [add_comm]; exact eq_add_of_sub_eq h
          subst hj; exact step_iff i
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hk_ge1
      obtain ⟨hB0, hB1⟩ := (Finset.mem_filter.mp hi₀).2
      have hB_edge0 := hB_edge_cases _ _ (hstep_adj i₀) hB0 hB1
      have hv_VB : v ∈ V_H ∩ B :=
        Finset.mem_inter.mpr ⟨(hVH_verts v).mpr hvH, Finset.mem_insert_self v M⟩
      have h0_VB : (e i₀).1 ∈ V_H ∩ B :=
        Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hB0⟩
      have h1_VB : (e (i₀ + 1)).1 ∈ V_H ∩ B :=
        Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hB1⟩
      have hv_not_pair : v ∉ ({xM, yM} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hv_not_M (h ▸ hxM), fun h ↦ hv_not_M (h ▸ hyM)⟩
      have h3_card : #({v, xM, yM} : Finset V) = 3 := by
        rw [Finset.card_insert_of_notMem hv_not_pair, Finset.card_pair hxyM]
      rcases (by omega : #(V_H ∩ B) = 3 ∨ #(V_H ∩ B) = 4) with hb3 | hb4
      · have hVHA_eq : V_H ∩ A = A :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        rcases hB_edge0 with hM_e | hz_e
        · have hsub3 : ({v, xM, yM} : Finset V) ⊆ V_H ∩ B := fun u hu ↦ by
            simp only [Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton] at hM_e hu
            rcases hu with rfl | rfl | rfl
            · exact hv_VB
            · rcases hM_e with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> assumption
            · rcases hM_e with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> assumption
          have hVH_eq : V_H = A ∪ {v, xM, yM} := by
            rw [← Finset.inter_eq_left.mpr hVH_sub, Finset.inter_union_distrib_left, hVHA_eq,
              (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm]
          exact ⟨A ∪ {v, xM, yM}, Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_singleton_self _)),
            by rw [← hVH_eq]; exact hVH_card, fun u hu ↦ Finset.mem_coe.mpr
              (hVH_eq ▸ (hVH_verts u).mpr hu)⟩
        · have hz_VB : zM ∈ V_H ∩ B := by
            simp only [Sym2.eq_iff] at hz_e
            rcases hz_e with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> assumption
          have hsub2 : ({v, zM} : Finset V) ⊆ V_H ∩ B :=
            Finset.insert_subset_iff.mpr ⟨hv_VB, Finset.singleton_subset_iff.mpr hz_VB⟩
          have hvz : v ≠ zM := fun h ↦ hv_not_M (h ▸ hzM)
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp
            (by rw [Finset.card_sdiff_of_subset hsub2, hb3, Finset.card_pair hvz]
              : #((V_H ∩ B) \ {v, zM}) = 1)
          have hw_mem : w ∈ (V_H ∩ B) \ {v, zM} := hw_eq ▸ Finset.mem_singleton_self w
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
          have hwM : w ∈ M.erase zM := Finset.mem_erase.mpr
            ⟨hw_mem.2.2, (Finset.mem_insert.mp (Finset.mem_inter.mp hw_mem.1).2).resolve_left
              hw_mem.2.1⟩
          have hVHB_eq : V_H ∩ B = {v, zM, w} := by
            have h1 := eq_insert_of_subset_card_succ hsub2 hw_mem.1
              (by simp [hw_mem.2.1, hw_mem.2.2]) (by rw [hb3, Finset.card_pair hvz])
            rw [h1]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
          have hVH_eq : V_H = A ∪ {v, zM, w} := by
            rw [← Finset.inter_eq_left.mpr hVH_sub, Finset.inter_union_distrib_left,
              hVHA_eq, hVHB_eq]
          exact ⟨A ∪ {v, zM, w}, Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hwM)),
            by rw [← hVH_eq]; exact hVH_card, fun u hu ↦ Finset.mem_coe.mpr
              (hVH_eq ▸ (hVH_verts u).mpr hu)⟩
      · have hk2 : #E_B = 2 := by omega
        have hEB_eq : E_B.image (fun i : Fin 6 ↦ s((e i).1, (e (i + 1)).1)) =
            {s(xM, yM), s(v, zM)} := by
          refine Finset.eq_of_subset_of_card_le (fun s hs ↦ ?_) ?_
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
            rcases hB_edge_cases _ _ (hstep_adj i) h1 h2 with h | h
            · exact Finset.mem_insert.mpr (Or.inl h)
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))
          · rw [Finset.card_image_of_injOn (fun _ _ _ _ heq ↦ sym2_cycle_eq_imp hinj heq), hk2]
            exact Finset.card_insert_le _ _
        obtain ⟨ixy, hixy, hxy_eq⟩ := Finset.mem_image.mp
          (hEB_eq ▸ Finset.mem_insert_self s(xM, yM) {s(v, zM)})
        obtain ⟨ivz, hivz, hvz_eq⟩ := Finset.mem_image.mp
          (hEB_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s(v, zM)))
        obtain ⟨hixy0, hixy1⟩ := (Finset.mem_filter.mp hixy).2
        obtain ⟨hivz0, hivz1⟩ := (Finset.mem_filter.mp hivz).2
        have hx_VB : xM ∈ V_H ∩ B := by
          simp only [Sym2.eq_iff] at hxy_eq
          rcases hxy_eq with ⟨h, _⟩ | ⟨_, h⟩
          · exact h ▸ Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hixy0⟩
          · exact h ▸ Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hixy1⟩
        have hy_VB : yM ∈ V_H ∩ B := by
          simp only [Sym2.eq_iff] at hxy_eq
          rcases hxy_eq with ⟨_, h⟩ | ⟨h, _⟩
          · exact h ▸ Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hixy1⟩
          · exact h ▸ Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hixy0⟩
        have hz_VB : zM ∈ V_H ∩ B := by
          simp only [Sym2.eq_iff] at hvz_eq
          rcases hvz_eq with ⟨_, h⟩ | ⟨h, _⟩
          · exact h ▸ Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hivz1⟩
          · exact h ▸ Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hivz0⟩
        have hVHA_mem : V_H ∩ A ∈ A.powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by omega⟩
        have hsub3 : ({v, xM, yM} : Finset V) ⊆ V_H ∩ B :=
          Finset.insert_subset_iff.mpr ⟨hv_VB,
            Finset.insert_subset_iff.mpr ⟨hx_VB, Finset.singleton_subset_iff.mpr hy_VB⟩⟩
        by_cases hz_in_xy : zM ∈ ({xM, yM} : Finset V)
        · obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp
            (by rw [Finset.card_sdiff_of_subset hsub3, hb4, h3_card]
              : #((V_H ∩ B) \ {v, xM, yM}) = 1)
          have hw_mem : w ∈ (V_H ∩ B) \ {v, xM, yM} := hw_eq ▸ Finset.mem_singleton_self w
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
            not_or, not_or] at hw_mem
          have hwM : w ∈ M \ {xM, yM} := Finset.mem_sdiff.mpr
            ⟨(Finset.mem_insert.mp (Finset.mem_inter.mp hw_mem.1).2).resolve_left hw_mem.2.1,
              by simp [hw_mem.2.2.1, hw_mem.2.2.2]⟩
          have hVHB_eq : V_H ∩ B = {v, xM, yM, w} := by
            have h1 := eq_insert_of_subset_card_succ hsub3 hw_mem.1
              (by simp [hw_mem.2.1, hw_mem.2.2.1, hw_mem.2.2.2]) (by rw [hb4, h3_card])
            rw [h1]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
          have hVH_eq : V_H = (V_H ∩ A) ∪ {v, xM, yM, w} := by
            conv_lhs => rw [← Finset.inter_eq_left.mpr hVH_sub, Finset.inter_union_distrib_left]
            rw [hVHB_eq]
          exact ⟨(V_H ∩ A) ∪ {v, xM, yM, w}, Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨V_H ∩ A, hVHA_mem,
                Finset.mem_union_right _ (Finset.mem_image_of_mem _ hwM)⟩),
            by rw [← hVH_eq]; exact hVH_card, fun u hu ↦ Finset.mem_coe.mpr
              (hVH_eq ▸ (hVH_verts u).mpr hu)⟩
        · have hsub4 : ({v, zM, xM, yM} : Finset V) ⊆ V_H ∩ B :=
            Finset.insert_subset_iff.mpr ⟨hv_VB, Finset.insert_subset_iff.mpr ⟨hz_VB,
              Finset.insert_subset_iff.mpr ⟨hx_VB, Finset.singleton_subset_iff.mpr hy_VB⟩⟩⟩
          have hv_not_3 : v ∉ ({zM, xM, yM} : Finset V) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ hv_not_M (h ▸ hzM), fun h ↦ hv_not_M (h ▸ hxM),
              fun h ↦ hv_not_M (h ▸ hyM)⟩
          have h4_card : #({v, zM, xM, yM} : Finset V) = 4 := by
            rw [Finset.card_insert_of_notMem hv_not_3,
              Finset.card_insert_of_notMem hz_in_xy, Finset.card_pair hxyM]
          have hVH_eq : V_H = (V_H ∩ A) ∪ {v, zM, xM, yM} := by
            conv_lhs => rw [← Finset.inter_eq_left.mpr hVH_sub, Finset.inter_union_distrib_left]
            rw [(Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm]
          exact ⟨(V_H ∩ A) ∪ {v, zM, xM, yM}, Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨V_H ∩ A, hVHA_mem,
                Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩),
            by rw [← hVH_eq]; exact hVH_card, fun u hu ↦ Finset.mem_coe.mpr
              (hVH_eq ▸ (hVH_verts u).mpr hu)⟩
    have hℱ_edge_sub : ℱ_edge ⊆
        (𝒮.filter fun S ↦ #S = 6).biUnion fun S ↦
          ℱ_edge.filter fun H ↦ H.verts ⊆ (S : Set V) := fun H hH ↦ by
      obtain ⟨S, hS_mem, hS6, hH_sub⟩ := h_cover H hH
      exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_mem, hS6⟩,
        Finset.mem_filter.mpr ⟨hH, hH_sub⟩⟩
    calc #ℱ_edge
        ≤ #((𝒮.filter fun S ↦ #S = 6).biUnion fun S ↦
            ℱ_edge.filter fun H ↦ H.verts ⊆ (S : Set V)) := Finset.card_le_card hℱ_edge_sub
      _ ≤ ∑ S ∈ 𝒮.filter (fun S ↦ #S = 6),
            #(ℱ_edge.filter fun H ↦ H.verts ⊆ (S : Set V)) := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ 𝒮.filter (fun S ↦ #S = 6), 60 :=
          Finset.sum_le_sum fun S hS ↦ card_subgraph_cycleGraph_six_subset_six_le G
            (Finset.mem_filter.mp hS).2 _ fun H hH ↦
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).1).2.1,
              (Finset.mem_filter.mp hH).2⟩
      _ = #(𝒮.filter fun S ↦ #S = 6) * 60 := by simp
      _ ≤ #𝒮 * 60 := Nat.mul_le_mul_right 60 (Finset.card_filter_le _ _)
      _ ≤ (5 * #M) * 60 := Nat.mul_le_mul_right 60 h𝒮_card
      _ = 300 * #M := by ring
  convert hℱ_split ▸ add_le_add h_alt_le h_edge_le

private lemma card_filter_oneDefect_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    {A : Finset V} (hA : #A = 3) (hM : 5 ≤ #(tripleCommonNeighbors G A))
    {v : V} (hv : v ∈ defectVertices G A) :
    #(@Finset.filter _ (fun H : G.Subgraph ↦
        v ∈ H.verts ∧ H.verts ∩ (defectVertices G A : Set V) = {v})
      (Classical.decPred _) (sixCycleSubgraphs G)) ≤
      #(tripleCommonNeighbors G A) * (#(tripleCommonNeighbors G A) - 1) +
        300 * #(tripleCommonNeighbors G A) := by
  classical
  have heq : (@Finset.filter _ (fun H : G.Subgraph ↦
      v ∈ H.verts ∧ H.verts ∩ (defectVertices G A : Set V) = {v})
      (Classical.decPred _) (sixCycleSubgraphs G)) =
      (@Finset.filter _ (fun H : G.Subgraph ↦
        Nonempty (cycleGraph 6 ≃g H.coe) ∧
          v ∈ H.verts ∧ H.verts ∩ (defectVertices G A : Set V) = {v})
      (Classical.decPred _) Finset.univ) := by
    ext H; simp [sixCycleSubgraphs]
  rw [heq]; convert one_defect_cycleGraph_six_le G hfree hA hM hv

end LemmaOneDefect

/-! ### 4. Lemma 3.3 (`lem:several-defects`): Copies Using at Least Two Defect Vertices -/

section LemmaSeveralDefects

private lemma ncard_inter_finset_eq_card_filter {V : Type*}
    (s : Set V) (Q : Finset V) [DecidablePred (· ∈ s)] :
    (s ∩ (Q : Set V)).ncard = #(Q.filter (· ∈ s)) := by
  have heq : s ∩ (Q : Set V) = ((Q.filter (· ∈ s) : Finset V) : Set V) := by
    ext x; simp [and_comm]
  rw [heq, Set.ncard_coe_finset]

private def fourEdgePaths {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (V' : Finset V) (p : V × V) :
    Finset (V × V × V) :=
  (V' ×ˢ V' ×ˢ V').filter fun t : V × V × V ↦
    G.Adj p.1 t.1 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 p.2 ∧
    p.1 ≠ t.1 ∧ p.1 ≠ t.2.1 ∧ p.1 ≠ t.2.2 ∧ p.1 ≠ p.2 ∧
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.1 ≠ p.2 ∧
    t.2.1 ≠ t.2.2 ∧ t.2.1 ≠ p.2 ∧ t.2.2 ≠ p.2

private lemma mem_fourEdgePaths {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {V' : Finset V} {p : V × V} {t : V × V × V} :
    t ∈ fourEdgePaths G V' p ↔
      t.1 ∈ V' ∧ t.2.1 ∈ V' ∧ t.2.2 ∈ V' ∧
      G.Adj p.1 t.1 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 p.2 ∧
      p.1 ≠ t.1 ∧ p.1 ≠ t.2.1 ∧ p.1 ≠ t.2.2 ∧ p.1 ≠ p.2 ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.1 ≠ p.2 ∧
      t.2.1 ≠ t.2.2 ∧ t.2.1 ≠ p.2 ∧ t.2.2 ≠ p.2 := by
  simp only [fourEdgePaths, Finset.mem_filter, Finset.mem_product, and_assoc]

private lemma card_four_edge_paths_le {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    (V' : Finset V) (v v' : V) :
    #(fourEdgePaths G V' (v, v')) ≤ 9 * (#V') ^ 2 := by
  by_cases hemp : fourEdgePaths G V' (v, v') = ∅
  · simp [hemp]
  · obtain ⟨⟨y₁, y₂, y₃⟩, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨_, _, _, hy1, hy2, hy3, hy4, hvy1, hvy2, hvy3, hvv', hy12, hy13, hy1v',
      hy23, hy2v', hy3v'⟩ := mem_fourEdgePaths.mp hp₀
    let S₀ : Finset V := {y₁, y₂, y₃}
    let slice : Fin 3 → V → Finset (V × V × V) := fun idx y ↦
      match idx with
      | 0 => ({y} : Finset V) ×ˢ V' ×ˢ V'
      | 1 => V' ×ˢ ({y} : Finset V) ×ˢ V'
      | 2 => V' ×ˢ V' ×ˢ ({y} : Finset V)
    have hslice_card : ∀ idx y, #(slice idx y) = (#V') ^ 2 := fun idx y ↦ by
      fin_cases idx <;> simp [slice, sq]
    have hP_sub : fourEdgePaths G V' (v, v') ⊆
        ((Finset.univ : Finset (Fin 3)) ×ˢ S₀).biUnion fun q ↦ slice q.1 q.2 := by
      intro ⟨x₁, x₂, x₃⟩ hp
      obtain ⟨hx1V, hx2V, hx3V, hx1, hx2, hx3, hx4, hvx1, hvx2, hvx3, _, hx12, hx13, hx1v',
        hx23, hx2v', hx3v'⟩ := mem_fourEdgePaths.mp hp
      have hhit : x₁ ∈ S₀ ∨ x₂ ∈ S₀ ∨ x₃ ∈ S₀ := by
        by_contra! hmiss
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hmiss
        refine not_free_cycleGraph_eight_of_tuple v x₁ x₂ x₃ v' y₃ y₂ y₁ ?_
          hx1 hx2 hx3 hx4 hy4.symm hy3.symm hy2.symm hy1.symm hfree
        exact card_eight_of_pairwise_ne hvx1 hvx2 hvx3 hvv' hvy3 hvy2 hvy1
          hx12 hx13 hx1v' hmiss.1.2.2 hmiss.1.2.1 hmiss.1.1
          hx23 hx2v' hmiss.2.1.2.2 hmiss.2.1.2.1 hmiss.2.1.1
          hx3v' hmiss.2.2.2.2 hmiss.2.2.2.1 hmiss.2.2.1
          hy3v'.symm hy2v'.symm hy1v'.symm hy23.symm hy13.symm hy12.symm
      rw [Finset.mem_biUnion]
      rcases hhit with h1 | h2 | h3
      · exact ⟨(0, x₁), Finset.mem_product.mpr ⟨Finset.mem_univ _, h1⟩,
          by simp [slice, hx2V, hx3V]⟩
      · exact ⟨(1, x₂), Finset.mem_product.mpr ⟨Finset.mem_univ _, h2⟩,
          by simp [slice, hx1V, hx3V]⟩
      · exact ⟨(2, x₃), Finset.mem_product.mpr ⟨Finset.mem_univ _, h3⟩,
          by simp [slice, hx1V, hx2V]⟩
    have hS₀_le : #S₀ ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])))
    calc #(fourEdgePaths G V' (v, v')) ≤
          #(((Finset.univ : Finset (Fin 3)) ×ˢ S₀).biUnion fun q ↦ slice q.1 q.2) :=
        Finset.card_le_card hP_sub
      _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin 3)) ×ˢ S₀, #(slice q.1 q.2) := Finset.card_biUnion_le
      _ = #((Finset.univ : Finset (Fin 3)) ×ˢ S₀) * (#V') ^ 2 := by
          simp_rw [hslice_card]; rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (3 * 3) * (#V') ^ 2 := Nat.mul_le_mul_right _ (by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
          exact Nat.mul_le_mul_left 3 hS₀_le)
      _ = 9 * (#V') ^ 2 := by ring

private lemma several_defects_avoiding_Mrem_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (Q V' : Finset V) (hV'_le : #V' ≤ 5 * #Q) (ℱ_0 : Finset G.Subgraph)
    {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hcopy : ((G.induce (V' : Set V)).copyCount (cycleGraph 6) : ℝ) ≤
      (C₂ ^ ((3 : ℝ) / 2) / 12) * (#V' : ℝ) ^ 3)
    (hsub_V' : ∀ H ∈ ℱ_0, Nonempty (cycleGraph 6 ≃g H.coe) ∧ H.verts ⊆ (V' : Set V)) :
    (#ℱ_0 : ℝ) ≤ (125 * C₂ ^ ((3 : ℝ) / 2) / 12) * (#Q : ℝ) ^ 3 := by
  have hV'_cast : (#V' : ℝ) ≤ 5 * (#Q : ℝ) := by exact_mod_cast hV'_le
  calc (#ℱ_0 : ℝ) ≤ ((G.induce (V' : Set V)).copyCount (cycleGraph 6) : ℝ) :=
        Nat.cast_le.mpr (card_subgraph_cycleGraph_six_subset_le G V' ℱ_0 hsub_V')
    _ ≤ (C₂ ^ ((3 : ℝ) / 2) / 12) * (#V' : ℝ) ^ 3 := hcopy
    _ ≤ (C₂ ^ ((3 : ℝ) / 2) / 12) * (5 * (#Q : ℝ)) ^ 3 := by gcongr
    _ = (125 * C₂ ^ ((3 : ℝ) / 2) / 12) * (#Q : ℝ) ^ 3 := by ring

private lemma card_several_defects_through_Mrem_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    {A M Q M_rem V' : Finset V} (hA : #A = 3)
    (hM_eq : M = tripleCommonNeighbors G A) (hQ_eq : Q = defectVertices G A)
    (hdisjAM : Disjoint A M) (hV'_le : #V' ≤ 5 * #Q)
    (hM_rem_sub : M_rem ⊆ M)
    (hrem_adj_A : ∀ {x y : V}, x ∈ M_rem → G.Adj x y → y ∈ A)
    (hnot_rem_in_V' : ∀ z, z ∉ M_rem → z ∈ V')
    (ℱ_1 : Finset G.Subgraph)
    (hℱ₁_mem : ∀ H ∈ ℱ_1,
      Nonempty (cycleGraph 6 ≃g H.coe) ∧
      2 ≤ (H.verts ∩ (Q : Set V)).ncard ∧
      ∃ u ∈ M_rem, u ∈ H.verts) :
    #ℱ_1 ≤ 1350 * (#Q) ^ 2 * #M := by
  classical
  have h_canon1 : ∀ H ∈ ℱ_1, ∃ u ∈ M_rem, ∃ e : cycleGraph 6 ≃g H.coe,
      (e 0).1 = u ∧ ((e 5).1, (e 1).1) ∈ A.offDiag ∧
      ((e 4).1, (e 3).1, (e 2).1) ∈ fourEdgePaths G V' ((e 5).1, (e 1).1) := by
    intro H hH₁
    obtain ⟨⟨e₀⟩, hHQ, u, hu_rem, huH⟩ := hℱ₁_mem H hH₁
    obtain ⟨e, he0⟩ : ∃ e : cycleGraph 6 ≃g H.coe, (e 0).1 = u :=
      ⟨dihCycleSixIso e₀ (e₀.symm ⟨u, huH⟩) false, by simp [dihCycleSixIso]⟩
    have hinj : Function.Injective (fun i : Fin 6 ↦ (e i).1) :=
      Subtype.val_injective.comp e.injective
    have hstep : ∀ i : Fin 6, H.Adj (e i).1 (e (i + 1)).1 := fun i ↦
      (e.map_rel_iff.mpr (cycleGraph_adj.mpr (Or.inr (by simp)))).coe
    have h1A : (e 1).1 ∈ A := hrem_adj_A hu_rem (he0 ▸ H.adj_sub (hstep 0))
    have h5A : (e 5).1 ∈ A := hrem_adj_A hu_rem (he0 ▸ (H.adj_sub (hstep 5)).symm)
    have h51_ne : (e 5).1 ≠ (e 1).1 := fun h ↦ absurd (hinj h) (by simp)
    have hnot_rem : ∀ j ∈ ({2, 3, 4} : Finset (Fin 6)), (e j).1 ∉ M_rem := by
      intro j hj hrem_j
      have hstep_jm := hstep (j - 1)
      rw [sub_add_cancel] at hstep_jm
      have hjmA : (e (j - 1)).1 ∈ A := hrem_adj_A hrem_j (H.adj_sub hstep_jm).symm
      have hjpA : (e (j + 1)).1 ∈ A := hrem_adj_A hrem_j (H.adj_sub (hstep j))
      let V_H := (Finset.univ : Finset (Fin 6)).image fun i ↦ (e i).1
      have hVH6 : #V_H = 6 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hVH_ge : #(V_H ∩ A) + #(V_H ∩ M) + #(V_H ∩ Q) ≤ 6 := by
        have hd1 : Disjoint (V_H ∩ A) (V_H ∩ M) :=
          hdisjAM.mono Finset.inter_subset_right Finset.inter_subset_right
        have hd2 : Disjoint ((V_H ∩ A) ∪ (V_H ∩ M)) (V_H ∩ Q) :=
          Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
            have hzQ : z ∈ defectVertices G A := hQ_eq ▸ (Finset.mem_inter.mp hz2).2
            rw [mem_defectVertices, ← hM_eq] at hzQ
            rcases Finset.mem_union.mp hz1 with hA' | hM'
            · exact hzQ.1 (Finset.mem_inter.mp hA').2
            · exact hzQ.2 (Finset.mem_inter.mp hM').2
        calc #(V_H ∩ A) + #(V_H ∩ M) + #(V_H ∩ Q)
            = #(((V_H ∩ A) ∪ (V_H ∩ M)) ∪ (V_H ∩ Q)) := by
              rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
          _ ≤ #V_H := Finset.card_le_card (Finset.union_subset
              (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
              Finset.inter_subset_left)
          _ = 6 := hVH6
      have hQ_ge2 : 2 ≤ #(V_H ∩ Q) := by
        have heqQ : #(Q.filter (· ∈ H.verts)) = #(V_H ∩ Q) :=
          Finset.card_bij (fun w _ ↦ w)
            (fun w hw ↦ by
              obtain ⟨hwQ, hwH⟩ := Finset.mem_filter.mp hw
              exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr
                ⟨e.symm ⟨w, hwH⟩, Finset.mem_univ _, by simp⟩, hwQ⟩)
            (fun _ _ _ _ h ↦ h)
            (fun w hw ↦ by
              obtain ⟨hwV, hwQ⟩ := Finset.mem_inter.mp hw
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwV
              exact ⟨(e i).1, Finset.mem_filter.mpr ⟨hwQ, (e i).2⟩, rfl⟩)
        rw [ncard_inter_finset_eq_card_filter] at hHQ; omega
      have hM_ge2 : 2 ≤ #(V_H ∩ M) := by
        have h0j : (0 : Fin 6) ≠ j := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl <;> simp
        rw [← Finset.card_pair (fun h ↦ h0j (hinj h))]
        exact Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr
            ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
              by change (e 0).1 ∈ M; rw [he0]; exact hM_rem_sub hu_rem⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
            ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
              hM_rem_sub hrem_j⟩)⟩)
      have hA3_contra : (e 3).1 ∈ A → False := fun h3A ↦ by
        have hc : #({(e 1).1, (e 3).1, (e 5).1} : Finset V) = 3 := by
          rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ absurd (hinj h) (by decide), h51_ne.symm⟩),
            Finset.card_pair (fun h ↦ absurd (hinj h) (by decide))]
        have hleA : #({(e 1).1, (e 3).1, (e 5).1} : Finset V) ≤ #(V_H ∩ A) :=
          Finset.card_le_card fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h1A⟩
            · exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h3A⟩
            · exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h5A⟩
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact False.elim (hA3_contra hjpA)
      · have hc : #({(e 1).1, (e 2).1, (e 4).1, (e 5).1} : Finset V) = 4 := by
          rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ absurd (hinj h) (by decide),
                fun h ↦ absurd (hinj h) (by decide), h51_ne.symm⟩),
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ absurd (hinj h) (by decide),
                fun h ↦ absurd (hinj h) (by decide)⟩),
            Finset.card_pair (fun h ↦ absurd (hinj h) (by decide))]
        have hsub4 : ({(e 1).1, (e 2).1, (e 4).1, (e 5).1} : Finset V) ⊆ A := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have hle3 := Finset.card_le_card hsub4
        omega
      · exact False.elim (hA3_contra hjmA)
    refine ⟨u, hu_rem, e, he0, Finset.mem_offDiag.mpr ⟨h5A, h1A, h51_ne⟩, ?_⟩
    exact mem_fourEdgePaths.mpr ⟨hnot_rem_in_V' _ (hnot_rem 4 (by decide)),
      hnot_rem_in_V' _ (hnot_rem 3 (by decide)), hnot_rem_in_V' _ (hnot_rem 2 (by decide)),
      by simpa using (H.adj_sub (hstep 4)).symm, by simpa using (H.adj_sub (hstep 3)).symm,
      by simpa using (H.adj_sub (hstep 2)).symm, by simpa using (H.adj_sub (hstep 1)).symm,
      fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide),
      fun h ↦ absurd (hinj h) (by decide), h51_ne,
      fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide),
      fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide),
      fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide)⟩
  choose u_of hu_rem_of e_of he_spec using h_canon1
  let Target := M_rem.biUnion fun u ↦ A.offDiag.biUnion fun p ↦
    (fourEdgePaths G V' p).image fun t ↦ (u, p, t)
  have hTarget_le : #Target ≤ 1350 * (#Q) ^ 2 * #M := by
    calc #Target ≤ ∑ u ∈ M_rem, #(A.offDiag.biUnion fun p ↦
          (fourEdgePaths G V' p).image fun t ↦ (u, p, t)) := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ M_rem, 1350 * (#Q) ^ 2 := Finset.sum_le_sum fun u _ ↦ by
          calc #(A.offDiag.biUnion fun p ↦ (fourEdgePaths G V' p).image fun t ↦ (u, p, t))
              ≤ ∑ p ∈ A.offDiag, #((fourEdgePaths G V' p).image fun t ↦ (u, p, t)) :=
                Finset.card_biUnion_le
            _ ≤ ∑ p ∈ A.offDiag, #(fourEdgePaths G V' p) :=
                Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
            _ ≤ ∑ _ ∈ A.offDiag, 9 * (5 * #Q) ^ 2 := Finset.sum_le_sum fun p _ ↦
                (card_four_edge_paths_le hfree V' p.1 p.2).trans
                  (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hV'_le 2))
            _ = #A.offDiag * (9 * (5 * #Q) ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
            _ = 1350 * (#Q) ^ 2 := by rw [Finset.offDiag_card, hA]; norm_num; ring
      _ = #M_rem * (1350 * (#Q) ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ #M * (1350 * (#Q) ^ 2) := Nat.mul_le_mul_right _ (Finset.card_le_card hM_rem_sub)
      _ = 1350 * (#Q) ^ 2 * #M := by ring
  rw [← Finset.card_attach]
  refine (Finset.card_le_card_of_injOn
    (fun H ↦ (u_of H.1 H.2, ((e_of H.1 H.2 5).1, (e_of H.1 H.2 1).1),
      ((e_of H.1 H.2 4).1, (e_of H.1 H.2 3).1, (e_of H.1 H.2 2).1)))
    (fun H _ ↦ by
      rcases he_spec H.1 H.2 with ⟨_, hpA, hpP⟩
      exact Finset.mem_biUnion.mpr ⟨u_of H.1 H.2, hu_rem_of H.1 H.2,
        Finset.mem_biUnion.mpr ⟨_, hpA, Finset.mem_image_of_mem _ hpP⟩⟩) ?_).trans hTarget_le
  intro H₁ _ H₂ _ heq
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨hu_eq, ⟨h5_eq, h1_eq⟩, ⟨h4_eq, h3_eq, h2_eq⟩⟩
  rcases he_spec H₁.1 H₁.2 with ⟨p0₁, _, _⟩
  rcases he_spec H₂.1 H₂.2 with ⟨p0₂, _, _⟩
  apply Subtype.ext
  refine subgraph_eq_of_iso_verts_eq (e_of H₁.1 H₁.2) (e_of H₂.1 H₂.2) fun i ↦ ?_
  fin_cases i
  exacts [p0₁.trans (hu_eq.trans p0₂.symm), h1_eq, h2_eq, h3_eq, h4_eq, h5_eq]

/-- Lemma 3.3 (`lem:several-defects`): there is an absolute constant $C_{\mathrm{sev}} > 0$
such that for every finite $C_8$-free graph $G$ and triple $A$ with $|M| \ge 5$, the number of
copies of $C_6$ containing at least two vertices of $Q$ is at most
$C_{\mathrm{sev}} (|Q|^2 |M| + |Q|^3)$. -/
theorem exists_several_defects_cycleGraph_six_le :
    ∃ C_sev : ℝ, 0 < C_sev ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        (cycleGraph 8).Free G →
        ∀ {A : Finset V}, #A = 3 → 5 ≤ #(tripleCommonNeighbors G A) →
          (#(@Finset.filter _ (fun H : G.Subgraph ↦ Nonempty (cycleGraph 6 ≃g H.coe) ∧
                2 ≤ (H.verts ∩ (defectVertices G A : Set V)).ncard)
              (Classical.decPred _) Finset.univ) : ℝ) ≤
            C_sev * ((#(defectVertices G A) : ℝ) ^ 2 * (#(tripleCommonNeighbors G A) : ℝ) +
              (#(defectVertices G A) : ℝ) ^ 3) := by
  classical
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := SimpleGraph.exists_sum_sq_codegree_le_of_free_cycleGraph_eight
  refine ⟨125 * C₂ ^ ((3 : ℝ) / 2) / 12 + 1350, by positivity, ?_⟩
  intro V _ _ G _ hfree A hA hM
  obtain ⟨M, hM_eq⟩ : ∃ M, M = tripleCommonNeighbors G A := ⟨_, rfl⟩
  obtain ⟨Q, hQ_eq⟩ : ∃ Q, Q = defectVertices G A := ⟨_, rfl⟩
  rw [← hM_eq] at hM ⊢; rw [← hQ_eq] at ⊢
  let ℱ_sev := @Finset.filter _ (fun H : G.Subgraph ↦
      Nonempty (cycleGraph 6 ≃g H.coe) ∧ 2 ≤ (H.verts ∩ (Q : Set V)).ncard)
    (Classical.decPred _) Finset.univ
  have hmem_sev : ∀ H ∈ ℱ_sev,
      Nonempty (cycleGraph 6 ≃g H.coe) ∧ 2 ≤ (H.verts ∩ (Q : Set V)).ncard := fun H hH ↦
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hH).2
  change (#ℱ_sev : ℝ) ≤ _
  by_cases hQ2 : #Q < 2
  · have hemp : ℱ_sev = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun H hH ↦ by
      have hge := (hmem_sev H hH).2
      rw [ncard_inter_finset_eq_card_filter] at hge
      have hle : #(Q.filter (· ∈ H.verts)) ≤ #Q := Finset.card_filter_le _ _
      omega
    simp only [hemp, Finset.card_empty, CharP.cast_eq_zero]; positivity
  · push Not at hQ2
    have hdisjAM : Disjoint A M := hM_eq ▸ disjoint_tripleCommonNeighbors G A
    have hM_edge :=
      hM_eq ▸ card_edgeFinset_induce_tripleCommonNeighbors_le_one hfree hA (hM_eq ▸ hM)
    let M₁ := M.filter fun u ↦ ∃ w ∈ Q, G.Adj u w
    let M₂ := M.filter fun u ↦ ∃ u' ∈ M, G.Adj u u'
    have hM₁_le : #M₁ ≤ #Q := by
      have hsub : M₁ ⊆ Q.biUnion fun w ↦ G.neighborFinset w ∩ M := fun u hu ↦ by
        obtain ⟨huM, w, hwQ, hadj⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_biUnion.mpr ⟨w, hwQ,
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr hadj.symm, huM⟩⟩
      calc #M₁ ≤ #(Q.biUnion fun w ↦ G.neighborFinset w ∩ M) := Finset.card_le_card hsub
        _ ≤ ∑ w ∈ Q, #(G.neighborFinset w ∩ M) := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Q, 1 := Finset.sum_le_sum fun w hw ↦
            hM_eq ▸ card_neighborFinset_inter_tripleCommonNeighbors_le_one hfree hA
              (hM_eq ▸ hM) (hQ_eq ▸ hw)
        _ = #Q := by simp
    have hM₂_le : #M₂ ≤ 2 := by
      obtain ⟨xM, yM, _, _, _, hM_uniq⟩ := exists_unique_edge_or_default (by omega) hM_edge
      have hsub2 : M₂ ⊆ ({xM, yM} : Finset V) := fun u hu ↦ by
        obtain ⟨huM, u', hu'M, hadj⟩ := Finset.mem_filter.mp hu
        have heq := hM_uniq u u' huM hu'M hadj
        simp only [Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton] at heq ⊢
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩; exacts [Or.inl h1, Or.inr h1]
      exact (Finset.card_le_card hsub2).trans ((Finset.card_insert_le xM {yM}).trans (by simp))
    let M_rem := M \ (M₁ ∪ M₂)
    let V' := A ∪ Q ∪ M₁ ∪ M₂
    have hV'_le : #V' ≤ 5 * #Q := by
      calc #V' ≤ #(A ∪ Q ∪ M₁) + #M₂ := Finset.card_union_le _ _
        _ ≤ #(A ∪ Q) + #M₁ + #M₂ := by gcongr; exact Finset.card_union_le _ _
        _ ≤ #A + #Q + #M₁ + #M₂ := by gcongr; exact Finset.card_union_le _ _
        _ ≤ 5 * #Q := by omega
    have hnot_rem_in_V' : ∀ w, w ∉ M_rem → w ∈ V' := by
      intro w hno_rem
      by_cases hwA : w ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hwA))
      · by_cases hwM : w ∈ M
        · by_cases hw1 : w ∈ M₁
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hw1)
          · by_cases hw2 : w ∈ M₂
            · exact Finset.mem_union_right _ hw2
            · exact absurd (Finset.mem_sdiff.mpr ⟨hwM, by simp [hw1, hw2]⟩) hno_rem
        · have hwQ : w ∈ Q := by rw [hQ_eq, mem_defectVertices, ← hM_eq]; exact ⟨hwA, hwM⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hwQ))
    let ℱ_0 := ℱ_sev.filter fun H ↦ ∀ u ∈ M_rem, u ∉ H.verts
    let ℱ_1 := ℱ_sev.filter fun H ↦ ¬ ∀ u ∈ M_rem, u ∉ H.verts
    have hℱ_split : #ℱ_sev = #ℱ_0 + #ℱ_1 := (Finset.card_filter_add_card_filter_not _).symm
    have hℱ₀_le : (#ℱ_0 : ℝ) ≤ (125 * C₂ ^ ((3 : ℝ) / 2) / 12) * (#Q : ℝ) ^ 3 := by
      have hfree' : (cycleGraph 8).Free (G.induce (V' : Set V)) := fun ⟨f⟩ ↦
        hfree ⟨⟨⟨fun i ↦ (f i).1, fun hab ↦ f.toHom.map_adj hab⟩,
          Subtype.val_injective.comp f.injective⟩⟩
      have hsum_sq := hC₂ (G.induce (V' : Set V)) hfree'
      have hcopy1 := copyCount_cycleGraph_six_le_of_sum_sq_codegree
        (G.induce (V' : Set V)) hC₂_pos.le hsum_sq
      have hcard_eq : (Fintype.card (V' : Set V) : ℝ) = (#V' : ℝ) :=
        congrArg Nat.cast (Fintype.card_coe V')
      rw [hcard_eq] at hcopy1
      refine several_defects_avoiding_Mrem_le G Q V' hV'_le ℱ_0 hC₂_pos hcopy1 fun H hH₀ ↦ ?_
      obtain ⟨hH, hno_rem⟩ := Finset.mem_filter.mp hH₀
      exact ⟨(hmem_sev H hH).1, fun w hw ↦
        Finset.mem_coe.mpr (hnot_rem_in_V' w fun hM ↦ hno_rem w hM hw)⟩
    have hℱ₁_le : #ℱ_1 ≤ 1350 * (#Q) ^ 2 * #M := by
      refine card_several_defects_through_Mrem_le G hfree hA hM_eq hQ_eq hdisjAM hV'_le
        Finset.sdiff_subset ?_ hnot_rem_in_V' ℱ_1 fun H hH₁ ↦ ?_
      · intro x y hx hadj
        obtain ⟨hxM, hx12⟩ := Finset.mem_sdiff.mp hx
        rw [Finset.mem_union, not_or] at hx12
        by_contra hyA
        by_cases hyM : y ∈ M
        · exact hx12.2 (Finset.mem_filter.mpr ⟨hxM, y, hyM, hadj⟩)
        · have hyQ : y ∈ Q := by rw [hQ_eq, mem_defectVertices, ← hM_eq]; exact ⟨hyA, hyM⟩
          exact hx12.1 (Finset.mem_filter.mpr ⟨hxM, y, hyQ, hadj⟩)
      · obtain ⟨hH, hex⟩ := Finset.mem_filter.mp hH₁
        push Not at hex
        obtain ⟨u, hu_rem, huH⟩ := hex
        obtain ⟨hcyc, hHQ⟩ := hmem_sev H hH
        exact ⟨hcyc, hHQ, u, hu_rem, huH⟩
    have hℱ₁_cast : (#ℱ_1 : ℝ) ≤ 1350 * (#Q : ℝ) ^ 2 * (#M : ℝ) := by exact_mod_cast hℱ₁_le
    rw [hℱ_split, Nat.cast_add]
    have hpos1 : 0 ≤ (#Q : ℝ) ^ 3 := by positivity
    have hpos2 : 0 ≤ (#Q : ℝ) ^ 2 * (#M : ℝ) := by positivity
    have hC₂_nonneg : 0 ≤ 125 * C₂ ^ ((3 : ℝ) / 2) / 12 := by positivity
    have hb1 : (125 * C₂ ^ ((3 : ℝ) / 2) / 12) * (#Q : ℝ) ^ 3 ≤
        (125 * C₂ ^ ((3 : ℝ) / 2) / 12) * ((#Q : ℝ) ^ 2 * (#M : ℝ) + (#Q : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hpos2) hC₂_nonneg
    have hb2 : 1350 * (#Q : ℝ) ^ 2 * (#M : ℝ) ≤
        1350 * ((#Q : ℝ) ^ 2 * (#M : ℝ) + (#Q : ℝ) ^ 3) := by
      have : 1350 * ((#Q : ℝ) ^ 2 * (#M : ℝ) + (#Q : ℝ) ^ 3) =
          1350 * (#Q : ℝ) ^ 2 * (#M : ℝ) + 1350 * (#Q : ℝ) ^ 3 := by ring
      linarith
    have hdist : (125 * C₂ ^ ((3 : ℝ) / 2) / 12 + 1350) *
        ((#Q : ℝ) ^ 2 * (#M : ℝ) + (#Q : ℝ) ^ 3) =
        (125 * C₂ ^ ((3 : ℝ) / 2) / 12) * ((#Q : ℝ) ^ 2 * (#M : ℝ) + (#Q : ℝ) ^ 3) +
        1350 * ((#Q : ℝ) ^ 2 * (#M : ℝ) + (#Q : ℝ) ^ 3) := by ring
    linarith

end LemmaSeveralDefects

/-! ### 5. Lemma 3.4 (`lem:absorption`): Defect Absorption Inequality -/

section LemmaAbsorption

private lemma cast_six_mul_choose_three_real (n : ℕ) :
    ((6 * n.choose 3 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  rw [six_mul_choose_three_eq]
  rcases n with _ | _ | _ | n
  · norm_num
  · norm_num
  · norm_num
  · have h1 : ((n + 3 - 1 : ℕ) : ℝ) = (n + 3 : ℕ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have h2 : ((n + 3 - 2 : ℕ) : ℝ) = (n + 3 : ℕ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [Nat.cast_mul, Nat.cast_mul, h1, h2]

private lemma cast_mul_pred_real (n : ℕ) :
    ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rcases n with _ | n
  · norm_num
  · have h1 : ((n + 1 - 1 : ℕ) : ℝ) = (n + 1 : ℕ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [Nat.cast_mul, h1]

private lemma absorption_real_bound {C_sev C δ₀ m q B₀ lhs rhs : ℝ}
    (hC_sev : C_sev ≤ C) (hC_312 : 312 ≤ C) (hδ₀ : 0 ≤ δ₀)
    (hδ₀_bound : C * (δ₀ + δ₀ ^ 2) ≤ 1 / 4)
    (hm : 5 ≤ m) (hq1 : 1 ≤ q) (hq_lt2_or : q = 1 ∨ 2 ≤ q)
    (hm_C : 2 * C + 4 ≤ m) (hq_le : q ≤ δ₀ * m)
    (hlhs : lhs ≤ B₀ + 300 * q * m + C_sev * (q ^ 2 * m + q ^ 3))
    (hrhs : rhs = B₀ + 2 * q * m * (m - 1) + 3 * m * q * (q - 1) +
      q * (q - 1) * (q - 2) + 12 * q) :
    lhs < rhs := by
  have hq_nonneg : 0 ≤ q := by linarith
  have hm_nonneg : 0 ≤ m := by linarith
  have hqm_nonneg : 0 ≤ q * m := mul_nonneg hq_nonneg hm_nonneg
  have hq_quad : q ^ 2 * m ≤ δ₀ * q * m ^ 2 := by nlinarith
  have hq_cube : q ^ 3 ≤ δ₀ ^ 2 * q * m ^ 2 := by
    calc q ^ 3 = q * q ^ 2 := by ring
      _ ≤ q * (δ₀ * m) ^ 2 := by nlinarith
      _ = δ₀ ^ 2 * q * m ^ 2 := by ring
  have hmain_quad : (3 : ℝ) / 2 * q * m ^ 2 ≤ 2 * q * m * (m - 1) - C * (q * m) := by nlinarith
  have hrem_nonneg : 0 ≤ 3 * m * q * (q - 1) + q * (q - 1) * (q - 2) + 12 * q := by
    rcases hq_lt2_or with rfl | hq2
    · norm_num
    · nlinarith
  have herr_bound : C_sev * (q ^ 2 * m + q ^ 3) + 300 * q * m ≤
      C * (q * m) + C * (δ₀ + δ₀ ^ 2) * q * m ^ 2 := by
    have hC_nonneg : 0 ≤ C := by linarith
    have h1 : C_sev * (q ^ 2 * m + q ^ 3) ≤ C * (q ^ 2 * m + q ^ 3) :=
      mul_le_mul_of_nonneg_right hC_sev (by positivity)
    have h2 : 300 * q * m ≤ C * (q * m) := by
      have hm2 := mul_le_mul_of_nonneg_right (by linarith : (300 : ℝ) ≤ C) hqm_nonneg
      linarith
    have h3 : C * (q ^ 2 * m + q ^ 3) ≤ C * (δ₀ + δ₀ ^ 2) * q * m ^ 2 := by
      have hm3 := mul_le_mul_of_nonneg_left (add_le_add hq_quad hq_cube) hC_nonneg
      linarith
    linarith
  have hstrict : C * (δ₀ + δ₀ ^ 2) * q * m ^ 2 < (3 : ℝ) / 2 * q * m ^ 2 := by
    have hqm_pos : 0 < q * m ^ 2 := by positivity
    have hlt : C * (δ₀ + δ₀ ^ 2) < (3 : ℝ) / 2 := by linarith
    have hm4 := (mul_lt_mul_iff_of_pos_right hqm_pos).mpr hlt
    linarith
  linarith

/-- Lemma 3.4 (`lem:absorption`): there are absolute constants $0 < \delta_0 \le 1$ and
$m_0 \ge 5$ such that whenever $G$ is $C_8$-free, $|A| = 3$, $|M| \ge m_0$, and
$1 \le |Q| \le \delta_0 |M|$, we have $\mathrm{N}(C_6, G) < R(|V|)$. -/
theorem exists_defect_absorption_lt_benchmarkC6Count :
    ∃ δ₀ : ℝ, (0 < δ₀ ∧ δ₀ ≤ 1) ∧
      ∃ m₀ : ℕ, 5 ≤ m₀ ∧
        ∀ {V : Type*} [Fintype V] [DecidableEq V]
          (G : SimpleGraph V) [DecidableRel G.Adj],
          (cycleGraph 8).Free G →
          ∀ {A : Finset V}, #A = 3 →
            m₀ ≤ #(tripleCommonNeighbors G A) →
            1 ≤ #(defectVertices G A) →
            (#(defectVertices G A) : ℝ) ≤ δ₀ * (#(tripleCommonNeighbors G A) : ℝ) →
            G.copyCount (cycleGraph 6) < benchmarkC6Count (Fintype.card V) := by
  classical
  obtain ⟨C_sev, hC_sev, hsev⟩ := exists_several_defects_cycleGraph_six_le
  let C : ℝ := max C_sev 312
  have hC_ge_sev : C_sev ≤ C := le_max_left _ _
  have hC_ge_312 : (312 : ℝ) ≤ C := le_max_right _ _
  have hC_pos : 0 < C := by linarith
  have hC_nonneg : 0 ≤ C := hC_pos.le
  let δ₀ : ℝ := min 1 (1 / (8 * C))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (by positivity)
  have hδ₀_nonneg : 0 ≤ δ₀ := hδ₀_pos.le
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_left _ _
  have hδ₀_bound : C * (δ₀ + δ₀ ^ 2) ≤ 1 / 4 := by
    have hδ_le : δ₀ ≤ 1 / (8 * C) := min_le_right _ _
    have hδ_sq : δ₀ ^ 2 ≤ δ₀ := by nlinarith
    have h1 : C * (δ₀ + δ₀ ^ 2) ≤ C * (2 * (1 / (8 * C))) :=
      mul_le_mul_of_nonneg_left (by linarith) hC_nonneg
    have hprod : C * (2 * (1 / (8 * C))) = 1 / 4 := by field_simp; ring
    linarith
  let m₀ : ℕ := max 5 (Nat.ceil (2 * C + 4) + 1)
  refine ⟨δ₀, ⟨hδ₀_pos, hδ₀_le1⟩, m₀, le_max_left _ _, ?_⟩
  intro V _ _ G _ hfree A hA hm₀ hQ1 hQ_le
  obtain ⟨M, hM_eq⟩ : ∃ M, M = tripleCommonNeighbors G A := ⟨_, rfl⟩
  obtain ⟨Q, hQ_eq⟩ : ∃ Q, Q = defectVertices G A := ⟨_, rfl⟩
  rw [← hM_eq] at hm₀ hQ_le; rw [← hQ_eq] at hQ1 hQ_le
  have hm5 : 5 ≤ #M := (le_max_left 5 _).trans hm₀
  have hm_ge_C : 2 * C + 4 ≤ (#M : ℝ) := by
    have hceil : Nat.ceil (2 * C + 4) + 1 ≤ #M := (le_max_right 5 _).trans hm₀
    have h1 : 2 * C + 4 ≤ (Nat.ceil (2 * C + 4) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (2 * C + 4) + 1 : ℕ) : ℝ) ≤ (#M : ℝ) := by exact_mod_cast hceil
    push_cast at h2; linarith
  have hcardV : Fintype.card V = 3 + #M + #Q := by
    rw [card_eq_three_add_card_tripleCommonNeighbors_add_card_defectVertices G hA, hM_eq, hQ_eq]
  let ℱ_all := sixCycleSubgraphs G
  let ℱ_0 := ℱ_all.filter fun H ↦ #(Q.filter (· ∈ H.verts)) = 0
  let ℱ_1 := ℱ_all.filter fun H ↦ #(Q.filter (· ∈ H.verts)) = 1
  let ℱ_2 := ℱ_all.filter fun H ↦ 2 ≤ #(Q.filter (· ∈ H.verts))
  have hpart : #ℱ_all = #ℱ_0 + #ℱ_1 + #ℱ_2 := by
    let ℱ_pos := ℱ_all.filter fun H ↦ ¬ #(Q.filter (· ∈ H.verts)) = 0
    have h1 : #ℱ_all = #ℱ_0 + #ℱ_pos := (Finset.card_filter_add_card_filter_not _).symm
    have h2 : #ℱ_pos = #ℱ_1 + #ℱ_2 := by
      have heq1 : (ℱ_pos.filter fun H ↦ #(Q.filter (· ∈ H.verts)) = 1) = ℱ_1 := by
        ext H; simp only [ℱ_pos, ℱ_1, Finset.mem_filter]
        exact ⟨fun ⟨⟨h, _⟩, h1⟩ ↦ ⟨h, h1⟩, fun ⟨h, h1⟩ ↦ ⟨⟨h, by omega⟩, h1⟩⟩
      have heq2 : (ℱ_pos.filter fun H ↦ ¬ #(Q.filter (· ∈ H.verts)) = 1) = ℱ_2 := by
        ext H; simp only [ℱ_pos, ℱ_2, Finset.mem_filter]
        exact ⟨fun ⟨⟨h, h0⟩, h1⟩ ↦ ⟨h, by omega⟩, fun ⟨h, h2⟩ ↦ ⟨⟨h, by omega⟩, by omega⟩⟩
      rw [← heq1, ← heq2]; exact (Finset.card_filter_add_card_filter_not _).symm
    omega
  have hℱ₀_le : #ℱ_0 ≤ 6 * (#M).choose 3 + 12 * (#M - 2) := by
    have hsub_AM : ∀ H ∈ ℱ_0, Nonempty (cycleGraph 6 ≃g H.coe) ∧
        H.verts ⊆ ((A ∪ M : Finset V) : Set V) := by
      intro H hH₀
      obtain ⟨hH, h0⟩ := Finset.mem_filter.mp hH₀
      refine ⟨mem_sixCycleSubgraphs.mp hH, fun w hw ↦ Finset.mem_coe.mpr ?_⟩
      by_cases hwA : w ∈ A
      · exact Finset.mem_union_left _ hwA
      · by_cases hwM : w ∈ M
        · exact Finset.mem_union_right _ hwM
        · have hwQ : w ∈ Q := by rw [hQ_eq, mem_defectVertices, ← hM_eq]; exact ⟨hwA, hwM⟩
          have hmem : w ∈ Q.filter (· ∈ H.verts) := Finset.mem_filter.mpr ⟨hwQ, hw⟩
          rw [Finset.card_eq_zero.mp h0] at hmem; exact absurd hmem (Finset.notMem_empty w)
    have hM_edge := hM_eq ▸
      card_edgeFinset_induce_tripleCommonNeighbors_le_one hfree hA (hM_eq ▸ hm5)
    have hcardA : Fintype.card (A : Set V) = #A := Fintype.card_coe A
    have hA_edge : #(G.induce (A : Set V)).edgeFinset ≤ 3 :=
      SimpleGraph.card_edgeFinset_le_card_choose_two.trans (by rw [hcardA, hA, choose_three_two])
    calc #ℱ_0 ≤ (G.induce ((A ∪ M : Finset V) : Set V)).copyCount (cycleGraph 6) :=
          card_subgraph_cycleGraph_six_subset_le G (A ∪ M) ℱ_0 hsub_AM
      _ = 6 * (#M).choose 3 + 4 * #(G.induce (A : Set V)).edgeFinset *
            #(G.induce (M : Set V)).edgeFinset * (#M - 2) := by
          rw [hM_eq]
          exact copyCount_cycleGraph_six_induce_union_tripleCommonNeighbors G hA (hM_eq ▸ hM_edge)
      _ ≤ 6 * (#M).choose 3 + 4 * 3 * 1 * (#M - 2) := by gcongr
      _ = 6 * (#M).choose 3 + 12 * (#M - 2) := by ring
  have hℱ₁_le : #ℱ_1 ≤ #Q * (#M * (#M - 1) + 300 * #M) := by
    let fib : V → Finset G.Subgraph := fun v ↦
      (sixCycleSubgraphs G).filter fun H ↦
        v ∈ H.verts ∧ H.verts ∩ (Q : Set V) = {v}
    have hsub_fib : ℱ_1 ⊆ Q.biUnion fib := by
      intro H hH₁
      obtain ⟨hH, h1⟩ := Finset.mem_filter.mp hH₁
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp h1
      have hv_mem_f : v ∈ Q.filter (· ∈ H.verts) := hv_eq ▸ Finset.mem_singleton_self v
      obtain ⟨hvQ, hvH⟩ := Finset.mem_filter.mp hv_mem_f
      refine Finset.mem_biUnion.mpr ⟨v, hvQ, Finset.mem_filter.mpr ⟨hH, hvH, ?_⟩⟩
      ext w; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_singleton_iff]
      refine ⟨fun ⟨hwH, hwQ⟩ ↦ ?_, fun h ↦ h ▸ ⟨hvH, hvQ⟩⟩
      have hmem_w : w ∈ Q.filter (· ∈ H.verts) := Finset.mem_filter.mpr ⟨hwQ, hwH⟩
      rwa [hv_eq, Finset.mem_singleton] at hmem_w
    calc #ℱ_1 ≤ #(Q.biUnion fib) := Finset.card_le_card hsub_fib
      _ ≤ ∑ v ∈ Q, #(fib v) := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Q, (#M * (#M - 1) + 300 * #M) := Finset.sum_le_sum fun v hv ↦ by
          have hv' : v ∈ defectVertices G A := hQ_eq ▸ hv
          have hle := card_filter_oneDefect_le G hfree hA (hM_eq ▸ hm5) hv'
          rw [← hM_eq, ← hQ_eq] at hle; convert hle
      _ = #Q * (#M * (#M - 1) + 300 * #M) := by rw [Finset.sum_const, smul_eq_mul]
  have hℱ₂_le : (#ℱ_2 : ℝ) ≤ C_sev * ((#Q : ℝ) ^ 2 * (#M : ℝ) + (#Q : ℝ) ^ 3) := by
    have heq2 : ℱ_2 = Finset.univ.filter fun H : G.Subgraph ↦
        Nonempty (cycleGraph 6 ≃g H.coe) ∧ 2 ≤ (H.verts ∩ (Q : Set V)).ncard := by
      ext H
      simp only [ℱ_2, ℱ_all, sixCycleSubgraphs, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ncard_inter_finset_eq_card_filter]
    rw [heq2, hM_eq, hQ_eq]; convert hsev G hfree hA (hM_eq ▸ hm5)
  suffices hlt_real : (G.copyCount (cycleGraph 6) : ℝ) < (benchmarkC6Count (Fintype.card V) : ℝ) by
    exact_mod_cast hlt_real
  have hbench : benchmarkC6Count (Fintype.card V) =
      6 * (#M + #Q).choose 3 + 12 * (#M + #Q - 2) := by
    rw [benchmarkC6Count_def, hcardV]
    have hsub1 : 3 + #M + #Q - 3 = #M + #Q := by omega
    have hsub2 : 3 + #M + #Q - 5 = #M + #Q - 2 := by omega
    rw [hsub1, hsub2]
  let B₀ : ℝ := ((6 * (#M).choose 3 + 12 * (#M - 2) + #Q * (#M * (#M - 1)) : ℕ) : ℝ)
  have hnat_bound : #ℱ_0 + #ℱ_1 ≤
      6 * (#M).choose 3 + 12 * (#M - 2) + #Q * (#M * (#M - 1)) + 300 * #Q * #M := by
    have : #Q * (#M * (#M - 1) + 300 * #M) = #Q * (#M * (#M - 1)) + 300 * #Q * #M := by ring
    omega
  have hreal_copy : (G.copyCount (cycleGraph 6) : ℝ) ≤
      B₀ + 300 * (#Q : ℝ) * (#M : ℝ) +
        C_sev * ((#Q : ℝ) ^ 2 * (#M : ℝ) + (#Q : ℝ) ^ 3) := by
    rw [copyCount_cycleGraph_six_eq_card]
    change (#ℱ_all : ℝ) ≤ _
    rw [hpart, Nat.cast_add]
    have h01 : ((#ℱ_0 + #ℱ_1 : ℕ) : ℝ) ≤ B₀ + 300 * (#Q : ℝ) * (#M : ℝ) := by
      have hcast := (Nat.cast_le (α := ℝ)).mpr hnat_bound
      simp only [B₀, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast ⊢
      linarith
    linarith
  have hbench_exp : (benchmarkC6Count (Fintype.card V) : ℝ) =
      B₀ + 2 * (#Q : ℝ) * (#M : ℝ) * ((#M : ℝ) - 1) +
        3 * (#M : ℝ) * (#Q : ℝ) * ((#Q : ℝ) - 1) +
        (#Q : ℝ) * ((#Q : ℝ) - 1) * ((#Q : ℝ) - 2) + 12 * (#Q : ℝ) := by
    have hm2 : ((#M + #Q - 2 : ℕ) : ℝ) = ((#M - 2 : ℕ) : ℝ) + (#Q : ℝ) := by
      have : #M + #Q - 2 = (#M - 2) + #Q := by omega
      rw [this, Nat.cast_add]
    rw [hbench, Nat.cast_add, cast_six_mul_choose_three_real, Nat.cast_mul, hm2]
    simp only [B₀, Nat.cast_add]
    rw [cast_six_mul_choose_three_real, Nat.cast_mul, Nat.cast_mul, cast_mul_pred_real]
    push_cast; ring
  have hm_real : (5 : ℝ) ≤ (#M : ℝ) := by exact_mod_cast hm5
  have hq_real : (1 : ℝ) ≤ (#Q : ℝ) := by exact_mod_cast hQ1
  have hq_cases : (#Q : ℝ) = 1 ∨ (2 : ℝ) ≤ (#Q : ℝ) := by
    rcases (by omega : #Q = 1 ∨ 2 ≤ #Q) with h1 | h2
    · exact Or.inl (by exact_mod_cast h1)
    · exact Or.inr (by exact_mod_cast h2)
  exact absorption_real_bound hC_ge_sev hC_ge_312 hδ₀_nonneg hδ₀_bound
    hm_real hq_real hq_cases hm_ge_C hQ_le hreal_copy hbench_exp

end LemmaAbsorption

end Papers.arxiv_2607_03856

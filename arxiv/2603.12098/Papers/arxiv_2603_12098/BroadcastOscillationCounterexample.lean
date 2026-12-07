module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Anzhi Sheng, Xin Mao, Can Chen,
   "Maximum-Entropy Random Walks on Hypergraphs", arXiv:2603.12098 (v2),
   https://arxiv.org/abs/2603.12098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12098.UniformBroadcastCounterexamples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Broadcast Sinkhorn Oscillation Counterexample at Order `k = 4` (Item 3b)

Constructs a concrete counterexample on the genuine simple `4`-uniform one-tail hypergraph
`oscillatingHypergraph4x8` showing that Algorithm 1's literal un-damped Sinkhorn update
`sinkhornBroadcastStep` (`main.tex:423-473`) diverges asymptotically in both `(u_t, v_t)` and the
induced transition tensors `B_t` from Algorithm 1's `(1, 1)` initialization under Slater
feasibility, and increases the marginal residual at step `2`. Uses standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2603_12098

open Finset BigOperators Matrix Convexity

private def oscillatingHeadFinsets (i : Fin 8) : Finset (Finset (Fin 8)) :=
  (((Finset.univ : Finset (Fin 8)).erase i).powersetCard 3).filter
    (fun S ↦ (∀ x ∈ S, x.val < 4 ↔ i.val < 4) ∨ (∀ x ∈ S, x.val < 4 ↔ ¬ i.val < 4))

private lemma mem_oscillatingHeadFinsets {i : Fin 8} {S : Finset (Fin 8)} :
    S ∈ oscillatingHeadFinsets i ↔
      #S = 3 ∧ i ∉ S ∧
        ((∀ x ∈ S, x.val < 4 ↔ i.val < 4) ∨ (∀ x ∈ S, x.val < 4 ↔ ¬ i.val < 4)) := by
  simp only [oscillatingHeadFinsets, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_iff, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun ⟨⟨hsub, hc3⟩, hblk⟩ ↦ ⟨hc3, fun hi ↦ hsub hi rfl, hblk⟩,
    fun ⟨hc3, hiS, hblk⟩ ↦ ⟨⟨fun x hx hxi ↦ hiS (hxi ▸ hx), hc3⟩, hblk⟩⟩

private def oscillatingEdgesFinset : Finset (DirectedHyperedge (Fin 8)) :=
  ((Finset.univ : Finset (Fin 8)).sigma oscillatingHeadFinsets).attach.map
    ⟨fun x ↦
      have hx := mem_oscillatingHeadFinsets.mp (Finset.mem_sigma.mp x.2).2
      ⟨{x.1.1}, x.1.2, Finset.singleton_nonempty x.1.1,
        Finset.card_pos.mp (by omega), Finset.disjoint_singleton_left.mpr hx.2.1⟩,
      by
        rintro ⟨⟨i₁, S₁⟩, _⟩ ⟨⟨i₂, S₂⟩, _⟩ heq
        have hi : i₁ = i₂ := Finset.singleton_injective (congrArg DirectedHyperedge.tail heq)
        have hS : S₁ = S₂ := congrArg DirectedHyperedge.head heq
        subst hi; subst hS; rfl⟩

/-- Genuine simple `4`-uniform one-tail directed hypergraph on `8` vertices (`G₀ = {0,1,2,3}`,
`G₁ = {4,5,6,7}`): each vertex `i` has `1` intra-block hyperedge and `4` inter-block hyperedges. -/
def oscillatingHypergraph4x8 : DirectedHypergraph (Fin 8) where
  edges := (oscillatingEdgesFinset : Set (DirectedHyperedge (Fin 8)))

/-- Stationary distribution `(1/10, 1/10, 1/10, 1/10, 3/20, 3/20, 3/20, 3/20)` on `Fin 8` for
`oscillatingHypergraph4x8`. -/
noncomputable def oscillatingProb8 : Fin 8 → ℝ := fun i ↦ if i.val < 4 then 1 / 10 else 3 / 20

private lemma oscillating8_edge_iff (i : Fin 8) (S : Finset (Fin 8)) :
    (∃ e ∈ oscillatingHypergraph4x8.edges, e.tail = {i} ∧ e.head = S) ↔
      #S = 3 ∧ i ∉ S ∧
        ((∀ x ∈ S, x.val < 4 ↔ i.val < 4) ∨ (∀ x ∈ S, x.val < 4 ↔ ¬ i.val < 4)) := by
  constructor
  · rintro ⟨e, he, htail, rfl⟩
    rw [oscillatingHypergraph4x8, Finset.mem_coe, oscillatingEdgesFinset, Finset.mem_map] at he
    rcases he with ⟨⟨⟨v, T⟩, hvT⟩, _, rfl⟩
    have hv : i = v := Finset.singleton_injective htail.symm
    subst hv
    exact mem_oscillatingHeadFinsets.mp (Finset.mem_sigma.mp hvT).2
  · rintro ⟨hc3, hiS, hblk⟩
    refine ⟨⟨{i}, S, Finset.singleton_nonempty i, Finset.card_pos.mp (by omega),
        Finset.disjoint_singleton_left.mpr hiS⟩, ?_, rfl, rfl⟩
    rw [oscillatingHypergraph4x8, Finset.mem_coe, oscillatingEdgesFinset, Finset.mem_map]
    exact ⟨⟨⟨i, S⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i,
      mem_oscillatingHeadFinsets.mpr ⟨hc3, hiS, hblk⟩⟩⟩, Finset.mem_attach _ _, rfl⟩

private lemma oscillating8_adj_props :
    IsOneTailUniform 4 oscillatingHypergraph4x8 ∧
      (∀ v : Fin 8, directedOutDegree oscillatingHypergraph4x8 v = 5) ∧
      (∀ a b c d : Fin 8, broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![a, b, c, d] =
        if b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧
          (((b.val < 4 ↔ a.val < 4) ∧ (c.val < 4 ↔ a.val < 4) ∧ (d.val < 4 ↔ a.val < 4)) ∨
           ((b.val < 4 ↔ ¬ a.val < 4) ∧ (c.val < 4 ↔ ¬ a.val < 4) ∧ (d.val < 4 ↔ ¬ a.val < 4)))
        then 1 / 30 else 0) := by
  have hUnif : IsOneTailUniform 4 oscillatingHypergraph4x8 := by
    refine isOneTailUniform_iff.mpr ⟨by omega, fun e he ↦ ?_⟩
    rw [oscillatingHypergraph4x8, Finset.mem_coe, oscillatingEdgesFinset, Finset.mem_map] at he
    rcases he with ⟨⟨⟨v, T⟩, hvT⟩, _, rfl⟩
    exact ⟨Finset.card_singleton v,
      (mem_oscillatingHeadFinsets.mp (Finset.mem_sigma.mp hvT).2).1⟩
  have hdeg (v : Fin 8) : directedOutDegree oscillatingHypergraph4x8 v = 5 := by
    classical
    rw [directedOutDegree_apply, oscillatingHypergraph4x8, ncard_filter_coe_finset]
    have hbij : #(oscillatingEdgesFinset.filter fun e ↦ e.tail = {v}) =
        #(oscillatingHeadFinsets v) :=
      Finset.card_bij (fun e _ ↦ e.head)
        (fun e he ↦ mem_oscillatingHeadFinsets.mpr <| (oscillating8_edge_iff v e.head).mp
          ⟨e, Finset.mem_coe.mpr (Finset.mem_filter.mp he).1,
            (Finset.mem_filter.mp he).2, rfl⟩)
        (fun e₁ he₁ e₂ he₂ hh ↦ DirectedHyperedge.ext
          ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) hh)
        (fun S hS ↦ by
          rcases (oscillating8_edge_iff v S).mpr (mem_oscillatingHeadFinsets.mp hS) with
            ⟨e, he, het, heh⟩
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp he, het⟩, heh⟩)
    rw [hbij]; dsimp only [oscillatingHeadFinsets]; fin_cases v <;> decide
  refine ⟨hUnif, hdeg, fun a b c d ↦ ?_⟩
  rw [congr_fun (broadcastAdjTensor_def 4 8 oscillatingHypergraph4x8) ![a, b, c, d]]
  have hrec : receiverFinset ![a, b, c, d] = {b, c, d} := by
    have hf : (Finset.univ.filter fun i : Fin 4 ↦ 0 < i.val) = {1, 2, 3} := by decide
    rw [receiverFinset_apply, hf]; ext x; simp
  have hcard : (#({b, c, d} : Finset (Fin 8)) = 3) ↔ (b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
    by_cases hbc : b = c <;> by_cases hbd : b = d <;> by_cases hcd : c = d <;> simp_all
  simp only [Nat.zero_lt_succ, ↓reduceDIte, hdeg, Nat.reduceSub, hrec, oscillating8_edge_iff]
  refine if_congr ?_ (by norm_num) rfl
  have ha0 : ![a, b, c, d] ⟨0, Nat.zero_lt_succ 3⟩ = a := rfl
  simp only [ha0, Finset.mem_insert, Finset.mem_singleton, not_or, forall_eq_or_imp, forall_eq,
    hcard, ne_eq]
  tauto

private lemma oscillating8_block_sum (f : Bool → Bool → Bool → Bool → ℝ) (a : Fin 8) :
    (∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
      broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![a, b, c, d] *
        f (decide (a.val < 4)) (decide (b.val < 4)) (decide (c.val < 4)) (decide (d.val < 4))) =
      if a.val < 4 then (1 / 5 : ℝ) * f true true true true + (4 / 5) * f true false false false
      else (1 / 5 : ℝ) * f false false false false + (4 / 5) * f false true true true := by
  classical
  let pack : Bool × Fin 4 ≃ Fin 8 :=
    { toFun := fun bx ↦ ⟨if bx.1 then bx.2.val else bx.2.val + 4,
        by cases bx.1 <;> simp <;> omega⟩
      invFun := fun x ↦ (decide (x.val < 4), ⟨x.val % 4, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨b, x⟩ ↦ by cases b <;> ext <;> simp [Nat.mod_eq_of_lt x.isLt]
      right_inv := fun x ↦ Fin.ext (by
        by_cases h : x.val < 4
        · simp [h]
        · simp [h]; omega) }
  have hpack_lt (b : Bool) (x : Fin 4) : (pack (b, x)).val < 4 ↔ b = true := by
    cases b <;> simp [pack]
  obtain ⟨ba, xa, ha⟩ : ∃ ba : Bool, ∃ xa : Fin 4, a = pack (ba, xa) :=
    ⟨(pack.symm a).1, (pack.symm a).2, (pack.apply_symm_apply a).symm⟩
  subst ha
  have hinner :
      (∑ x : Bool × Bool × Bool, ∑ xyz : Fin 4 × Fin 4 × Fin 4,
        broadcastAdjTensor 4 8 oscillatingHypergraph4x8
          ![pack (ba, xa), pack (x.1, xyz.1), pack (x.2.1, xyz.2.1), pack (x.2.2, xyz.2.2)] *
          f (decide ((pack (ba, xa)).val < 4)) (decide ((pack (x.1, xyz.1)).val < 4))
            (decide ((pack (x.2.1, xyz.2.1)).val < 4))
            (decide ((pack (x.2.2, xyz.2.2)).val < 4))) =
      (if ba then (1 / 5 : ℝ) * f true true true true + (4 / 5) * f true false false false
       else (1 / 5 : ℝ) * f false false false false + (4 / 5) * f false true true true) := by
    have hsplit (b1 b2 b3 : Bool) (v : ℝ)
        (P : Fin 4 × Fin 4 × Fin 4 → Prop) [DecidablePred P]
        (hval : ∀ xyz : Fin 4 × Fin 4 × Fin 4,
          broadcastAdjTensor 4 8 oscillatingHypergraph4x8
            ![pack (ba, xa), pack (b1, xyz.1), pack (b2, xyz.2.1), pack (b3, xyz.2.2)] =
            if P xyz then 1 / 30 else 0) :
        (∑ xyz : Fin 4 × Fin 4 × Fin 4,
          broadcastAdjTensor 4 8 oscillatingHypergraph4x8
            ![pack (ba, xa), pack (b1, xyz.1), pack (b2, xyz.2.1), pack (b3, xyz.2.2)] * v) =
          ((#(Finset.univ.filter P) : ℕ) : ℝ) * ((1 / 30 : ℝ) * v) := by
      simp_rw [hval, ite_mul, zero_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hpack_dec (b : Bool) (x : Fin 4) : decide ((pack (b, x)).val < 4) = b := by
      cases b <;> simp [hpack_lt]
    simp_rw [hpack_dec]
    rw [Fintype.sum_prod_type]
    have hsum_b : ∀ b1 : Bool, (∑ x : Bool × Bool, ∑ xyz : Fin 4 × Fin 4 × Fin 4,
        broadcastAdjTensor 4 8 oscillatingHypergraph4x8
          ![pack (ba, xa), pack (b1, xyz.1), pack (x.1, xyz.2.1), pack (x.2, xyz.2.2)] *
          f ba b1 x.1 x.2) =
        ∑ b2 : Bool, ∑ b3 : Bool, ∑ xyz : Fin 4 × Fin 4 × Fin 4,
          broadcastAdjTensor 4 8 oscillatingHypergraph4x8
            ![pack (ba, xa), pack (b1, xyz.1), pack (b2, xyz.2.1), pack (b3, xyz.2.2)] *
            f ba b1 b2 b3 := fun _ ↦ Fintype.sum_prod_type _
    simp_rw [hsum_b, Fintype.sum_bool]
    have hzero {b1 b2 b3 : Bool}
        (hnot : ¬ ((b1 = ba ∧ b2 = ba ∧ b3 = ba) ∨ (b1 = !ba ∧ b2 = !ba ∧ b3 = !ba))) :
        (∑ xyz : Fin 4 × Fin 4 × Fin 4,
          broadcastAdjTensor 4 8 oscillatingHypergraph4x8
            ![pack (ba, xa), pack (b1, xyz.1), pack (b2, xyz.2.1), pack (b3, xyz.2.2)] *
            f ba b1 b2 b3) = 0 := by
      refine Finset.sum_eq_zero fun xyz _ ↦ ?_
      rw [oscillating8_adj_props.2.2]
      have hf : ¬ (((pack (b1, xyz.1)).val < 4 ↔ (pack (ba, xa)).val < 4) ∧
            ((pack (b2, xyz.2.1)).val < 4 ↔ (pack (ba, xa)).val < 4) ∧
            ((pack (b3, xyz.2.2)).val < 4 ↔ (pack (ba, xa)).val < 4)) ∧
          ¬ (((pack (b1, xyz.1)).val < 4 ↔ ¬ (pack (ba, xa)).val < 4) ∧
            ((pack (b2, xyz.2.1)).val < 4 ↔ ¬ (pack (ba, xa)).val < 4) ∧
            ((pack (b3, xyz.2.2)).val < 4 ↔ ¬ (pack (ba, xa)).val < 4)) := by
        simp only [hpack_lt]
        cases ba <;> cases b1 <;> cases b2 <;> cases b3 <;>
          first | exact absurd (by decide : _) hnot | simp
      split_ifs with hc
      · exfalso; rcases hc.2.2.2.2.2.2 with hs | ho <;> [exact hf.1 hs; exact hf.2 ho]
      · exact zero_mul _
    have hsame : (∑ xyz : Fin 4 × Fin 4 × Fin 4,
        broadcastAdjTensor 4 8 oscillatingHypergraph4x8
          ![pack (ba, xa), pack (ba, xyz.1), pack (ba, xyz.2.1), pack (ba, xyz.2.2)] *
          f ba ba ba ba) = (1 / 5 : ℝ) * f ba ba ba ba := by
      rw [hsplit ba ba ba (f ba ba ba ba) (fun xyz ↦ xyz.1 ≠ xyz.2.1 ∧ xyz.1 ≠ xyz.2.2 ∧
          xyz.2.1 ≠ xyz.2.2 ∧ xa ≠ xyz.1 ∧ xa ≠ xyz.2.1 ∧ xa ≠ xyz.2.2) (fun xyz ↦ by
        rw [oscillating8_adj_props.2.2]
        simp only [ne_eq, hpack_lt, pack.injective.eq_iff, Prod.mk.injEq, true_and, iff_self,
          and_self, true_or, and_true])]
      have hc : #(Finset.univ.filter fun xyz : Fin 4 × Fin 4 × Fin 4 ↦
          xyz.1 ≠ xyz.2.1 ∧ xyz.1 ≠ xyz.2.2 ∧ xyz.2.1 ≠ xyz.2.2 ∧
          xa ≠ xyz.1 ∧ xa ≠ xyz.2.1 ∧ xa ≠ xyz.2.2) = 6 := by fin_cases xa <;> decide
      rw [hc]; norm_num; ring
    have hopp : (∑ xyz : Fin 4 × Fin 4 × Fin 4,
        broadcastAdjTensor 4 8 oscillatingHypergraph4x8
          ![pack (ba, xa), pack (!ba, xyz.1), pack (!ba, xyz.2.1), pack (!ba, xyz.2.2)] *
          f ba (!ba) (!ba) (!ba)) = (4 / 5 : ℝ) * f ba (!ba) (!ba) (!ba) := by
      rw [hsplit (!ba) (!ba) (!ba) (f ba (!ba) (!ba) (!ba)) (fun xyz ↦
          xyz.1 ≠ xyz.2.1 ∧ xyz.1 ≠ xyz.2.2 ∧ xyz.2.1 ≠ xyz.2.2) (fun xyz ↦ by
        rw [oscillating8_adj_props.2.2]
        simp only [ne_eq, hpack_lt, pack.injective.eq_iff, Prod.mk.injEq]
        cases ba <;> simp)]
      have hc : #(Finset.univ.filter fun xyz : Fin 4 × Fin 4 × Fin 4 ↦
          xyz.1 ≠ xyz.2.1 ∧ xyz.1 ≠ xyz.2.2 ∧ xyz.2.1 ≠ xyz.2.2) = 24 := by decide
      rw [hc]; norm_num; ring
    cases ba
    · simp only [Bool.not_false] at hopp
      rw [hsame, hopp, hzero (by decide), hzero (by decide), hzero (by decide),
        hzero (by decide), hzero (by decide), hzero (by decide)]
      simp; ring
    · simp only [Bool.not_true] at hopp
      rw [hsame, hopp, hzero (by decide), hzero (by decide), hzero (by decide),
        hzero (by decide), hzero (by decide), hzero (by decide)]
      simp
  let e3 : (Bool × Bool × Bool) × (Fin 4 × Fin 4 × Fin 4) ≃ Fin 8 × Fin 8 × Fin 8 :=
    { toFun := fun ⟨b3, x3⟩ ↦ (pack (b3.1, x3.1), pack (b3.2.1, x3.2.1), pack (b3.2.2, x3.2.2))
      invFun := fun ⟨x, y, z⟩ ↦ (((pack.symm x).1, (pack.symm y).1, (pack.symm z).1),
        ((pack.symm x).2, (pack.symm y).2, (pack.symm z).2))
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ ↦ by simp
      right_inv := fun ⟨_, _, _⟩ ↦ by simp }
  have hsum_eq : (∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
      broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![pack (ba, xa), b, c, d] *
        f (decide ((pack (ba, xa)).val < 4)) (decide (b.val < 4)) (decide (c.val < 4))
          (decide (d.val < 4))) =
      ∑ x : Bool × Bool × Bool, ∑ xyz : Fin 4 × Fin 4 × Fin 4,
        broadcastAdjTensor 4 8 oscillatingHypergraph4x8
          ![pack (ba, xa), pack (x.1, xyz.1), pack (x.2.1, xyz.2.1), pack (x.2.2, xyz.2.2)] *
          f (decide ((pack (ba, xa)).val < 4)) (decide ((pack (x.1, xyz.1)).val < 4))
            (decide ((pack (x.2.1, xyz.2.1)).val < 4))
            (decide ((pack (x.2.2, xyz.2.2)).val < 4)) := by
    have hl : (∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
        broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![pack (ba, xa), b, c, d] *
          f (decide ((pack (ba, xa)).val < 4)) (decide (b.val < 4)) (decide (c.val < 4))
            (decide (d.val < 4))) =
        ∑ y : Fin 8 × Fin 8 × Fin 8,
          broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![pack (ba, xa), y.1, y.2.1, y.2.2] *
            f (decide ((pack (ba, xa)).val < 4)) (decide (y.1.val < 4)) (decide (y.2.1.val < 4))
              (decide (y.2.2.val < 4)) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Fintype.sum_prod_type]
    rw [hl, ← Equiv.sum_comp e3, Fintype.sum_prod_type]; rfl
  rw [hsum_eq, hinner]; simp only [hpack_lt]

private lemma oscillating8_col_sum (g : Bool → Bool → Bool → Bool → ℝ) (r : Fin 8) :
    (∑ a : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8,
      broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![a, r, c, d] *
        g (decide (a.val < 4)) (decide (r.val < 4)) (decide (c.val < 4)) (decide (d.val < 4))) =
      if r.val < 4 then (1 / 5 : ℝ) * g true true true true + (4 / 5) * g false true true true
      else (1 / 5 : ℝ) * g false false false false + (4 / 5) * g true false false false := by
  classical
  let pack : Bool × Fin 4 ≃ Fin 8 :=
    { toFun := fun bx ↦ ⟨if bx.1 then bx.2.val else bx.2.val + 4,
        by cases bx.1 <;> dsimp <;> omega⟩
      invFun := fun x ↦ (decide (x.val < 4), ⟨x.val % 4, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨b, x⟩ ↦ by cases b <;> ext <;> simp [Nat.mod_eq_of_lt x.isLt]
      right_inv := fun x ↦ Fin.ext (by
        by_cases h : x.val < 4
        · simp [h, Nat.mod_eq_of_lt h]
        · simp [h]; omega) }
  have hpack_lt (b : Bool) (x : Fin 4) : (pack (b, x)).val < 4 ↔ b = true := by
    cases b
    · simp [pack]
    · simp [pack]
  have hpack_dec (b : Bool) (x : Fin 4) : decide ((pack (b, x)).val < 4) = b := by
    cases b <;> simp [hpack_lt]
  have hpack_same (b : Bool) (x₁ x₂ : Fin 4) : pack (b, x₁) = pack (b, x₂) ↔ x₁ = x₂ := by
    cases b <;> simp [pack, Fin.ext_iff]
  have hpack_opp (b : Bool) (x₁ x₂ : Fin 4) : pack (b, x₁) ≠ pack (!b, x₂) := by
    cases b <;> simp [pack, Fin.ext_iff] <;> omega
  obtain ⟨br, xr, hr⟩ : ∃ br : Bool, ∃ xr : Fin 4, r = pack (br, xr) :=
    ⟨(pack.symm r).1, (pack.symm r).2, (pack.apply_symm_apply r).symm⟩
  subst hr
  have hinner (ba : Bool) (xa : Fin 4) :
      (∑ c : Fin 8, ∑ d : Fin 8,
        broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![pack (ba, xa), pack (br, xr), c, d] *
          g (decide ((pack (ba, xa)).val < 4)) (decide ((pack (br, xr)).val < 4))
            (decide (c.val < 4)) (decide (d.val < 4))) =
      (if ba = br then if xa = xr then 0 else (1 / 15 : ℝ) * g br br br br
       else (1 / 5 : ℝ) * g (!br) br br br) := by
    let e2 : (Bool × Bool) × (Fin 4 × Fin 4) ≃ Fin 8 × Fin 8 :=
      { toFun := fun ⟨bc, xy⟩ ↦ (pack (bc.1, xy.1), pack (bc.2, xy.2))
        invFun := fun ⟨x, y⟩ ↦ (((pack.symm x).1, (pack.symm y).1),
          ((pack.symm x).2, (pack.symm y).2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by simp
        right_inv := fun ⟨_, _⟩ ↦ by simp }
    have hsum_eq : (∑ c : Fin 8, ∑ d : Fin 8,
        broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![pack (ba, xa), pack (br, xr), c, d] *
          g (decide ((pack (ba, xa)).val < 4)) (decide ((pack (br, xr)).val < 4))
            (decide (c.val < 4)) (decide (d.val < 4))) =
        ∑ bc : Bool × Bool, ∑ xy : Fin 4 × Fin 4,
          broadcastAdjTensor 4 8 oscillatingHypergraph4x8
            ![pack (ba, xa), pack (br, xr), pack (bc.1, xy.1), pack (bc.2, xy.2)] *
            g ba br bc.1 bc.2 := by
      have hl : (∑ c : Fin 8, ∑ d : Fin 8,
          broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![pack (ba, xa), pack (br, xr), c, d] *
            g (decide ((pack (ba, xa)).val < 4)) (decide ((pack (br, xr)).val < 4))
              (decide (c.val < 4)) (decide (d.val < 4))) =
          ∑ y : Fin 8 × Fin 8,
            broadcastAdjTensor 4 8 oscillatingHypergraph4x8
              ![pack (ba, xa), pack (br, xr), y.1, y.2] *
              g (decide ((pack (ba, xa)).val < 4)) (decide ((pack (br, xr)).val < 4))
                (decide (y.1.val < 4)) (decide (y.2.val < 4)) := by
        rw [Fintype.sum_prod_type]
      rw [hl, ← Equiv.sum_comp e2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun bc _ ↦ Finset.sum_congr rfl fun xy _ ↦ ?_
      simp [e2, hpack_dec]
    have hzero (b2 b3 : Bool) (hnot : ¬ (b2 = br ∧ b3 = br)) :
        (∑ xy : Fin 4 × Fin 4,
          broadcastAdjTensor 4 8 oscillatingHypergraph4x8
            ![pack (ba, xa), pack (br, xr), pack (b2, xy.1), pack (b3, xy.2)] *
            g ba br b2 b3) = 0 := by
      refine Finset.sum_eq_zero fun xy _ ↦ ?_
      rw [oscillating8_adj_props.2.2]
      have hf : ¬ (((pack (br, xr)).val < 4 ↔ (pack (ba, xa)).val < 4) ∧
            ((pack (b2, xy.1)).val < 4 ↔ (pack (ba, xa)).val < 4) ∧
            ((pack (b3, xy.2)).val < 4 ↔ (pack (ba, xa)).val < 4)) ∧
          ¬ (((pack (br, xr)).val < 4 ↔ ¬ (pack (ba, xa)).val < 4) ∧
            ((pack (b2, xy.1)).val < 4 ↔ ¬ (pack (ba, xa)).val < 4) ∧
            ((pack (b3, xy.2)).val < 4 ↔ ¬ (pack (ba, xa)).val < 4)) := by
        simp only [hpack_lt]
        cases ba <;> cases br <;> cases b2 <;> cases b3 <;>
          first | exact absurd (by decide : _) hnot | simp
      split_ifs with hc
      · exfalso; rcases hc.2.2.2.2.2.2 with hs | ho <;> [exact hf.1 hs; exact hf.2 ho]
      · exact zero_mul _
    have hsplit (v : ℝ) (P : Fin 4 × Fin 4 → Prop) [DecidablePred P]
        (hval : ∀ xy : Fin 4 × Fin 4,
          broadcastAdjTensor 4 8 oscillatingHypergraph4x8
            ![pack (ba, xa), pack (br, xr), pack (br, xy.1), pack (br, xy.2)] =
            if P xy then 1 / 30 else 0) :
        (∑ xy : Fin 4 × Fin 4,
          broadcastAdjTensor 4 8 oscillatingHypergraph4x8
            ![pack (ba, xa), pack (br, xr), pack (br, xy.1), pack (br, xy.2)] * v) =
          ((#(Finset.univ.filter P) : ℕ) : ℝ) * ((1 / 30 : ℝ) * v) := by
      simp_rw [hval, ite_mul, zero_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have hbr_sum : (∑ xy : Fin 4 × Fin 4,
        broadcastAdjTensor 4 8 oscillatingHypergraph4x8
          ![pack (ba, xa), pack (br, xr), pack (br, xy.1), pack (br, xy.2)] *
          g ba br br br) =
        if ba = br then if xa = xr then 0 else (1 / 15 : ℝ) * g br br br br
        else (1 / 5 : ℝ) * g (!br) br br br := by
      by_cases hab : ba = br
      · subst hab; by_cases hxr : xa = xr
        · subst hxr; simp only [↓reduceIte]
          refine Finset.sum_eq_zero fun xy _ ↦ ?_
          rw [oscillating8_adj_props.2.2]; simp [ne_eq]
        · rw [hsplit (g ba ba ba ba) (fun xy ↦
              xy.1 ≠ xy.2 ∧ xa ≠ xy.1 ∧ xa ≠ xy.2 ∧ xr ≠ xy.1 ∧ xr ≠ xy.2) (fun xy ↦ by
            rw [oscillating8_adj_props.2.2]
            simp only [ne_eq, hpack_lt, iff_self, and_self, true_or, and_true, hpack_same]
            refine if_congr ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h3, h5, h6, h1, h2⟩,
              fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h4, h5, h1, hxr, h2, h3⟩⟩ rfl rfl)]
          have hc : #(Finset.univ.filter fun xy : Fin 4 × Fin 4 ↦
              xy.1 ≠ xy.2 ∧ xa ≠ xy.1 ∧ xa ≠ xy.2 ∧ xr ≠ xy.1 ∧ xr ≠ xy.2) = 2 := by
            fin_cases xa <;> fin_cases xr <;> first | exact absurd rfl hxr | decide
          rw [hc]; simp only [hxr, ↓reduceIte]; norm_num; ring
      · have hba_eq : ba = !br := by cases ba <;> cases br <;> simp_all
        subst hba_eq
        rw [hsplit (g (!br) br br br) (fun xy ↦ xy.1 ≠ xy.2 ∧ xr ≠ xy.1 ∧ xr ≠ xy.2)
          (fun xy ↦ by
            rw [oscillating8_adj_props.2.2]
            have hcond :
                ((pack (br, xr)).val < 4 ↔ (pack (!br, xa)).val < 4) ∧
                  ((pack (br, xy.1)).val < 4 ↔ (pack (!br, xa)).val < 4) ∧
                  ((pack (br, xy.2)).val < 4 ↔ (pack (!br, xa)).val < 4) ∨
                ((pack (br, xr)).val < 4 ↔ ¬ (pack (!br, xa)).val < 4) ∧
                  ((pack (br, xy.1)).val < 4 ↔ ¬ (pack (!br, xa)).val < 4) ∧
                  ((pack (br, xy.2)).val < 4 ↔ ¬ (pack (!br, xa)).val < 4) := by
              simp only [hpack_lt]; cases br <;> simp
            have hn1 : pack (!br, xa) ≠ pack (br, xr) := (hpack_opp br xr xa).symm
            have hn2 : pack (!br, xa) ≠ pack (br, xy.1) := (hpack_opp br xy.1 xa).symm
            have hn3 : pack (!br, xa) ≠ pack (br, xy.2) := (hpack_opp br xy.2 xa).symm
            simp only [ne_eq, hcond, and_true, hn1, hn2, hn3, not_false_eq_true, hpack_same]
            refine if_congr ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h1, h2⟩,
              fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩⟩ rfl rfl)]
        have hc : #(Finset.univ.filter fun xy : Fin 4 × Fin 4 ↦
            xy.1 ≠ xy.2 ∧ xr ≠ xy.1 ∧ xr ≠ xy.2) = 6 := by fin_cases xr <;> decide
        rw [hc]; simp only [hab, ↓reduceIte]; norm_num; ring
    cases br
    · rw [hzero true true (by decide), hzero true false (by decide), hzero false true (by decide)]
      simpa [Bool.not_false] using hbr_sum
    · rw [hzero true false (by decide), hzero false true (by decide), hzero false false (by decide)]
      simpa [Bool.not_true] using hbr_sum
  rw [← Equiv.sum_comp pack, Fintype.sum_prod_type]
  have hsum_ba (ba : Bool) : (∑ xa : Fin 4, ∑ c : Fin 8, ∑ d : Fin 8,
      broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![pack (ba, xa), pack (br, xr), c, d] *
        g (decide ((pack (ba, xa)).val < 4)) (decide ((pack (br, xr)).val < 4))
          (decide (c.val < 4)) (decide (d.val < 4))) =
      if ba = br then (1 / 5 : ℝ) * g br br br br else (4 / 5 : ℝ) * g (!br) br br br := by
    simp_rw [hinner ba]
    by_cases hab : ba = br
    · subst hab; simp only [↓reduceIte]
      rw [Fin.sum_univ_four]
      fin_cases xr <;> simp <;> ring
    · simp only [hab, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num; ring
  rw [Fintype.sum_bool, hsum_ba true, hsum_ba false]
  simp only [hpack_lt]
  cases br
  · simp; ring
  · simp

private def oscillatingLam : ℕ → ℝ := fun k ↦ if k = 4 then 1 else 0

private noncomputable def oscillatingA8 : LayeredTensor 8 := fun k ↦
  if hk : k = 4 then hk ▸ broadcastAdjTensor 4 8 oscillatingHypergraph4x8 else 0

private def oscillatingUv0 : (Fin 8 → ℝ) × (Fin 8 → ℝ) := (fun _ ↦ 1, fun _ ↦ 1)

private noncomputable def oscNextX0 (y0 y1 : ℝ) : ℝ :=
  50 / (y0 ^ 3 + 4 * y1 ^ 3)

private noncomputable def oscNextX1 (y0 y1 : ℝ) : ℝ :=
  100 / (3 * (4 * y0 ^ 3 + y1 ^ 3))

private noncomputable def oscNextY0 (y0 y1 : ℝ) : ℝ :=
  (1 / 10) / (((1 / 500 : ℝ) * oscNextX0 y0 y1 + (9 / 500) * oscNextX1 y0 y1) * y0 ^ 2)

private noncomputable def oscNextY1 (y0 y1 : ℝ) : ℝ :=
  (3 / 20) / (((1 / 125 : ℝ) * oscNextX0 y0 y1 + (9 / 2000) * oscNextX1 y0 y1) * y1 ^ 2)

private noncomputable def oscY0Y1 : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | t + 1 =>
    (oscNextY0 (oscY0Y1 t).1 (oscY0Y1 t).2, oscNextY1 (oscY0Y1 t).1 (oscY0Y1 t).2)

private noncomputable def oscY0 (t : ℕ) : ℝ := (oscY0Y1 t).1

private noncomputable def oscY1 (t : ℕ) : ℝ := (oscY0Y1 t).2

private noncomputable def oscX0 : ℕ → ℝ
  | 0 => 1
  | t + 1 => oscNextX0 (oscY0 t) (oscY1 t)

private noncomputable def oscX1 : ℕ → ℝ
  | 0 => 1
  | t + 1 => oscNextX1 (oscY0 t) (oscY1 t)

private noncomputable def oscY (t : ℕ) : ℝ := oscY0 t / oscY1 t

private noncomputable def oscillatingBt (t : ℕ) : LayeredTensor 8 := fun k ↦
  if k = 4 then
    broadcastScale (broadcastPrior oscillatingProb8 (oscillatingA8 k))
      ((sinkhornBroadcastStep 4 8 oscillatingLam oscillatingProb8 oscillatingA8)^[t]
        oscillatingUv0).1
      ((sinkhornBroadcastStep 4 8 oscillatingLam oscillatingProb8 oscillatingA8)^[t]
        oscillatingUv0).2
  else 0

private lemma oscPhi_blk (x0 x1 y0 y1 : ℝ) :
    let u : Fin 8 → ℝ := fun i ↦ if i.val < 4 then x0 else x1
    let v : Fin 8 → ℝ := fun i ↦ if i.val < 4 then y0 else y1
    ∀ a : Fin 8, broadcastPhi 4 8 oscillatingLam oscillatingProb8 oscillatingA8 u v a =
      if a.val < 4 then (1 / 10) * x0 * ((y0 ^ 3 + 4 * y1 ^ 3) / 5)
      else (3 / 20) * x1 * ((4 * y0 ^ 3 + y1 ^ 3) / 5) := by
  intro u v a
  have hIcc : (Finset.Icc 2 4 : Finset ℕ) = {2, 3, 4} := by decide
  have hA8_val (j : Fin 4 → Fin 8) :
      oscillatingA8 4 j = broadcastAdjTensor 4 8 oscillatingHypergraph4x8 j := by
    simp [oscillatingA8]
  rw [broadcastPhi_apply, hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [oscillatingLam, ↓reduceIte, zero_mul, zero_add, one_mul, Nat.reduceEqDiff,
    broadcastRowSum_four]
  have hterm (b c d : Fin 8) :
      broadcastScale (broadcastPrior oscillatingProb8 (oscillatingA8 4)) u v ![a, b, c, d] =
      broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![a, b, c, d] *
        ((if decide (a.val < 4) then (1 / 10 : ℝ) * x0 else (3 / 20) * x1) *
          ((if decide (b.val < 4) then y0 else y1) *
           (if decide (c.val < 4) then y0 else y1) *
           (if decide (d.val < 4) then y0 else y1))) := by
    rw [broadcastScale_four_apply, broadcastPrior_apply_of_pos (Nat.zero_lt_succ 3), hA8_val]
    dsimp only [oscillatingProb8, u, v]
    by_cases ha : a.val < 4 <;> by_cases hb : b.val < 4 <;>
      by_cases hc : c.val < 4 <;> by_cases hd : d.val < 4 <;>
      simp [ha, hb, hc, hd] <;> ring
  simp_rw [hterm]
  rw [oscillating8_block_sum (fun ba bb bc bd ↦
    (if ba then (1 / 10 : ℝ) * x0 else (3 / 20) * x1) *
      ((if bb then y0 else y1) * (if bc then y0 else y1) * (if bd then y0 else y1))) a]
  by_cases ha : a.val < 4 <;> simp [ha] <;> ring

private lemma oscEta_blk (x0 x1 y0 y1 : ℝ) :
    let u : Fin 8 → ℝ := fun i ↦ if i.val < 4 then x0 else x1
    let v : Fin 8 → ℝ := fun i ↦ if i.val < 4 then y0 else y1
    ∀ r : Fin 8, broadcastEta 4 8 oscillatingLam oscillatingProb8 oscillatingA8 u v r =
      if r.val < 4 then ((1 / 500 : ℝ) * x0 + (9 / 500) * x1) * y0 ^ 3
      else ((1 / 125 : ℝ) * x0 + (9 / 2000) * x1) * y1 ^ 3 := by
  intro u v r
  have hIcc : (Finset.Icc 2 4 : Finset ℕ) = {2, 3, 4} := by decide
  have hA8_val (j : Fin 4 → Fin 8) :
      oscillatingA8 4 j = broadcastAdjTensor 4 8 oscillatingHypergraph4x8 j := by
    simp [oscillatingA8]
  rw [broadcastEta_apply, hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [oscillatingLam, ↓reduceIte, zero_mul, zero_add, one_mul, Nat.reduceEqDiff,
    broadcastStep_four]
  have hterm (a c d : Fin 8) :
      oscillatingProb8 a *
        broadcastScale (broadcastPrior oscillatingProb8 (oscillatingA8 4)) u v ![a, r, c, d] =
      broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![a, r, c, d] *
        ((if decide (a.val < 4) then (1 / 100 : ℝ) * x0 else (9 / 400) * x1) *
          ((if decide (r.val < 4) then y0 else y1) *
           (if decide (c.val < 4) then y0 else y1) *
           (if decide (d.val < 4) then y0 else y1))) := by
    rw [broadcastScale_four_apply, broadcastPrior_apply_of_pos (Nat.zero_lt_succ 3), hA8_val]
    dsimp only [oscillatingProb8, u, v]
    by_cases ha : a.val < 4 <;> by_cases hr : r.val < 4 <;>
      by_cases hc : c.val < 4 <;> by_cases hd : d.val < 4 <;>
      simp [ha, hr, hc, hd] <;> ring
  simp_rw [hterm]
  rw [oscillating8_col_sum (fun ba br bc bd ↦
    (if ba then (1 / 100 : ℝ) * x0 else (9 / 400) * x1) *
      ((if br then y0 else y1) * (if bc then y0 else y1) * (if bd then y0 else y1))) r]
  by_cases hr : r.val < 4 <;> simp [hr] <;> ring

private lemma oscStep_blk (x0 x1 y0 y1 : ℝ) (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0)
    (hy1 : y1 ≠ 0) (hphi0 : y0 ^ 3 + 4 * y1 ^ 3 ≠ 0) (hphi1 : 4 * y0 ^ 3 + y1 ^ 3 ≠ 0) :
    let u : Fin 8 → ℝ := fun i ↦ if i.val < 4 then x0 else x1
    let v : Fin 8 → ℝ := fun i ↦ if i.val < 4 then y0 else y1
    sinkhornBroadcastStep 4 8 oscillatingLam oscillatingProb8 oscillatingA8 (u, v) =
      (fun i ↦ if i.val < 4 then oscNextX0 y0 y1 else oscNextX1 y0 y1,
       fun i ↦ if i.val < 4 then oscNextY0 y0 y1 else oscNextY1 y0 y1) := by
  intro u v
  rw [sinkhornBroadcastStep_def]; dsimp only
  have hu' : (fun a : Fin 8 ↦
      u a / broadcastPhi 4 8 oscillatingLam oscillatingProb8 oscillatingA8 u v a) =
      fun i ↦ if i.val < 4 then oscNextX0 y0 y1 else oscNextX1 y0 y1 := by
    funext a; rw [oscPhi_blk x0 x1 y0 y1 a]; dsimp only [u, oscNextX0, oscNextX1]
    by_cases ha : a.val < 4 <;> simp [ha] <;> field_simp <;> norm_num
  rw [hu']; congr 1; funext r
  rw [oscEta_blk (oscNextX0 y0 y1) (oscNextX1 y0 y1) y0 y1 r]
  dsimp only [v, oscillatingProb8, oscNextY0, oscNextY1]
  by_cases hr : r.val < 4 <;> simp [hr] <;> field_simp

private lemma oscNext_pos {y0 y1 : ℝ} (hy0 : 0 < y0) (hy1 : 0 < y1) :
    0 < oscNextX0 y0 y1 ∧ 0 < oscNextX1 y0 y1 ∧
      0 < oscNextY0 y0 y1 ∧ 0 < oscNextY1 y0 y1 := by
  have hx0 : 0 < oscNextX0 y0 y1 := by dsimp only [oscNextX0]; positivity
  have hx1 : 0 < oscNextX1 y0 y1 := by dsimp only [oscNextX1]; positivity
  have hy0' : 0 < oscNextY0 y0 y1 := by dsimp only [oscNextY0]; positivity
  have hy1' : 0 < oscNextY1 y0 y1 := by dsimp only [oscNextY1]; positivity
  exact ⟨hx0, hx1, hy0', hy1'⟩

private lemma oscNextY0_eq {y0 y1 : ℝ} (hy0 : 0 < y0) (hy1 : 0 < y1) :
    oscNextY0 y0 y1 =
      (y0 ^ 3 + 4 * y1 ^ 3) * (4 * y0 ^ 3 + y1 ^ 3) /
        (5 * y0 ^ 2 * (2 * y0 ^ 3 + 5 * y1 ^ 3)) := by
  have h_eta0 : (1 / 500 : ℝ) * oscNextX0 y0 y1 + (9 / 500) * oscNextX1 y0 y1 =
      (2 * y0 ^ 3 + 5 * y1 ^ 3) /
        (2 * (y0 ^ 3 + 4 * y1 ^ 3) * (4 * y0 ^ 3 + y1 ^ 3)) := by
    dsimp only [oscNextX0, oscNextX1]; field_simp; ring
  dsimp only [oscNextY0]; rw [h_eta0]; field_simp; ring

private lemma oscNextY1_eq {y0 y1 : ℝ} (hy0 : 0 < y0) (hy1 : 0 < y1) :
    oscNextY1 y0 y1 =
      3 * (y0 ^ 3 + 4 * y1 ^ 3) * (4 * y0 ^ 3 + y1 ^ 3) /
        (5 * y1 ^ 2 * (7 * y0 ^ 3 + 4 * y1 ^ 3)) := by
  have h_eta1 : (1 / 125 : ℝ) * oscNextX0 y0 y1 + (9 / 2000) * oscNextX1 y0 y1 =
      (7 * y0 ^ 3 + 4 * y1 ^ 3) /
        (4 * (y0 ^ 3 + 4 * y1 ^ 3) * (4 * y0 ^ 3 + y1 ^ 3)) := by
    dsimp only [oscNextX0, oscNextX1]; field_simp; ring
  dsimp only [oscNextY1]; rw [h_eta1]; field_simp; ring

private lemma oscNextY0_div_oscNextY1 {y0 y1 : ℝ} (hy0 : 0 < y0) (hy1 : 0 < y1) :
    oscNextY0 y0 y1 / oscNextY1 y0 y1 =
      (7 * (y0 / y1) ^ 3 + 4) / (3 * (y0 / y1) ^ 2 * (2 * (y0 / y1) ^ 3 + 5)) := by
  rw [oscNextY0_eq hy0 hy1, oscNextY1_eq hy0 hy1]
  field_simp

private lemma oscNext_tensor_entry {y0 y1 : ℝ} (hy0 : 0 < y0) (hy1 : 0 < y1) :
    (1 / 300 : ℝ) * oscNextX0 y0 y1 * (oscNextY1 y0 y1) ^ 3 =
      9 * ((y0 / y1) ^ 3 + 4) ^ 2 * (4 * (y0 / y1) ^ 3 + 1) ^ 3 /
        (250 * (7 * (y0 / y1) ^ 3 + 4) ^ 3) := by
  rw [oscNextY1_eq hy0 hy1]; dsimp only [oscNextX0]
  field_simp; ring

private lemma oscY_pos (t : ℕ) : 0 < oscY0 t ∧ 0 < oscY1 t := by
  induction t with
  | zero =>
    dsimp only [oscY0, oscY1, oscY0Y1]
    exact ⟨by norm_num, by norm_num⟩
  | succ t ih =>
    exact ⟨(oscNext_pos ih.1 ih.2).2.2.1, (oscNext_pos ih.1 ih.2).2.2.2⟩

private lemma oscX_pos (t : ℕ) : 0 < oscX0 t ∧ 0 < oscX1 t := by
  cases t with
  | zero =>
    dsimp only [oscX0, oscX1]
    exact ⟨by norm_num, by norm_num⟩
  | succ s =>
    exact ⟨(oscNext_pos (oscY_pos s).1 (oscY_pos s).2).1,
      (oscNext_pos (oscY_pos s).1 (oscY_pos s).2).2.1⟩

private lemma oscY_zero : oscY 0 = 1 := by
  dsimp only [oscY, oscY0, oscY1, oscY0Y1]; norm_num

private lemma oscY_succ (t : ℕ) :
    oscY (t + 1) =
      (7 * (oscY t) ^ 3 + 4) / (3 * (oscY t) ^ 2 * (2 * (oscY t) ^ 3 + 5)) :=
  oscNextY0_div_oscNextY1 (oscY_pos t).1 (oscY_pos t).2

private lemma oscY_one : oscY 1 = 11 / 21 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, oscY_succ, oscY_zero]; norm_num

private lemma oscY_ratio_pos (t : ℕ) : 0 < oscY t :=
  div_pos (oscY_pos t).1 (oscY_pos t).2

private lemma cube_le_cube {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  have hb : 0 ≤ b := ha.trans hab
  have h : 0 ≤ (b - a) * (a ^ 2 + a * b + b ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hab) (by positivity)
  linarith [show b ^ 3 - a ^ 3 = (b - a) * (a ^ 2 + a * b + b ^ 2) by ring]

private lemma oscRatio_le_11_21 {z : ℝ} (hz : 1 ≤ z) :
    (7 * z ^ 3 + 4) / (3 * z ^ 2 * (2 * z ^ 3 + 5)) ≤ 11 / 21 := by
  have hz0 : 0 < z := by linarith
  have hden : 0 < 3 * z ^ 2 * (2 * z ^ 3 + 5) := by positivity
  rw [div_le_div_iff₀ hden (by norm_num)]
  have hu : 0 ≤ z - 1 := by linarith
  have hid : (11 : ℝ) * (3 * z ^ 2 * (2 * z ^ 3 + 5)) - (7 * z ^ 3 + 4) * 21 =
      66 * (z - 1) ^ 5 + 330 * (z - 1) ^ 4 + 513 * (z - 1) ^ 3 +
        384 * (z - 1) ^ 2 + 219 * (z - 1) := by ring
  have hnn : 0 ≤ 66 * (z - 1) ^ 5 + 330 * (z - 1) ^ 4 + 513 * (z - 1) ^ 3 +
      384 * (z - 1) ^ 2 + 219 * (z - 1) := by positivity
  linarith

private lemma oscRatio_gt_one {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 11 / 21) :
    1 < (7 * z ^ 3 + 4) / (3 * z ^ 2 * (2 * z ^ 3 + 5)) := by
  have hden : 0 < 3 * z ^ 2 * (2 * z ^ 3 + 5) := by positivity
  rw [one_lt_div hden]
  by_cases hhalf : z ≤ 1 / 2
  · have hz2 : z ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have h : 0 ≤ (1 / 2 - z) * (1 / 2 + z) := mul_nonneg (by linarith) (by linarith)
      linarith [show (1 / 2 : ℝ) ^ 2 - z ^ 2 = (1 / 2 - z) * (1 / 2 + z) by ring]
    have hz3 : z ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := cube_le_cube hz0.le hhalf
    have hprod : 3 * z ^ 2 * (2 * z ^ 3 + 5) ≤
        3 * (1 / 2 : ℝ) ^ 2 * (2 * (1 / 2 : ℝ) ^ 3 + 5) := by
      have h1 : 0 ≤ ((1 / 2 : ℝ) ^ 2 - z ^ 2) * (2 * (1 / 2 : ℝ) ^ 3 + 5) :=
        mul_nonneg (by linarith) (by norm_num)
      have h2 : 0 ≤ z ^ 2 * (2 * ((1 / 2 : ℝ) ^ 3 - z ^ 3)) :=
        mul_nonneg (sq_nonneg z) (by linarith)
      linarith [show 3 * (1 / 2 : ℝ) ^ 2 * (2 * (1 / 2 : ℝ) ^ 3 + 5) -
          3 * z ^ 2 * (2 * z ^ 3 + 5) =
        3 * (((1 / 2 : ℝ) ^ 2 - z ^ 2) * (2 * (1 / 2 : ℝ) ^ 3 + 5) +
          z ^ 2 * (2 * ((1 / 2 : ℝ) ^ 3 - z ^ 3))) by ring]
    have hz3_pos : 0 < 7 * z ^ 3 := by positivity
    linarith [show 3 * (1 / 2 : ℝ) ^ 2 * (2 * (1 / 2 : ℝ) ^ 3 + 5) < 4 by norm_num]
  · have hz_ge : 1 / 2 ≤ z := by linarith
    have hz2 : z ^ 2 ≤ (11 / 21 : ℝ) ^ 2 := by
      have h : 0 ≤ (11 / 21 - z) * (11 / 21 + z) := mul_nonneg (by linarith) (by linarith)
      linarith [show (11 / 21 : ℝ) ^ 2 - z ^ 2 = (11 / 21 - z) * (11 / 21 + z) by ring]
    have hz3_ub : z ^ 3 ≤ (11 / 21 : ℝ) ^ 3 := cube_le_cube hz0.le hz1
    have hz3_lb : (1 / 2 : ℝ) ^ 3 ≤ z ^ 3 := cube_le_cube (by norm_num) hz_ge
    have hprod : 3 * z ^ 2 * (2 * z ^ 3 + 5) ≤
        3 * (11 / 21 : ℝ) ^ 2 * (2 * (11 / 21 : ℝ) ^ 3 + 5) := by
      have h1 : 0 ≤ ((11 / 21 : ℝ) ^ 2 - z ^ 2) * (2 * (11 / 21 : ℝ) ^ 3 + 5) :=
        mul_nonneg (by linarith) (by norm_num)
      have h2 : 0 ≤ z ^ 2 * (2 * ((11 / 21 : ℝ) ^ 3 - z ^ 3)) :=
        mul_nonneg (sq_nonneg z) (by linarith)
      linarith [show 3 * (11 / 21 : ℝ) ^ 2 * (2 * (11 / 21 : ℝ) ^ 3 + 5) -
          3 * z ^ 2 * (2 * z ^ 3 + 5) =
        3 * (((11 / 21 : ℝ) ^ 2 - z ^ 2) * (2 * (11 / 21 : ℝ) ^ 3 + 5) +
          z ^ 2 * (2 * ((11 / 21 : ℝ) ^ 3 - z ^ 3))) by ring]
    linarith [show 3 * (11 / 21 : ℝ) ^ 2 * (2 * (11 / 21 : ℝ) ^ 3 + 5) <
      7 * (1 / 2 : ℝ) ^ 3 + 4 by norm_num]

private lemma oscY_even_ge_one_and_odd_le (m : ℕ) :
    1 ≤ oscY (2 * m) ∧ oscY (2 * m + 1) ≤ 11 / 21 := by
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [Nat.mul_zero, oscY_zero]
    · rw [Nat.mul_zero, Nat.zero_add, oscY_one]
  | succ m ih =>
    have h2m1 : 0 < oscY (2 * m + 1) := oscY_ratio_pos (2 * m + 1)
    have h2m2 : 1 < oscY (2 * (m + 1)) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, oscY_succ]
      exact oscRatio_gt_one h2m1 ih.2
    have h2m3 : oscY (2 * (m + 1) + 1) ≤ 11 / 21 := by
      rw [oscY_succ]
      exact oscRatio_le_11_21 h2m2.le
    exact ⟨h2m2.le, h2m3⟩

private lemma oscB_le_of_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 3 / 20) :
    9 * (w + 4) ^ 2 * (4 * w + 1) ^ 3 / (250 * (7 * w + 4) ^ 3) ≤ 1 / 25 := by
  have hden : 0 < 250 * (7 * w + 4) ^ 3 := by positivity
  rw [div_le_div_iff₀ hden (by norm_num)]
  have hA : (w + 4) ^ 2 ≤ (3 / 20 + 4 : ℝ) ^ 2 := by
    have h : 0 ≤ (3 / 20 - w) * (w + 4 + (3 / 20 + 4)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [show (3 / 20 + 4 : ℝ) ^ 2 - (w + 4) ^ 2 =
      (3 / 20 - w) * (w + 4 + (3 / 20 + 4)) by ring]
  have hB : (4 * w + 1) ^ 3 ≤ (4 * (3 / 20 : ℝ) + 1) ^ 3 :=
    cube_le_cube (by linarith) (by linarith)
  have hnum : 9 * (w + 4) ^ 2 * (4 * w + 1) ^ 3 ≤
      (9 : ℝ) * (3 / 20 + 4 : ℝ) ^ 2 * (4 * (3 / 20 : ℝ) + 1) ^ 3 := by
    have h1 : 0 ≤ ((3 / 20 + 4 : ℝ) ^ 2 - (w + 4) ^ 2) * (4 * (3 / 20 : ℝ) + 1) ^ 3 :=
      mul_nonneg (by linarith) (by norm_num)
    have h2 : 0 ≤ (w + 4) ^ 2 * ((4 * (3 / 20 : ℝ) + 1) ^ 3 - (4 * w + 1) ^ 3) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith [show (9 : ℝ) * (3 / 20 + 4 : ℝ) ^ 2 * (4 * (3 / 20 : ℝ) + 1) ^ 3 -
        9 * (w + 4) ^ 2 * (4 * w + 1) ^ 3 =
      9 * (((3 / 20 + 4 : ℝ) ^ 2 - (w + 4) ^ 2) * (4 * (3 / 20 : ℝ) + 1) ^ 3 +
        (w + 4) ^ 2 * ((4 * (3 / 20 : ℝ) + 1) ^ 3 - (4 * w + 1) ^ 3)) by ring]
  have hden_lb : (4 : ℝ) ^ 3 ≤ (7 * w + 4) ^ 3 :=
    cube_le_cube (by norm_num) (by linarith)
  linarith [show (9 : ℝ) * (3 / 20 + 4 : ℝ) ^ 2 * (4 * (3 / 20 : ℝ) + 1) ^ 3 * 25 ≤
    1 * (250 * (4 : ℝ) ^ 3) by norm_num]

private lemma oscB_ge_of_one_le {w : ℝ} (hw : 1 ≤ w) :
    1 / 15 ≤ 9 * (w + 4) ^ 2 * (4 * w + 1) ^ 3 / (250 * (7 * w + 4) ^ 3) := by
  have hw0 : 0 ≤ w := by linarith
  have hden : 0 < 250 * (7 * w + 4) ^ 3 := by positivity
  rw [div_le_div_iff₀ (by norm_num) hden]
  have hu : 0 ≤ w - 1 := by linarith
  have hid : 9 * (w + 4) ^ 2 * (4 * w + 1) ^ 3 * 15 - 1 * (250 * (7 * w + 4) ^ 3) =
      5 * (1728 * (w - 1) ^ 5 + 23760 * (w - 1) ^ 4 + 98950 * (w - 1) ^ 3 +
        165525 * (w - 1) ^ 2 + 109200 * (w - 1) + 17825) := by ring
  have hnn : 0 ≤ 5 * (1728 * (w - 1) ^ 5 + 23760 * (w - 1) ^ 4 + 98950 * (w - 1) ^ 3 +
      165525 * (w - 1) ^ 2 + 109200 * (w - 1) + 17825) := by positivity
  linarith

private lemma oscIter_eq (t : ℕ) :
    (sinkhornBroadcastStep 4 8 oscillatingLam oscillatingProb8 oscillatingA8)^[t]
        oscillatingUv0 =
      (fun i : Fin 8 ↦ if i.val < 4 then oscX0 t else oscX1 t,
       fun i : Fin 8 ↦ if i.val < 4 then oscY0 t else oscY1 t) := by
  induction t with
  | zero =>
    ext i
    · dsimp only [oscillatingUv0, oscX0, oscX1]; simp
    · dsimp only [oscillatingUv0, oscY0, oscY1, oscY0Y1]; simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    have hx := oscX_pos t
    have ⟨hy0, hy1⟩ := oscY_pos t
    exact oscStep_blk (oscX0 t) (oscX1 t) (oscY0 t) (oscY1 t)
      hx.1.ne' hx.2.ne' hy0.ne' hy1.ne' (by positivity) (by positivity)

private lemma oscillatingBt_entry_eq (t : ℕ) :
    oscillatingBt t 4 ![0, 4, 5, 6] = (1 / 300 : ℝ) * oscX0 t * (oscY1 t) ^ 3 := by
  dsimp only [oscillatingBt]
  rw [ite_eq_left rfl, oscIter_eq t, broadcastScale_four_apply,
    broadcastPrior_apply_of_pos (Nat.zero_lt_succ 3)]
  have hA8_val : oscillatingA8 4 = broadcastAdjTensor 4 8 oscillatingHypergraph4x8 :=
    dite_eq_left rfl
  have hA_entry : broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![0, 4, 5, 6] = 1 / 30 := by
    rw [oscillating8_adj_props.2.2]
    split_ifs with h
    · rfl
    · exfalso; exact h (by decide)
  have hidx0 : (![0, 4, 5, 6] ⟨0, Nat.zero_lt_succ 3⟩ : Fin 8) = 0 := rfl
  have h0lt : (0 : Fin 8).val < 4 := by decide
  have h4lt : ¬ (4 : Fin 8).val < 4 := by decide
  have h5lt : ¬ (5 : Fin 8).val < 4 := by decide
  have h6lt : ¬ (6 : Fin 8).val < 4 := by decide
  rw [hA8_val, hA_entry, hidx0]
  dsimp only [oscillatingProb8]
  simp only [h0lt, h4lt, h5lt, h6lt, ↓reduceIte]; ring

private lemma oscillatingBt_succ_entry (t : ℕ) :
    oscillatingBt (t + 1) 4 ![0, 4, 5, 6] =
      9 * ((oscY t) ^ 3 + 4) ^ 2 * (4 * (oscY t) ^ 3 + 1) ^ 3 /
        (250 * (7 * (oscY t) ^ 3 + 4) ^ 3) := by
  rw [oscillatingBt_entry_eq (t + 1)]
  exact oscNext_tensor_entry (oscY_pos t).1 (oscY_pos t).2

private lemma oscillatingBt_odd_ge (m : ℕ) :
    1 / 15 ≤ oscillatingBt (2 * m + 1) 4 ![0, 4, 5, 6] := by
  rw [oscillatingBt_succ_entry (2 * m)]
  have hw : 1 ≤ (oscY (2 * m)) ^ 3 := by
    linarith [cube_le_cube (by norm_num) (oscY_even_ge_one_and_odd_le m).1,
      show (1 : ℝ) ^ 3 = 1 by norm_num]
  exact oscB_ge_of_one_le hw

private lemma oscillatingBt_even_le (m : ℕ) :
    oscillatingBt (2 * m + 2) 4 ![0, 4, 5, 6] ≤ 1 / 25 := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, oscillatingBt_succ_entry (2 * m + 1)]
  have hw0 : 0 ≤ (oscY (2 * m + 1)) ^ 3 := pow_nonneg (oscY_ratio_pos (2 * m + 1)).le 3
  have hw1 : (oscY (2 * m + 1)) ^ 3 ≤ 3 / 20 := by
    have hcube := cube_le_cube (oscY_ratio_pos (2 * m + 1)).le (oscY_even_ge_one_and_odd_le m).2
    linarith [show (11 / 21 : ℝ) ^ 3 ≤ 3 / 20 by norm_num]
  exact oscB_le_of_le hw0 hw1

private lemma not_tendsto_oscillatingBt_entry (L : ℝ) :
    ¬ Filter.Tendsto (fun t : ℕ ↦ oscillatingBt t 4 ![0, 4, 5, 6]) Filter.atTop (nhds L) := by
  intro hlim
  have h2m1 : Filter.Tendsto (fun m : ℕ ↦ 2 * m + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
  have h2m2 : Filter.Tendsto (fun m : ℕ ↦ 2 * m + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
  have hL_ge : 1 / 15 ≤ L := ge_of_tendsto (hlim.comp h2m1)
    (Filter.Eventually.of_forall fun m ↦ oscillatingBt_odd_ge m)
  have hL_le : L ≤ 1 / 25 := le_of_tendsto (hlim.comp h2m2)
    (Filter.Eventually.of_forall fun m ↦ oscillatingBt_even_le m)
  linarith

/-- Counterexample to Algorithm 1 convergence for `k = 4` (`main.tex:423-473`): on the genuine
simple `4`-uniform one-tail `oscillatingHypergraph4x8` with `outDegree = 5 > 0`, `A8 4` is
nonnegative and front-symmetric, Slater feasibility holds, and from Algorithm 1's literal `(1, 1)`
initialization the marginal residual `|η^{(2)}_0 - p_0|` strictly exceeds `|η^{(0)}_0 - p_0|` and
both the scaling iterates `(u_t, v_t)` and induced transition tensors `B_t` fail to converge. -/
theorem sinkhornBroadcast_k4_diverges :
    let lam : ℕ → ℝ := fun k ↦ if k = 4 then 1 else 0
    let A8 : LayeredTensor 8 := fun k ↦
      if hk : k = 4 then hk ▸ broadcastAdjTensor 4 8 oscillatingHypergraph4x8 else 0
    let uv0 : (Fin 8 → ℝ) × (Fin 8 → ℝ) := (fun _ ↦ 1, fun _ ↦ 1)
    let uv2 := (sinkhornBroadcastStep 4 8 lam oscillatingProb8 A8)^[2] uv0
    let B_t : ℕ → LayeredTensor 8 := fun t k ↦
      if k = 4 then
        broadcastScale (broadcastPrior oscillatingProb8 (A8 k))
          ((sinkhornBroadcastStep 4 8 lam oscillatingProb8 A8)^[t] uv0).1
          ((sinkhornBroadcastStep 4 8 lam oscillatingProb8 A8)^[t] uv0).2
      else 0
    IsOneTailUniform 4 oscillatingHypergraph4x8 ∧
      (∀ v : Fin 8, 0 < directedOutDegree oscillatingHypergraph4x8 v) ∧
      oscillatingProb8 ∈ PosProbSimplex 8 ∧
      (IsNonnegTensor (A8 4) ∧ IsFrontSymmetric (A8 4)) ∧
      (∃ B ∈ BroadcastFeasible 4 8 oscillatingProb8 (A8 4), HasSameSupport B (A8 4)) ∧
      |broadcastEta 4 8 lam oscillatingProb8 A8 uv0.1 uv0.2 0 - oscillatingProb8 0| <
        |broadcastEta 4 8 lam oscillatingProb8 A8 uv2.1 uv2.2 0 - oscillatingProb8 0| ∧
      (¬ ∃ uvStar, Filter.Tendsto
        (fun t : ℕ ↦ (sinkhornBroadcastStep 4 8 lam oscillatingProb8 A8)^[t] uv0)
        Filter.atTop (nhds uvStar)) ∧
      (¬ ∃ BStar, Filter.Tendsto B_t Filter.atTop (nhds BStar)) := by
  intro lam A8 uv0 uv2 B_t
  have hlam_eq : lam = oscillatingLam := rfl
  have hA8_eq : A8 = oscillatingA8 := rfl
  have huv0_eq : uv0 = oscillatingUv0 := rfl
  have hBt_eq : B_t = oscillatingBt := by dsimp only [B_t, lam, A8, uv0]; rfl
  have hp8 : oscillatingProb8 ∈ PosProbSimplex 8 := by
    rw [mem_posProbSimplex_iff]
    exact ⟨⟨fun i ↦ by fin_cases i <;> norm_num [oscillatingProb8],
        by simp [Fin.sum_univ_eight, oscillatingProb8]; norm_num⟩,
      fun i ↦ by fin_cases i <;> norm_num [oscillatingProb8]⟩
  let B : CubicalTensor 4 8 := fun j ↦
    if A8 4 j = 0 then 0 else
    if (j 0).val < 4 then if (j 1).val < 4 then 1 / 24 else 1 / 32
    else if 4 ≤ (j 1).val then 1 / 12 else 1 / 48
  have hA8_val (j : Fin 4 → Fin 8) :
      A8 4 j = broadcastAdjTensor 4 8 oscillatingHypergraph4x8 j := by simp [A8]
  have hA8_4 : A8 4 = broadcastAdjTensor 4 8 oscillatingHypergraph4x8 := funext hA8_val
  have hB_same : HasSameSupport B (A8 4) := hasSameSupport_iff.mpr fun j ↦ by
    dsimp only [B]; split_ifs with h0 <;> norm_num [h0]
  have hB_fs : IsFrontSymmetric B := by
    rw [isFrontSymmetric_iff]; intro σ hσ j
    have h0 : σ 0 = 0 := hσ 0 rfl
    have hA_eq : A8 4 (j ∘ σ) = A8 4 j := by
      rw [hA8_val, hA8_val]
      exact (isFrontSymmetric_iff.mp (isFrontSymmetric_broadcastAdjTensor 4 8 _)) σ hσ j
    by_cases h0z : A8 4 j = 0
    · simp [B, hA_eq, h0z]
    · have h0z' := h0z
      rw [hA8_val, ← fin4_eta j, oscillating8_adj_props.2.2] at h0z'
      have hmem : (j (σ 1)) = j 1 ∨ (j (σ 1)) = j 2 ∨ (j (σ 1)) = j 3 := by
        have hne : (σ 1).val ≠ 0 := fun h ↦ absurd (σ.injective ((Fin.ext h).trans h0.symm))
          (by decide)
        have hlt := (σ 1).isLt
        rcases (by omega : (σ 1).val = 1 ∨ (σ 1).val = 2 ∨ (σ 1).val = 3) with h | h | h
        · left; exact congrArg j (Fin.ext h)
        · right; left; exact congrArg j (Fin.ext h)
        · right; right; exact congrArg j (Fin.ext h)
      have hblk : ((j (σ 1)).val < 4 ↔ (j 1).val < 4) ∧
          ((4 ≤ (j (σ 1)).val) ↔ (4 ≤ (j 1).val)) := by
        split_ifs at h0z' with hcond
        · rcases hcond with ⟨_, _, _, _, _, _, hsym⟩
          rcases hsym with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
            (rcases hmem with h | h | h <;> rw [h] <;> omega)
        · norm_num at h0z'
      dsimp only [B]; simp only [Function.comp_apply, h0, hA_eq, h0z, ↓reduceIte]
      by_cases ha : (j 0).val < 4
      · simp only [ha, ↓reduceIte, hblk.1]
      · simp only [ha, ↓reduceIte, hblk.2]
  have hB_row (a : Fin 8) : broadcastRowSum B a = 1 := by
    rw [broadcastRowSum_four]
    have hterm (b c d : Fin 8) : B ![a, b, c, d] =
        broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![a, b, c, d] *
          (if decide (a.val < 4) then if decide (b.val < 4) then (30 / 24 : ℝ) else 30 / 32
           else if decide (b.val < 4) then 30 / 48 else 30 / 12) := by
      dsimp only [B]; rw [hA8_val]
      by_cases h0 : broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![a, b, c, d] = 0
      · simp [h0]
      · have hv : broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![a, b, c, d] = 1 / 30 := by
          rw [oscillating8_adj_props.2.2] at h0 ⊢; split_ifs at h0 ⊢ <;> simp_all
        have h4b : 4 ≤ b.val ↔ ¬ b.val < 4 := by omega
        by_cases ha : a.val < 4 <;> by_cases hb : b.val < 4 <;>
          simp [hv, ha, hb, h4b] <;> norm_num
    simp_rw [hterm]
    have hsum := oscillating8_block_sum (fun ba bb _ _ ↦
      if ba then if bb then (30 / 24 : ℝ) else 30 / 32 else if bb then 30 / 48 else 30 / 12) a
    rw [hsum]; by_cases ha : a.val < 4 <;> simp [ha] <;> norm_num
  have hB_step : broadcastStep B oscillatingProb8 = oscillatingProb8 := by
    ext r; rw [broadcastStep_four]
    have hterm (a c d : Fin 8) : oscillatingProb8 a * B ![a, r, c, d] =
        broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![a, r, c, d] *
          ((if decide (a.val < 4) then (1 / 10 : ℝ) else 3 / 20) *
            (if decide (a.val < 4) then if decide (r.val < 4) then (30 / 24 : ℝ) else 30 / 32
             else if decide (r.val < 4) then 30 / 48 else 30 / 12)) := by
      dsimp only [B, oscillatingProb8]; rw [hA8_val]
      by_cases h0 : broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![a, r, c, d] = 0
      · simp [h0]
      · have hv : broadcastAdjTensor 4 8 oscillatingHypergraph4x8 ![a, r, c, d] = 1 / 30 := by
          rw [oscillating8_adj_props.2.2] at h0 ⊢; split_ifs at h0 ⊢ <;> simp_all
        have h4r : 4 ≤ r.val ↔ ¬ r.val < 4 := by omega
        by_cases ha : a.val < 4 <;> by_cases hr : r.val < 4 <;>
          simp [hv, ha, hr, h4r] <;> norm_num
    simp_rw [hterm]
    rw [oscillating8_col_sum (fun ba br _ _ ↦
      (if ba then (1 / 10 : ℝ) else 3 / 20) *
        (if ba then if br then (30 / 24 : ℝ) else 30 / 32
         else if br then 30 / 48 else 30 / 12)) r]
    dsimp only [oscillatingProb8]; by_cases hr : r.val < 4 <;> simp [hr] <;> norm_num
  have hB_feas : B ∈ BroadcastFeasible 4 8 oscillatingProb8 (A8 4) :=
    mem_broadcastFeasible_iff.mpr ⟨mem_broadcastAdmissible_iff.mpr
      ⟨isNonnegTensor_iff.mpr fun j ↦ by dsimp only [B]; split_ifs <;> norm_num,
        hB_fs, hB_row, hB_step⟩,
      supportSubset_iff.mpr fun j hj ↦ ((hasSameSupport_iff.mp hB_same) j).mpr hj⟩
  have huv0_blk : oscillatingUv0 =
      (fun i : Fin 8 ↦ if i.val < 4 then (1 : ℝ) else 1,
       fun i : Fin 8 ↦ if i.val < 4 then (1 : ℝ) else 1) := by
    ext i <;> dsimp only [oscillatingUv0] <;> simp
  have he0 : broadcastEta 4 8 lam oscillatingProb8 A8 uv0.1 uv0.2 0 = 1 / 50 := by
    rw [hlam_eq, hA8_eq, huv0_eq, huv0_blk, oscEta_blk 1 1 1 1 0]; norm_num
  have hy1_vals : oscY0 1 = 5 / 7 ∧ oscY1 1 = 15 / 11 := by
    change oscNextY0 1 1 = 5 / 7 ∧ oscNextY1 1 1 = 15 / 11
    dsimp only [oscNextY0, oscNextY1, oscNextX0, oscNextX1]
    constructor <;> norm_num
  have huv2_vals : oscX0 2 = 913066 / 191875 ∧ oscX1 2 = 1826132 / 218775 ∧
      oscY0 2 = 559699375 / 456225539 ∧ oscY1 2 = 559699375 / 524760159 := by
    change oscNextX0 (oscY0 1) (oscY1 1) = _ ∧ oscNextX1 (oscY0 1) (oscY1 1) = _ ∧
      oscNextY0 (oscY0 1) (oscY1 1) = _ ∧ oscNextY1 (oscY0 1) (oscY1 1) = _
    rw [hy1_vals.1, hy1_vals.2]
    dsimp only [oscNextX0, oscNextX1, oscNextY0, oscNextY1]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have he2 : broadcastEta 4 8 lam oscillatingProb8 A8 uv2.1 uv2.2 0 =
      2506107123003125 / 8495581323911858 := by
    dsimp only [uv2]
    rw [hlam_eq, hA8_eq, huv0_eq, oscIter_eq 2]
    dsimp only
    rw [huv2_vals.1, huv2_vals.2.1, huv2_vals.2.2.1, huv2_vals.2.2.2, oscEta_blk _ _ _ _ 0]
    norm_num
  have hres :
      |broadcastEta 4 8 lam oscillatingProb8 A8 uv0.1 uv0.2 0 - oscillatingProb8 0| <
        |broadcastEta 4 8 lam oscillatingProb8 A8 uv2.1 uv2.2 0 - oscillatingProb8 0| := by
    rw [he0, he2]; dsimp only [oscillatingProb8]; norm_num
  have huv_div : ¬ ∃ uvStar, Filter.Tendsto
      (fun t : ℕ ↦ (sinkhornBroadcastStep 4 8 lam oscillatingProb8 A8)^[t] uv0)
      Filter.atTop (nhds uvStar) := by
    rintro ⟨uvStar, huvLim⟩
    rw [hlam_eq, hA8_eq, huv0_eq] at huvLim
    have hu_lim : Filter.Tendsto (fun t : ℕ ↦
        ((sinkhornBroadcastStep 4 8 oscillatingLam oscillatingProb8 oscillatingA8)^[t]
          oscillatingUv0).1) Filter.atTop (nhds uvStar.1) :=
      (continuous_fst.tendsto _).comp huvLim
    have hv_lim : Filter.Tendsto (fun t : ℕ ↦
        ((sinkhornBroadcastStep 4 8 oscillatingLam oscillatingProb8 oscillatingA8)^[t]
          oscillatingUv0).2) Filter.atTop (nhds uvStar.2) :=
      (continuous_snd.tendsto _).comp huvLim
    have hu0 := (tendsto_pi_nhds.mp hu_lim) 0
    have hv4 := (tendsto_pi_nhds.mp hv_lim) 4
    have hv5 := (tendsto_pi_nhds.mp hv_lim) 5
    have hv6 := (tendsto_pi_nhds.mp hv_lim) 6
    have hprod : Filter.Tendsto (fun t : ℕ ↦ (1 / 300 : ℝ) *
        ((sinkhornBroadcastStep 4 8 oscillatingLam oscillatingProb8 oscillatingA8)^[t]
          oscillatingUv0).1 0 *
        (((sinkhornBroadcastStep 4 8 oscillatingLam oscillatingProb8 oscillatingA8)^[t]
          oscillatingUv0).2 4 *
         ((sinkhornBroadcastStep 4 8 oscillatingLam oscillatingProb8 oscillatingA8)^[t]
          oscillatingUv0).2 5 *
         ((sinkhornBroadcastStep 4 8 oscillatingLam oscillatingProb8 oscillatingA8)^[t]
          oscillatingUv0).2 6)) Filter.atTop
        (nhds ((1 / 300 : ℝ) * uvStar.1 0 * (uvStar.2 4 * uvStar.2 5 * uvStar.2 6))) :=
      (hu0.const_mul (1 / 300 : ℝ)).mul ((hv4.mul hv5).mul hv6)
    have hfun : (fun t : ℕ ↦ (1 / 300 : ℝ) *
        ((sinkhornBroadcastStep 4 8 oscillatingLam oscillatingProb8 oscillatingA8)^[t]
          oscillatingUv0).1 0 *
        (((sinkhornBroadcastStep 4 8 oscillatingLam oscillatingProb8 oscillatingA8)^[t]
          oscillatingUv0).2 4 *
         ((sinkhornBroadcastStep 4 8 oscillatingLam oscillatingProb8 oscillatingA8)^[t]
          oscillatingUv0).2 5 *
         ((sinkhornBroadcastStep 4 8 oscillatingLam oscillatingProb8 oscillatingA8)^[t]
          oscillatingUv0).2 6)) =
        fun t : ℕ ↦ oscillatingBt t 4 ![0, 4, 5, 6] := by
      funext t
      rw [oscillatingBt_entry_eq t, oscIter_eq t]
      dsimp only
      have h0lt : (0 : Fin 8).val < 4 := by decide
      have h4lt : ¬ (4 : Fin 8).val < 4 := by decide
      have h5lt : ¬ (5 : Fin 8).val < 4 := by decide
      have h6lt : ¬ (6 : Fin 8).val < 4 := by decide
      simp only [h0lt, h4lt, h5lt, h6lt, ↓reduceIte]; ring
    rw [hfun] at hprod
    exact not_tendsto_oscillatingBt_entry _ hprod
  have hB_div : ¬ ∃ BStar, Filter.Tendsto B_t Filter.atTop (nhds BStar) := by
    rintro ⟨BStar, hBlim⟩
    rw [hBt_eq] at hBlim
    have h4 := (tendsto_pi_nhds.mp hBlim) 4
    have hpt := (tendsto_pi_nhds.mp h4) ![0, 4, 5, 6]
    exact not_tendsto_oscillatingBt_entry (BStar 4 ![0, 4, 5, 6]) hpt
  exact ⟨oscillating8_adj_props.1, fun v ↦ by rw [oscillating8_adj_props.2.1 v]; omega,
    hp8, ⟨by rw [hA8_4]; exact isNonnegTensor_broadcastAdjTensor 4 8 _,
      by rw [hA8_4]; exact isFrontSymmetric_broadcastAdjTensor 4 8 _⟩,
    ⟨B, hB_feas, hB_same⟩, hres, huv_div, hB_div⟩

end Papers.arxiv_2603_12098

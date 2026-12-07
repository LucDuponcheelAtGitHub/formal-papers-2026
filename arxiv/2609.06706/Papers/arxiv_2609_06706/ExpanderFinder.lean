module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Wilson, "Rainbow paths in directed
   graphs", arXiv:2609.06706, https://arxiv.org/abs/2609.06706v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06706.Defs

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finding a Robust Out-Expander Subdigraph

This module formalizes the robust out-expander extraction lemma from Chase Wilson's
"Rainbow paths in directed graphs" (`arXiv:2609.06706`): every finite nonempty digraph `G`
on `n` vertices with minimum out-degree at least `α n` contains a nonempty induced subdigraph
`G'` which is a robust `(ν, τ)`-out-expander and preserves every vertex's out-degree up to
an additive loss of at most `δ n`. All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_06706

open Finset

section PrivateHelpers

/-- Backward recursion generating the rapidly decreasing threshold hierarchy `γ_i`. -/
private noncomputable def stepBack : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => (stepBack k x / 4) ^ 2

private lemma stepBack_eq_iterate (x : ℝ) :
    ∀ k, stepBack k x = (fun y : ℝ ↦ (y / 4) ^ 2)^[k] x
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', ← stepBack_eq_iterate x k]
    rfl

private lemma stepBack_pos {x : ℝ} (hx : 0 < x) : ∀ k, 0 < stepBack k x
  | 0 => hx
  | k + 1 => by
    have hk := stepBack_pos hx k
    dsimp [stepBack]
    positivity

private lemma stepBack_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ k, stepBack k x ≤ x
  | 0 => le_rfl
  | k + 1 => by
    have hk : stepBack k x ≤ x := stepBack_le hx0 hx1 k
    have hk0 : 0 ≤ stepBack k x := by
      cases k with
      | zero => exact hx0
      | succ k' => dsimp [stepBack]; positivity
    have hk1 : stepBack k x ≤ 1 := le_trans hk hx1
    dsimp [stepBack]
    nlinarith

private lemma stepBack_add_sqrt_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    stepBack (k + 1) x + Real.sqrt (stepBack (k + 1) x) ≤ stepBack k x / 2 := by
  have hk0 : 0 ≤ stepBack k x := by
    cases k with
    | zero => exact hx0
    | succ k' => dsimp [stepBack]; positivity
  have hk1 : stepBack k x ≤ 1 := le_trans (stepBack_le hx0 hx1 k) hx1
  dsimp [stepBack]
  rw [Real.sqrt_sq (by linarith)]
  nlinarith

private lemma stepBack_antitone {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → stepBack k₂ x ≤ stepBack k₁ x := by
  intro k₁ k₂ hle
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    have h1 : stepBack (m + 1) x ≤ stepBack m x / 2 := by
      have h := stepBack_add_sqrt_le hx0 hx1 m
      have hsq : 0 ≤ Real.sqrt (stepBack (m + 1) x) := Real.sqrt_nonneg _
      linarith
    have hm0 : 0 ≤ stepBack m x := by
      cases m with
      | zero => exact hx0
      | succ m' => dsimp [stepBack]; positivity
    linarith

/-- Iteration bound `T` ensuring `(1 - min τ (1/2)) ^ T < α / 2`. -/
private noncomputable def expanderStepBound (τ α : ℝ) : ℕ :=
  Nat.ceil (2 / (min τ (1 / 2) * α)) + 1

/-- Top threshold `cTop` for the hierarchy `γ_1 ≤ ... ≤ γ_{T+1} = cTop`. -/
private noncomputable def expanderTopGamma (δ τ α : ℝ) : ℝ :=
  min (min (min τ (1 / 2) * α ^ 2 / 16) ((min (δ / 2) (α / 4)) ^ 2)) (1 / 4)

private lemma expanderTopGamma_pos {δ τ α : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hα : 0 < α) :
    0 < expanderTopGamma δ τ α := by
  have hτ' : 0 < min τ (1 / 2) := lt_min hτ (by norm_num)
  have hm : 0 < min (δ / 2) (α / 4) := lt_min (by linarith) (by linarith)
  dsimp [expanderTopGamma]
  exact lt_min (lt_min (by positivity) (by positivity)) (by norm_num)

private lemma expanderTopGamma_le_quarter (δ τ α : ℝ) :
    expanderTopGamma δ τ α ≤ 1 / 4 :=
  min_le_right _ _

private lemma expanderTopGamma_le_claim (δ τ α : ℝ) :
    expanderTopGamma δ τ α ≤ min τ (1 / 2) * α ^ 2 / 16 :=
  le_trans (min_le_left _ _) (min_le_left _ _)

private lemma expanderTopGamma_le_sq (δ τ α : ℝ) :
    expanderTopGamma δ τ α ≤ (min (δ / 2) (α / 4)) ^ 2 :=
  le_trans (min_le_left _ _) (min_le_right _ _)

private lemma bernoulli_nonneg {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, 1 + (n : ℝ) * x ≤ (1 + x) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bernoulli_nonneg hx n
    have h1 : (1 + x) ^ (n + 1) = (1 + x) ^ n * (1 + x) := pow_succ (1 + x) n
    rw [h1, Nat.cast_add, Nat.cast_one]
    have hnn : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
    nlinarith

private lemma one_sub_pow_lt_half_alpha {τ α : ℝ} (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2) (hα : 0 < α) :
    (1 - τ) ^ expanderStepBound τ α < α / 2 := by
  have hmin : min τ (1 / 2) = τ := min_eq_left hτ2
  set T := expanderStepBound τ α
  have hT : 2 / (τ * α) < (T : ℝ) := by
    have hceil : 2 / (τ * α) ≤ (Nat.ceil (2 / (τ * α)) : ℝ) := Nat.le_ceil _
    have hdef : T = Nat.ceil (2 / (τ * α)) + 1 := by
      dsimp [T, expanderStepBound]
      rw [hmin]
    rw [hdef, Nat.cast_add, Nat.cast_one]
    linarith
  have hτα : 0 < τ * α := mul_pos hτ hα
  have hTmul : 2 / α < (T : ℝ) * τ := by
    have h1 : 2 / (τ * α) * τ < (T : ℝ) * τ := mul_lt_mul_of_pos_right hT hτ
    have h2 : 2 / (τ * α) * τ = 2 / α := by field_simp
    linarith
  have hbern : 1 + (T : ℝ) * τ ≤ (1 + τ) ^ T := bernoulli_nonneg (le_of_lt hτ) T
  have hprod : (1 - τ) ^ T * (1 + τ) ^ T ≤ 1 := by
    rw [← mul_pow]
    have hbase : (1 - τ) * (1 + τ) ≤ 1 := by nlinarith
    have hnn : 0 ≤ (1 - τ) * (1 + τ) := by nlinarith
    exact pow_le_one₀ hnn hbase
  have hpow_pos : 0 < (1 - τ) ^ T := pow_pos (by linarith) T
  have hlt : (1 - τ) ^ T * (2 / α) < 1 := by
    have h1 : (1 - τ) ^ T * (2 / α) < (1 - τ) ^ T * (1 + τ) ^ T :=
      mul_lt_mul_of_pos_left (by linarith) hpow_pos
    exact lt_of_lt_of_le h1 hprod
  have h2 : (1 - τ) ^ T * (2 / α) * (α / 2) < 1 * (α / 2) :=
    mul_lt_mul_of_pos_right hlt (by linarith)
  have hcancel : (1 - τ) ^ T * (2 / α) * (α / 2) = (1 - τ) ^ T := by field_simp
  linarith

/-- Threshold sequence `γ 0 = 0`, `γ i = stepBack (T + 1 - i) cTop` for `1 ≤ i ≤ T + 1`. -/
private noncomputable def gammaSeq (δ τ α : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else stepBack (expanderStepBound τ α + 1 - i) (expanderTopGamma δ τ α)

private lemma gammaSeq_zero (δ τ α : ℝ) : gammaSeq δ τ α 0 = 0 := by
  simp [gammaSeq]

private lemma gammaSeq_pos {δ τ α : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hα : 0 < α)
    {i : ℕ} (hi : 1 ≤ i) : 0 < gammaSeq δ τ α i := by
  have hne : i ≠ 0 := by omega
  simp only [gammaSeq, hne, ↓reduceIte]
  exact stepBack_pos (expanderTopGamma_pos hδ hτ hα) _

private lemma gammaSeq_nonneg {δ τ α : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hα : 0 < α) (i : ℕ) :
    0 ≤ gammaSeq δ τ α i := by
  by_cases hi : i = 0
  · simp [gammaSeq, hi]
  · exact le_of_lt (gammaSeq_pos hδ hτ hα (Nat.pos_of_ne_zero hi))

private lemma gammaSeq_le_top {δ τ α : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hα : 0 < α) (i : ℕ) :
    gammaSeq δ τ α i ≤ expanderTopGamma δ τ α := by
  have hc0 : 0 ≤ expanderTopGamma δ τ α := le_of_lt (expanderTopGamma_pos hδ hτ hα)
  have hc1 : expanderTopGamma δ τ α ≤ 1 :=
    le_trans (expanderTopGamma_le_quarter δ τ α) (by norm_num)
  by_cases hi : i = 0
  · simp [gammaSeq, hi, hc0]
  · simp only [gammaSeq, hi, ↓reduceIte]
    exact stepBack_le hc0 hc1 _

private lemma gammaSeq_one_le {δ τ α : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hα : 0 < α)
    {i : ℕ} (hi1 : 1 ≤ i) (hiT : i ≤ expanderStepBound τ α + 1) :
    gammaSeq δ τ α 1 ≤ gammaSeq δ τ α i := by
  have hc0 : 0 ≤ expanderTopGamma δ τ α := le_of_lt (expanderTopGamma_pos hδ hτ hα)
  have hc1 : expanderTopGamma δ τ α ≤ 1 :=
    le_trans (expanderTopGamma_le_quarter δ τ α) (by norm_num)
  have hne : i ≠ 0 := by omega
  simp only [gammaSeq, one_ne_zero, hne, ↓reduceIte]
  exact stepBack_antitone hc0 hc1 (by omega)

private lemma gammaSeq_step {δ τ α : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hα : 0 < α)
    {i : ℕ} (hiT : i ≤ expanderStepBound τ α) :
    gammaSeq δ τ α i + Real.sqrt (gammaSeq δ τ α i) ≤ gammaSeq δ τ α (i + 1) / 2 := by
  have hc0 : 0 ≤ expanderTopGamma δ τ α := le_of_lt (expanderTopGamma_pos hδ hτ hα)
  have hc1 : expanderTopGamma δ τ α ≤ 1 :=
    le_trans (expanderTopGamma_le_quarter δ τ α) (by norm_num)
  by_cases hi : i = 0
  · subst hi
    simp only [gammaSeq_zero, Real.sqrt_zero, add_zero]
    have h1 := gammaSeq_pos hδ hτ hα (i := 1) le_rfl
    linarith
  · have hne1 : i + 1 ≠ 0 := Nat.succ_ne_zero i
    simp only [gammaSeq, hi, hne1, ↓reduceIte]
    have hsub : expanderStepBound τ α + 1 - i = (expanderStepBound τ α + 1 - (i + 1)) + 1 := by
      omega
    rw [hsub]
    exact stepBack_add_sqrt_le hc0 hc1 _

private lemma sqrt_gammaSeq_le {δ τ α : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hα : 0 < α) (i : ℕ) :
    Real.sqrt (gammaSeq δ τ α i) ≤ min (δ / 2) (α / 4) := by
  have hle : gammaSeq δ τ α i ≤ (min (δ / 2) (α / 4)) ^ 2 :=
    le_trans (gammaSeq_le_top hδ hτ hα i) (expanderTopGamma_le_sq δ τ α)
  have hnn : 0 ≤ min (δ / 2) (α / 4) := le_min (by linarith) (by linarith)
  calc
    Real.sqrt (gammaSeq δ τ α i) ≤ Real.sqrt ((min (δ / 2) (α / 4)) ^ 2) :=
      Real.sqrt_le_sqrt hle
    _ = min (δ / 2) (α / 4) := Real.sqrt_sq hnn

/-- Out-degree of any vertex in a finite digraph is at most `Fintype.card V`. -/
private lemma outDegree_le_card {V : Type*} [Fintype V] (G : Digraph V) (v : V) :
    G.outDegree v ≤ Fintype.card V := by
  classical
  rw [Digraph.outDegree_eq_ncard]
  calc
    (G.outNeighborSet v).ncard ≤ (Set.univ : Set V).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card V := by
      rw [← Finset.coe_univ, Set.ncard_coe_finset, Finset.card_univ]

/-- Lower bound on out-boundary `e_G(A, V \ A)` in terms of out-degrees and `#A`. -/
private lemma sum_outDegree_le_arcCountBetween_add_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (A : Finset V) :
    ∑ u ∈ A, G.outDegree u ≤ G.arcCountBetween A (Finset.univ \ A) + #A * #A := by
  classical
  rw [Digraph.arcCountBetween_eq_sum_outNeighbor]
  have hterm : ∀ u ∈ A,
      G.outDegree u ≤ (G.outNeighborSet u ∩ ((Finset.univ \ A : Finset V) : Set V)).ncard + #A := by
    intro u _
    rw [Digraph.outDegree_eq_ncard]
    have hsub : G.outNeighborSet u ⊆
        (G.outNeighborSet u ∩ ((Finset.univ \ A : Finset V) : Set V)) ∪ (A : Set V) := by
      intro w hw
      by_cases hwA : w ∈ A
      · exact Or.inr hwA
      · exact Or.inl ⟨hw, by simp [hwA]⟩
    calc
      (G.outNeighborSet u).ncard ≤
          ((G.outNeighborSet u ∩ ((Finset.univ \ A : Finset V) : Set V)) ∪ (A : Set V)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (G.outNeighborSet u ∩ ((Finset.univ \ A : Finset V) : Set V)).ncard +
            (A : Set V).ncard :=
        Set.ncard_union_le _ _
      _ = (G.outNeighborSet u ∩ ((Finset.univ \ A : Finset V) : Set V)).ncard + #A := by
        rw [Set.ncard_coe_finset]
  calc
    ∑ u ∈ A, G.outDegree u ≤
        ∑ u ∈ A, ((G.outNeighborSet u ∩ ((Finset.univ \ A : Finset V) : Set V)).ncard + #A) :=
      Finset.sum_le_sum hterm
    _ = (∑ u ∈ A, (G.outNeighborSet u ∩ ((Finset.univ \ A : Finset V) : Set V)).ncard) +
          ∑ _u ∈ A, #A :=
      Finset.sum_add_distrib
    _ = (∑ u ∈ A, (G.outNeighborSet u ∩ ((Finset.univ \ A : Finset V) : Set V)).ncard) +
          #A * #A := by
      simp [Finset.sum_const, smul_eq_mul]

/-- Arc count between `A` and `B` is at most `#A * #B`. -/
private lemma arcCountBetween_le_mul {V : Type*} (G : Digraph V) (A B : Finset V) :
    G.arcCountBetween A B ≤ #A * #B := by
  classical
  rw [Digraph.arcCountBetween_def]
  calc
    (((A : Set V) ×ˢ (B : Set V)) ∩ G.arcSet).ncard ≤ ((A : Set V) ×ˢ (B : Set V)).ncard :=
      Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
    _ = #A * #B := by
      rw [← Finset.coe_product, Set.ncard_coe_finset, Finset.card_product]

/-- Subadditivity of `arcCountBetween` in the second argument. -/
private lemma arcCountBetween_union_right_le {V : Type*} [DecidableEq V]
    (G : Digraph V) (A B₁ B₂ : Finset V) :
    G.arcCountBetween A (B₁ ∪ B₂) ≤ G.arcCountBetween A B₁ + G.arcCountBetween A B₂ := by
  classical
  rw [Digraph.arcCountBetween_eq_sum_outNeighbor, Digraph.arcCountBetween_eq_sum_outNeighbor,
    Digraph.arcCountBetween_eq_sum_outNeighbor, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [Finset.coe_union, Set.inter_union_distrib_left]
  exact Set.ncard_union_le _ _

/-- Out-degree of `v ∈ U'` in `G.induce U'` equals `|(G.outNeighborSet v.1) ∩ U'|`. -/
private lemma outDegree_induce_eq_ncard {V : Type*}
    (G : Digraph V) (U' : Finset V) (v : (U' : Set V)) :
    (G.induce (U' : Set V)).outDegree v = (G.outNeighborSet v.1 ∩ (U' : Set V)).ncard := by
  rw [Digraph.outDegree_eq_ncard]
  rw [← Set.ncard_image_of_injective ((G.induce (U' : Set V)).outNeighborSet v)
    Subtype.val_injective]
  congr 1
  ext w
  simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Digraph.induce_adj, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨w', hw'⟩, hadj, rfl⟩
    exact ⟨hadj, hw'⟩
  · rintro ⟨hadj, hw'⟩
    exact ⟨⟨w, hw'⟩, hadj, rfl⟩

/-- Induced arc count matches ambient arc count between lifted subsets. -/
private lemma arcCountBetween_induce_eq {V : Type*} [DecidableEq V]
    (G : Digraph V) (U' : Finset V) (W : Finset (U' : Set V)) :
    (G.induce (U' : Set V)).arcCountBetween W (Finset.univ \ W) =
      G.arcCountBetween (W.map ⟨Subtype.val, Subtype.val_injective⟩)
        (U' \ W.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  set W₀ : Finset V := W.map ⟨Subtype.val, Subtype.val_injective⟩
  rw [Digraph.arcCountBetween_eq_card_filter, Digraph.arcCountBetween_eq_card_filter]
  refine Finset.card_bij
    (fun (p : ↥(U' : Set V) × ↥(U' : Set V)) _ ↦ (p.1.1, p.2.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Digraph.induce_adj] at hp ⊢
    refine ⟨⟨?_, ⟨p.2.2, ?_⟩⟩, hp.2⟩
    · exact Finset.mem_map.mpr ⟨p.1, hp.1.1, rfl⟩
    · intro hmem
      rcases Finset.mem_map.mp hmem with ⟨q, hqW, hqeq⟩
      have : q = p.2 := Subtype.ext hqeq
      exact hp.1.2 (this ▸ hqW)
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hq
    rcases Finset.mem_map.mp hq.1.1 with ⟨a, haW, haeq⟩
    refine ⟨(a, ⟨q.2, hq.1.2.1⟩), ?_, Prod.ext haeq rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Digraph.induce_adj]
    refine ⟨⟨haW, ?_⟩, ?_⟩
    · intro hmem
      exact hq.1.2.2 (Finset.mem_map.mpr ⟨⟨q.2, hq.1.2.1⟩, hmem, rfl⟩)
    · change a.1 = q.1 at haeq
      rw [haeq]
      exact hq.2

/-- A valid descending chain of length `t` in the iterative expander-finding procedure. -/
private def IsValidChain {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (δ τ α : ℝ) (t : ℕ) (U : ℕ → Finset V) : Prop :=
  U 0 = Finset.univ ∧
  ∀ i < t,
    U (i + 1) ⊆ U i ∧
    (τ / 2) * (#(U i) : ℝ) ≤ (#(U (i + 1)) : ℝ) ∧
    (#(U (i + 1)) : ℝ) ≤ (1 - τ) * (#(U i) : ℝ) ∧
    (G.arcCountBetween (U (i + 1)) (Finset.univ \ U (i + 1)) : ℝ) ≤
      gammaSeq δ τ α (i + 1) * (Fintype.card V : ℝ) ^ 2

private lemma validChain_card_upper {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {δ τ α : ℝ} {t : ℕ} {U : ℕ → Finset V}
    (hτ2 : τ ≤ 1 / 2) (hU : IsValidChain G δ τ α t U) :
    ∀ i ≤ t, (#(U i) : ℝ) ≤ (1 - τ) ^ i * (Fintype.card V : ℝ) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp [hU.1]
  | succ i ih =>
    intro hi
    have hstep := hU.2 i (by omega)
    have hprev := ih (by omega)
    have h1τ : 0 ≤ 1 - τ := by linarith
    calc
      (#(U (i + 1)) : ℝ) ≤ (1 - τ) * (#(U i) : ℝ) := hstep.2.2.1
      _ ≤ (1 - τ) * ((1 - τ) ^ i * (Fintype.card V : ℝ)) :=
        mul_le_mul_of_nonneg_left hprev h1τ
      _ = (1 - τ) ^ (i + 1) * (Fintype.card V : ℝ) := by ring

end PrivateHelpers

public section

/-- Explicit positive expansion parameter `ν(δ, τ, α)` produced by the expander-finding lemma. -/
noncomputable def expanderFinderNu (δ τ α : ℝ) : ℝ :=
  (fun y : ℝ ↦ (y / 4) ^ 2)^[Nat.ceil (2 / (min τ (1 / 2) * α)) + 1]
    (min (min (min τ (1 / 2) * α ^ 2 / 16) ((min (δ / 2) (α / 4)) ^ 2)) (1 / 4)) / 4

private lemma expanderFinderNu_eq_stepBack (δ τ α : ℝ) :
    expanderFinderNu δ τ α = stepBack (expanderStepBound τ α) (expanderTopGamma δ τ α) / 4 := by
  rw [expanderFinderNu, stepBack_eq_iterate]
  rfl

/-- The expansion parameter `expanderFinderNu δ τ α` is strictly positive whenever `δ, τ, α > 0`. -/
theorem expanderFinderNu_pos {δ τ α : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hα : 0 < α) :
    0 < expanderFinderNu δ τ α := by
  rw [expanderFinderNu_eq_stepBack]
  exact div_pos (stepBack_pos (expanderTopGamma_pos hδ hτ hα) _) (by norm_num)

/-- One-step size lower bound from the proof of the expander-finding lemma: in a finite digraph
with minimum out-degree at least `α n`, if a set `U_curr` has size at least `(τ / 2) * #U_prev`
with `#U_prev ≥ α n / 2` and out-boundary at most `γ n²` for `γ ≤ τ α² / 16`, then
`#U_curr ≥ α n / 2`. -/
theorem claim_expander_set_size {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : Digraph V} {τ α γ : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (hdeg : α * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ))
    {U_prev U_curr : Finset V}
    (hprev : α * (Fintype.card V : ℝ) / 2 ≤ (#U_prev : ℝ))
    (hsize : (τ / 2) * (#U_prev : ℝ) ≤ (#U_curr : ℝ))
    (hγ : γ ≤ τ * α ^ 2 / 16)
    (hbd : (G.arcCountBetween U_curr (Finset.univ \ U_curr) : ℝ) ≤
      γ * (Fintype.card V : ℝ) ^ 2) :
    α * (Fintype.card V : ℝ) / 2 ≤ (#U_curr : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  by_contra hlt
  push Not at hlt
  have hlow : τ * α * n / 4 ≤ (#U_curr : ℝ) := by nlinarith
  have hdeg_all : ∀ u : V, α * n ≤ (G.outDegree u : ℝ) :=
    Digraph.real_le_minOutDegree_iff.mp hdeg
  have hsum : (#U_curr : ℝ) * (α * n) ≤ (∑ u ∈ U_curr, G.outDegree u : ℕ) := by
    rw [Nat.cast_sum]
    calc
      (#U_curr : ℝ) * (α * n) = ∑ _u ∈ U_curr, (α * n) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ U_curr, (G.outDegree u : ℝ) := Finset.sum_le_sum fun u _ ↦ hdeg_all u
  have hcut_nat := sum_outDegree_le_arcCountBetween_add_sq G U_curr
  have hcut : ((∑ u ∈ U_curr, G.outDegree u : ℕ) : ℝ) ≤
      (G.arcCountBetween U_curr (Finset.univ \ U_curr) : ℝ) + (#U_curr : ℝ) * (#U_curr : ℝ) := by
    exact_mod_cast hcut_nat
  have hbd_low : (#U_curr : ℝ) * (α * n / 2) ≤
      (G.arcCountBetween U_curr (Finset.univ \ U_curr) : ℝ) := by
    have hsq : (#U_curr : ℝ) * (#U_curr : ℝ) ≤ (#U_curr : ℝ) * (α * n / 2) := by
      have hnn : (0 : ℝ) ≤ (#U_curr : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_left (le_of_lt hlt) hnn
    linarith
  have hfinal : τ * α ^ 2 * n ^ 2 / 8 ≤ (G.arcCountBetween U_curr (Finset.univ \ U_curr) : ℝ) := by
    have hmul : (τ * α * n / 4) * (α * n / 2) ≤ (#U_curr : ℝ) * (α * n / 2) :=
      mul_le_mul_of_nonneg_right hlow (by positivity)
    linarith
  have hstrict : γ * n ^ 2 < τ * α ^ 2 * n ^ 2 / 8 := by
    have hpos : 0 < τ * α ^ 2 * n ^ 2 := by positivity
    nlinarith
  linarith

/-- Expander-finding lemma: for any `δ, τ, α > 0`, every finite nonempty digraph `G` on `V` with
minimum out-degree at least `α |V|` has a nonempty induced subdigraph `G' = G[U']` that is a
robust `(expanderFinderNu δ τ α, τ)`-out-expander with `deg^+_{G'}(v) ≥ deg^+_G(v) - δ |V|` for
all `v ∈ U'`. -/
theorem lemma_expander_finder {V : Type*} [Fintype V] [Nonempty V]
    {δ τ α : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hα : 0 < α)
    {G : Digraph V} (hdeg : α * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ)) :
    ∃ U' : Finset V, U'.Nonempty ∧
      IsRobustExtOutExpander (G.induce (U' : Set V)) (expanderFinderNu δ τ α) τ ∧
      ∀ v : (U' : Set V),
        (G.outDegree v.1 : ℝ) - δ * (Fintype.card V : ℝ) ≤
          ((G.induce (U' : Set V)).outDegree v : ℝ) := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  -- Trivial case: `τ > 1 / 2`, where the robust expander condition is vacuous on `U' = univ`.
  by_cases hτ2 : τ ≤ 1 / 2
  swap
  · push Not at hτ2
    refine ⟨Finset.univ, Finset.univ_nonempty, ?_, ?_⟩
    · rw [isRobustExtOutExpander_iff]
      intro W hlow hhigh
      have hcardU : (0 : ℝ) < (Fintype.card ((Finset.univ : Finset V) : Set V) : ℝ) := by
        have hEq : Fintype.card ((Finset.univ : Finset V) : Set V) = Fintype.card V :=
          (Fintype.card_coe (Finset.univ : Finset V)).trans Finset.card_univ
        rw [hEq]
        exact hn
      nlinarith
    · intro v
      have hdeg_eq : ((G.induce ((Finset.univ : Finset V) : Set V)).outDegree v : ℝ) =
          (G.outDegree v.1 : ℝ) := by
        rw [outDegree_induce_eq_ncard, Digraph.outDegree_eq_ncard]
        congr 2
        ext w
        simp
      rw [hdeg_eq]
      nlinarith
  -- Main case: `0 < τ ≤ 1 / 2`.
  have hminτ : min τ (1 / 2) = τ := min_eq_left hτ2
  set T := expanderStepBound τ α
  set ν := expanderFinderNu δ τ α
  have hν_pos : 0 < ν := expanderFinderNu_pos hδ hτ hα
  have hν_eq : ν = gammaSeq δ τ α 1 / 4 := by
    simp [ν, expanderFinderNu_eq_stepBack, gammaSeq]
  -- Every valid chain satisfies the Claim lower bound `#(U i) ≥ α n / 2` and therefore `t < T`.
  have hα_le_one : α ≤ 1 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h1 : α * n ≤ (G.outDegree v₀ : ℝ) := Digraph.real_le_minOutDegree_iff.mp hdeg v₀
    have h2 : (G.outDegree v₀ : ℝ) ≤ n := Nat.cast_le.mpr (outDegree_le_card G v₀)
    nlinarith
  have hclaim : ∀ {t : ℕ} {U : ℕ → Finset V},
      IsValidChain G δ τ α t U → ∀ i ≤ t, α * n / 2 ≤ (#(U i) : ℝ) := by
    intro t U hU i
    induction i with
    | zero =>
      intro _
      rw [hU.1, Finset.card_univ]
      nlinarith
    | succ i ih =>
      intro hi
      have hstep := hU.2 i (by omega)
      have hprev := ih (by omega)
      have hγ : gammaSeq δ τ α (i + 1) ≤ τ * α ^ 2 / 16 := by
        have h1 := gammaSeq_le_top hδ hτ hα (i + 1)
        have h2 := expanderTopGamma_le_claim δ τ α
        rw [hminτ] at h2
        exact le_trans h1 h2
      exact claim_expander_set_size hτ hα hdeg hprev hstep.2.1 hγ hstep.2.2.2
  have hlen_lt_T : ∀ {t : ℕ} {U : ℕ → Finset V}, IsValidChain G δ τ α t U → t < T := by
    intro t U hU
    by_contra hge
    push Not at hge
    have hlow := hclaim hU T hge
    have hhigh := validChain_card_upper hτ2 hU T hge
    have hpow := one_sub_pow_lt_half_alpha hτ hτ2 hα
    have hmul : (1 - τ) ^ T * n < (α / 2) * n := mul_lt_mul_of_pos_right hpow hn
    linarith
  -- Pick a valid chain `(t, U)` of maximum length `t < T`.
  set S_len : Finset ℕ := (Finset.range T).filter fun t ↦ ∃ U, IsValidChain G δ τ α t U
  have hT_pos : 0 < T := Nat.succ_pos _
  have h0_mem : 0 ∈ S_len := by
    simp only [S_len, Finset.mem_filter, Finset.mem_range]
    exact ⟨hT_pos, fun _ ↦ Finset.univ, rfl, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
  set t := S_len.max' ⟨0, h0_mem⟩
  have ht_mem : t ∈ S_len := Finset.max'_mem S_len ⟨0, h0_mem⟩
  simp only [S_len, Finset.mem_filter, Finset.mem_range] at ht_mem
  obtain ⟨ht_lt_T, U, hU⟩ := ht_mem
  have ht_max : ∀ W ⊆ U t,
      (τ / 2) * (#(U t) : ℝ) ≤ (#W : ℝ) →
      (#W : ℝ) ≤ (1 - τ) * (#(U t) : ℝ) →
      gammaSeq δ τ α (t + 1) * n ^ 2 < (G.arcCountBetween W (Finset.univ \ W) : ℝ) := by
    intro W hWU hWlow hWhigh
    by_contra hle
    push Not at hle
    let U' : ℕ → Finset V := fun j ↦ if j ≤ t then U j else W
    have hU' : IsValidChain G δ τ α (t + 1) U' := by
      refine ⟨by simp [U', hU.1], fun i hi ↦ ?_⟩
      by_cases hit : i < t
      · have h1 : i ≤ t := by omega
        have h2 : i + 1 ≤ t := by omega
        simpa [U', h1, h2] using hU.2 i hit
      · have hit_eq : i = t := by omega
        subst hit_eq
        have hnot : ¬ (t + 1 ≤ t) := by omega
        simpa [U', le_rfl, hnot] using ⟨hWU, hWlow, hWhigh, hle⟩
    have hlt_T' : t + 1 < T := hlen_lt_T hU'
    have hmem' : t + 1 ∈ S_len := by
      simp only [S_len, Finset.mem_filter, Finset.mem_range]
      exact ⟨hlt_T', U', hU'⟩
    have hle_max : t + 1 ≤ t := Finset.le_max' S_len (t + 1) hmem'
    omega
  -- Out-boundary of `U t` is bounded by `γ t * n ^ 2` (for both `t = 0` and `t ≥ 1`).
  have hUt_bd : (G.arcCountBetween (U t) (Finset.univ \ U t) : ℝ) ≤
      gammaSeq δ τ α t * n ^ 2 := by
    cases ht : t with
    | zero =>
      rw [hU.1, Finset.sdiff_self, Digraph.arcCountBetween_empty_right, Nat.cast_zero,
        gammaSeq_zero, zero_mul]
    | succ t' =>
      have hlt : t' < t := by omega
      exact (hU.2 t' hlt).2.2.2
  -- Define `U'` and `Y = U t \ U'`.
  set sγ : ℝ := Real.sqrt (gammaSeq δ τ α t)
  have hsγ_nn : 0 ≤ sγ := Real.sqrt_nonneg _
  have hsγ_le : sγ ≤ min (δ / 2) (α / 4) := sqrt_gammaSeq_le hδ hτ hα t
  set U' : Finset V := (U t).filter fun v ↦
    ((G.outNeighborSet v ∩ ((Finset.univ \ U t : Finset V) : Set V)).ncard : ℝ) ≤ sγ * n
  set Y : Finset V := U t \ U'
  have hU'_sub : U' ⊆ U t := Finset.filter_subset _ _
  have hY_sub : Y ⊆ U t := Finset.sdiff_subset
  have hcard_split : #U' + #Y = #(U t) := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hU'_sub
  -- Markov bound `#Y ≤ sγ * n`.
  have hY_card : (#Y : ℝ) ≤ sγ * n := by
    by_cases hs0 : sγ = 0
    · have hγ0 : gammaSeq δ τ α t = 0 := by
        have hsq := Real.sq_sqrt (gammaSeq_nonneg hδ hτ hα t)
        rw [← hsq]
        dsimp [sγ] at hs0
        rw [hs0, sq, zero_mul]
      have hbd0 : G.arcCountBetween (U t) (Finset.univ \ U t) = 0 := by
        have hle0 : (G.arcCountBetween (U t) (Finset.univ \ U t) : ℝ) ≤ 0 := by
          simpa [hγ0] using hUt_bd
        exact_mod_cast le_antisymm hle0 (Nat.cast_nonneg _)
      have hY_empty : Y = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        simp only [Y, U', Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hv
        have hgt := hv.2 hv.1
        rw [hs0, zero_mul] at hgt
        rw [Digraph.arcCountBetween_eq_sum_outNeighbor] at hbd0
        have hv0 : (G.outNeighborSet v ∩ ((Finset.univ \ U t : Finset V) : Set V)).ncard = 0 :=
          (Finset.sum_eq_zero_iff.mp hbd0) v hv.1
        rw [hv0, Nat.cast_zero] at hgt
        exact lt_irrefl 0 hgt
      simp [hY_empty, hs0]
    · have hs_pos : 0 < sγ := lt_of_le_of_ne hsγ_nn (Ne.symm hs0)
      have hmarkov : (#Y : ℝ) * (sγ * n) ≤
          (G.arcCountBetween (U t) (Finset.univ \ U t) : ℝ) := by
        rw [Digraph.arcCountBetween_eq_sum_outNeighbor, Nat.cast_sum]
        calc
          (#Y : ℝ) * (sγ * n) = ∑ _v ∈ Y, (sγ * n) := by
            simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ Y,
              ((G.outNeighborSet v ∩ ((Finset.univ \ U t : Finset V) : Set V)).ncard : ℝ) := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            simp only [Y, U', Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hv
            exact le_of_lt (hv.2 hv.1)
          _ ≤ ∑ v ∈ U t,
              ((G.outNeighborSet v ∩ ((Finset.univ \ U t : Finset V) : Set V)).ncard : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hY_sub fun _ _ _ ↦ Nat.cast_nonneg _
      have hsq : gammaSeq δ τ α t * n ^ 2 = (sγ * n) * (sγ * n) := by
        have h1 : sγ ^ 2 = gammaSeq δ τ α t := Real.sq_sqrt (gammaSeq_nonneg hδ hτ hα t)
        nlinarith
      have hprod_le : (#Y : ℝ) * (sγ * n) ≤ (sγ * n) * (sγ * n) := by linarith
      exact le_of_mul_le_mul_right hprod_le (mul_pos hs_pos hn)
  -- Size of `U'`: `#U' ≥ #(U t) / 2 ≥ α n / 4 > 0`.
  have hUt_low : α * n / 2 ≤ (#(U t) : ℝ) := hclaim hU t le_rfl
  have hY_le_half : (#Y : ℝ) ≤ (#(U t) : ℝ) / 2 := by
    have h1 : sγ ≤ α / 4 := le_trans hsγ_le (min_le_right _ _)
    have h2 : sγ * n ≤ (α / 4) * n := mul_le_mul_of_nonneg_right h1 (le_of_lt hn)
    linarith
  have hU'_half : (#(U t) : ℝ) / 2 ≤ (#U' : ℝ) := by
    have hcast : (#U' : ℝ) + (#Y : ℝ) = (#(U t) : ℝ) := by exact_mod_cast hcard_split
    linarith
  have hU'_nonempty : U'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hU'_half
    linarith [mul_pos hα hn]
  refine ⟨U', hU'_nonempty, ?_, ?_⟩
  · -- Verify A1: `IsRobustExtOutExpander (G.induce U') ν τ`.
    rw [isRobustExtOutExpander_iff]
    intro W hWlow hWhigh
    set W₀ : Finset V := W.map ⟨Subtype.val, Subtype.val_injective⟩
    have hW_card : #W₀ = #W := Finset.card_map _
    have hU'_card : Fintype.card (U' : Set V) = #U' := Fintype.card_coe U'
    rw [hU'_card] at hWlow hWhigh ⊢
    have hW₀_sub_U' : W₀ ⊆ U' := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      exact a.2
    have hW₀_sub_Ut : W₀ ⊆ U t := Subset.trans hW₀_sub_U' hU'_sub
    have hW₀_low : (τ / 2) * (#(U t) : ℝ) ≤ (#W₀ : ℝ) := by
      rw [hW_card]
      have hmul : (τ / 2) * (#(U t) : ℝ) ≤ τ * (#U' : ℝ) := by
        have h1 : (#(U t) : ℝ) / 2 ≤ (#U' : ℝ) := hU'_half
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hτ)
        linarith
      exact le_trans hmul hWlow
    have hW₀_high : (#W₀ : ℝ) ≤ (1 - τ) * (#(U t) : ℝ) := by
      rw [hW_card]
      have hle : (#U' : ℝ) ≤ (#(U t) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hU'_sub)
      have hmul : (1 - τ) * (#U' : ℝ) ≤ (1 - τ) * (#(U t) : ℝ) :=
        mul_le_mul_of_nonneg_left hle (by linarith)
      exact le_trans hWhigh hmul
    have hcut_gt : gammaSeq δ τ α (t + 1) * n ^ 2 <
        (G.arcCountBetween W₀ (Finset.univ \ W₀) : ℝ) :=
      ht_max W₀ hW₀_sub_Ut hW₀_low hW₀_high
    -- Split `univ \ W₀ ⊆ (U' \ W₀) ∪ Y ∪ (univ \ U t)`.
    have hpart : Finset.univ \ W₀ ⊆ (U' \ W₀) ∪ Y ∪ (Finset.univ \ U t) := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
      by_cases hxUt : x ∈ U t
      · by_cases hxU' : x ∈ U'
        · exact Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxU', hx⟩))
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxUt, hxU'⟩))
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxUt⟩)
    have hsplit_nat : G.arcCountBetween W₀ (Finset.univ \ W₀) ≤
        G.arcCountBetween W₀ (U' \ W₀) + G.arcCountBetween W₀ Y +
          G.arcCountBetween W₀ (Finset.univ \ U t) := by
      calc
        G.arcCountBetween W₀ (Finset.univ \ W₀) ≤
            G.arcCountBetween W₀ ((U' \ W₀) ∪ Y ∪ (Finset.univ \ U t)) :=
          G.arcCountBetween_mono_right W₀ hpart
        _ ≤ G.arcCountBetween W₀ ((U' \ W₀) ∪ Y) + G.arcCountBetween W₀ (Finset.univ \ U t) :=
          arcCountBetween_union_right_le G W₀ _ _
        _ ≤ G.arcCountBetween W₀ (U' \ W₀) + G.arcCountBetween W₀ Y +
              G.arcCountBetween W₀ (Finset.univ \ U t) :=
          Nat.add_le_add_right (arcCountBetween_union_right_le G W₀ _ _) _
    have hsplit : (G.arcCountBetween W₀ (Finset.univ \ W₀) : ℝ) ≤
        (G.arcCountBetween W₀ (U' \ W₀) : ℝ) + (G.arcCountBetween W₀ Y : ℝ) +
          (G.arcCountBetween W₀ (Finset.univ \ U t) : ℝ) := by
      exact_mod_cast hsplit_nat
    have hterm_out : (G.arcCountBetween W₀ (Finset.univ \ U t) : ℝ) ≤
        gammaSeq δ τ α t * n ^ 2 := by
      have h1 : G.arcCountBetween W₀ (Finset.univ \ U t) ≤
          G.arcCountBetween (U t) (Finset.univ \ U t) :=
        G.arcCountBetween_mono_left hW₀_sub_Ut _
      exact le_trans (Nat.cast_le.mpr h1) hUt_bd
    have hterm_Y : (G.arcCountBetween W₀ Y : ℝ) ≤ sγ * n ^ 2 := by
      have h1 : (G.arcCountBetween W₀ Y : ℝ) ≤ (#W₀ : ℝ) * (#Y : ℝ) := by
        exact_mod_cast arcCountBetween_le_mul G W₀ Y
      have h2 : (#W₀ : ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_univ W₀)
      calc
        (G.arcCountBetween W₀ Y : ℝ) ≤ (#W₀ : ℝ) * (#Y : ℝ) := h1
        _ ≤ n * (sγ * n) := mul_le_mul h2 hY_card (Nat.cast_nonneg _) (le_of_lt hn)
        _ = sγ * n ^ 2 := by ring
    have hstep_γ := gammaSeq_step hδ hτ hα (le_of_lt ht_lt_T)
    have hγ1_le : gammaSeq δ τ α 1 ≤ gammaSeq δ τ α (t + 1) :=
      gammaSeq_one_le hδ hτ hα (by omega) (by omega)
    have hind_gt : 2 * ν * n ^ 2 <
        ((G.induce (U' : Set V)).arcCountBetween W (Finset.univ \ W) : ℝ) := by
      rw [arcCountBetween_induce_eq G U' W]
      have hn2 : 0 ≤ n ^ 2 := sq_nonneg n
      have hstep_mul : (gammaSeq δ τ α t + sγ) * n ^ 2 ≤
          (gammaSeq δ τ α (t + 1) / 2) * n ^ 2 :=
        mul_le_mul_of_nonneg_right hstep_γ hn2
      have h1 : (gammaSeq δ τ α (t + 1) / 2) * n ^ 2 <
          (G.arcCountBetween W₀ (U' \ W₀) : ℝ) := by
        linarith
      have h2 : 2 * ν * n ^ 2 ≤ (gammaSeq δ τ α (t + 1) / 2) * n ^ 2 := by
        rw [hν_eq]
        have h3 : 2 * (gammaSeq δ τ α 1 / 4) ≤ gammaSeq δ τ α (t + 1) / 2 := by linarith
        have h4 := mul_le_mul_of_nonneg_right h3 hn2
        linarith
      linarith
    -- Double-count arcs into `univ \ W` via `S_rob = RN^+_{ν, G'}(W) \ W`.
    set G' := G.induce (U' : Set V)
    set S_rob : Finset (U' : Set V) := G'.robustOutNeighborhood ν W \ W
    set R_non : Finset (U' : Set V) := (Finset.univ \ W) \ S_rob
    have hSR_disj : Disjoint S_rob R_non := disjoint_sdiff_self_right
    have hSR_union : S_rob ∪ R_non = Finset.univ \ W := by
      apply Finset.union_sdiff_of_subset
      intro x hx
      simp only [S_rob, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    have hsum_in : (G'.arcCountBetween W (Finset.univ \ W) : ℝ) ≤
        (#S_rob : ℝ) * n + (#R_non : ℝ) * (ν * n) := by
      rw [Digraph.arcCountBetween_eq_sum_inNeighbor, ← hSR_union,
        Finset.sum_union hSR_disj, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
      have hU'_le_n : (#U' : ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_univ U')
      have hS_bound :
          ∑ u ∈ S_rob, ((G'.inNeighborSet u ∩ (W : Set (U' : Set V))).ncard : ℝ) ≤
            (#S_rob : ℝ) * n := by
        calc
          ∑ u ∈ S_rob, ((G'.inNeighborSet u ∩ (W : Set (U' : Set V))).ncard : ℝ) ≤
              ∑ _u ∈ S_rob, n := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            have h1 : (G'.inNeighborSet u ∩ (W : Set (U' : Set V))).ncard ≤ #W := by
              calc
                (G'.inNeighborSet u ∩ (W : Set (U' : Set V))).ncard ≤
                    (W : Set (U' : Set V)).ncard :=
                  Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
                _ = #W := Set.ncard_coe_finset W
            have h2 : (#W : ℝ) ≤ (#U' : ℝ) := by
              rw [← hU'_card]
              exact Nat.cast_le.mpr (Finset.card_le_univ W)
            exact le_trans (Nat.cast_le.mpr h1) (le_trans h2 hU'_le_n)
          _ = (#S_rob : ℝ) * n := by simp [Finset.sum_const, nsmul_eq_mul]
      have hR_bound :
          ∑ u ∈ R_non, ((G'.inNeighborSet u ∩ (W : Set (U' : Set V))).ncard : ℝ) ≤
            (#R_non : ℝ) * (ν * n) := by
        calc
          ∑ u ∈ R_non, ((G'.inNeighborSet u ∩ (W : Set (U' : Set V))).ncard : ℝ) ≤
              ∑ _u ∈ R_non, (ν * n) := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            have hnot : u ∉ G'.robustOutNeighborhood ν W := by
              intro hmem
              simp only [R_non, S_rob, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu
              exact hu.2 ⟨hmem, hu.1⟩
            rw [Digraph.mem_robustOutNeighborhood_iff, hU'_card, not_le] at hnot
            exact le_trans (le_of_lt hnot) (mul_le_mul_of_nonneg_left hU'_le_n (le_of_lt hν_pos))
          _ = (#R_non : ℝ) * (ν * n) := by simp [Finset.sum_const, nsmul_eq_mul]
      linarith
    have hR_le_n : (#R_non : ℝ) ≤ n := by
      have h1 : #R_non ≤ Fintype.card (U' : Set V) := Finset.card_le_univ R_non
      rw [hU'_card] at h1
      exact Nat.cast_le.mpr (le_trans h1 (Finset.card_le_univ U'))
    have hS_gt : ν * n < (#S_rob : ℝ) := by
      have h2 : (#R_non : ℝ) * (ν * n) ≤ n * (ν * n) :=
        mul_le_mul_of_nonneg_right hR_le_n (by positivity)
      have hsq : n ^ 2 = n * n := sq n
      have h3 : (ν * n) * n < (#S_rob : ℝ) * n := by linarith
      exact lt_of_mul_lt_mul_right h3 (le_of_lt hn)
    have hS_ncard : ((G'.robustOutNeighborhood ν W : Set (U' : Set V)) \
        (W : Set (U' : Set V))).ncard = #S_rob := by
      rw [← Finset.coe_sdiff, Set.ncard_coe_finset]
    rw [hS_ncard]
    have hU'_le_n : (#U' : ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_univ U')
    have h1 : ν * (#U' : ℝ) ≤ ν * n := mul_le_mul_of_nonneg_left hU'_le_n (le_of_lt hν_pos)
    linarith
  · -- Verify A2: `deg^+_{G'}(v) ≥ deg^+_G(v) - δ n` for every `v ∈ U'`.
    intro v
    rw [outDegree_induce_eq_ncard, Digraph.outDegree_eq_ncard]
    have hv_filt : ((G.outNeighborSet v.1 ∩
        ((Finset.univ \ U t : Finset V) : Set V)).ncard : ℝ) ≤ sγ * n :=
      (Finset.mem_filter.mp v.2).2
    have hsub : G.outNeighborSet v.1 ⊆
        (G.outNeighborSet v.1 ∩ (U' : Set V)) ∪
        ((Y : Set V) ∪ (G.outNeighborSet v.1 ∩ ((Finset.univ \ U t : Finset V) : Set V))) := by
      intro w hw
      by_cases hwUt : w ∈ U t
      · by_cases hwU' : w ∈ U'
        · exact Or.inl ⟨hw, hwU'⟩
        · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hwUt, hwU'⟩))
      · exact Or.inr (Or.inr ⟨hw, by simp [hwUt]⟩)
    have hdeg_le : (G.outNeighborSet v.1).ncard ≤
        (G.outNeighborSet v.1 ∩ (U' : Set V)).ncard + #Y +
          (G.outNeighborSet v.1 ∩ ((Finset.univ \ U t : Finset V) : Set V)).ncard := by
      calc
        (G.outNeighborSet v.1).ncard ≤
            ((G.outNeighborSet v.1 ∩ (U' : Set V)) ∪
              ((Y : Set V) ∪
                (G.outNeighborSet v.1 ∩ ((Finset.univ \ U t : Finset V) : Set V)))).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ (G.outNeighborSet v.1 ∩ (U' : Set V)).ncard +
            ((Y : Set V) ∪
              (G.outNeighborSet v.1 ∩ ((Finset.univ \ U t : Finset V) : Set V))).ncard :=
          Set.ncard_union_le _ _
        _ ≤ (G.outNeighborSet v.1 ∩ (U' : Set V)).ncard +
            ((Y : Set V).ncard +
              (G.outNeighborSet v.1 ∩ ((Finset.univ \ U t : Finset V) : Set V)).ncard) :=
          Nat.add_le_add_left (Set.ncard_union_le _ _) _
        _ = (G.outNeighborSet v.1 ∩ (U' : Set V)).ncard + #Y +
            (G.outNeighborSet v.1 ∩ ((Finset.univ \ U t : Finset V) : Set V)).ncard := by
          rw [Set.ncard_coe_finset, Nat.add_assoc]
    have hdeg_leR : ((G.outNeighborSet v.1).ncard : ℝ) ≤
        ((G.outNeighborSet v.1 ∩ (U' : Set V)).ncard : ℝ) + (#Y : ℝ) +
          ((G.outNeighborSet v.1 ∩ ((Finset.univ \ U t : Finset V) : Set V)).ncard : ℝ) := by
      exact_mod_cast hdeg_le
    have h2sγ : 2 * sγ ≤ δ := by
      have h1 : sγ ≤ δ / 2 := le_trans hsγ_le (min_le_left _ _)
      linarith
    have h2sγn : 2 * sγ * n ≤ δ * n := mul_le_mul_of_nonneg_right h2sγ (le_of_lt hn)
    linarith

end

end Papers.arxiv_2609_06706

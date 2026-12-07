module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, "A tight
   1/3-approximation algorithm and fully polynomial-time approximation schemes for the Colored
   Knapsack Problem", arXiv:2609.17713 (v1), https://arxiv.org/abs/2609.17713v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17713.Defs
public import Papers.arxiv_2609_17713.StepModel
public import Papers.arxiv_2609_17713.DualQ
public import Papers.arxiv_2609_17713.LPSolver1D

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Dual Objective, 1D Coercivity, and Convex Region Primitives

Provides the rational 2D Lagrangian dual objective `dualObj2D` / `evalObj2D`, 1D `DualQ` coercivity
lemmas connecting boundedness below to `prepTerms1D` slopes, and the step-counted 2D polyhedron
`Region2D` with cut insertion, interval intersection, and affine-cell minimization.
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

/-! ### 2D Dual Objective over `ℚ` and `DualQ` -/

/-- Rational 2D Lagrangian dual objective for fixed color `cStar`:
`b * u + v + ∑ i, max 0 (p_i - w_i * u - s_i * v)`. -/
@[expose] def ColoredKnapsack.dualObj2D {n m : ℕ} (I : ColoredKnapsack n m)
    (cStar : Fin m) (u v : ℚ) : ℚ :=
  (I.capacity : ℚ) * u + v +
    ∑ i : Fin n, max 0
      ((I.profit i : ℚ) - (I.weight i : ℚ) * u -
        (if I.color i = cStar then (1 : ℚ) else -1) * v)

theorem ColoredKnapsack.dualObj2D_def {n m : ℕ} (I : ColoredKnapsack n m)
    (cStar : Fin m) (u v : ℚ) :
    I.dualObj2D cStar u v =
      (I.capacity : ℚ) * u + v +
        ∑ i : Fin n, max 0
          ((I.profit i : ℚ) - (I.weight i : ℚ) * u -
            (if I.color i = cStar then (1 : ℚ) else -1) * v) := rfl

/-- Parameterized 2D piecewise-linear dual objective over `(p, w, s)` triples. -/
@[expose] def evalObj2D (cConst cU cV : ℚ) (terms : List (ℚ × ℚ × ℚ)) (u v : ℚ) : ℚ :=
  cConst + cU * u + cV * v +
    (terms.map fun t ↦ max 0 (t.1 - t.2.1 * u - t.2.2 * v)).sum

theorem evalObj2D_def (cConst cU cV : ℚ) (terms : List (ℚ × ℚ × ℚ)) (u v : ℚ) :
    evalObj2D cConst cU cV terms u v =
      cConst + cU * u + cV * v +
        (terms.map fun t ↦ max 0 (t.1 - t.2.1 * u - t.2.2 * v)).sum := rfl

/-- Exact `DualQ` evaluation of `evalObj2D` at `(u, v)`. -/
@[expose] def evalObj2DDQ (cConst cU cV : ℚ) (terms : List (ℚ × ℚ × ℚ))
    (u v : DualQ) : DualQ :=
  ⟨cConst, 0⟩ + DualQ.scale cU u + DualQ.scale cV v +
    (terms.map fun t ↦
      max 0 (⟨t.1, 0⟩ - DualQ.scale t.2.1 u - DualQ.scale t.2.2 v)).foldl (· + ·) 0

theorem evalObj2DDQ_def (cConst cU cV : ℚ) (terms : List (ℚ × ℚ × ℚ)) (u v : DualQ) :
    evalObj2DDQ cConst cU cV terms u v =
      ⟨cConst, 0⟩ + DualQ.scale cU u + DualQ.scale cV v +
        (terms.map fun t ↦
          max 0 (⟨t.1, 0⟩ - DualQ.scale t.2.1 u - DualQ.scale t.2.2 v)).foldl (· + ·) 0 := rfl

private lemma foldl_add_eval (δ : ℚ) (init : DualQ) :
    ∀ l : List DualQ,
      DualQ.eval δ (l.foldl (· + ·) init) =
        DualQ.eval δ init + (l.map (DualQ.eval δ)).sum := by
  intro l
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, DualQ.eval_add]
      ring

private lemma eval_max_zero_eq (δ : ℚ) {a : DualQ}
    (hpres : 0 ≤ a ↔ 0 ≤ DualQ.eval δ a) :
    DualQ.eval δ (max 0 a) = max 0 (DualQ.eval δ a) := by
  by_cases ha : (0 : DualQ) ≤ a
  · have ha' : 0 ≤ DualQ.eval δ a := hpres.mp ha
    rw [max_eq_right ha, max_eq_right ha']
  · have ha' : ¬ 0 ≤ DualQ.eval δ a := fun h ↦ ha (hpres.mpr h)
    rw [max_eq_left (le_of_not_ge ha), max_eq_left (le_of_not_ge ha'), DualQ.eval_zero]

private lemma foldl_add_dq_val (l : List DualQ) :
    (l.foldl (· + ·) 0).val = (l.map DualQ.val).sum := by
  have h : l.map (DualQ.eval 0) = l.map DualQ.val := by
    apply List.map_congr_left
    intro x _
    simp [DualQ.eval_def]
  have he := foldl_add_eval 0 0 l
  simp only [DualQ.eval_zero, zero_add, h] at he
  simpa [DualQ.eval_def] using he

theorem evalObj2DDQ_val (cConst cU cV : ℚ) (terms : List (ℚ × ℚ × ℚ))
    (u v : ℚ) :
    (evalObj2DDQ cConst cU cV terms ⟨u, 0⟩ ⟨v, 0⟩).val =
      evalObj2D cConst cU cV terms u v := by
  simp only [evalObj2DDQ, evalObj2D, DualQ.add_val, DualQ.scale_val, foldl_add_dq_val]
  congr 1
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  have hsub : (⟨t.1, 0⟩ - DualQ.scale t.2.1 ⟨u, 0⟩ - DualQ.scale t.2.2 ⟨v, 0⟩ : DualQ) =
      ⟨t.1 - t.2.1 * u - t.2.2 * v, 0⟩ := by
    ext <;> simp
  dsimp only [Function.comp_def]
  rw [hsub]
  by_cases h : 0 ≤ t.1 - t.2.1 * u - t.2.2 * v
  · have hdq : (0 : DualQ) ≤ ⟨t.1 - t.2.1 * u - t.2.2 * v, 0⟩ := by
      simp only [DualQ.le_def, DualQ.zero_val, DualQ.zero_eps]
      rcases eq_or_lt_of_le h with heq | hlt
      · exact Or.inr ⟨heq, le_rfl⟩
      · exact Or.inl hlt
    rw [max_eq_right hdq, max_eq_right h]
  · have hdq : ¬ (0 : DualQ) ≤ ⟨t.1 - t.2.1 * u - t.2.2 * v, 0⟩ := by
      simp only [DualQ.le_def, DualQ.zero_val, DualQ.zero_eps]
      rintro (hlt | ⟨heq, _⟩) <;> linarith
    rw [max_eq_left (le_of_not_ge hdq), max_eq_left (le_of_not_ge h)]
    rfl

theorem evalObj2DDQ_eval (cConst cU cV : ℚ) (terms : List (ℚ × ℚ × ℚ))
    (u v : DualQ) :
    ∃ δ₀ : ℚ, 0 < δ₀ ∧ ∀ δ : ℚ, 0 < δ → δ < δ₀ →
      DualQ.eval δ (evalObj2DDQ cConst cU cV terms u v) =
        evalObj2D cConst cU cV terms (DualQ.eval δ u) (DualQ.eval δ v) := by
  let pairs : List (DualQ × DualQ) :=
    terms.map fun t ↦ (0, ⟨t.1, 0⟩ - DualQ.scale t.2.1 u - DualQ.scale t.2.2 v)
  obtain ⟨δ₀, hδ₀, hpres⟩ := DualQ.exists_pos_eval_iff pairs
  refine ⟨δ₀, hδ₀, fun δ hpos hlt ↦ ?_⟩
  simp only [evalObj2DDQ, evalObj2D, DualQ.eval_add, DualQ.eval_scale,
    foldl_add_eval, DualQ.eval_zero, zero_add]
  have hev0 : DualQ.eval δ ⟨cConst, 0⟩ = cConst := by simp [DualQ.eval_def]
  rw [hev0]
  congr 1
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro t ht
  have hp := hpres δ hpos hlt (0, ⟨t.1, 0⟩ - DualQ.scale t.2.1 u - DualQ.scale t.2.2 v)
    (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hmax := eval_max_zero_eq δ (a := ⟨t.1, 0⟩ - DualQ.scale t.2.1 u - DualQ.scale t.2.2 v)
    (by simpa [DualQ.eval_zero] using hp.2)
  simp only [Function.comp_apply, DualQ.eval_sub, DualQ.eval_scale] at hmax ⊢
  have hevt : DualQ.eval δ ⟨t.1, 0⟩ = t.1 := by simp [DualQ.eval_def]
  rwa [hevt] at hmax

/-- Canonical initial term list `(p_i, w_i, s_i)` for `I.dualObj2D cStar`. -/
@[expose] def ColoredKnapsack.dualInitTerms {n m : ℕ} (I : ColoredKnapsack n m)
    (cStar : Fin m) : List (ℚ × ℚ × ℚ) :=
  (List.finRange n).map fun i ↦
    ((I.profit i : ℚ), (I.weight i : ℚ), if I.color i = cStar then (1 : ℚ) else -1)

theorem ColoredKnapsack.dualInitTerms_length {n m : ℕ} (I : ColoredKnapsack n m)
    (cStar : Fin m) : (I.dualInitTerms cStar).length = n := by
  change ((List.finRange n).map fun i ↦
    ((I.profit i : ℚ), (I.weight i : ℚ), if I.color i = cStar then (1 : ℚ) else -1)).length = n
  simp

theorem ColoredKnapsack.dualInitTerms_mem {n m : ℕ} (I : ColoredKnapsack n m)
    (cStar : Fin m) {t : ℚ × ℚ × ℚ} (ht : t ∈ I.dualInitTerms cStar) :
    0 < t.2.1 ∧ (t.2.2 = 1 ∨ t.2.2 = -1) := by
  rw [dualInitTerms, List.mem_map] at ht
  rcases ht with ⟨i, _, rfl⟩
  dsimp only
  refine ⟨by exact_mod_cast I.weight_pos i, ?_⟩
  split_ifs <;> simp

private lemma list_map_sum_eq_finset_sum {α : Type*} [DecidableEq α] (f : α → ℚ) :
    ∀ l : List α, l.Nodup → (l.map f).sum = ∑ i ∈ l.toFinset, f i
  | [], _ => by simp
  | a :: as, hnd => by
      simp only [List.nodup_cons] at hnd
      have ha : a ∉ as.toFinset := by simpa using hnd.1
      simp [List.toFinset_cons, Finset.sum_insert ha, list_map_sum_eq_finset_sum f as hnd.2]

theorem ColoredKnapsack.dualObj2D_eq_evalObj2D {n m : ℕ} (I : ColoredKnapsack n m)
    (cStar : Fin m) (u v : ℚ) :
    I.dualObj2D cStar u v =
      evalObj2D 0 (I.capacity : ℚ) 1 (I.dualInitTerms cStar) u v := by
  simp only [dualObj2D, evalObj2D, dualInitTerms, List.map_map, zero_add, one_mul]
  have heq : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext i; simp
  have hs := list_map_sum_eq_finset_sum (fun i : Fin n ↦ max 0 ((I.profit i : ℚ) -
    (I.weight i : ℚ) * u - (if I.color i = cStar then (1 : ℚ) else -1) * v))
    (List.finRange n) (List.nodup_finRange n)
  rw [heq] at hs
  dsimp only [Function.comp_def]
  rw [hs]

/-! ### 1D Coercivity and 2D-to-1D Line Restrictions -/

private lemma evalBps1D_tail_eq (s0 : ℚ) (bps : List (DualQ × ℚ)) :
    ∃ (cLo cHi xLo xHi : DualQ),
      (∀ x : DualQ, x ≤ xLo → evalBps1D s0 bps x = cLo + DualQ.scale s0 x) ∧
      (∀ x : DualQ, xHi ≤ x →
        evalBps1D s0 bps x = cHi + DualQ.scale (s0 + sumW bps) x) := by
  induction bps with
  | nil =>
      refine ⟨0, 0, 0, 0, fun x _ ↦ ?_, fun x _ ↦ ?_⟩ <;>
        simp [evalBps1D_def, sumW_def, DualQ.zero_add, DualQ.add_zero]
  | cons p ps ih =>
      obtain ⟨cLo, cHi, xLo, xHi, hLo, hHi⟩ := ih
      refine ⟨cLo, cHi - DualQ.scale p.2 p.1, min p.1 xLo, max p.1 xHi, fun x hx ↦ ?_,
        fun x hx ↦ ?_⟩
      · have hp : x ≤ p.1 := le_trans hx (min_le_left _ _)
        have hps : x ≤ xLo := le_trans hx (min_le_right _ _)
        have hsub : x - p.1 ≤ 0 := by
          rcases hp with h | ⟨h1, h2⟩
          · exact Or.inl (by simp; linarith)
          · exact Or.inr ⟨by simp [h1], by simp; linarith⟩
        simp only [evalBps1D_def, List.map_cons, foldl_add_cons, max_eq_left hsub,
          DualQ.scale_zero, DualQ.zero_add]
        exact hLo x hps
      · have hp : p.1 ≤ x := le_trans (le_max_left _ _) hx
        have hps : xHi ≤ x := le_trans (le_max_right _ _) hx
        have hsub : 0 ≤ x - p.1 := by
          rcases hp with h | ⟨h1, h2⟩
          · exact Or.inl (by simp; linarith)
          · exact Or.inr ⟨by simp [h1.symm], by simp; linarith⟩
        have hps_eq := hHi x hps
        have hadd : evalBps1D s0 (p :: ps) x = DualQ.scale p.2 (x - p.1) + evalBps1D s0 ps x := by
          simp only [evalBps1D_def, List.map_cons, foldl_add_cons, max_eq_right hsub]
          ext <;> simp <;> ring
        rw [hadd, hps_eq]
        simp only [sumW_def, List.map_cons, List.sum_cons]
        ext <;> simp <;> ring

theorem evalObj1D_coercive_lo_of_bdd (c : ℚ) (terms : List (DualQ × ℚ)) (lb : ℚ)
    (hbdd : ∃ x₀ : ℚ, ∀ x : ℚ, x ≤ x₀ → lb ≤ (evalObj1D c terms ⟨x, 0⟩).val) :
    (prepTerms1D c terms).val.2.1 ≤ 0 := by
  have hspec := prepTerms1D_spec c terms
  rcases hprep : (prepTerms1D c terms).val with ⟨const0, s0, bps⟩
  simp only [hprep] at hspec ⊢
  obtain ⟨_, _, heval⟩ := hspec
  obtain ⟨cLo, _, xLo, _, hLo, _⟩ := evalBps1D_tail_eq s0 bps
  obtain ⟨x₀, hx₀⟩ := hbdd
  by_contra hpos
  have hs0_pos : 0 < s0 := lt_of_not_ge hpos
  let x : ℚ := min (min x₀ xLo.val - 1) ((lb - const0.val - cLo.val - 1) / s0)
  have hx_le : x ≤ x₀ := le_trans (min_le_left _ _) (by linarith [min_le_left x₀ xLo.val])
  have hx_dq : (⟨x, 0⟩ : DualQ) ≤ xLo := Or.inl (by
    change x < xLo.val
    calc x ≤ min x₀ xLo.val - 1 := min_le_left _ _
      _ < xLo.val := by linarith [min_le_right x₀ xLo.val])
  have h1 := hx₀ x hx_le
  have h2 := congrArg DualQ.val (heval ⟨x, 0⟩)
  have h3 := congrArg DualQ.val (hLo ⟨x, 0⟩ hx_dq)
  simp only [DualQ.add_val, DualQ.scale_val] at h2 h3
  have hx_rhs : x ≤ (lb - const0.val - cLo.val - 1) / s0 := min_le_right _ _
  have hmul : s0 * x ≤ lb - const0.val - cLo.val - 1 := (le_div_iff₀' hs0_pos).mp hx_rhs
  linarith

theorem evalObj1D_coercive_hi_of_bdd (c : ℚ) (terms : List (DualQ × ℚ)) (lb : ℚ)
    (hbdd : ∃ x₀ : ℚ, ∀ x : ℚ, x₀ ≤ x → lb ≤ (evalObj1D c terms ⟨x, 0⟩).val) :
    0 ≤ (prepTerms1D c terms).val.2.1 + sumW (prepTerms1D c terms).val.2.2 := by
  have hspec := prepTerms1D_spec c terms
  rcases hprep : (prepTerms1D c terms).val with ⟨const0, s0, bps⟩
  simp only [hprep] at hspec ⊢
  obtain ⟨_, _, heval⟩ := hspec
  obtain ⟨_, cHi, _, xHi, _, hHi⟩ := evalBps1D_tail_eq s0 bps
  obtain ⟨x₀, hx₀⟩ := hbdd
  by_contra hneg
  have hslope_neg : s0 + sumW bps < 0 := lt_of_not_ge hneg
  let x : ℚ := max (max x₀ xHi.val + 1) ((lb - const0.val - cHi.val - 1) / (s0 + sumW bps))
  have hx_le : x₀ ≤ x := le_trans (by linarith [le_max_left x₀ xHi.val]) (le_max_left _ _)
  have hx_dq : xHi ≤ (⟨x, 0⟩ : DualQ) := Or.inl (by
    change xHi.val < x
    calc xHi.val < max x₀ xHi.val + 1 := by linarith [le_max_right x₀ xHi.val]
      _ ≤ x := le_max_left _ _)
  have h1 := hx₀ x hx_le
  have h2 := congrArg DualQ.val (heval ⟨x, 0⟩)
  have h3 := congrArg DualQ.val (hHi ⟨x, 0⟩ hx_dq)
  simp only [DualQ.add_val, DualQ.scale_val] at h2 h3
  have hx_rhs : (lb - const0.val - cHi.val - 1) / (s0 + sumW bps) ≤ x := le_max_right _ _
  have hmul : (s0 + sumW bps) * x ≤ lb - const0.val - cHi.val - 1 := by
    have hp : 0 < -(s0 + sumW bps) := neg_pos.mpr hslope_neg
    have h4 : (-(lb - const0.val - cHi.val - 1)) / (-(s0 + sumW bps)) ≤ x := by
      rw [neg_div_neg_eq]; exact hx_rhs
    have h5 := (div_le_iff₀' hp).mp h4
    linarith
  linarith

/-- Restriction of `evalObj2DDQ cConst cU cV terms u v` to fixed `u : DualQ` as a 1D objective
in `v`. -/
@[expose] def vertSliceTerms (terms : List (ℚ × ℚ × ℚ)) (u : DualQ) : List (DualQ × ℚ) :=
  terms.map fun t ↦ (⟨t.1, 0⟩ - DualQ.scale t.2.1 u, t.2.2)

theorem vertSliceTerms_def (terms : List (ℚ × ℚ × ℚ)) (u : DualQ) :
    vertSliceTerms terms u = terms.map fun t ↦ (⟨t.1, 0⟩ - DualQ.scale t.2.1 u, t.2.2) := rfl

theorem evalObj2DDQ_vert_eq (cConst cU cV : ℚ) (terms : List (ℚ × ℚ × ℚ)) (u v : DualQ) :
    evalObj2DDQ cConst cU cV terms u v =
      (⟨cConst, 0⟩ + DualQ.scale cU u) +
        evalObj1D cV (vertSliceTerms terms u) v := by
  simp only [evalObj2DDQ, evalObj1D_def, vertSliceTerms, List.map_map, Function.comp_def]
  have heq : (⟨cConst, 0⟩ + DualQ.scale cU u + DualQ.scale cV v : DualQ) =
      (⟨cConst, 0⟩ + DualQ.scale cU u) + DualQ.scale cV v := rfl
  ext <;> simp <;> ring

/-- Restriction of `evalObj2DDQ cConst cU cV terms u (α u + γ)` to the line `v = α u + γ`. -/
@[expose] def lineSliceTerms (terms : List (ℚ × ℚ × ℚ)) (α : ℚ) (γ : DualQ) :
    List (DualQ × ℚ) :=
  terms.map fun t ↦ (⟨t.1, 0⟩ - DualQ.scale t.2.2 γ, t.2.1 + t.2.2 * α)

theorem lineSliceTerms_def (terms : List (ℚ × ℚ × ℚ)) (α : ℚ) (γ : DualQ) :
    lineSliceTerms terms α γ =
      terms.map fun t ↦ (⟨t.1, 0⟩ - DualQ.scale t.2.2 γ, t.2.1 + t.2.2 * α) := rfl

theorem evalObj2DDQ_line_eq (cConst cU cV : ℚ) (terms : List (ℚ × ℚ × ℚ))
    (α : ℚ) (γ u : DualQ) :
    evalObj2DDQ cConst cU cV terms u (DualQ.scale α u + γ) =
      (⟨cConst, 0⟩ + DualQ.scale cV γ) +
        evalObj1D (cU + cV * α) (lineSliceTerms terms α γ) u := by
  simp only [evalObj2DDQ, evalObj1D_def, lineSliceTerms, List.map_map, Function.comp_def]
  have hterms :
      (terms.map fun t ↦ max 0 (⟨t.1, 0⟩ - DualQ.scale t.2.1 u -
        DualQ.scale t.2.2 (DualQ.scale α u + γ))) =
      (terms.map fun t ↦ max 0 (⟨t.1, 0⟩ - DualQ.scale t.2.2 γ -
        DualQ.scale (t.2.1 + t.2.2 * α) u)) := by
    apply List.map_congr_left
    intro t _
    congr 1
    ext <;> simp <;> ring
  rw [hterms]
  ext <;> simp <;> ring

/-! ### 2D Convex Polyhedral Region `Region2D` -/

/-- Interval membership on `ℚ` for optional bounds `[lo, hi]`. -/
@[expose] def InIntervalQ (lo hi : Option ℚ) (u : ℚ) : Prop :=
  (∀ l, lo = some l → l ≤ u) ∧ (∀ h, hi = some h → u ≤ h)

theorem InIntervalQ_def (lo hi : Option ℚ) (u : ℚ) :
    InIntervalQ lo hi u ↔ (∀ l, lo = some l → l ≤ u) ∧ (∀ h, hi = some h → u ≤ h) := Iff.rfl

/-- Lift an optional `ℚ` bound to an optional `DualQ` bound `(·, 0)`. -/
@[expose] def liftOptDQ : Option ℚ → Option DualQ
  | none => none
  | some q => some ⟨q, 0⟩

theorem inInterval_liftOptDQ {lo hi : Option ℚ} {u : DualQ} :
    InInterval (liftOptDQ lo) (liftOptDQ hi) u ↔
      (∀ l, lo = some l → (⟨l, 0⟩ : DualQ) ≤ u) ∧
      (∀ h, hi = some h → u ≤ ⟨h, 0⟩) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun l hl ↦ h1 ⟨l, 0⟩ (by simp [liftOptDQ, hl]),
           fun h hh ↦ h2 ⟨h, 0⟩ (by simp [liftOptDQ, hh])⟩
  · rintro ⟨h1, h2⟩
    constructor
    · intro l hl
      cases lo with
      | none => simp [liftOptDQ] at hl
      | some q => simp only [liftOptDQ, Option.some.injEq] at hl; subst hl; exact h1 q rfl
    · intro h hh
      cases hi with
      | none => simp [liftOptDQ] at hh
      | some q => simp only [liftOptDQ, Option.some.injEq] at hh; subst hh; exact h2 q rfl

theorem inIntervalQ_iff_eval {lo hi : Option ℚ} {u : DualQ} :
    (InInterval (liftOptDQ lo) (liftOptDQ hi) u) ↔
      ∃ δ₀ : ℚ, 0 < δ₀ ∧ ∀ δ : ℚ, 0 < δ → δ < δ₀ → InIntervalQ lo hi (DualQ.eval δ u) := by
  rw [inInterval_liftOptDQ]
  constructor
  · rintro ⟨hL, hH⟩
    let pairs : List (DualQ × DualQ) :=
      (lo.elim [] fun l ↦ [(⟨l, 0⟩, u)]) ++ (hi.elim [] fun h ↦ [(u, ⟨h, 0⟩)])
    obtain ⟨δ₀, hδ₀, hpres⟩ := DualQ.exists_pos_eval_iff pairs
    refine ⟨δ₀, hδ₀, fun δ hpos hlt ↦ ⟨fun l hl ↦ ?_, fun h hh ↦ ?_⟩⟩
    · have hm : (⟨l, 0⟩, u) ∈ pairs := by simp [pairs, hl]
      have he := (hpres δ hpos hlt _ hm).2.mp (hL l hl)
      simpa [DualQ.eval_def] using he
    · have hm : (u, ⟨h, 0⟩) ∈ pairs := by simp [pairs, hh]
      have he := (hpres δ hpos hlt _ hm).2.mp (hH h hh)
      simpa [DualQ.eval_def] using he
  · rintro ⟨δ₀, hδ₀, hev⟩
    refine ⟨fun l hl ↦ ?_, fun h hh ↦ ?_⟩
    · by_contra hlt
      have hgt : u < ⟨l, 0⟩ := lt_of_not_ge hlt
      obtain ⟨δ₁, hδ₁, hpres⟩ := DualQ.exists_pos_eval_iff [(u, ⟨l, 0⟩)]
      let δ := min δ₀ δ₁ / 2
      have hpos : 0 < δ := div_pos (lt_min hδ₀ hδ₁) (by decide)
      have hlt0 : δ < δ₀ := lt_of_lt_of_le (half_lt_self (lt_min hδ₀ hδ₁)) (min_le_left _ _)
      have hlt1 : δ < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₀ hδ₁)) (min_le_right _ _)
      have h1 := (hev δ hpos hlt0).1 l hl
      have h2 := (hpres δ hpos hlt1 (u, ⟨l, 0⟩) (by simp)).1.mp hgt
      simp only [DualQ.eval_def] at h1 h2
      linarith
    · by_contra hlt
      have hgt : (⟨h, 0⟩ : DualQ) < u := lt_of_not_ge hlt
      obtain ⟨δ₁, hδ₁, hpres⟩ := DualQ.exists_pos_eval_iff [(⟨h, 0⟩, u)]
      let δ := min δ₀ δ₁ / 2
      have hpos : 0 < δ := div_pos (lt_min hδ₀ hδ₁) (by decide)
      have hlt0 : δ < δ₀ := lt_of_lt_of_le (half_lt_self (lt_min hδ₀ hδ₁)) (min_le_left _ _)
      have hlt1 : δ < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₀ hδ₁)) (min_le_right _ _)
      have h1 := (hev δ hpos hlt0).2 h hh
      have h2 := (hpres δ hpos hlt1 (⟨h, 0⟩, u) (by simp)).1.mp hgt
      simp only [DualQ.eval_def] at h1 h2
      linarith

/-- Convex 2D search region `{ (u, v) : u ∈ [uLo, uHi], cutsLo ≤ v ≤ cutsHi }`. -/
structure Region2D where
  /-- Lower bound on `u` (always `some` in solver). -/
  uLo : Option ℚ
  /-- Optional upper bound on `u`. -/
  uHi : Option ℚ
  /-- Lower slanted cuts `(α, γ)` representing `α * u + γ ≤ v`. -/
  cutsLo : List (ℚ × ℚ)
  /-- Upper slanted cuts `(α, γ)` representing `v ≤ α * u + γ`. -/
  cutsHi : List (ℚ × ℚ)

/-- Membership of `(u, v) : ℚ × ℚ` in `R : Region2D`. -/
@[expose] def Region2D.InRegion (R : Region2D) (u v : ℚ) : Prop :=
  InIntervalQ R.uLo R.uHi u ∧
  (∀ c ∈ R.cutsLo, c.1 * u + c.2 ≤ v) ∧
  (∀ c ∈ R.cutsHi, v ≤ c.1 * u + c.2)

theorem Region2D.InRegion_def (R : Region2D) (u v : ℚ) :
    R.InRegion u v ↔
      InIntervalQ R.uLo R.uHi u ∧
      (∀ c ∈ R.cutsLo, c.1 * u + c.2 ≤ v) ∧
      (∀ c ∈ R.cutsHi, v ≤ c.1 * u + c.2) := by
  cases R; exact Iff.rfl

/-- Membership of `(u, v) : DualQ × DualQ` in `R : Region2D`. -/
@[expose] def Region2D.InRegionDQ (R : Region2D) (u v : DualQ) : Prop :=
  InInterval (liftOptDQ R.uLo) (liftOptDQ R.uHi) u ∧
  (∀ c ∈ R.cutsLo, DualQ.scale c.1 u + ⟨c.2, 0⟩ ≤ v) ∧
  (∀ c ∈ R.cutsHi, v ≤ DualQ.scale c.1 u + ⟨c.2, 0⟩)

/-- Consistency invariant on `Region2D`: `[uLo, uHi]` is nonempty and every lower cut lies below
every upper cut across all of `[uLo, uHi]`. -/
@[expose] def RegionValid (R : Region2D) : Prop :=
  (∃ u : ℚ, InIntervalQ R.uLo R.uHi u) ∧
  (∀ u : ℚ, InIntervalQ R.uLo R.uHi u →
    ∀ l ∈ R.cutsLo, ∀ h ∈ R.cutsHi, l.1 * u + l.2 ≤ h.1 * u + h.2)

theorem RegionValid.inInterval_vBounds {R : Region2D} (hR : RegionValid R) {u : ℚ}
    (hu : InIntervalQ R.uLo R.uHi u) :
    ∃ v : ℚ, R.InRegion u v := by
  cases hlo : R.cutsLo with
  | nil =>
      cases hhi : R.cutsHi with
      | nil => exact ⟨0, hu, fun _ h ↦ by simp [hlo] at h, fun _ h ↦ by simp [hhi] at h⟩
      | cons h0 hs =>
          let vmin := (h0 :: hs).foldl (fun acc c ↦ min acc (c.1 * u + c.2)) (h0.1 * u + h0.2)
          have hle : ∀ c ∈ h0 :: hs, vmin ≤ c.1 * u + c.2 := by
            have hfold : ∀ (init : ℚ) (l : List (ℚ × ℚ)),
                l.foldl (fun acc c ↦ min acc (c.1 * u + c.2)) init ≤ init ∧
                ∀ c ∈ l, l.foldl (fun acc c ↦ min acc (c.1 * u + c.2)) init ≤ c.1 * u + c.2 := by
              intro init l
              induction l generalizing init with
              | nil => exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
              | cons a as ih =>
                  simp only [List.foldl_cons, List.mem_cons]
                  obtain ⟨hi1, hi2⟩ := ih (min init (a.1 * u + a.2))
                  refine ⟨le_trans hi1 (min_le_left _ _), ?_⟩
                  rintro c (hc | hc)
                  · rw [hc]; exact le_trans hi1 (min_le_right _ _)
                  · exact hi2 c hc
            intro c hc
            dsimp only [vmin]
            simp only [List.foldl_cons, min_self]
            rcases List.mem_cons.mp hc with hc | hc'
            · rw [hc]; exact (hfold (h0.1 * u + h0.2) hs).1
            · exact (hfold (h0.1 * u + h0.2) hs).2 c hc'
          exact ⟨vmin, hu, fun _ h ↦ by simp [hlo] at h, fun c hc ↦ hle c (by rw [← hhi]; exact hc)⟩
  | cons l0 ls =>
      let vmax := (l0 :: ls).foldl (fun acc c ↦ max acc (c.1 * u + c.2)) (l0.1 * u + l0.2)
      have hge : ∀ c ∈ l0 :: ls, c.1 * u + c.2 ≤ vmax := by
        have hfold : ∀ (init : ℚ) (l : List (ℚ × ℚ)),
            init ≤ l.foldl (fun acc c ↦ max acc (c.1 * u + c.2)) init ∧
            ∀ c ∈ l, c.1 * u + c.2 ≤ l.foldl (fun acc c ↦ max acc (c.1 * u + c.2)) init := by
          intro init l
          induction l generalizing init with
          | nil => exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
          | cons a as ih =>
              simp only [List.foldl_cons, List.mem_cons]
              obtain ⟨hi1, hi2⟩ := ih (max init (a.1 * u + a.2))
              refine ⟨le_trans (le_max_left _ _) hi1, ?_⟩
              rintro c (hc | hc)
              · rw [hc]; exact le_trans (le_max_right _ _) hi1
              · exact hi2 c hc
        intro c hc
        dsimp only [vmax]
        simp only [List.foldl_cons, max_self]
        rcases List.mem_cons.mp hc with hc | hc'
        · rw [hc]; exact (hfold (l0.1 * u + l0.2) ls).1
        · exact (hfold (l0.1 * u + l0.2) ls).2 c hc'
      have hmax_mem : ∃ lm ∈ l0 :: ls, vmax = lm.1 * u + lm.2 := by
        have hfold : ∀ (init : ℚ) (l : List (ℚ × ℚ)),
            l.foldl (fun acc c ↦ max acc (c.1 * u + c.2)) init = init ∨
            ∃ c ∈ l, l.foldl (fun acc c ↦ max acc (c.1 * u + c.2)) init = c.1 * u + c.2 := by
          intro init l
          induction l generalizing init with
          | nil => exact Or.inl rfl
          | cons a as ih =>
              simp only [List.foldl_cons, List.mem_cons]
              rcases ih (max init (a.1 * u + a.2)) with h | ⟨c, hc, heq⟩
              · rcases le_total init (a.1 * u + a.2) with hle | hle
                · exact Or.inr ⟨a, Or.inl rfl, h.trans (max_eq_right hle)⟩
                · exact Or.inl (h.trans (max_eq_left hle))
              · exact Or.inr ⟨c, Or.inr hc, heq⟩
        dsimp only [vmax]
        simp only [List.foldl_cons, max_self]
        rcases hfold (l0.1 * u + l0.2) ls with h | ⟨c, hc, heq⟩
        · exact ⟨l0, List.mem_cons_self, h⟩
        · exact ⟨c, List.mem_cons_of_mem _ hc, heq⟩
      obtain ⟨lm, hlm, hvmax⟩ := hmax_mem
      refine ⟨vmax, hu, fun c hc ↦ hge c (by rw [← hlo]; exact hc), fun h hh ↦ ?_⟩
      rw [hvmax]
      exact hR.2 u hu lm (by rw [hlo]; exact hlm) h hh

/-- Tighten lower `u` bound `opt` with `max`. -/
@[expose] def maxOptQ (a : Option ℚ) (b : ℚ) : Option ℚ :=
  match a with | none => some b | some x => some (max x b)

/-- Tighten upper `u` bound `opt` with `min`. -/
@[expose] def minOptQ (a : Option ℚ) (b : ℚ) : Option ℚ :=
  match a with | none => some b | some x => some (min x b)

theorem inIntervalQ_maxOptQ {lo hi : Option ℚ} {b u : ℚ} :
    InIntervalQ (maxOptQ lo b) hi u ↔ InIntervalQ lo hi u ∧ b ≤ u := by
  cases lo with
  | none =>
      simp only [InIntervalQ, maxOptQ, Option.some.injEq, forall_eq', reduceCtorEq,
        false_implies, implies_true, true_and]
      tauto
  | some l =>
      simp only [InIntervalQ, maxOptQ, Option.some.injEq, forall_eq']
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨le_trans (le_max_left _ _) h1, h2⟩, le_trans (le_max_right _ _) h1⟩
      · rintro ⟨⟨h1, h2⟩, hb⟩
        exact ⟨max_le h1 hb, h2⟩

theorem inIntervalQ_minOptQ {lo hi : Option ℚ} {b u : ℚ} :
    InIntervalQ lo (minOptQ hi b) u ↔ InIntervalQ lo hi u ∧ u ≤ b := by
  cases hi with
  | none =>
      simp only [InIntervalQ, minOptQ, Option.some.injEq, forall_eq', reduceCtorEq,
        false_implies, implies_true, and_true]
  | some h =>
      simp only [InIntervalQ, minOptQ, Option.some.injEq, forall_eq']
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, le_trans h2 (min_le_left _ _)⟩, le_trans h2 (min_le_right _ _)⟩
      · rintro ⟨⟨h1, h2⟩, hb⟩
        exact ⟨h1, le_min h2 hb⟩

/-- Tighten `(uLo, uHi)` when enforcing a lower cut `newLo` against a list of upper cuts. -/
@[expose] def tightenWithLoCut (newLo : ℚ × ℚ) :
    List (ℚ × ℚ) → Option ℚ → Option ℚ → Timed (Option ℚ × Option ℚ)
  | [], uLo, uHi => Timed.pure (uLo, uHi)
  | h :: hs, uLo, uHi =>
      if newLo.1 < h.1 then
        ((tightenWithLoCut newLo hs (maxOptQ uLo ((newLo.2 - h.2) / (h.1 - newLo.1))) uHi)).tick 1
      else if h.1 < newLo.1 then
        ((tightenWithLoCut newLo hs uLo (minOptQ uHi ((h.2 - newLo.2) / (newLo.1 - h.1))))).tick 1
      else
        (tightenWithLoCut newLo hs uLo uHi).tick 1

/-- Tighten `(uLo, uHi)` when enforcing an upper cut `newHi` against a list of lower cuts. -/
@[expose] def tightenWithHiCut (newHi : ℚ × ℚ) :
    List (ℚ × ℚ) → Option ℚ → Option ℚ → Timed (Option ℚ × Option ℚ)
  | [], uLo, uHi => Timed.pure (uLo, uHi)
  | l :: ls, uLo, uHi =>
      if l.1 < newHi.1 then
        ((tightenWithHiCut newHi ls (maxOptQ uLo ((l.2 - newHi.2) / (newHi.1 - l.1))) uHi)).tick 1
      else if newHi.1 < l.1 then
        ((tightenWithHiCut newHi ls uLo (minOptQ uHi ((newHi.2 - l.2) / (l.1 - newHi.1))))).tick 1
      else
        (tightenWithHiCut newHi ls uLo uHi).tick 1

theorem tightenWithLoCut_steps_le (newLo : ℚ × ℚ) :
    ∀ (hs : List (ℚ × ℚ)) (uLo uHi : Option ℚ),
      (tightenWithLoCut newLo hs uLo uHi).steps ≤ hs.length
  | [], _, _ => by simp [tightenWithLoCut]
  | h :: hs, uLo, uHi => by
      simp only [tightenWithLoCut]
      split_ifs <;> simp only [Timed.tick_steps, List.length_cons] <;>
        exact Nat.succ_le_succ (tightenWithLoCut_steps_le newLo hs _ _)

theorem tightenWithHiCut_steps_le (newHi : ℚ × ℚ) :
    ∀ (ls : List (ℚ × ℚ)) (uLo uHi : Option ℚ),
      (tightenWithHiCut newHi ls uLo uHi).steps ≤ ls.length
  | [], _, _ => by simp [tightenWithHiCut]
  | l :: ls, uLo, uHi => by
      simp only [tightenWithHiCut]
      split_ifs <;> simp only [Timed.tick_steps, List.length_cons] <;>
        exact Nat.succ_le_succ (tightenWithHiCut_steps_le newHi ls _ _)

theorem tightenWithLoCut_spec (newLo : ℚ × ℚ) :
    ∀ (hs : List (ℚ × ℚ)) (uLo uHi : Option ℚ) (u : ℚ),
      InIntervalQ (tightenWithLoCut newLo hs uLo uHi).val.1
        (tightenWithLoCut newLo hs uLo uHi).val.2 u ↔
      InIntervalQ uLo uHi u ∧
        (∀ h ∈ hs, newLo.1 ≠ h.1 → newLo.1 * u + newLo.2 ≤ h.1 * u + h.2) := by
  intro hs
  induction hs with
  | nil => intro uLo uHi u; simp [tightenWithLoCut]
  | cons h hs ih =>
      intro uLo uHi u
      simp only [tightenWithLoCut]
      by_cases hlt : newLo.1 < h.1
      · simp only [hlt, ↓reduceIte, Timed.tick_val]
        rw [ih, inIntervalQ_maxOptQ]
        have hne : newLo.1 ≠ h.1 := ne_of_lt hlt
        have hpos : 0 < h.1 - newLo.1 := sub_pos.mpr hlt
        have hdiv : (newLo.2 - h.2) / (h.1 - newLo.1) ≤ u ↔
            newLo.1 * u + newLo.2 ≤ h.1 * u + h.2 := by
          rw [div_le_iff₀ hpos]; constructor <;> intro h' <;> linarith
        simp only [List.mem_cons, forall_eq_or_imp]
        constructor
        · rintro ⟨⟨hu, hb⟩, hrest⟩
          exact ⟨hu, fun _ ↦ hdiv.mp hb, hrest⟩
        · rintro ⟨hu, hh, hrest⟩
          exact ⟨⟨hu, hdiv.mpr (hh hne)⟩, hrest⟩
      · by_cases hgt : h.1 < newLo.1
        · simp only [hlt, ↓reduceIte, hgt, Timed.tick_val]
          rw [ih, inIntervalQ_minOptQ]
          have hne : newLo.1 ≠ h.1 := ne_of_gt hgt
          have hpos : 0 < newLo.1 - h.1 := sub_pos.mpr hgt
          have hdiv : u ≤ (h.2 - newLo.2) / (newLo.1 - h.1) ↔
              newLo.1 * u + newLo.2 ≤ h.1 * u + h.2 := by
            rw [le_div_iff₀ hpos]; constructor <;> intro h' <;> linarith
          simp only [List.mem_cons, forall_eq_or_imp]
          constructor
          · rintro ⟨⟨hu, hb⟩, hrest⟩
            exact ⟨hu, fun _ ↦ hdiv.mp hb, hrest⟩
          · rintro ⟨hu, hh, hrest⟩
            exact ⟨⟨hu, hdiv.mpr (hh hne)⟩, hrest⟩
        · have heq : newLo.1 = h.1 := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
          simp only [hlt, ↓reduceIte, hgt, Timed.tick_val]
          rw [ih]
          simp [heq]

theorem tightenWithHiCut_spec (newHi : ℚ × ℚ) :
    ∀ (ls : List (ℚ × ℚ)) (uLo uHi : Option ℚ) (u : ℚ),
      InIntervalQ (tightenWithHiCut newHi ls uLo uHi).val.1
        (tightenWithHiCut newHi ls uLo uHi).val.2 u ↔
      InIntervalQ uLo uHi u ∧
        (∀ l ∈ ls, l.1 ≠ newHi.1 → l.1 * u + l.2 ≤ newHi.1 * u + newHi.2) := by
  intro ls
  induction ls with
  | nil => intro uLo uHi u; simp [tightenWithHiCut]
  | cons l ls ih =>
      intro uLo uHi u
      simp only [tightenWithHiCut]
      by_cases hlt : l.1 < newHi.1
      · simp only [hlt, ↓reduceIte, Timed.tick_val]
        rw [ih, inIntervalQ_maxOptQ]
        have hne : l.1 ≠ newHi.1 := ne_of_lt hlt
        have hpos : 0 < newHi.1 - l.1 := sub_pos.mpr hlt
        have hdiv : (l.2 - newHi.2) / (newHi.1 - l.1) ≤ u ↔
            l.1 * u + l.2 ≤ newHi.1 * u + newHi.2 := by
          rw [div_le_iff₀ hpos]; constructor <;> intro h' <;> linarith
        simp only [List.mem_cons, forall_eq_or_imp]
        constructor
        · rintro ⟨⟨hu, hb⟩, hrest⟩
          exact ⟨hu, fun _ ↦ hdiv.mp hb, hrest⟩
        · rintro ⟨hu, hl, hrest⟩
          exact ⟨⟨hu, hdiv.mpr (hl hne)⟩, hrest⟩
      · by_cases hgt : newHi.1 < l.1
        · simp only [hlt, ↓reduceIte, hgt, Timed.tick_val]
          rw [ih, inIntervalQ_minOptQ]
          have hne : l.1 ≠ newHi.1 := ne_of_gt hgt
          have hpos : 0 < l.1 - newHi.1 := sub_pos.mpr hgt
          have hdiv : u ≤ (newHi.2 - l.2) / (l.1 - newHi.1) ↔
              l.1 * u + l.2 ≤ newHi.1 * u + newHi.2 := by
            rw [le_div_iff₀ hpos]; constructor <;> intro h' <;> linarith
          simp only [List.mem_cons, forall_eq_or_imp]
          constructor
          · rintro ⟨⟨hu, hb⟩, hrest⟩
            exact ⟨hu, fun _ ↦ hdiv.mp hb, hrest⟩
          · rintro ⟨hu, hl, hrest⟩
            exact ⟨⟨hu, hdiv.mpr (hl hne)⟩, hrest⟩
        · have heq : l.1 = newHi.1 := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
          simp only [hlt, ↓reduceIte, hgt, Timed.tick_val]
          rw [ih]
          simp [heq]

/-- Add a lower slanted cut `newLo` (`α * u + γ ≤ v`) to `R`, tightening `[uLo, uHi]` against
existing upper cuts. -/
@[expose] def Region2D.addCutLoTimed (R : Region2D) (newLo : ℚ × ℚ) : Timed Region2D :=
  (tightenWithLoCut newLo R.cutsHi R.uLo R.uHi).map fun (uLo', uHi') ↦
    ⟨uLo', uHi', newLo :: R.cutsLo, R.cutsHi⟩

theorem Region2D.addCutLoTimed_def (R : Region2D) (newLo : ℚ × ℚ) :
    R.addCutLoTimed newLo =
      (tightenWithLoCut newLo R.cutsHi R.uLo R.uHi).map fun (uLo', uHi') ↦
        ⟨uLo', uHi', newLo :: R.cutsLo, R.cutsHi⟩ := rfl

/-- Add an upper slanted cut `newHi` (`v ≤ α * u + γ`) to `R`, tightening `[uLo, uHi]` against
existing lower cuts. -/
@[expose] def Region2D.addCutHiTimed (R : Region2D) (newHi : ℚ × ℚ) : Timed Region2D :=
  (tightenWithHiCut newHi R.cutsLo R.uLo R.uHi).map fun (uLo', uHi') ↦
    ⟨uLo', uHi', R.cutsLo, newHi :: R.cutsHi⟩

theorem Region2D.addCutHiTimed_def (R : Region2D) (newHi : ℚ × ℚ) :
    R.addCutHiTimed newHi =
      (tightenWithHiCut newHi R.cutsLo R.uLo R.uHi).map fun (uLo', uHi') ↦
        ⟨uLo', uHi', R.cutsLo, newHi :: R.cutsHi⟩ := rfl

theorem Region2D.addCutLoTimed_spec {R : Region2D} (hR : RegionValid R) (newLo : ℚ × ℚ)
    (hwit : ∃ u₀ v₀ : ℚ, R.InRegion u₀ v₀ ∧ newLo.1 * u₀ + newLo.2 ≤ v₀) :
    let R' := (R.addCutLoTimed newLo).val
    RegionValid R' ∧
    (R.addCutLoTimed newLo).steps ≤ R.cutsHi.length ∧
    (∀ u v : ℚ, R'.InRegion u v ↔ R.InRegion u v ∧ newLo.1 * u + newLo.2 ≤ v) := by
  obtain ⟨u₀, v₀, hRu₀, hnew₀⟩ := hwit
  have hin0 : ∀ h ∈ R.cutsHi, newLo.1 * u₀ + newLo.2 ≤ h.1 * u₀ + h.2 := fun h hh ↦
    le_trans hnew₀ (hRu₀.2.2 h hh)
  have ht := fun u ↦ tightenWithLoCut_spec newLo R.cutsHi R.uLo R.uHi u
  refine ⟨⟨⟨u₀, (ht u₀).mpr ⟨hRu₀.1, fun h hh _ ↦ hin0 h hh⟩⟩, fun u hu l hl h hh ↦ ?_⟩,
    by simpa [addCutLoTimed] using tightenWithLoCut_steps_le newLo R.cutsHi R.uLo R.uHi,
    fun u v ↦ ?_⟩
  · obtain ⟨hu_old, hnew_le⟩ := (ht u).mp hu
    rcases List.mem_cons.mp hl with rfl | hl'
    · by_cases heq : l.1 = h.1
      · have h0 := hin0 h hh
        rw [heq] at h0 ⊢; linarith
      · exact hnew_le h hh heq
    · exact hR.2 u hu_old l hl' h hh
  · simp only [addCutLoTimed, Timed.map_val, InRegion, List.mem_cons, forall_eq_or_imp, ht]
    constructor
    · rintro ⟨⟨hu, _⟩, ⟨hl0, hl⟩, hh⟩
      exact ⟨⟨hu, hl, hh⟩, hl0⟩
    · rintro ⟨⟨hu, hl, hh⟩, hl0⟩
      exact ⟨⟨hu, fun h hhi _ ↦ le_trans hl0 (hh h hhi)⟩, ⟨hl0, hl⟩, hh⟩

theorem Region2D.addCutHiTimed_spec {R : Region2D} (hR : RegionValid R) (newHi : ℚ × ℚ)
    (hwit : ∃ u₀ v₀ : ℚ, R.InRegion u₀ v₀ ∧ v₀ ≤ newHi.1 * u₀ + newHi.2) :
    let R' := (R.addCutHiTimed newHi).val
    RegionValid R' ∧
    (R.addCutHiTimed newHi).steps ≤ R.cutsLo.length ∧
    (∀ u v : ℚ, R'.InRegion u v ↔ R.InRegion u v ∧ v ≤ newHi.1 * u + newHi.2) := by
  obtain ⟨u₀, v₀, hRu₀, hnew₀⟩ := hwit
  have hin0 : ∀ l ∈ R.cutsLo, l.1 * u₀ + l.2 ≤ newHi.1 * u₀ + newHi.2 := fun l hl ↦
    le_trans (hRu₀.2.1 l hl) hnew₀
  have ht := fun u ↦ tightenWithHiCut_spec newHi R.cutsLo R.uLo R.uHi u
  refine ⟨⟨⟨u₀, (ht u₀).mpr ⟨hRu₀.1, fun l hl _ ↦ hin0 l hl⟩⟩, fun u hu l hl h hh ↦ ?_⟩,
    by simpa [addCutHiTimed] using tightenWithHiCut_steps_le newHi R.cutsLo R.uLo R.uHi,
    fun u v ↦ ?_⟩
  · obtain ⟨hu_old, hnew_ge⟩ := (ht u).mp hu
    rcases List.mem_cons.mp hh with rfl | hh'
    · by_cases heq : l.1 = h.1
      · have h0 := hin0 l hl
        rw [heq] at h0 ⊢; linarith
      · exact hnew_ge l hl heq
    · exact hR.2 u hu_old l hl h hh'
  · simp only [addCutHiTimed, Timed.map_val, InRegion, List.mem_cons, forall_eq_or_imp, ht]
    constructor
    · rintro ⟨⟨hu, _⟩, hl, hh0, hh⟩
      exact ⟨⟨hu, hl, hh⟩, hh0⟩
    · rintro ⟨⟨hu, hl, hh⟩, hh0⟩
      exact ⟨⟨hu, fun l hlo _ ↦ le_trans (hl l hlo) hh0⟩, hl, hh0, hh⟩

/-- Compute `[vLo, vHi]` bounds in `DualQ` at fixed `u : DualQ` for region `R`. -/
@[expose] def Region2D.vBoundsDQTimed (R : Region2D) (u : DualQ) :
    Timed (Option DualQ × Option DualQ) :=
  let vLo := R.cutsLo.foldl (fun acc c ↦
    let val := DualQ.scale c.1 u + ⟨c.2, 0⟩
    match acc with | none => some val | some m => some (max m val)) none
  let vHi := R.cutsHi.foldl (fun acc c ↦
    let val := DualQ.scale c.1 u + ⟨c.2, 0⟩
    match acc with | none => some val | some m => some (min m val)) none
  Timed.pure (vLo, vHi) |>.tick (R.cutsLo.length + R.cutsHi.length + 1)

theorem Region2D.vBoundsDQTimed_def (R : Region2D) (u : DualQ) :
    R.vBoundsDQTimed u =
      (Timed.pure (
        R.cutsLo.foldl (fun acc c ↦
          let val := DualQ.scale c.1 u + ⟨c.2, 0⟩
          match acc with | none => some val | some m => some (max m val)) none,
        R.cutsHi.foldl (fun acc c ↦
          let val := DualQ.scale c.1 u + ⟨c.2, 0⟩
          match acc with | none => some val | some m => some (min m val)) none) |>.tick
        (R.cutsLo.length + R.cutsHi.length + 1)) := rfl

theorem Region2D.vBoundsDQTimed_steps (R : Region2D) (u : DualQ) :
    (R.vBoundsDQTimed u).steps = R.cutsLo.length + R.cutsHi.length + 1 := by
  rw [R.vBoundsDQTimed_def u]
  simp

private lemma foldl_opt_max (u : DualQ) :
    ∀ (l : List (ℚ × ℚ)) (init : Option DualQ) (v : DualQ),
      (∀ x, init = some x → x ≤ v) ∧ (∀ c ∈ l, DualQ.scale c.1 u + ⟨c.2, 0⟩ ≤ v) ↔
        ∀ b, l.foldl (fun acc c ↦
          let val := DualQ.scale c.1 u + ⟨c.2, 0⟩
          match acc with | none => some val | some m => some (max m val)) init = some b →
          b ≤ v := by
  intro l
  induction l with
  | nil => intro init v; simp
  | cons c cs ih =>
      intro init v
      simp only [List.foldl_cons, List.mem_cons]
      rw [← ih]
      cases init with
      | none =>
          simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, implies_true,
            true_and, forall_eq_or_imp]
      | some m =>
          simp only [Option.some.injEq, forall_eq', max_le_iff, forall_eq_or_imp]
          tauto

private lemma foldl_opt_min (u : DualQ) :
    ∀ (l : List (ℚ × ℚ)) (init : Option DualQ) (v : DualQ),
      (∀ x, init = some x → v ≤ x) ∧ (∀ c ∈ l, v ≤ DualQ.scale c.1 u + ⟨c.2, 0⟩) ↔
        ∀ b, l.foldl (fun acc c ↦
          let val := DualQ.scale c.1 u + ⟨c.2, 0⟩
          match acc with | none => some val | some m => some (min m val)) init = some b →
          v ≤ b := by
  intro l
  induction l with
  | nil => intro init v; simp
  | cons c cs ih =>
      intro init v
      simp only [List.foldl_cons, List.mem_cons]
      rw [← ih]
      cases init with
      | none =>
          simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, implies_true,
            true_and, forall_eq_or_imp]
      | some m =>
          simp only [Option.some.injEq, forall_eq', le_min_iff, forall_eq_or_imp]
          tauto

theorem Region2D.vBoundsDQTimed_spec (R : Region2D) (u v : DualQ)
    (hu : InInterval (liftOptDQ R.uLo) (liftOptDQ R.uHi) u) :
    InInterval (R.vBoundsDQTimed u).val.1 (R.vBoundsDQTimed u).val.2 v ↔
      R.InRegionDQ u v := by
  simp only [vBoundsDQTimed, Timed.tick_val, Timed.pure_val, InInterval_def, Region2D.InRegionDQ]
  have h1 := (foldl_opt_max u R.cutsLo none v).symm
  have h2 := (foldl_opt_min u R.cutsHi none v).symm
  simp only [reduceCtorEq, false_implies, implies_true, true_and] at h1 h2
  rw [← h1, ← h2]
  constructor
  · rintro ⟨hL, hH⟩; exact ⟨hu, hL, hH⟩
  · rintro ⟨_, hL, hH⟩; exact ⟨hL, hH⟩

/-- Fold step for lower cuts when intersecting `R` with line `v = α * u + γ`. -/
@[expose] def lineStepLo (α : ℚ) (γ : DualQ)
    (acc : Option DualQ × Option DualQ) (c : ℚ × ℚ) : Option DualQ × Option DualQ :=
  if c.1 < α then
    let b := DualQ.scale (1 / (α - c.1)) (⟨c.2, 0⟩ - γ)
    (match acc.1 with | none => some b | some x => some (max x b), acc.2)
  else if α < c.1 then
    let b := DualQ.scale (1 / (c.1 - α)) (γ - ⟨c.2, 0⟩)
    (acc.1, match acc.2 with | none => some b | some x => some (min x b))
  else
    if ⟨c.2, 0⟩ ≤ γ then acc else (some ⟨1, 0⟩, some ⟨0, 0⟩)

/-- Fold step for upper cuts when intersecting `R` with line `v = α * u + γ`. -/
@[expose] def lineStepHi (α : ℚ) (γ : DualQ)
    (acc : Option DualQ × Option DualQ) (c : ℚ × ℚ) : Option DualQ × Option DualQ :=
  if α < c.1 then
    let b := DualQ.scale (1 / (c.1 - α)) (γ - ⟨c.2, 0⟩)
    (match acc.1 with | none => some b | some x => some (max x b), acc.2)
  else if c.1 < α then
    let b := DualQ.scale (1 / (α - c.1)) (⟨c.2, 0⟩ - γ)
    (acc.1, match acc.2 with | none => some b | some x => some (min x b))
  else
    if γ ≤ ⟨c.2, 0⟩ then acc else (some ⟨1, 0⟩, some ⟨0, 0⟩)

/-- Compute `[uLo', uHi']` in `DualQ` of `{(u, α u + γ) ∈ R}` for `α : ℚ`, `γ : DualQ`. -/
@[expose] def Region2D.lineUBoundsDQTimed (R : Region2D) (α : ℚ) (γ : DualQ) :
    Timed (Option DualQ × Option DualQ) :=
  let u0 := (liftOptDQ R.uLo, liftOptDQ R.uHi)
  let u1 := R.cutsLo.foldl (lineStepLo α γ) u0
  let u2 := R.cutsHi.foldl (lineStepHi α γ) u1
  Timed.pure u2 |>.tick (R.cutsLo.length + R.cutsHi.length + 1)

theorem Region2D.lineUBoundsDQTimed_steps (R : Region2D) (α : ℚ) (γ : DualQ) :
    (R.lineUBoundsDQTimed α γ).steps = R.cutsLo.length + R.cutsHi.length + 1 := by
  cases R; simp [lineUBoundsDQTimed]

private lemma inInterval_maxOptDQ (lo hi : Option DualQ) (b u : DualQ) :
    InInterval (match lo with | none => some b | some x => some (max x b)) hi u ↔
      InInterval lo hi u ∧ b ≤ u := by
  cases lo with
  | none =>
      simp only [InInterval_def, Option.some.injEq, forall_eq', reduceCtorEq, false_implies,
        implies_true, true_and]; tauto
  | some x =>
      simp only [InInterval_def, Option.some.injEq, forall_eq', max_le_iff]
      tauto

private lemma inInterval_minOptDQ (lo hi : Option DualQ) (b u : DualQ) :
    InInterval lo (match hi with | none => some b | some x => some (min x b)) u ↔
      InInterval lo hi u ∧ u ≤ b := by
  cases hi with
  | none =>
      simp only [InInterval_def, Option.some.injEq, forall_eq', reduceCtorEq, false_implies,
        implies_true, and_true]
  | some x =>
      simp only [InInterval_def, Option.some.injEq, forall_eq', le_min_iff]
      tauto

private lemma scale_div_le_iff {q : ℚ} (hq : 0 < q) (a b : DualQ) :
    DualQ.scale (1 / q) a ≤ b ↔ a ≤ DualQ.scale q b := by
  constructor <;> intro h
  · have := DualQ.scale_le_scale_of_nonneg (le_of_lt hq) h
    rwa [DualQ.scale_scale, mul_one_div_cancel (ne_of_gt hq), DualQ.one_scale] at this
  · have hqinv : 0 ≤ 1 / q := div_nonneg zero_le_one (le_of_lt hq)
    have := DualQ.scale_le_scale_of_nonneg hqinv h
    rwa [DualQ.scale_scale, one_div_mul_cancel (ne_of_gt hq), DualQ.one_scale] at this

private lemma le_scale_div_iff {q : ℚ} (hq : 0 < q) (a b : DualQ) :
    a ≤ DualQ.scale (1 / q) b ↔ DualQ.scale q a ≤ b := by
  constructor <;> intro h
  · have := DualQ.scale_le_scale_of_nonneg (le_of_lt hq) h
    rwa [DualQ.scale_scale, mul_one_div_cancel (ne_of_gt hq), DualQ.one_scale] at this
  · have hqinv : 0 ≤ 1 / q := div_nonneg zero_le_one (le_of_lt hq)
    have := DualQ.scale_le_scale_of_nonneg hqinv h
    rwa [DualQ.scale_scale, one_div_mul_cancel (ne_of_gt hq), DualQ.one_scale] at this

private lemma dq_line_le_iff_rhs (s1 s2 : ℚ) (a b u : DualQ) :
    DualQ.scale s1 u + a ≤ DualQ.scale s2 u + b ↔
      a - b ≤ DualQ.scale (s2 - s1) u := by
  rw [DualQ.sub_scale]
  constructor <;> intro h
  · rcases h with hlt | ⟨heq, hle⟩
    · refine Or.inl ?_
      simp only [DualQ.sub_val, DualQ.add_val, DualQ.scale_val] at hlt ⊢; linarith
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [DualQ.sub_val, DualQ.add_val, DualQ.scale_val] at heq ⊢; linarith
      · simp only [DualQ.sub_eps, DualQ.add_eps, DualQ.scale_eps] at hle ⊢; linarith
  · rcases h with hlt | ⟨heq, hle⟩
    · refine Or.inl ?_
      simp only [DualQ.sub_val, DualQ.add_val, DualQ.scale_val] at hlt ⊢; linarith
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [DualQ.sub_val, DualQ.add_val, DualQ.scale_val] at heq ⊢; linarith
      · simp only [DualQ.sub_eps, DualQ.add_eps, DualQ.scale_eps] at hle ⊢; linarith

private lemma dq_line_le_iff_lhs (s1 s2 : ℚ) (a b u : DualQ) :
    DualQ.scale s1 u + a ≤ DualQ.scale s2 u + b ↔
      DualQ.scale (s1 - s2) u ≤ b - a := by
  rw [DualQ.sub_scale]
  constructor <;> intro h
  · rcases h with hlt | ⟨heq, hle⟩
    · refine Or.inl ?_
      simp only [DualQ.sub_val, DualQ.add_val, DualQ.scale_val] at hlt ⊢; linarith
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [DualQ.sub_val, DualQ.add_val, DualQ.scale_val] at heq ⊢; linarith
      · simp only [DualQ.sub_eps, DualQ.add_eps, DualQ.scale_eps] at hle ⊢; linarith
  · rcases h with hlt | ⟨heq, hle⟩
    · refine Or.inl ?_
      simp only [DualQ.sub_val, DualQ.add_val, DualQ.scale_val] at hlt ⊢; linarith
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [DualQ.sub_val, DualQ.add_val, DualQ.scale_val] at heq ⊢; linarith
      · simp only [DualQ.sub_eps, DualQ.add_eps, DualQ.scale_eps] at hle ⊢; linarith

private lemma lineStepLo_iff (α : ℚ) (γ : DualQ) (acc : Option DualQ × Option DualQ)
    (c : ℚ × ℚ) (u : DualQ) :
    InInterval (lineStepLo α γ acc c).1 (lineStepLo α γ acc c).2 u ↔
      InInterval acc.1 acc.2 u ∧ DualQ.scale c.1 u + ⟨c.2, 0⟩ ≤ DualQ.scale α u + γ := by
  simp only [lineStepLo]
  by_cases h1 : c.1 < α
  · simp only [h1, ↓reduceIte]
    rw [inInterval_maxOptDQ, scale_div_le_iff (sub_pos.mpr h1), dq_line_le_iff_rhs]
  · by_cases h2 : α < c.1
    · simp only [h1, h2, ↓reduceIte]
      rw [inInterval_minOptDQ, le_scale_div_iff (sub_pos.mpr h2), dq_line_le_iff_lhs]
    · have heq : c.1 = α := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
      simp only [heq, lt_self_iff_false, ↓reduceIte]
      by_cases h3 : (⟨c.2, 0⟩ : DualQ) ≤ γ
      · simp only [h3, ↓reduceIte, iff_self_and]
        intro _; exact DualQ.add_le_add_left h3 _
      · have hnot : ¬ (DualQ.scale α u + ⟨c.2, 0⟩ ≤ DualQ.scale α u + γ) := by
          intro hle; apply h3
          rcases hle with hlt | ⟨hveq, hveps⟩
          · exact Or.inl (by simp only [DualQ.add_val, DualQ.scale_val] at hlt; linarith)
          · exact Or.inr ⟨by simp only [DualQ.add_val, DualQ.scale_val] at hveq; linarith,
              by simp only [DualQ.add_eps, DualQ.scale_eps] at hveps; linarith⟩
        simp only [h3, ↓reduceIte, hnot, and_false, iff_false]
        rintro ⟨ha, hb⟩
        have h10 : (⟨1, 0⟩ : DualQ) ≤ ⟨0, 0⟩ := le_trans (ha ⟨1, 0⟩ rfl) (hb ⟨0, 0⟩ rfl)
        rcases h10 with hlt | ⟨heq0, _⟩
        · norm_num at hlt
        · norm_num at heq0

private lemma lineStepHi_iff (α : ℚ) (γ : DualQ) (acc : Option DualQ × Option DualQ)
    (c : ℚ × ℚ) (u : DualQ) :
    InInterval (lineStepHi α γ acc c).1 (lineStepHi α γ acc c).2 u ↔
      InInterval acc.1 acc.2 u ∧ DualQ.scale α u + γ ≤ DualQ.scale c.1 u + ⟨c.2, 0⟩ := by
  simp only [lineStepHi]
  by_cases h1 : α < c.1
  · simp only [h1, ↓reduceIte]
    rw [inInterval_maxOptDQ, scale_div_le_iff (sub_pos.mpr h1), dq_line_le_iff_rhs]
  · by_cases h2 : c.1 < α
    · simp only [h1, h2, ↓reduceIte]
      rw [inInterval_minOptDQ, le_scale_div_iff (sub_pos.mpr h2), dq_line_le_iff_lhs]
    · have heq : α = c.1 := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
      simp only [← heq, lt_self_iff_false, ↓reduceIte]
      by_cases h3 : γ ≤ (⟨c.2, 0⟩ : DualQ)
      · simp only [h3, ↓reduceIte, iff_self_and]
        intro _; exact DualQ.add_le_add_left h3 _
      · have hnot : ¬ (DualQ.scale α u + γ ≤ DualQ.scale α u + ⟨c.2, 0⟩) := by
          intro hle; apply h3
          rcases hle with hlt | ⟨hveq, hveps⟩
          · exact Or.inl (by simp only [DualQ.add_val, DualQ.scale_val] at hlt; linarith)
          · exact Or.inr ⟨by simp only [DualQ.add_val, DualQ.scale_val] at hveq; linarith,
              by simp only [DualQ.add_eps, DualQ.scale_eps] at hveps; linarith⟩
        simp only [h3, ↓reduceIte, hnot, and_false, iff_false]
        rintro ⟨ha, hb⟩
        have h10 : (⟨1, 0⟩ : DualQ) ≤ ⟨0, 0⟩ := le_trans (ha ⟨1, 0⟩ rfl) (hb ⟨0, 0⟩ rfl)
        rcases h10 with hlt | ⟨heq0, _⟩
        · norm_num at hlt
        · norm_num at heq0

private lemma foldl_lineStepLo_iff (α : ℚ) (γ : DualQ) :
    ∀ (l : List (ℚ × ℚ)) (acc : Option DualQ × Option DualQ) (u : DualQ),
      InInterval (l.foldl (lineStepLo α γ) acc).1 (l.foldl (lineStepLo α γ) acc).2 u ↔
        InInterval acc.1 acc.2 u ∧ ∀ c ∈ l, DualQ.scale c.1 u + ⟨c.2, 0⟩ ≤ DualQ.scale α u + γ
  | [], _, _ => by simp
  | c :: cs, acc, u => by
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [foldl_lineStepLo_iff α γ cs, lineStepLo_iff]
      tauto

private lemma foldl_lineStepHi_iff (α : ℚ) (γ : DualQ) :
    ∀ (l : List (ℚ × ℚ)) (acc : Option DualQ × Option DualQ) (u : DualQ),
      InInterval (l.foldl (lineStepHi α γ) acc).1 (l.foldl (lineStepHi α γ) acc).2 u ↔
        InInterval acc.1 acc.2 u ∧ ∀ c ∈ l, DualQ.scale α u + γ ≤ DualQ.scale c.1 u + ⟨c.2, 0⟩
  | [], _, _ => by simp
  | c :: cs, acc, u => by
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [foldl_lineStepHi_iff α γ cs, lineStepHi_iff]
      tauto

theorem Region2D.lineUBoundsDQTimed_spec (R : Region2D) (α : ℚ) (γ u : DualQ) :
    InInterval (R.lineUBoundsDQTimed α γ).val.1 (R.lineUBoundsDQTimed α γ).val.2 u ↔
      R.InRegionDQ u (DualQ.scale α u + γ) := by
  simp only [lineUBoundsDQTimed, Timed.tick_val, Timed.pure_val, Region2D.InRegionDQ]
  rw [foldl_lineStepHi_iff α γ R.cutsHi, foldl_lineStepLo_iff α γ R.cutsLo]
  tauto

end Papers.arxiv_2609_17713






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

public import Papers.arxiv_2609_17713.DualPruneStep2D

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Time 2D Dual Prune-and-Search Solver (`solveDual2DTimed`)

Implements Megiddo's deterministic $O(n)$ 2D prune-and-search algorithm for minimizing the
Lagrangian dual `I.dualObj2D cStar u v` of the two-constraint relaxation $\mathrm{LP}_2^=(c^\ast)$
over $u \ge 0, v \in \mathbb{Q}$, charging elementary steps in `Timed` and proving an explicit
linear bound `O(n)` independent of the number of colors `m`.
-/

public section

namespace Papers.arxiv_2609_17713

open Finset


/-- Eliminate `< 16` remaining terms one by one via `oracleLineTimed`, then call
`solveAffineOnRegionTimed`. -/
@[expose] def resolveBaseTermsTimed (cConst cU cV : ℚ) (R : Region2D) :
    List (ℚ × ℚ × ℚ) → Timed (ℚ × ℚ)
  | [] => solveAffineOnRegionTimed cConst cU cV R
  | t :: ts =>
      let α := termSlope t
      let γ := termIntercept t
      (oracleLineTimed cConst cU cV R (t :: ts) α γ).bind fun vDir ↦
        if vDir then
          (R.addCutHiTimed (α, γ)).bind fun R' ↦
            if t.2.2 = 1 then
              resolveBaseTermsTimed (cConst + t.1) (cU - t.2.1) (cV - t.2.2) R' ts
            else
              resolveBaseTermsTimed cConst cU cV R' ts
        else
          (R.addCutLoTimed (α, γ)).bind fun R' ↦
            if t.2.2 = -1 then
              resolveBaseTermsTimed (cConst + t.1) (cU - t.2.1) (cV - t.2.2) R' ts
            else
              resolveBaseTermsTimed cConst cU cV R' ts

private lemma resolveBaseTermsTimed_steps_le (cConst cU cV : ℚ) (R : Region2D) :
    ∀ rem : List (ℚ × ℚ × ℚ),
      (resolveBaseTermsTimed cConst cU cV R rem).steps ≤
        5000 * rem.length ^ 2 +
          10 * (R.cutsLo.length + R.cutsHi.length + 2 * rem.length + 1) ^ 2
  | [] => by
      have h := solveAffineOnRegionTimed_steps_le cConst cU cV R
      simp only [resolveBaseTermsTimed, List.length_nil, sq, Nat.mul_zero, zero_add,
        add_zero] at h ⊢
      omega
  | t :: ts => by
      simp only [resolveBaseTermsTimed, Timed.bind_steps]
      have ho := oracleLineTimed_steps_le cConst cU cV R (t :: ts) (termSlope t) (termIntercept t)
      set C := R.cutsLo.length + R.cutsHi.length
      set S := C + 2 * ts.length + 2
      have hS_sq : S ^ 2 + (2 * S + 1) = (S + 1) ^ 2 := by ring
      have hts_sq : ts.length ^ 2 + (2 * ts.length + 1) = (ts.length + 1) ^ 2 := by ring
      by_cases hv : (oracleLineTimed cConst cU cV R (t :: ts) (termSlope t) (termIntercept t)).val
      · simp only [hv, ↓reduceIte, Timed.bind_steps]
        have ha : (R.addCutHiTimed (termSlope t, termIntercept t)).steps ≤ R.cutsLo.length := by
          simp [Region2D.addCutHiTimed_def, tightenWithHiCut_steps_le]
        set R' := (R.addCutHiTimed (termSlope t, termIntercept t)).val
        have hC : R'.cutsLo.length + R'.cutsHi.length = C + 1 := by
          simp only [R', Region2D.addCutHiTimed_def, Timed.map_val, List.length_cons, C]; omega
        have ih1 := resolveBaseTermsTimed_steps_le (cConst + t.1) (cU - t.2.1) (cV - t.2.2) R' ts
        have ih2 := resolveBaseTermsTimed_steps_le cConst cU cV R' ts
        rw [hC] at ih1 ih2
        have hlen_S : R.cutsLo.length + R.cutsHi.length + 2 * ts.length + 2 = S := rfl
        have hlen_S1 : C + 2 * (ts.length + 1) + 1 = S + 1 := by omega
        have hC_le : C ≤ S := by omega
        simp only [List.length_cons] at ho ⊢
        split_ifs
        · have : C + 1 + 2 * ts.length + 1 = S := by omega
          rw [this] at ih1
          calc _ ≤ (4040 * (ts.length + 1) + 3 * C + 24) + R.cutsLo.length +
                (5000 * ts.length ^ 2 + 10 * S ^ 2) := by omega
            _ ≤ 5000 * (ts.length ^ 2 + (2 * ts.length + 1)) + 10 * (S ^ 2 + (2 * S + 1)) := by
              omega
            _ = 5000 * (ts.length + 1) ^ 2 + 10 * (S + 1) ^ 2 := by
              rw [hts_sq, hS_sq]
        · have : C + 1 + 2 * ts.length + 1 = S := by omega
          rw [this] at ih2
          calc _ ≤ (4040 * (ts.length + 1) + 3 * C + 24) + R.cutsLo.length +
                (5000 * ts.length ^ 2 + 10 * S ^ 2) := by omega
            _ ≤ 5000 * (ts.length ^ 2 + (2 * ts.length + 1)) + 10 * (S ^ 2 + (2 * S + 1)) := by
              omega
            _ = 5000 * (ts.length + 1) ^ 2 + 10 * (S + 1) ^ 2 := by
              rw [hts_sq, hS_sq]
      · have hvf : (oracleLineTimed cConst cU cV R (t :: ts) (termSlope t) (termIntercept t)).val =
            false := Bool.eq_false_of_ne_true hv
        simp only [hvf, Bool.false_eq_true, ↓reduceIte, Timed.bind_steps]
        have ha : (R.addCutLoTimed (termSlope t, termIntercept t)).steps ≤ R.cutsHi.length := by
          simp [Region2D.addCutLoTimed_def, tightenWithLoCut_steps_le]
        set R' := (R.addCutLoTimed (termSlope t, termIntercept t)).val
        have hC : R'.cutsLo.length + R'.cutsHi.length = C + 1 := by
          simp only [R', Region2D.addCutLoTimed_def, Timed.map_val, List.length_cons, C]; omega
        have ih1 := resolveBaseTermsTimed_steps_le (cConst + t.1) (cU - t.2.1) (cV - t.2.2) R' ts
        have ih2 := resolveBaseTermsTimed_steps_le cConst cU cV R' ts
        rw [hC] at ih1 ih2
        have hC_le : C ≤ S := by omega
        simp only [List.length_cons] at ho ⊢
        split_ifs
        · have : C + 1 + 2 * ts.length + 1 = S := by omega
          rw [this] at ih1
          calc _ ≤ (4040 * (ts.length + 1) + 3 * C + 24) + R.cutsHi.length +
                (5000 * ts.length ^ 2 + 10 * S ^ 2) := by omega
            _ ≤ 5000 * (ts.length ^ 2 + (2 * ts.length + 1)) + 10 * (S ^ 2 + (2 * S + 1)) := by
              omega
            _ = 5000 * (ts.length + 1) ^ 2 + 10 * (S + 1) ^ 2 := by
              rw [hts_sq, hS_sq]
        · have : C + 1 + 2 * ts.length + 1 = S := by omega
          rw [this] at ih2
          calc _ ≤ (4040 * (ts.length + 1) + 3 * C + 24) + R.cutsHi.length +
                (5000 * ts.length ^ 2 + 10 * S ^ 2) := by omega
            _ ≤ 5000 * (ts.length ^ 2 + (2 * ts.length + 1)) + 10 * (S ^ 2 + (2 * S + 1)) := by
              omega
            _ = 5000 * (ts.length + 1) ^ 2 + 10 * (S + 1) ^ 2 := by
              rw [hts_sq, hS_sq]

private lemma resolveBaseTermsTimed_spec :
    ∀ (rem : List (ℚ × ℚ × ℚ)) (cConst cU cV : ℚ) (R : Region2D),
      RegionValid R →
      (∀ t ∈ rem, t.2.2 = 1 ∨ t.2.2 = -1) →
      (∃ lb : ℚ, ∀ u v : ℚ, R.InRegion u v → lb ≤ evalObj2D cConst cU cV rem u v) →
      let uv := (resolveBaseTermsTimed cConst cU cV R rem).val
      R.InRegion uv.1 uv.2 ∧
      ∀ u v : ℚ, R.InRegion u v →
        evalObj2D cConst cU cV rem uv.1 uv.2 ≤ evalObj2D cConst cU cV rem u v
  | [], cConst, cU, cV, R, hR, _, hbdd =>
      solveAffineOnRegionTimed_spec hR hbdd
  | t :: ts, cConst, cU, cV, R, hR, hsign, hbdd => by
      have hor := oracleLineTimed_spec hR hbdd (termSlope t) (termIntercept t)
      have hst : t.2.2 = 1 ∨ t.2.2 = -1 := hsign t List.mem_cons_self
      have hts : ∀ a ∈ ts, a.2.2 = 1 ∨ a.2.2 = -1 := fun a ha ↦ hsign a (List.mem_cons_of_mem _ ha)
      simp only [resolveBaseTermsTimed, Timed.bind_val]
      by_cases hv : (oracleLineTimed cConst cU cV R (t :: ts) (termSlope t) (termIntercept t)).val =
          true
      · simp only [hv, ↓reduceIte, Timed.bind_val]
        obtain ⟨u₀, v₀, hu₀, hvu₀⟩ := hor.1 hv
        have hcut := R.addCutHiTimed_spec hR (termSlope t, termIntercept t) ⟨u₀, v₀, hu₀, hvu₀⟩
        set R' := (R.addCutHiTimed (termSlope t, termIntercept t)).val
        have heq_obj : ∀ u v : ℚ, R'.InRegion u v →
            R.InRegion u v ∧
            (if t.2.2 = 1 then
              evalObj2D (cConst + t.1) (cU - t.2.1) (cV - t.2.2) ts u v
            else evalObj2D cConst cU cV ts u v) = evalObj2D cConst cU cV (t :: ts) u v := by
          intro u v huv
          have huv' := (hcut.2.2 u v).mp huv
          have hmax := term_val_sign_lo hst huv'.2
          refine ⟨huv'.1, ?_⟩
          by_cases hm : t.2.2 = 1
          · simp only [hm, ↓reduceIte, evalObj2D_def, List.map_cons, List.sum_cons] at hmax ⊢
            linarith
          · simp only [hm, ↓reduceIte, evalObj2D_def, List.map_cons, List.sum_cons] at hmax ⊢
            linarith
        obtain ⟨lb, hlb⟩ := hbdd
        by_cases hm : t.2.2 = 1
        · simp only [eq_true hm, ↓reduceIte]
          have hbdd' : ∃ lb' : ℚ, ∀ u v : ℚ, R'.InRegion u v →
              lb' ≤ evalObj2D (cConst + t.1) (cU - t.2.1) (cV - t.2.2) ts u v :=
            ⟨lb, fun u v huv ↦ by
              have h := heq_obj u v huv
              simp only [eq_true hm, ↓reduceIte] at h
              rw [h.2]; exact hlb u v h.1⟩
          obtain ⟨hres_R', hres_min⟩ :=
            resolveBaseTermsTimed_spec ts (cConst + t.1) (cU - t.2.1) (cV - t.2.2) R' hcut.1
              hts hbdd'
          have hres := heq_obj _ _ hres_R'
          simp only [eq_true hm, ↓reduceIte] at hres
          refine ⟨hres.1, fun u v huv ↦ ?_⟩
          obtain ⟨u', v', huv', hv', hle⟩ := hor.2.2.1 hv u v huv
          have hu'R' : R'.InRegion u' v' := (hcut.2.2 u' v').mpr ⟨huv', hv'⟩
          have h' := heq_obj u' v' hu'R'
          simp only [eq_true hm, ↓reduceIte] at h'
          calc evalObj2D cConst cU cV (t :: ts) _ _
              = evalObj2D (cConst + t.1) (cU - t.2.1) (cV - t.2.2) ts _ _ := hres.2.symm
            _ ≤ evalObj2D (cConst + t.1) (cU - t.2.1) (cV - t.2.2) ts u' v' :=
                hres_min u' v' hu'R'
            _ = evalObj2D cConst cU cV (t :: ts) u' v' := h'.2
            _ ≤ evalObj2D cConst cU cV (t :: ts) u v := hle
        · simp only [eq_false hm, ↓reduceIte]
          have hbdd' : ∃ lb' : ℚ, ∀ u v : ℚ, R'.InRegion u v →
              lb' ≤ evalObj2D cConst cU cV ts u v :=
            ⟨lb, fun u v huv ↦ by
              have h := heq_obj u v huv
              simp only [eq_false hm, ↓reduceIte] at h
              rw [h.2]; exact hlb u v h.1⟩
          obtain ⟨hres_R', hres_min⟩ :=
            resolveBaseTermsTimed_spec ts cConst cU cV R' hcut.1 hts hbdd'
          have hres := heq_obj _ _ hres_R'
          simp only [eq_false hm, ↓reduceIte] at hres
          refine ⟨hres.1, fun u v huv ↦ ?_⟩
          obtain ⟨u', v', huv', hv', hle⟩ := hor.2.2.1 hv u v huv
          have hu'R' : R'.InRegion u' v' := (hcut.2.2 u' v').mpr ⟨huv', hv'⟩
          have h' := heq_obj u' v' hu'R'
          simp only [eq_false hm, ↓reduceIte] at h'
          calc evalObj2D cConst cU cV (t :: ts) _ _
              = evalObj2D cConst cU cV ts _ _ := hres.2.symm
            _ ≤ evalObj2D cConst cU cV ts u' v' := hres_min u' v' hu'R'
            _ = evalObj2D cConst cU cV (t :: ts) u' v' := h'.2
            _ ≤ evalObj2D cConst cU cV (t :: ts) u v := hle
      · have hvf : (oracleLineTimed cConst cU cV R (t :: ts) (termSlope t) (termIntercept t)).val =
            false := Bool.eq_false_of_ne_true hv
        simp only [hvf, Bool.false_eq_true, ↓reduceIte, Timed.bind_val]
        obtain ⟨u₀, v₀, hu₀, hvu₀⟩ := hor.2.1 hvf
        have hcut := R.addCutLoTimed_spec hR (termSlope t, termIntercept t) ⟨u₀, v₀, hu₀, hvu₀⟩
        set R' := (R.addCutLoTimed (termSlope t, termIntercept t)).val
        have heq_obj : ∀ u v : ℚ, R'.InRegion u v →
            R.InRegion u v ∧
            (if t.2.2 = -1 then
              evalObj2D (cConst + t.1) (cU - t.2.1) (cV - t.2.2) ts u v
            else evalObj2D cConst cU cV ts u v) = evalObj2D cConst cU cV (t :: ts) u v := by
          intro u v huv
          have huv' := (hcut.2.2 u v).mp huv
          have hmax := term_val_sign_hi hst huv'.2
          refine ⟨huv'.1, ?_⟩
          by_cases hm : t.2.2 = -1
          · simp only [hm, ↓reduceIte, evalObj2D_def, List.map_cons, List.sum_cons] at hmax ⊢
            linarith
          · simp only [hm, ↓reduceIte, evalObj2D_def, List.map_cons, List.sum_cons] at hmax ⊢
            linarith
        obtain ⟨lb, hlb⟩ := hbdd
        by_cases hm : t.2.2 = -1
        · simp only [eq_true hm, ↓reduceIte]
          have hbdd' : ∃ lb' : ℚ, ∀ u v : ℚ, R'.InRegion u v →
              lb' ≤ evalObj2D (cConst + t.1) (cU - t.2.1) (cV - t.2.2) ts u v :=
            ⟨lb, fun u v huv ↦ by
              have h := heq_obj u v huv
              simp only [eq_true hm, ↓reduceIte] at h
              rw [h.2]; exact hlb u v h.1⟩
          obtain ⟨hres_R', hres_min⟩ :=
            resolveBaseTermsTimed_spec ts (cConst + t.1) (cU - t.2.1) (cV - t.2.2) R' hcut.1
              hts hbdd'
          have hres := heq_obj _ _ hres_R'
          simp only [eq_true hm, ↓reduceIte] at hres
          refine ⟨hres.1, fun u v huv ↦ ?_⟩
          obtain ⟨u', v', huv', hv', hle⟩ := hor.2.2.2 hvf u v huv
          have hu'R' : R'.InRegion u' v' := (hcut.2.2 u' v').mpr ⟨huv', hv'⟩
          have h' := heq_obj u' v' hu'R'
          simp only [eq_true hm, ↓reduceIte] at h'
          calc evalObj2D cConst cU cV (t :: ts) _ _
              = evalObj2D (cConst + t.1) (cU - t.2.1) (cV - t.2.2) ts _ _ := hres.2.symm
            _ ≤ evalObj2D (cConst + t.1) (cU - t.2.1) (cV - t.2.2) ts u' v' :=
                hres_min u' v' hu'R'
            _ = evalObj2D cConst cU cV (t :: ts) u' v' := h'.2
            _ ≤ evalObj2D cConst cU cV (t :: ts) u v := hle
        · simp only [eq_false hm, ↓reduceIte]
          have hbdd' : ∃ lb' : ℚ, ∀ u v : ℚ, R'.InRegion u v →
              lb' ≤ evalObj2D cConst cU cV ts u v :=
            ⟨lb, fun u v huv ↦ by
              have h := heq_obj u v huv
              simp only [eq_false hm, ↓reduceIte] at h
              rw [h.2]; exact hlb u v h.1⟩
          obtain ⟨hres_R', hres_min⟩ :=
            resolveBaseTermsTimed_spec ts cConst cU cV R' hcut.1 hts hbdd'
          have hres := heq_obj _ _ hres_R'
          simp only [eq_false hm, ↓reduceIte] at hres
          refine ⟨hres.1, fun u v huv ↦ ?_⟩
          obtain ⟨u', v', huv', hv', hle⟩ := hor.2.2.2 hvf u v huv
          have hu'R' : R'.InRegion u' v' := (hcut.2.2 u' v').mpr ⟨huv', hv'⟩
          have h' := heq_obj u' v' hu'R'
          simp only [eq_false hm, ↓reduceIte] at h'
          calc evalObj2D cConst cU cV (t :: ts) _ _
              = evalObj2D cConst cU cV ts _ _ := hres.2.symm
            _ ≤ evalObj2D cConst cU cV ts u' v' := hres_min u' v' hu'R'
            _ = evalObj2D cConst cU cV (t :: ts) u' v' := h'.2
            _ ≤ evalObj2D cConst cU cV (t :: ts) u v := hle

/-! ### Main 2D Dual Prune-and-Search Loop & Complexity -/

/-- Recursive 2D dual minimizer combining Megiddo halving (`solveDual2DStepTimed`) with base
cleanup (`resolveBaseTermsTimed`). -/
@[expose] def solveDual2DLoopTimed (cConst cU cV : ℚ) (R : Region2D)
    (rem : List (ℚ × ℚ × ℚ)) : Timed (ℚ × ℚ) :=
  if _h : rem.length < 16 then
    resolveBaseTermsTimed cConst cU cV R rem
  else
    (solveDual2DStepTimed cConst cU cV R rem).bind fun res ↦
      if _hdec : res.2.2.2.2.length < rem.length then
        solveDual2DLoopTimed res.1 res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2
      else
        resolveBaseTermsTimed cConst cU cV R rem
termination_by rem.length

/-- Cut-accumulation upper bound function for `solveDual2DLoopTimed`. -/
@[expose] def cutsBound2D (k : ℕ) : ℕ :=
  if _h : k < 16 then 2 * k else 2 + cutsBound2D (k - max 1 (k / 16))
termination_by k
decreasing_by omega

private lemma cutsBound2D_le_two_mul_lt32 : ∀ k < 32, cutsBound2D k ≤ 2 * k
  | k, hk => by
      unfold cutsBound2D
      split_ifs with h16
      · omega
      · have ih := cutsBound2D_le_two_mul_lt32 (k - max 1 (k / 16)) (by omega)
        omega

private lemma cutsBound2D_cube_le : ∀ k : ℕ, (cutsBound2D k) ^ 3 ≤ 10000000 * k + 10000000
  | k => by
      by_cases h32 : k < 32
      · have hle := cutsBound2D_le_two_mul_lt32 k h32
        have : cutsBound2D k ≤ 62 := by omega
        calc (cutsBound2D k) ^ 3 ≤ 62 ^ 3 := Nat.pow_le_pow_left this 3
          _ ≤ 10000000 * k + 10000000 := by omega
      · have hk32 : 32 ≤ k := le_of_not_gt h32
        have h16 : ¬ k < 16 := by omega
        rw [cutsBound2D, dite_eq_right fun h ↦ absurd h h16]
        set d := max 1 (k / 16)
        set m := k - d
        have hd_eq : d = k / 16 := by omega
        have hd2 : 2 ≤ d := by omega
        have hd32 : k ≤ 32 * d := by omega
        have hm_lt : m < k := by omega
        have ih := cutsBound2D_cube_le m
        set x := cutsBound2D m
        have hx_le : x ^ 3 ≤ 10312500 * k := by
          have : 10000000 * m + 10000000 ≤ 10312500 * k := by omega
          exact le_trans ih this
        have hdiff : 6 * x ^ 2 + 12 * x + 8 ≤ 10000000 * d := by
          by_cases hx100 : x ≤ 100
          · nlinarith
          · have h7 : 6 * x ^ 2 + 12 * x + 8 ≤ 7 * x ^ 2 := by nlinarith
            have hcube : (7 * x ^ 2) ^ 3 ≤ (10000000 * d) ^ 3 := by
              have h3125 : 312500 * k ≤ 10000000 * d := by omega
              have hkpow : 343 * (10312500 * k) ^ 2 ≤ (312500 * k) ^ 3 := by
                have hk2 : 0 < k ^ 2 := by positivity
                have hnum : 343 * 10312500 ^ 2 ≤ 312500 ^ 3 * k := by omega
                calc 343 * (10312500 * k) ^ 2
                    = (343 * 10312500 ^ 2) * k ^ 2 := by ring
                  _ ≤ (312500 ^ 3 * k) * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hnum
                  _ = (312500 * k) ^ 3 := by ring
              calc (7 * x ^ 2) ^ 3 = 343 * (x ^ 3) ^ 2 := by ring
                _ ≤ 343 * (10312500 * k) ^ 2 := by
                    gcongr
                _ ≤ (312500 * k) ^ 3 := hkpow
                _ ≤ (10000000 * d) ^ 3 := Nat.pow_le_pow_left h3125 3
            have h7le : 7 * x ^ 2 ≤ 10000000 * d :=
              (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp hcube
            exact le_trans h7 h7le
        calc (2 + x) ^ 3 = x ^ 3 + (6 * x ^ 2 + 12 * x + 8) := by ring
          _ ≤ (10000000 * m + 10000000) + 10000000 * d := Nat.add_le_add ih hdiff
          _ = 10000000 * k + 10000000 := by omega

private lemma cutsBound2D_step_ge {a b : ℕ} (ha : 16 ≤ a) (hb : b ≤ a - max 1 (a / 16)) :
    cutsBound2D b + 2 ≤ cutsBound2D a := by
  have hmono : ∀ x y : ℕ, x ≤ y → cutsBound2D x ≤ cutsBound2D y := by
    intro x y hxy
    induction y using Nat.strong_induction_on generalizing x with
    | ind y ih =>
        by_cases hx16 : x < 16
        · by_cases hy16 : y < 16
          · conv_lhs => rw [cutsBound2D, dite_eq_left hx16]
            conv_rhs => rw [cutsBound2D, dite_eq_left hy16]
            omega
          · conv_lhs => rw [cutsBound2D, dite_eq_left hx16]
            have h16_le : 16 ≤ y := by omega
            have hsub_ge : 15 ≤ y - max 1 (y / 16) := by omega
            have h15 : cutsBound2D 15 ≤ cutsBound2D (y - max 1 (y / 16)) :=
              ih (y - max 1 (y / 16)) (by omega) 15 hsub_ge
            have hc15 : cutsBound2D 15 = 30 := by unfold cutsBound2D; simp
            conv_rhs => rw [cutsBound2D, dite_eq_right fun h ↦ absurd h hy16]
            omega
        · have hy16 : ¬ y < 16 := by omega
          conv_lhs => rw [cutsBound2D, dite_eq_right fun h ↦ absurd h hx16]
          conv_rhs => rw [cutsBound2D, dite_eq_right fun h ↦ absurd h hy16]
          have hsub : x - max 1 (x / 16) ≤ y - max 1 (y / 16) := by omega
          have ih' := ih (y - max 1 (y / 16)) (by omega) (x - max 1 (x / 16)) hsub
          omega
  conv_rhs => rw [cutsBound2D, dite_eq_right fun h ↦ absurd h (show ¬ a < 16 by omega)]
  have := hmono b (a - max 1 (a / 16)) hb
  omega

private lemma solveDual2DLoopTimed_steps_le_aux :
    ∀ (N : ℕ) (cConst cU cV : ℚ) (R : Region2D) (rem : List (ℚ × ℚ × ℚ)),
      rem.length = N →
      RegionValid R →
      (∀ t ∈ rem, t.2.2 = 1 ∨ t.2.2 = -1) →
      (∃ lb : ℚ, ∀ u v : ℚ, R.InRegion u v → lb ≤ evalObj2D cConst cU cV rem u v) →
      (solveDual2DLoopTimed cConst cU cV R rem).steps ≤
        400000 * rem.length +
          20 * (R.cutsLo.length + R.cutsHi.length + cutsBound2D rem.length + 1) ^ 3 + 2000000 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
      intro cConst cU cV R rem hN hR hsign hbdd
      subst hN
      unfold solveDual2DLoopTimed
      by_cases h16 : rem.length < 16
      · simp only [h16, ↓reduceDIte]
        have hb := resolveBaseTermsTimed_steps_le cConst cU cV R rem
        have hc : cutsBound2D rem.length = 2 * rem.length := by unfold cutsBound2D; simp [h16]
        rw [hc]
        set S := R.cutsLo.length + R.cutsHi.length + 2 * rem.length + 1
        have hS3 : S ^ 2 ≤ S ^ 3 := by nlinarith [show 1 ≤ S by omega]
        have hr2 : rem.length ^ 2 ≤ 15 * rem.length := by nlinarith [h16]
        omega
      · simp only [h16, ↓reduceDIte]
        have hlen16 : 16 ≤ rem.length := le_of_not_gt h16
        have hspec := solveDual2DStepTimed_spec hR hlen16 hsign hbdd
        set nxt := solveDual2DStepTimed cConst cU cV R rem
        have hdec : nxt.val.2.2.2.2.length < rem.length := by
          have : 1 ≤ max 1 (rem.length / 16) := le_max_left 1 _
          omega
        simp only [Timed.bind_steps, hdec, ↓reduceDIte]
        have hstep : nxt.steps ≤
            12100 * rem.length + 7 * (R.cutsLo.length + R.cutsHi.length) + 60 :=
          solveDual2DStepTimed_steps_le cConst cU cV R rem
        have hih := ih nxt.val.2.2.2.2.length hdec nxt.val.1 nxt.val.2.1 nxt.val.2.2.1
          nxt.val.2.2.2.1 nxt.val.2.2.2.2 rfl hspec.1 hspec.2.2.2.1 hspec.2.2.2.2.2.1
        set C := R.cutsLo.length + R.cutsHi.length
        set C' := nxt.val.2.2.2.1.cutsLo.length + nxt.val.2.2.2.1.cutsHi.length
        have hcb := cutsBound2D_step_ge hlen16 hspec.2.2.1
        set P := C + cutsBound2D rem.length + 1
        set P' := C' + cutsBound2D nxt.val.2.2.2.2.length + 1
        have hP2 : 2 ≤ P := by
          have : 2 ≤ cutsBound2D rem.length := by
            have := cutsBound2D_step_ge hlen16 (le_refl _)
            omega
          omega
        have hPP' : P' + 1 ≤ P := by omega
        have hP1 : 1 ≤ P - 1 := by omega
        have hdiff : (P - 1) ^ 3 + 3 * (P - 1) ^ 2 + 3 * (P - 1) + 1 = P ^ 3 := by
          zify [show 1 ≤ P by omega]; ring
        have hsq : P - 1 ≤ (P - 1) ^ 2 := by nlinarith
        have hC_le : C ≤ P := by omega
        have hcub_drop : 20 * P' ^ 3 + 7 * C + 60 ≤ 20 * P ^ 3 := by
          have h1 : P' ^ 3 ≤ (P - 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
        have hrem_drop : 400000 * nxt.val.2.2.2.2.length + 12100 * rem.length ≤
            400000 * rem.length := by
          have hq : rem.length / 16 ≤ max 1 (rem.length / 16) := le_max_right _ _
          have hrem31 : rem.length ≤ 31 * (rem.length / 16) := by omega
          omega
        omega

private lemma solveDual2DLoopTimed_spec_aux :
    ∀ (N : ℕ) (cConst cU cV : ℚ) (R : Region2D) (rem : List (ℚ × ℚ × ℚ)),
      rem.length = N →
      RegionValid R →
      (∀ t ∈ rem, t.2.2 = 1 ∨ t.2.2 = -1) →
      (∃ lb : ℚ, ∀ u v : ℚ, R.InRegion u v → lb ≤ evalObj2D cConst cU cV rem u v) →
      let uv := (solveDual2DLoopTimed cConst cU cV R rem).val
      R.InRegion uv.1 uv.2 ∧
      ∀ u v : ℚ, R.InRegion u v →
        evalObj2D cConst cU cV rem uv.1 uv.2 ≤ evalObj2D cConst cU cV rem u v := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
      intro cConst cU cV R rem hN hR hsign hbdd
      subst hN
      unfold solveDual2DLoopTimed
      by_cases h16 : rem.length < 16
      · simp only [h16, ↓reduceDIte]
        exact resolveBaseTermsTimed_spec rem cConst cU cV R hR hsign hbdd
      · simp only [h16, ↓reduceDIte]
        have hlen16 : 16 ≤ rem.length := le_of_not_gt h16
        have hspec := solveDual2DStepTimed_spec hR hlen16 hsign hbdd
        set nxt := solveDual2DStepTimed cConst cU cV R rem
        have hdec : nxt.val.2.2.2.2.length < rem.length := by
          have : 1 ≤ max 1 (rem.length / 16) := le_max_left 1 _
          omega
        simp only [Timed.bind_val, hdec, ↓reduceDIte]
        have hih := ih nxt.val.2.2.2.2.length hdec nxt.val.1 nxt.val.2.1 nxt.val.2.2.1
          nxt.val.2.2.2.1 nxt.val.2.2.2.2 rfl hspec.1 hspec.2.2.2.1 hspec.2.2.2.2.2.1
        obtain ⟨huv_R', huv_min'⟩ := hih
        have huv := hspec.2.2.2.2.1 _ _ huv_R'
        refine ⟨huv.1, fun u v hRuv ↦ ?_⟩
        obtain ⟨u', v', hu'v', hle⟩ := hspec.2.2.2.2.2.2 u v hRuv
        calc evalObj2D cConst cU cV rem _ _
            = evalObj2D nxt.val.1 nxt.val.2.1 nxt.val.2.2.1 nxt.val.2.2.2.2 _ _ := huv.2.symm
          _ ≤ evalObj2D nxt.val.1 nxt.val.2.1 nxt.val.2.2.1 nxt.val.2.2.2.2 u' v' :=
              huv_min' u' v' hu'v'
          _ ≤ evalObj2D cConst cU cV rem u v := hle

namespace ColoredKnapsack

/-- Computable $O(n)$ 2D dual solver minimizing `I.dualObj2D cStar u v` over `0 ≤ u`, `v : ℚ`
using Megiddo's 2D prune-and-search algorithm, independent of `m`. -/
@[expose] def solveDual2DTimed {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m) :
    Timed (ℚ × ℚ) :=
  solveDual2DLoopTimed 0 (I.capacity : ℚ) 1 ⟨some 0, none, [], []⟩ (I.dualInitTerms cStar)

private lemma dualInitRegion_valid : RegionValid ⟨some 0, none, [], []⟩ :=
  ⟨⟨0, fun l hl ↦ by injection hl with hl'; exact le_of_eq hl'.symm, fun _ h ↦ by simp at h⟩,
    fun _ _ _ hl ↦ by simp at hl⟩

private lemma dualInitRegion_inRegion (u v : ℚ) :
    (⟨some 0, none, [], []⟩ : Region2D).InRegion u v ↔ 0 ≤ u := by
  simp only [Region2D.InRegion_def, InIntervalQ_def]
  constructor
  · rintro ⟨h1, _, _⟩; exact h1.1 0 rfl
  · intro hu
    exact ⟨⟨fun l hl ↦ by injection hl with hl'; subst hl'; exact hu, fun _ h ↦ by simp at h⟩,
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩

/-- Linear execution-step bound for `solveDual2DTimed` independent of `m`. -/
theorem solveDual2DTimed_steps_le {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    (hbdd : ∃ lb : ℚ, ∀ u v : ℚ, 0 ≤ u → lb ≤ I.dualObj2D cStar u v) :
    (I.solveDual2DTimed cStar).steps ≤ 1700000000 * n + 1700000000 := by
  obtain ⟨lb, hlb⟩ := hbdd
  have hbdd' : ∃ lb' : ℚ, ∀ u v : ℚ, (⟨some 0, none, [], []⟩ : Region2D).InRegion u v →
      lb' ≤ evalObj2D 0 (I.capacity : ℚ) 1 (I.dualInitTerms cStar) u v := by
    refine ⟨lb, fun u v huv ↦ ?_⟩
    rw [← I.dualObj2D_eq_evalObj2D cStar u v]
    exact hlb u v ((dualInitRegion_inRegion u v).mp huv)
  have hsign : ∀ t ∈ I.dualInitTerms cStar, t.2.2 = 1 ∨ t.2.2 = -1 :=
    fun t ht ↦ (I.dualInitTerms_mem cStar ht).2
  have h := solveDual2DLoopTimed_steps_le_aux n 0 (I.capacity : ℚ) 1
    ⟨some 0, none, [], []⟩ (I.dualInitTerms cStar) (I.dualInitTerms_length cStar)
    dualInitRegion_valid hsign hbdd'
  have hcub := cutsBound2D_cube_le (I.dualInitTerms cStar).length
  have hle1 : (0 + 0 + cutsBound2D (I.dualInitTerms cStar).length + 1) ^ 3 ≤
      8 * (cutsBound2D (I.dualInitTerms cStar).length) ^ 3 + 8 := by
    rcases Nat.eq_zero_or_pos (cutsBound2D (I.dualInitTerms cStar).length) with h0 | hpos
    · simp [h0]
    · have : cutsBound2D (I.dualInitTerms cStar).length + 1 ≤
          2 * cutsBound2D (I.dualInitTerms cStar).length := by omega
      calc (0 + 0 + cutsBound2D (I.dualInitTerms cStar).length + 1) ^ 3
          ≤ (2 * cutsBound2D (I.dualInitTerms cStar).length) ^ 3 :=
            Nat.pow_le_pow_left (by omega) 3
        _ = 8 * (cutsBound2D (I.dualInitTerms cStar).length) ^ 3 := by ring
        _ ≤ _ := Nat.le_add_right _ 8
  rw [I.dualInitTerms_length cStar] at h hcub hle1
  simp only [solveDual2DTimed, List.length_nil, zero_add] at h hle1 ⊢
  omega

/-- Global optimality specification of `solveDual2DTimed` over `u ≥ 0, v ∈ ℚ`. -/
theorem solveDual2DTimed_spec {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    (hbdd : ∃ lb : ℚ, ∀ u v : ℚ, 0 ≤ u → lb ≤ I.dualObj2D cStar u v) :
    let uv := (I.solveDual2DTimed cStar).val
    0 ≤ uv.1 ∧ ∀ u v : ℚ, 0 ≤ u → I.dualObj2D cStar uv.1 uv.2 ≤ I.dualObj2D cStar u v := by
  obtain ⟨lb, hlb⟩ := hbdd
  have hbdd' : ∃ lb' : ℚ, ∀ u v : ℚ, (⟨some 0, none, [], []⟩ : Region2D).InRegion u v →
      lb' ≤ evalObj2D 0 (I.capacity : ℚ) 1 (I.dualInitTerms cStar) u v := by
    refine ⟨lb, fun u v huv ↦ ?_⟩
    rw [← I.dualObj2D_eq_evalObj2D cStar u v]
    exact hlb u v ((dualInitRegion_inRegion u v).mp huv)
  have hsign : ∀ t ∈ I.dualInitTerms cStar, t.2.2 = 1 ∨ t.2.2 = -1 :=
    fun t ht ↦ (I.dualInitTerms_mem cStar ht).2
  have h := solveDual2DLoopTimed_spec_aux n 0 (I.capacity : ℚ) 1
    ⟨some 0, none, [], []⟩ (I.dualInitTerms cStar) (I.dualInitTerms_length cStar)
    dualInitRegion_valid hsign hbdd'
  refine ⟨(dualInitRegion_inRegion _ _).mp h.1, fun u v hu ↦ ?_⟩
  rw [I.dualObj2D_eq_evalObj2D, I.dualObj2D_eq_evalObj2D]
  exact h.2 u v ((dualInitRegion_inRegion u v).mpr hu)

end ColoredKnapsack

end Papers.arxiv_2609_17713

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Russell Luke, Titus Pinta, Qinyu Yan,
   "First-Order Analysis of Optimization in Uniformly Convex Metric Spaces: Directional
   Subderivatives and Basic Descent", arXiv:2607.20677 (v1), https://arxiv.org/abs/2607.20677.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20677.Smoothness

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Non-Open Domain Counterexample for Theorem 1.1

Explicit counterexample on `EuclideanSpace ℝ (Fin 2)` demonstrating that literal Theorem 1.1 in
`arXiv:2607.20677v1` (*First-Order Analysis of Optimization in
Uniformly Convex Metric Spaces: Directional Subderivatives and Basic Descent* by D. Russell Luke,
Titus Pinta, and Qinyu Yan) fails on closed non-open convex sets `U = [0, 1] × {0}` when neither
`U ∈ 𝓝 (x k)` nor `lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ U` is assumed, formalized under
standard Lean axioms inside `namespace Papers.arxiv_2607_20677`.

## Main declarations

- `theorem11_nonopen_counterexample`: on `EuclideanSpace ℝ (Fin 2)` with the non-open closed
  convex segment `U = [0, 1] × {0}`, a globally continuous function `f`, unique global minimizer in
  `geodesicInterior U`, `HasLocalUniformLipschitzGradOn U 2 f`, and an infinite bounded-step BD
  trajectory in `geodesicInterior U` satisfying Theorem 1.1(a)–(c) where `d⁻ ≤ -1/2` and
  `D⁻ ≤ -2` for all `k`.

## Source correspondence

In `LukPinYan_arxiv.tex` (`arXiv:2607.20677v1`):
- Theorem 1.1 (lines 196–223 and proof lines 789–795):
  `theorem11_nonopen_counterexample` refutes the literal non-open statement when both
  `U ∈ 𝓝 (x k)` and `lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ U` are omitted.
-/

public section

namespace Papers.arxiv_2607_20677

open Filter Metric Set
open scoped Topology ENNReal

section Theorem11Counterexample

private lemma euc2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma euc2_dist_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma euc2_abs_fst_sub_le_dist (u v : EuclideanSpace ℝ (Fin 2)) :
    |u 0 - v 0| ≤ dist u v := by
  rw [euc2_dist_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private lemma not_summable_one_div_add_eight :
    ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 8)) := by
  intro hs
  have hcomp : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
    rw [← summable_nat_add_iff 8]
    exact hs.congr fun k ↦ by simp
  exact Real.not_summable_one_div_natCast hcomp

private lemma summable_one_div_add_eight_sq :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 8) ^ 2) := by
  have hbase : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by simp
  rw [← summable_nat_add_iff 8] at hbase
  exact hbase.congr fun k ↦ by simp

private noncomputable def ce11U (k : ℕ) : ℝ :=
  1 / 2 + (-1 : ℝ) ^ k / ((k : ℝ) + 8)

private noncomputable def ce11R (k : ℕ) : ℝ :=
  1 / (16 * ((k : ℝ) + 10) ^ 2)

private lemma ce11R_pos (k : ℕ) : 0 < ce11R k := by
  unfold ce11R; positivity

private lemma ce11U_sub_half_abs (k : ℕ) : |ce11U k - 1 / 2| = 1 / ((k : ℝ) + 8) := by
  rw [ce11U, add_sub_cancel_left, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity)]

private lemma ce11U_mem_Ioo (k : ℕ) : ce11U k ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  have hle : |ce11U k - 1 / 2| ≤ 1 / 8 := by
    rw [ce11U_sub_half_abs]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  obtain ⟨h1, h2⟩ := abs_le.1 hle
  exact ⟨by linarith, by linarith⟩

private lemma ce11R_lt_half_gap (k : ℕ) : ce11R k < 1 / (2 * ((k : ℝ) + 8)) := by
  rw [ce11R]
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

private lemma ce11_gap_lower {k j : ℕ} (hkj : k < j) :
    2 / (((k : ℝ) + 8) * ((k : ℝ) + 10)) ≤ |ce11U k - ce11U j| := by
  have hsk : (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 := by
    have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    exact sq_eq_one_iff.1 hsq
  have hsj : (-1 : ℝ) ^ j = 1 ∨ (-1 : ℝ) ^ j = -1 := by
    have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    exact sq_eq_one_iff.1 hsq
  by_cases hpar : (-1 : ℝ) ^ k = (-1 : ℝ) ^ j
  · have hj_ne : j ≠ k + 1 := by
      intro h
      rw [h, pow_succ] at hpar
      rcases hsk with h1 | h1 <;> linarith
    have hkj2 : k + 2 ≤ j := by omega
    have hj_ge : (k : ℝ) + 10 ≤ (j : ℝ) + 8 := by
      have : ((k + 2 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 hkj2
      push_cast at this; linarith
    have hinv : 1 / ((j : ℝ) + 8) ≤ 1 / ((k : ℝ) + 10) :=
      one_div_le_one_div_of_le (by positivity) hj_ge
    have hinv_k : 1 / ((j : ℝ) + 8) ≤ 1 / ((k : ℝ) + 8) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hdiff : ce11U k - ce11U j =
        (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 8) - 1 / ((j : ℝ) + 8)) := by
      rw [ce11U, ce11U, ← hpar]; ring
    rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (sub_nonneg.2 hinv_k)]
    have heq : 2 / (((k : ℝ) + 8) * ((k : ℝ) + 10)) =
        1 / ((k : ℝ) + 8) - 1 / ((k : ℝ) + 10) := by
      field_simp [show (k : ℝ) + 8 ≠ 0 by positivity, show (k : ℝ) + 10 ≠ 0 by positivity]
      ring
    linarith
  · have hopp : (-1 : ℝ) ^ j = -(-1 : ℝ) ^ k := by
      rcases hsk with h1 | h1 <;> rcases hsj with h2 | h2 <;>
        simp [h1, h2] at hpar ⊢
    have hdiff : ce11U k - ce11U j =
        (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 8) + 1 / ((j : ℝ) + 8)) := by
      rw [ce11U, ce11U, hopp]; ring
    rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity)]
    have hle1 : 2 / (((k : ℝ) + 8) * ((k : ℝ) + 10)) ≤ 1 / ((k : ℝ) + 8) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    linarith [show (0 : ℝ) < 1 / ((j : ℝ) + 8) by positivity]

private lemma ce11_strip_disjoint {s : ℝ} {k j : ℕ}
    (hk : |s - ce11U k| < ce11R k) (hj : |s - ce11U j| < ce11R j) : k = j := by
  by_contra hne
  have aux {a b : ℕ} (hab : a < b) (ha : |s - ce11U a| < ce11R a)
      (hb : |s - ce11U b| < ce11R b) : False := by
    have htri : |ce11U a - ce11U b| < ce11R a + ce11R b := by
      have h1 : |ce11U a - ce11U b| ≤ |ce11U a - s| + |s - ce11U b| := by
        simpa [sub_eq_add_neg, add_assoc] using abs_sub_le (ce11U a) s (ce11U b)
      rw [abs_sub_comm (ce11U a) s] at h1
      linarith
    have hrb_le : ce11R b ≤ ce11R a := by
      rw [ce11R, ce11R]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hle : (a : ℝ) + 10 ≤ (b : ℝ) + 10 := by
        have := (Nat.cast_le (α := ℝ)).2 hab.le; linarith
      nlinarith
    have hlow := ce11_gap_lower hab
    have hcmp : 1 / (8 * ((a : ℝ) + 10) ^ 2) < 2 / (((a : ℝ) + 8) * ((a : ℝ) + 10)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      nlinarith
    have hr2 : ce11R a + ce11R a = 1 / (8 * ((a : ℝ) + 10) ^ 2) := by
      rw [ce11R]; field_simp; ring
    linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux h hk hj
  · exact aux h hj hk

private noncomputable def ce11BumpTerm (k : ℕ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if v 0 = ce11U k then 0 else
    min (max 0 (ce11R k - |v 0 - ce11U k|))
      (min |v 0 - ce11U k| (|v 1| / |v 0 - ce11U k|))

private lemma ce11BumpTerm_nonneg (k : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ce11BumpTerm k v := by
  rw [ce11BumpTerm]; split_ifs
  · exact le_rfl
  · exact le_min (le_max_left _ _) (le_min (abs_nonneg _) (by positivity))

private lemma ce11BumpTerm_le_abs_sub (k : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    ce11BumpTerm k v ≤ |v 0 - ce11U k| := by
  rw [ce11BumpTerm]; split_ifs
  · exact abs_nonneg _
  · exact (min_le_right _ _).trans (min_le_left _ _)

private lemma ce11BumpTerm_le_R (k : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    ce11BumpTerm k v ≤ ce11R k := by
  rw [ce11BumpTerm]; split_ifs
  · exact (ce11R_pos k).le
  · exact (min_le_left _ _).trans (max_le (ce11R_pos k).le (sub_le_self _ (abs_nonneg _)))

private lemma ce11BumpTerm_eq_zero_of_le {k : ℕ} {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ce11R k ≤ |v 0 - ce11U k|) : ce11BumpTerm k v = 0 := by
  rw [ce11BumpTerm]; split_ifs
  · rfl
  · rw [max_eq_left (sub_nonpos.2 hv),
      min_eq_left (le_min (abs_nonneg _) (by positivity))]

private lemma ce11BumpTerm_eq_zero_of_snd_zero {k : ℕ} {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v 1 = 0) : ce11BumpTerm k v = 0 := by
  rw [ce11BumpTerm]; split_ifs
  · rfl
  · simp only [hv, abs_zero, zero_div]
    have hmin : min |v 0 - ce11U k| 0 = 0 := min_eq_right (abs_nonneg _)
    rw [hmin, min_eq_right (le_max_left _ _)]

private lemma ce11BumpTerm_le_sq_quarter (k : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    ce11BumpTerm k v ≤ (v 0 - 1 / 2) ^ 2 / 4 := by
  by_cases hv : |v 0 - ce11U k| < ce11R k
  · have hgap : 1 / (2 * ((k : ℝ) + 10)) < |v 0 - 1 / 2| := by
      have h1 : 1 / (2 * ((k : ℝ) + 10)) < 1 / (2 * ((k : ℝ) + 8)) := by
        refine one_div_lt_one_div_of_lt (by positivity) ?_
        linarith
      have h2 : 1 / (2 * ((k : ℝ) + 8)) < 1 / ((k : ℝ) + 8) - ce11R k := by
        have hlt := ce11R_lt_half_gap k
        have heq : 1 / ((k : ℝ) + 8) - 1 / (2 * ((k : ℝ) + 8)) = 1 / (2 * ((k : ℝ) + 8)) := by
          field_simp [show (k : ℝ) + 8 ≠ 0 by positivity]; ring
        linarith
      have htri : |ce11U k - 1 / 2| - |v 0 - ce11U k| ≤ |v 0 - 1 / 2| := by
        have h := abs_sub_le (ce11U k) (v 0) (1 / 2)
        rw [abs_sub_comm (ce11U k) (v 0)] at h
        linarith
      rw [ce11U_sub_half_abs] at htri
      linarith
    have hsq : (1 / (2 * ((k : ℝ) + 10))) ^ 2 < |v 0 - 1 / 2| ^ 2 :=
      sq_lt_sq' (by linarith [show (0 : ℝ) < 1 / (2 * ((k : ℝ) + 10)) by positivity]) hgap
    rw [sq_abs] at hsq
    have hr_eq : ce11R k = (1 / (2 * ((k : ℝ) + 10))) ^ 2 / 4 := by
      rw [ce11R]; field_simp; ring
    exact (ce11BumpTerm_le_R k v).trans (by linarith)
  · rw [ce11BumpTerm_eq_zero_of_le (not_lt.1 hv)]
    positivity

private lemma continuous_ce11BumpTerm (k : ℕ) : Continuous (ce11BumpTerm k) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v 0 = ce11U k
  · rw [Metric.continuousAt_iff]
    refine fun ε hε ↦ ⟨ε, hε, fun {w} hw ↦ ?_⟩
    rw [Real.dist_eq, show ce11BumpTerm k v = 0 by simp [ce11BumpTerm, hv], sub_zero,
      abs_of_nonneg (ce11BumpTerm_nonneg k w)]
    have hw0 : |w 0 - ce11U k| ≤ dist w v := by
      simpa only [← hv] using euc2_abs_fst_sub_le_dist w v
    exact ((ce11BumpTerm_le_abs_sub k w).trans hw0).trans_lt hw
  · have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | w 0 ≠ ce11U k} :=
      isOpen_ne.preimage (PiLp.continuous_apply 2 _ 0)
    have hc0 : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ |w 0 - ce11U k|) :=
      continuous_abs.comp ((PiLp.continuous_apply 2 _ 0).sub continuous_const)
    have hc1 : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ |w 1|) :=
      continuous_abs.comp (PiLp.continuous_apply 2 _ 1)
    have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
        min (max 0 (ce11R k - |w 0 - ce11U k|))
          (min |w 0 - ce11U k| (|w 1| / |w 0 - ce11U k|))) v := by
      refine (continuousAt_const.max (continuousAt_const.sub hc0.continuousAt)).min
        (hc0.continuousAt.min (hc1.continuousAt.div hc0.continuousAt ?_))
      exact abs_ne_zero.2 (sub_ne_zero.2 hv)
    refine hcont.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hv] with w hw
    rw [ce11BumpTerm, ite_eq_right (fun h ↦ absurd h hw)]

private noncomputable def ce11Bump (v : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical
  exact if h : ∃ k : ℕ, |v 0 - ce11U k| < ce11R k then ce11BumpTerm (Nat.find h) v else 0

private lemma ce11Bump_nonneg (v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ce11Bump v := by
  classical
  unfold ce11Bump; split_ifs
  · exact ce11BumpTerm_nonneg _ v
  · exact le_rfl

private lemma ce11Bump_le_sq_quarter (v : EuclideanSpace ℝ (Fin 2)) :
    ce11Bump v ≤ (v 0 - 1 / 2) ^ 2 / 4 := by
  classical
  unfold ce11Bump; split_ifs
  · exact ce11BumpTerm_le_sq_quarter _ v
  · positivity

private lemma ce11Bump_eq_zero_of_snd_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v 1 = 0) :
    ce11Bump v = 0 := by
  classical
  unfold ce11Bump; split_ifs
  · exact ce11BumpTerm_eq_zero_of_snd_zero hv
  · rfl

private lemma ce11Bump_eq_term_of_lt {v : EuclideanSpace ℝ (Fin 2)} {k : ℕ}
    (hk : |v 0 - ce11U k| < ce11R k) : ce11Bump v = ce11BumpTerm k v := by
  classical
  have hex : ∃ j : ℕ, |v 0 - ce11U j| < ce11R j := ⟨k, hk⟩
  rw [ce11Bump, dite_eq_left hex, ce11_strip_disjoint (Nat.find_spec hex) hk]

private lemma ce11Bump_eq_zero_of_fst_half {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 = 1 / 2) :
    ce11Bump v = 0 := by
  classical
  have hno : ¬ ∃ k : ℕ, |v 0 - ce11U k| < ce11R k := by
    rintro ⟨k, hk⟩
    rw [hv, abs_sub_comm, ce11U_sub_half_abs] at hk
    have hlt := ce11R_lt_half_gap k
    have hhalf : 1 / (2 * ((k : ℝ) + 8)) ≤ 1 / ((k : ℝ) + 8) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  rw [ce11Bump, dite_eq_right hno]

private lemma continuous_ce11Bump : Continuous ce11Bump := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v 0 = 1 / 2
  · rw [ContinuousAt, ce11Bump_eq_zero_of_fst_half hv]
    have hsq_tend : Tendsto (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0 - 1 / 2) ^ 2 / 4)
        (𝓝 v) (𝓝 0) := by
      have hc : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0 - 1 / 2) ^ 2 / 4) := by
        have h0 := PiLp.continuous_apply (p := 2) (fun _ : Fin 2 ↦ ℝ) 0
        fun_prop
      simpa [hv] using (hc.continuousAt (x := v)).tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_tend
      ce11Bump_nonneg ce11Bump_le_sq_quarter
  · set δ : ℝ := |v 0 - 1 / 2| / 2
    have hδ : 0 < δ := half_pos (abs_pos.2 (sub_ne_zero.2 hv))
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hδ)
    have hfar (k : ℕ) (hk : K ≤ k) {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ ball v (δ / 2)) :
        ce11R k ≤ |w 0 - ce11U k| := by
      have hw0 : |w 0 - v 0| < δ / 2 :=
        (euc2_abs_fst_sub_le_dist w v).trans_lt (mem_ball.1 hw)
      have hv_eq : 2 * δ = |v 0 - 1 / 2| := by dsimp only [δ]; ring
      have hw_half : 3 * δ / 2 < |w 0 - 1 / 2| := by
        have htri : |v 0 - 1 / 2| ≤ |v 0 - w 0| + |w 0 - 1 / 2| := abs_sub_le _ _ _
        rw [abs_sub_comm (v 0) (w 0)] at htri
        linarith
      have hU_lt : |ce11U k - 1 / 2| < δ / 2 := by
        rw [ce11U_sub_half_abs]
        have h1 : 1 / ((k : ℝ) + 8) ≤ 1 / ((K : ℝ) + 1) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have := (Nat.cast_le (α := ℝ)).2 hk
          linarith
        exact h1.trans_lt hK
      have hR_lt : ce11R k < δ / 2 := (ce11R_lt_half_gap k).trans <| by
        have h1 : 1 / (2 * ((k : ℝ) + 8)) ≤ 1 / ((k : ℝ) + 8) :=
          one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        exact h1.trans_lt (by simpa only [ce11U_sub_half_abs] using hU_lt)
      have htri2 : |w 0 - 1 / 2| ≤ |w 0 - ce11U k| + |ce11U k - 1 / 2| := abs_sub_le _ _ _
      linarith
    have heq_on : ∀ w ∈ ball v (δ / 2),
        ce11Bump w = ∑ k ∈ Finset.range K, ce11BumpTerm k w := by
      classical
      intro w hw
      by_cases hex : ∃ k : ℕ, |w 0 - ce11U k| < ce11R k
      · set k₀ := Nat.find hex
        have hk₀_lt : |w 0 - ce11U k₀| < ce11R k₀ := Nat.find_spec hex
        have hk₀_range : k₀ ∈ Finset.range K := by
          rw [Finset.mem_range]
          by_contra hnot
          exact absurd hk₀_lt (not_lt.2 (hfar k₀ (not_lt.1 hnot) hw))
        rw [ce11Bump, dite_eq_left hex]
        symm
        refine Finset.sum_eq_single k₀ (fun j _ hjk ↦ ?_) (fun hk_not ↦ absurd hk₀_range hk_not)
        refine ce11BumpTerm_eq_zero_of_le (not_lt.1 fun hj_lt ↦ hjk ?_)
        exact ce11_strip_disjoint hj_lt hk₀_lt
      · rw [ce11Bump, dite_eq_right hex]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ce11BumpTerm_eq_zero_of_le (not_lt.1 fun hk ↦ ?_)
        exact hex ⟨k, hk⟩
    have hcont_sum : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦
        ∑ k ∈ Finset.range K, ce11BumpTerm k w) := by
      suffices h : ∀ n : ℕ, Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦
          ∑ k ∈ Finset.range n, ce11BumpTerm k w) from h K
      intro n
      induction n with
      | zero => simpa using continuous_const
      | succ n ih =>
        convert ih.add (continuous_ce11BumpTerm n) using 1
        ext w
        exact Finset.sum_range_succ (fun k ↦ ce11BumpTerm k w) n
    refine hcont_sum.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds v (half_pos hδ)] with w hw
    exact heq_on w hw

private noncomputable def ce11Fn (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (v 0 - 1 / 2) ^ 2 + (v 1) ^ 2 - 2 * ce11Bump v

private noncomputable def ce11X (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ce11U k, 0]

private noncomputable def ce11Y (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ce11U k - (-1 : ℝ) ^ k * (1 / 4), 0]

private noncomputable def ce11Lam (k : ℕ) : ℝ :=
  4 * (1 / ((k : ℝ) + 8) + 1 / ((k : ℝ) + 9))

/-- **Theorem 1.1 Non-Open `U` Counterexample**: on `G = EuclideanSpace ℝ (Fin 2)` with the closed
non-open convex segment `U = [0, 1] × {0}`, there exist a continuous function `f`, a non-terminating
bounded-step Basic Descent sequence `(x, y, lam)` in `geodesicInterior U` with `argmin (ofRealFn f)`
nonempty and contained in `geodesicInterior U`, `HasLocalUniformLipschitzGradOn U 2 f`, strict
decrease, `∑ (lam_k d_k)^2 < ∞`, and `∑ lam_k d_k = ∞`, yet `d⁻ f(x^k)[γ_{[x^k, y^k]}] ≤ -1/2`
and `D⁻ f(x^k)[γ_{[x^k, y^k]}] ≤ -2` for all `k` (disproving literal Theorem 1.1(i)–(ii) when
`U ∈ 𝓝 (x^k)` and `lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ U` are omitted). -/
theorem theorem11_nonopen_counterexample :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {v | v 0 ∈ Icc (0 : ℝ) 1 ∧ v 1 = 0}
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℕ → EuclideanSpace ℝ (Fin 2)) (lam : ℕ → ℝ),
      IsGeodesicallyConvex U ∧
        ¬ IsOpen U ∧
        Continuous f ∧
        HasLocalUniformLipschitzGradOn U 2 f ∧
        (∀ k : ℕ, x k ∈ geodesicInterior U ∧ y k ∈ geodesicInterior U) ∧
        IsBDSequenceOn U (ofRealFn f) x y lam ∧
        (argmin (ofRealFn f)).Nonempty ∧
        argmin (ofRealFn f) ⊆ geodesicInterior U ∧
        (∀ k : ℕ, f (uniqueGeodesic (x k) (y k) (lam k)) < f (x k)) ∧
        (∀ k : ℕ, f (x (k + 1)) < f (x k)) ∧
        Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
        ¬ Summable (fun k ↦ lam k * dist (x k) (y k)) ∧
        (∀ k : ℕ, dist (x k) (y k) = 1 / 4) ∧
        (¬ ∃ xBar : EuclideanSpace ℝ (Fin 2), ConvergesFinitelyOn U x xBar) ∧
        (∀ k : ℕ,
          dirSubderiv (ofRealFn f) (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) ≤
            ((-1 / 2 : ℝ) : EReal)) ∧
        (∀ k : ℕ,
          normDirSubderiv (ofRealFn f) (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) ≤
            ((-2 : ℝ) : EReal)) ∧
        ¬ Tendsto
          (fun k ↦ dirSubderiv (ofRealFn f) (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)))
          atTop (𝓝 0) ∧
        limsup
          (fun k ↦ dirSubderiv (ofRealFn f) (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)))
          atTop < 0 ∧
        limsup
          (fun k ↦ normDirSubderiv (ofRealFn f) (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)))
          atTop < 0 := by
  intro U
  refine ⟨ce11Fn, ce11X, ce11Y, ce11Lam, ?_⟩
  have hU_cvx : IsGeodesicallyConvex U := by
    rw [isGeodesicallyConvex_iff_uniqueGeodesic]
    intro u hu v hv t ht
    rw [mem_ofPred, uniqueGeodesic_eq_lineMap u v ht]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨⟨by nlinarith [hu.1.1, hv.1.1, ht.1, ht.2],
      by nlinarith [hu.1.2, hv.1.2, ht.1, ht.2]⟩, by simp [hu.2, hv.2]⟩
  have hU_not_open : ¬ IsOpen U := by
    intro hopen
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (0 : EuclideanSpace ℝ (Fin 2))
      ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
    have hmem : WithLp.toLp 2 ![0, r / 2] ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
      rw [mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hr.le,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
        sq_abs]
      have h0 : (WithLp.toLp 2 ![0, r / 2]) 0 = 0 := rfl
      have h1 : (WithLp.toLp 2 ![0, r / 2]) 1 = r / 2 := rfl
      rw [h0, h1]
      nlinarith
    have hU := hball hmem
    have h1 : (WithLp.toLp 2 ![0, r / 2]) 1 = 0 := hU.2
    have h1' : (WithLp.toLp 2 ![0, r / 2]) 1 = r / 2 := rfl
    linarith
  have hf_cont : Continuous ce11Fn := by
    have h0 := PiLp.continuous_apply (p := 2) (fun _ : Fin 2 ↦ ℝ) 0
    have h1 := PiLp.continuous_apply (p := 2) (fun _ : Fin 2 ↦ ℝ) 1
    exact (((h0.sub continuous_const).pow 2).add (h1.pow 2)).sub
      (continuous_const.mul continuous_ce11Bump)
  have hf_on_U {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ U) :
      ce11Fn v = (v 0 - 1 / 2) ^ 2 := by
    rw [ce11Fn, hv.2, ce11Bump_eq_zero_of_snd_zero hv.2]
    ring
  have hf_dir_U {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ U) (hv : v ∈ U) :
      dirDeriv (ofRealFn ce11Fn) u (CenteredGeodesic.ofEndpoint u v) =
        2 * (u 0 - 1 / 2) * (v 0 - u 0) := by
    have hd : HasDerivAt (fun t : ℝ ↦ (u 0 - 1 / 2 + t * (v 0 - u 0)) ^ 2)
        (2 * (u 0 - 1 / 2) * (v 0 - u 0)) 0 := by
      have hg := ((hasDerivAt_const (0 : ℝ) (u 0 - 1 / 2)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (v 0 - u 0))).fun_pow 2
      simpa using hg.congr_deriv (by ring)
    refine (hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi <|
      hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_).2
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmem := (isGeodesicallyConvex_iff_uniqueGeodesic.1 hU_cvx) u hu v hv t
        ⟨ht.1.le, ht.2.le⟩
      rw [CenteredGeodesic.ofEndpoint_apply, hf_on_U hmem,
        uniqueGeodesic_eq_lineMap u v ⟨ht.1.le, ht.2.le⟩]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring_nf
    · rw [(CenteredGeodesic.ofEndpoint u v).apply_zero, hf_on_U hu]; ring
  have hlip : HasLocalUniformLipschitzGradOn U 2 ce11Fn := by
    rw [hasLocalUniformLipschitzGradOn_iff]
    refine ⟨zero_lt_two, isGeodesicallyC1On_iff.2 ⟨hf_cont.continuousOn, fun u hu v hv _ ↦ ?_⟩,
      fun u hu v hv t ht s hs ↦ ?_⟩
    · rw [isGeodesicallyC1Along_iff]
      have hlin : ContDiff ℝ 1 (fun t : ℝ ↦ ((1 - t) * u 0 + t * v 0 - 1 / 2) ^ 2) := by
        fun_prop
      exact hlin.contDiffOn.congr fun t ht ↦ by
        have hmem := (isGeodesicallyConvex_iff_uniqueGeodesic.1 hU_cvx) u hu v hv t ht
        rw [CenteredGeodesic.ofEndpoint_apply, hf_on_U hmem, uniqueGeodesic_eq_lineMap u v ht]
        simp
    · rcases eq_or_ne u v with rfl | huv
      · rw [uniqueGeodesic_self u ⟨ht.1, ht.2.le⟩, uniqueGeodesic_self u ⟨hs.1, hs.2.le⟩,
          normDirDeriv_ofEndpoint_self, sub_self, abs_zero, dist_self, mul_zero]
      · have hu0v0 : v 0 - u 0 ≠ 0 := fun h ↦
          huv (euc2_ext (sub_eq_zero.1 h).symm (hu.2.trans hv.2.symm))
        have hdist_uv : dist u v = |v 0 - u 0| := by
          rw [euc2_dist_eq, hu.2, hv.2, sub_self, zero_pow two_ne_zero, add_zero,
            Real.sqrt_sq_eq_abs, abs_sub_comm]
        have hnorm_at (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
            normDirDeriv (ofRealFn ce11Fn) (uniqueGeodesic u v r)
              (CenteredGeodesic.ofEndpoint (uniqueGeodesic u v r) v) =
              2 * ((uniqueGeodesic u v r) 0 - 1 / 2) * (v 0 - u 0) / |v 0 - u 0| := by
          have hzr := (isGeodesicallyConvex_iff_uniqueGeodesic.1 hU_cvx) u hu v hv r
            ⟨hr.1, hr.2.le⟩
          rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
            CenteredGeodesic.endpoint_ofEndpoint, hf_dir_U hzr hv,
            dist_uniqueGeodesic_right u v ⟨hr.1, hr.2.le⟩, hdist_uv,
            uniqueGeodesic_eq_lineMap u v ⟨hr.1, hr.2.le⟩]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hsub : v 0 - ((1 - r) * u 0 + r * v 0) = (1 - r) * (v 0 - u 0) := by ring
          rw [hsub]
          field_simp [(sub_pos.2 hr.2).ne', abs_ne_zero.2 hu0v0]
        rw [hnorm_at t ht, hnorm_at s hs]
        have hdiff : 2 * ((uniqueGeodesic u v t) 0 - 1 / 2) * (v 0 - u 0) / |v 0 - u 0| -
            2 * ((uniqueGeodesic u v s) 0 - 1 / 2) * (v 0 - u 0) / |v 0 - u 0| =
            2 * ((uniqueGeodesic u v t) 0 - (uniqueGeodesic u v s) 0) *
              ((v 0 - u 0) / |v 0 - u 0|) := by ring
        rw [hdiff, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_div, abs_abs,
          div_self (abs_ne_zero.2 hu0v0), mul_one]
        exact mul_le_mul_of_nonneg_left (euc2_abs_fst_sub_le_dist _ _) (by norm_num)
  have hmem_gi {v : EuclideanSpace ℝ (Fin 2)} (hv0 : v 0 ∈ Ioo (0 : ℝ) 1) (hv1 : v 1 = 0) :
      v ∈ geodesicInterior U := by
    rw [mem_geodesicInterior_iff]
    refine ⟨⟨⟨hv0.1.le, hv0.2.le⟩, hv1⟩, fun u hu huv ↦ ?_⟩
    have hu0_ne : u 0 ≠ v 0 := fun h ↦ huv (euc2_ext h (hu.2.trans hv1.symm))
    rcases lt_or_gt_of_ne hu0_ne with hlt | hgt
    · let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      let t : ℝ := (v 0 - u 0) / (1 - u 0)
      have h1u : 0 < 1 - u 0 := sub_pos.2 (hlt.trans hv0.2)
      have ht0 : 0 < t := div_pos (sub_pos.2 hlt) h1u
      have ht1 : t < 1 := (div_lt_one h1u).2 (by linarith [hv0.2])
      refine ⟨z, ⟨⟨zero_le_one, le_rfl⟩, rfl⟩, t, ⟨ht0, ht1⟩, ?_⟩
      rw [uniqueGeodesic_eq_lineMap u z ⟨ht0.le, ht1.le⟩]
      refine euc2_ext ?_ ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z, t]
        change (1 - (v 0 - u 0) / (1 - u 0)) * u 0 + (v 0 - u 0) / (1 - u 0) * 1 = v 0
        field_simp [h1u.ne']; ring
      · simp [z, hu.2, hv1]
    · let z : EuclideanSpace ℝ (Fin 2) := 0
      let t : ℝ := (u 0 - v 0) / u 0
      have hu0_pos : 0 < u 0 := hv0.1.trans hgt
      have ht0 : 0 < t := div_pos (sub_pos.2 hgt) hu0_pos
      have ht1 : t < 1 := (div_lt_one hu0_pos).2 (by linarith [hv0.1])
      refine ⟨z, ⟨⟨le_rfl, zero_le_one⟩, rfl⟩, t, ⟨ht0, ht1⟩, ?_⟩
      rw [uniqueGeodesic_eq_lineMap u z ⟨ht0.le, ht1.le⟩]
      refine euc2_ext ?_ ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z, t]
        change (1 - (u 0 - v 0) / u 0) * u 0 + (u 0 - v 0) / u 0 * 0 = v 0
        field_simp [hu0_pos.ne']; ring
      · simp [z, hu.2, hv1]
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hxStar_gi : xStar ∈ geodesicInterior U := by
    have hx0 : xStar 0 = 1 / 2 := rfl
    have hx1 : xStar 1 = 0 := rfl
    exact hmem_gi (by rw [hx0]; constructor <;> norm_num) hx1
  have hf_lb (v : EuclideanSpace ℝ (Fin 2)) :
      (1 / 2 : ℝ) * (v 0 - 1 / 2) ^ 2 + (v 1) ^ 2 ≤ ce11Fn v := by
    rw [ce11Fn]
    linarith [ce11Bump_le_sq_quarter v]
  have hf_xStar : ce11Fn xStar = 0 := by
    rw [ce11Fn]
    have hx0 : xStar 0 = 1 / 2 := rfl
    have hx1 : xStar 1 = 0 := rfl
    rw [hx0, hx1, ce11Bump_eq_zero_of_snd_zero hx1]
    ring
  have hxStar_min : xStar ∈ argmin (ofRealFn ce11Fn) := by
    rw [mem_argmin_ofRealFn_iff]
    intro v
    rw [hf_xStar]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (v 0 - 1 / 2) ^ 2 + (v 1) ^ 2 := by positivity
    exact hnn.trans (hf_lb v)
  have harg_sub : argmin (ofRealFn ce11Fn) ⊆ geodesicInterior U := by
    intro v hv
    have hle : ce11Fn v ≤ ce11Fn xStar := (mem_argmin_ofRealFn_iff.1 hv) xStar
    rw [hf_xStar] at hle
    have hlb := hf_lb v
    have hsq0 : (v 0 - 1 / 2) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (v 1)]
    have hv0 : v 0 = 1 / 2 := sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))
    have hsq1 : (v 1) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (v 0 - 1 / 2)]
    have hv1 : v 1 = 0 := sq_eq_zero_iff.1 (le_antisymm hsq1 (sq_nonneg _))
    exact (show v = xStar from euc2_ext (hv0.trans rfl) (hv1.trans rfl)) ▸ hxStar_gi
  have hx_gi (k : ℕ) : ce11X k ∈ geodesicInterior U := by
    refine hmem_gi ?_ rfl
    have hxk := ce11U_mem_Ioo k
    have hx0 : ce11X k 0 = ce11U k := rfl
    rw [hx0]
    exact ⟨by linarith [hxk.1], by linarith [hxk.2]⟩
  have hy_gi (k : ℕ) : ce11Y k ∈ geodesicInterior U := by
    refine hmem_gi ?_ rfl
    have hy0 : ce11Y k 0 = ce11U k - (-1 : ℝ) ^ k * (1 / 4) := rfl
    rw [hy0]
    have hxk := ce11U_mem_Ioo k
    have hs : |(-1 : ℝ) ^ k * (1 / 4)| = 1 / 4 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by norm_num)]
    obtain ⟨h1, h2⟩ := abs_le.1 hs.le
    exact ⟨by linarith [hxk.1], by linarith [hxk.2]⟩
  have hxU (k : ℕ) : ce11X k ∈ U := geodesicInterior_subset U (hx_gi k)
  have hyU (k : ℕ) : ce11Y k ∈ U := geodesicInterior_subset U (hy_gi k)
  have hdist_xy (k : ℕ) : dist (ce11X k) (ce11Y k) = 1 / 4 := by
    rw [euc2_dist_eq]
    have hx0 : ce11X k 0 = ce11U k := rfl
    have hy0 : ce11Y k 0 = ce11U k - (-1 : ℝ) ^ k * (1 / 4) := rfl
    have hx1 : ce11X k 1 = 0 := rfl
    have hy1 : ce11Y k 1 = 0 := rfl
    rw [hx0, hy0, hx1, hy1, sub_zero, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq_eq_abs, show ce11U k - (ce11U k - (-1 : ℝ) ^ k * (1 / 4)) =
        (-1 : ℝ) ^ k * (1 / 4) by ring, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by norm_num)]
  have hne_xy (k : ℕ) : ce11Y k ≠ ce11X k := by
    intro h
    have hd := hdist_xy k
    rw [h, dist_self] at hd
    norm_num at hd
  have hlam_mem (k : ℕ) : ce11Lam k ∈ Ioc (0 : ℝ) 1 := by
    rw [ce11Lam]
    have h8 : 1 / ((k : ℝ) + 8) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have h9 : 1 / ((k : ℝ) + 9) ≤ 1 / 9 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact ⟨by positivity, by linarith⟩
  have hnext (k : ℕ) :
      ce11X (k + 1) = uniqueGeodesic (ce11X k) (ce11Y k) (ce11Lam k) := by
    rw [uniqueGeodesic_eq_lineMap _ _ ⟨(hlam_mem k).1.le, (hlam_mem k).2⟩]
    refine euc2_ext ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change ce11U (k + 1) =
        (1 - ce11Lam k) * ce11U k + ce11Lam k * (ce11U k - (-1 : ℝ) ^ k * (1 / 4))
      rw [ce11U, ce11U, ce11Lam, pow_succ]
      push_cast
      ring
    · simp [ce11X, ce11Y]
  have hf_x (k : ℕ) : ce11Fn (ce11X k) = 1 / ((k : ℝ) + 8) ^ 2 := by
    rw [hf_on_U (hxU k)]
    have hx0 : ce11X k 0 = ce11U k := rfl
    rw [hx0, ← sq_abs, ce11U_sub_half_abs, one_div_pow]
  have hf_dec (k : ℕ) : ce11Fn (ce11X (k + 1)) < ce11Fn (ce11X k) := by
    rw [hf_x (k + 1), hf_x k]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hdir_sub (k : ℕ) :
      dirSubderiv (ofRealFn ce11Fn) (ce11X k) (CenteredGeodesic.ofEndpoint (ce11X k) (ce11Y k)) ≤
        ((-1 / 2 : ℝ) : EReal) := by
    let w : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun m ↦ ce11Y k + WithLp.toLp 2 ![0, 1 / ((m : ℝ) + 1)]
    have hsub_w (m : ℕ) :
        geodesicSubslope (ofRealFn ce11Fn) (ce11X k)
          (CenteredGeodesic.ofEndpoint (ce11X k) (w m)) ≤ ((-1 / 2 : ℝ) : EReal) := by
      have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      let t₀ : ℝ := min (2 * ce11R k) (min 1 (16 / ((m : ℝ) + 1)))
      have ht₀ : 0 < t₀ := lt_min (mul_pos zero_lt_two (ce11R_pos k))
        (lt_min zero_lt_one (by positivity))
      let slope0 : ℝ := -(1 / (2 * ((k : ℝ) + 8))) - 1 / 2
      have hslope0_le : slope0 ≤ -1 / 2 := by
        dsimp only [slope0]
        linarith [show (0 : ℝ) < 1 / (2 * ((k : ℝ) + 8)) by positivity]
      have hval_lim : Tendsto (fun t : ℝ ↦
          ((slope0 + t * (1 / 16 + 1 / ((m : ℝ) + 1) ^ 2) : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) (𝓝 (slope0 : EReal)) := by
        have hc : Continuous (fun t : ℝ ↦
            ((slope0 + t * (1 / 16 + 1 / ((m : ℝ) + 1) ^ 2) : ℝ) : EReal)) :=
          continuous_coe_real_ereal.comp
            (continuous_const.add (continuous_id.mul continuous_const))
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hcongr : diffQuotient (ofRealFn ce11Fn) (ce11X k)
          (CenteredGeodesic.ofEndpoint (ce11X k) (w m)) =ᶠ[𝓝[>] (0 : ℝ)]
          fun t ↦ ((slope0 + t * (1 / 16 + 1 / ((m : ℝ) + 1) ^ 2) : ℝ) : EReal) := by
        filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
        have ht1 : t ≤ 1 := ht.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
        have ht2R : t < 2 * ce11R k := ht.2.trans_le (min_le_left _ _)
        have ht16 : t < 16 / ((m : ℝ) + 1) :=
          ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        rw [diffQuotient_ofRealFn, CenteredGeodesic.ofEndpoint_apply,
          uniqueGeodesic_eq_lineMap (ce11X k) (w m) ⟨ht.1.le, ht1⟩]
        set u := (1 - t) • ce11X k + t • w m
        have hu0 : u 0 = ce11U k - t * (-1 : ℝ) ^ k * (1 / 4) := by
          simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w]
          change (1 - t) * ce11U k + t * ((ce11U k - (-1 : ℝ) ^ k * (1 / 4)) + 0) = _
          ring
        have hu1 : u 1 = t / ((m : ℝ) + 1) := by
          simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w]
          change (1 - t) * 0 + t * (0 + 1 / ((m : ℝ) + 1)) = _
          ring
        have hu0_abs : |u 0 - ce11U k| = t / 4 := by
          rw [hu0, show ce11U k - t * (-1 : ℝ) ^ k * (1 / 4) - ce11U k =
            -(t * (-1 : ℝ) ^ k * (1 / 4)) by ring, abs_neg, abs_mul, abs_mul,
            abs_of_pos ht.1, abs_pow, abs_neg, abs_one, one_pow, mul_one,
            abs_of_pos (by norm_num)]
          ring
        have hstrip : |u 0 - ce11U k| < ce11R k := by
          rw [hu0_abs]
          linarith [ce11R_pos k]
        have hquot : (t / ((m : ℝ) + 1)) / (t / 4) = 4 / ((m : ℝ) + 1) := by
          field_simp [ht.1.ne', show (m : ℝ) + 1 ≠ 0 by positivity]
        have hbump_u : ce11Bump u = t / 4 := by
          have hlt16 : t * ((m : ℝ) + 1) < 16 := (lt_div_iff₀ (by positivity)).1 ht16
          have hmin1 : min (t / 4) (4 / ((m : ℝ) + 1)) = t / 4 :=
            min_eq_left (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith)
          have hmax1 : max 0 (ce11R k - t / 4) = ce11R k - t / 4 := max_eq_right (by linarith)
          rw [ce11Bump_eq_term_of_lt hstrip, ce11BumpTerm,
            ite_eq_right (fun h ↦ by rw [h, sub_self, abs_zero] at hu0_abs; linarith [ht.1]),
            hu0_abs, hu1, abs_of_pos (div_pos ht.1 (by positivity)), hquot, hmin1, hmax1,
            min_eq_right (by linarith)]
        have hnum : ce11Fn u - ce11Fn (ce11X k) =
            t * (slope0 + t * (1 / 16 + 1 / ((m : ℝ) + 1) ^ 2)) := by
          rw [ce11Fn, hf_x k, hbump_u, hu0, hu1, ce11U]
          have hpow2 : (-1 : ℝ) ^ (k * 2) = 1 := by
            rw [mul_comm, pow_mul]; norm_num
          dsimp only [slope0]
          ring_nf
          rw [hpow2]
          field_simp [show (k : ℝ) + 8 ≠ 0 by positivity, show (m : ℝ) + 1 ≠ 0 by positivity]
          ring
        rw [hnum, mul_div_cancel_left₀ _ ht.1.ne']
      rw [geodesicSubslope_def, (hval_lim.congr' hcongr.symm).liminf_eq, EReal.coe_le_coe_iff]
      exact hslope0_le
    rw [dirSubderiv_def, liminf_eq]
    refine sSup_le fun a ha ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (mem_ofPred.1 ha)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
    have hdist : dist (CenteredGeodesic.ofEndpoint (ce11X k) (w m))
        (CenteredGeodesic.ofEndpoint (ce11X k) (ce11Y k)) < r := by
      rw [CenteredGeodesic.dist_def, CenteredGeodesic.endpoint_ofEndpoint,
        CenteredGeodesic.endpoint_ofEndpoint, euc2_dist_eq]
      have hw0 : w m 0 = ce11Y k 0 := by simp [w]
      have hw1 : w m 1 = ce11Y k 1 + 1 / ((m : ℝ) + 1) := by simp [w]
      rw [hw0, hw1, sub_self, zero_pow two_ne_zero, zero_add, add_sub_cancel_left,
        Real.sqrt_sq (by positivity)]
      exact hm
    exact (hball hdist).trans (hsub_w m)
  have hnorm_sub (k : ℕ) :
      normDirSubderiv (ofRealFn ce11Fn) (ce11X k)
          (CenteredGeodesic.ofEndpoint (ce11X k) (ce11Y k)) ≤ ((-2 : ℝ) : EReal) := by
    rw [normDirSubderiv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
      CenteredGeodesic.endpoint_ofEndpoint, hdist_xy k]
    calc dirSubderiv (ofRealFn ce11Fn) (ce11X k)
            (CenteredGeodesic.ofEndpoint (ce11X k) (ce11Y k)) / ((1 / 4 : ℝ) : EReal)
        ≤ ((-1 / 2 : ℝ) : EReal) / ((1 / 4 : ℝ) : EReal) :=
          EReal.div_le_div_right_of_nonneg (by positivity) (hdir_sub k)
      _ = ((-2 : ℝ) : EReal) := by
          rw [← EReal.coe_div (-1 / 2) (1 / 4)]
          congr 1; norm_num
  have hbd : IsBDSequenceOn U (ofRealFn ce11Fn) ce11X ce11Y ce11Lam := by
    rw [isBDSequenceOn_iff]
    intro k
    refine Or.inl ⟨mem_descentSetOn_iff.2 ⟨hyU k, hne_xy k, ?_⟩, hlam_mem k, hnext k⟩
    exact (hnorm_sub k).trans_lt (EReal.coe_lt_coe_iff.2 (by norm_num))
  have hsum_sq : Summable (fun k ↦ (ce11Lam k * dist (ce11X k) (ce11Y k)) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (summable_one_div_add_eight_sq.mul_left 4)
    rw [hdist_xy k, ce11Lam]
    have hprod : 4 * (1 / ((k : ℝ) + 8) + 1 / ((k : ℝ) + 9)) * (1 / 4) ≤
        2 / ((k : ℝ) + 8) := by
      have h9 : 1 / ((k : ℝ) + 9) ≤ 1 / ((k : ℝ) + 8) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hring : 4 * (1 / ((k : ℝ) + 8) + 1 / ((k : ℝ) + 9)) * (1 / 4) =
          1 / ((k : ℝ) + 8) + 1 / ((k : ℝ) + 9) := by ring
      have hring2 : 2 / ((k : ℝ) + 8) = 1 / ((k : ℝ) + 8) + 1 / ((k : ℝ) + 8) := by ring
      linarith [h9]
    have hpos : 0 ≤ 4 * (1 / ((k : ℝ) + 8) + 1 / ((k : ℝ) + 9)) * (1 / 4) := by positivity
    exact (sq_le_sq' (by linarith) hprod).trans_eq (by field_simp; ring)
  have hnot_sum : ¬ Summable (fun k ↦ ce11Lam k * dist (ce11X k) (ce11Y k)) := by
    intro hs
    refine not_summable_one_div_add_eight (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ ?_) hs)
    rw [hdist_xy k, ce11Lam]
    have h9 : 0 ≤ 1 / ((k : ℝ) + 9) := by positivity
    linarith
  have hnot_conv : ¬ ∃ xBar : EuclideanSpace ℝ (Fin 2), ConvergesFinitelyOn U ce11X xBar := by
    rintro ⟨xBar, hconv⟩
    obtain ⟨_, K, hK⟩ := convergesFinitelyOn_iff.1 hconv
    have h1 := (hK K le_rfl).trans (hK (K + 1) (Nat.le_succ K)).symm
    have hlt := hf_dec K
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  have hnot_tend : ¬ Tendsto
      (fun k ↦ dirSubderiv (ofRealFn ce11Fn) (ce11X k)
        (CenteredGeodesic.ofEndpoint (ce11X k) (ce11Y k))) atTop (𝓝 0) := by
    intro ht
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (Ioo_mem_nhds
      (EReal.coe_lt_coe_iff.2 (by norm_num : (-1 / 4 : ℝ) < 0))
      (EReal.coe_lt_coe_iff.2 (by norm_num : (0 : ℝ) < 1))))
    exact not_lt_of_ge (hdir_sub N)
      (lt_trans (EReal.coe_lt_coe_iff.2 (by norm_num : (-1 / 2 : ℝ) < -1 / 4)) (hN N le_rfl).1)
  have hsup_dir : limsup
      (fun k ↦ dirSubderiv (ofRealFn ce11Fn) (ce11X k)
        (CenteredGeodesic.ofEndpoint (ce11X k) (ce11Y k))) atTop < 0 := by
    have hle : limsup (fun k ↦ dirSubderiv (ofRealFn ce11Fn) (ce11X k)
        (CenteredGeodesic.ofEndpoint (ce11X k) (ce11Y k))) atTop ≤ ((-1 / 2 : ℝ) : EReal) := by
      calc limsup (fun k ↦ dirSubderiv (ofRealFn ce11Fn) (ce11X k)
            (CenteredGeodesic.ofEndpoint (ce11X k) (ce11Y k))) atTop
          ≤ limsup (fun _ : ℕ ↦ ((-1 / 2 : ℝ) : EReal)) atTop :=
            limsup_le_limsup (Eventually.of_forall hdir_sub)
        _ = ((-1 / 2 : ℝ) : EReal) := limsup_const _
    exact hle.trans_lt (EReal.coe_lt_coe_iff.2 (by norm_num))
  have hsup_norm : limsup
      (fun k ↦ normDirSubderiv (ofRealFn ce11Fn) (ce11X k)
        (CenteredGeodesic.ofEndpoint (ce11X k) (ce11Y k))) atTop < 0 := by
    have hle : limsup (fun k ↦ normDirSubderiv (ofRealFn ce11Fn) (ce11X k)
        (CenteredGeodesic.ofEndpoint (ce11X k) (ce11Y k))) atTop ≤ ((-2 : ℝ) : EReal) := by
      calc limsup (fun k ↦ normDirSubderiv (ofRealFn ce11Fn) (ce11X k)
            (CenteredGeodesic.ofEndpoint (ce11X k) (ce11Y k))) atTop
          ≤ limsup (fun _ : ℕ ↦ ((-2 : ℝ) : EReal)) atTop :=
            limsup_le_limsup (Eventually.of_forall hnorm_sub)
        _ = ((-2 : ℝ) : EReal) := limsup_const _
    exact hle.trans_lt (EReal.coe_lt_coe_iff.2 (by norm_num))
  exact ⟨hU_cvx, hU_not_open, hf_cont, hlip, fun k ↦ ⟨hx_gi k, hy_gi k⟩, hbd,
    ⟨xStar, hxStar_min⟩, harg_sub, fun k ↦ hnext k ▸ hf_dec k, hf_dec, hsum_sq, hnot_sum,
    hdist_xy, hnot_conv, hdir_sub, hnorm_sub, hnot_tend, hsup_dir, hsup_norm⟩

end Theorem11Counterexample

end Papers.arxiv_2607_20677

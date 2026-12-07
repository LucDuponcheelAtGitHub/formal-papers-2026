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

public import Papers.arxiv_2607_20677.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Counterexamples for Lemma 3.2, Theorem 3.6, and Theorem 1.1

Explicit Euclidean counterexamples on `EuclideanSpace ℝ (Fin 2)` with `f v = ‖v‖ ^ 2` verifying
the sharp refinements to Lemma 3.2, Theorem 3.6, and Theorem 1.1 of
`arXiv:2607.20677v1` (*First-Order Analysis of Optimization in Uniformly Convex Metric Spaces:
Directional Subderivatives and Basic Descent* by D. Russell Luke, Titus Pinta, and Qinyu Yan),
proved under standard Lean axioms inside `namespace Papers.arxiv_2607_20677`.

## Main declarations

- `Papers.arxiv_2607_20677.lemma32_unbounded_step_counterexample`: unbounded-step counterexample
  showing `d⁻ f(x^k)[γ_{[x^k, y^k]}] ≤ -4` for all `k` while `D⁻ f(x^k)[γ_{[x^k, y^k]}] → 0`
  and all hypotheses of Lemma 3.2, Theorem 3.6, and Theorem 1.1 hold.
- `Papers.arxiv_2607_20677.lemma32_bounded_step_limsup_counterexample`: bounded-step
  (`dist (x k) (y k) = 1`) counterexample showing `limsup d⁻ = limsup D⁻ = 0` holds, while both
  `d⁻` and `D⁻` drop to `≤ -2` along `k = 2 ^ m` (`m ≥ 1`), so neither converges to `0`.

## Formalization notes

Documented under `## Formalization Notes` (Note 2) in `Papers/arxiv_2607_20677/README.md` for
`arXiv:2607.20677v1` (lines 216–220, 485–488, 621–624).
-/

public section

namespace Papers.arxiv_2607_20677

open Filter Metric Set
open scoped Topology

section Helpers

private lemma not_summable_one_div_add_nat (n : ℕ) :
    ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + n)) := by
  intro hs
  have hcomp : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
    rw [← summable_nat_add_iff n]
    refine hs.congr fun k ↦ ?_
    simp [add_comm]
  exact Real.not_summable_one_div_natCast hcomp

private lemma summable_one_div_add_nat_sq (n : ℕ) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + n) ^ 2) := by
  have hbase : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
    simp
  rw [← summable_nat_add_iff n] at hbase
  refine hbase.congr fun k ↦ ?_
  simp [add_comm]

private lemma euc2_dist_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma euc2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

private noncomputable def euc2Quad (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a * (v 0) ^ 2 + b * (v 1) ^ 2

private lemma euc2Quad_one_one : euc2Quad 1 1 = fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ 2 := by
  ext v; simp [euc2Quad, euc2_norm_sq_eq]

private lemma continuous_euc2Quad (a b : ℝ) : Continuous (euc2Quad a b) :=
  (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).pow 2)).add
    (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).pow 2))

private lemma euc2Quad_line_eq (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    euc2Quad a b (uniqueGeodesic x y s) =
      a * ((1 - s) * x 0 + s * y 0) ^ 2 + b * ((1 - s) * x 1 + s * y 1) ^ 2 := by
  rw [uniqueGeodesic_eq_lineMap x y hs]
  simp [euc2Quad]

private lemma isGeodesicallyC1Along_euc2Quad (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    IsGeodesicallyC1Along (euc2Quad a b) (CenteredGeodesic.ofEndpoint x y) := by
  rw [isGeodesicallyC1Along_iff]
  have hpoly : ContDiff ℝ 1 (fun s : ℝ ↦
      a * ((1 - s) * x 0 + s * y 0) ^ 2 + b * ((1 - s) * x 1 + s * y 1) ^ 2) := by
    fun_prop
  refine hpoly.contDiffOn.congr fun s hs ↦ ?_
  rw [CenteredGeodesic.ofEndpoint_apply, euc2Quad_line_eq a b x y hs]

private lemma dirDeriv_euc2Quad (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv (ofRealFn (euc2Quad a b)) x (CenteredGeodesic.ofEndpoint x y) =
      2 * (a * x 0 * (y 0 - x 0) + b * x 1 * (y 1 - x 1)) := by
  let l0 : ℝ → ℝ := fun s ↦ (1 - s) * x 0 + s * y 0
  let l1 : ℝ → ℝ := fun s ↦ (1 - s) * x 1 + s * y 1
  have hl0 : HasDerivAt l0 (y 0 - x 0) 0 :=
    ((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' 0) |>.mul_const (x 0) |>.fun_add
      ((hasDerivAt_id' 0).mul_const (y 0))).congr_deriv (by ring)
  have hl1 : HasDerivAt l1 (y 1 - x 1) 0 :=
    ((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' 0) |>.mul_const (x 1) |>.fun_add
      ((hasDerivAt_id' 0).mul_const (y 1))).congr_deriv (by ring)
  have hsum : HasDerivAt (fun s : ℝ ↦ a * l0 s ^ 2 + b * l1 s ^ 2)
      (2 * (a * x 0 * (y 0 - x 0) + b * x 1 * (y 1 - x 1))) 0 := by
    refine (((hl0.pow 2).const_mul a).fun_add ((hl1.pow 2).const_mul b)).congr_deriv ?_
    simp only [l0, l1, sub_zero, one_mul, zero_mul, add_zero, Nat.cast_ofNat]; ring
  have hwithin : HasDerivWithinAt (fun s ↦ euc2Quad a b (CenteredGeodesic.ofEndpoint x y s))
      (2 * (a * x 0 * (y 0 - x 0) + b * x 1 * (y 1 - x 1))) (Ioi 0) 0 := by
    refine hsum.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
      rw [CenteredGeodesic.ofEndpoint_apply, euc2Quad_line_eq a b x y ⟨hs.1.le, hs.2.le⟩]
    · rw [(CenteredGeodesic.ofEndpoint x y).apply_zero]; simp [euc2Quad, l0, l1]
  exact (hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi hwithin).2

private lemma hasLocalUniformLipschitzGradOn_euc2Quad {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hL : 0 < L) (habL : 2 * max a b ≤ L) (U : Set (EuclideanSpace ℝ (Fin 2))) :
    HasLocalUniformLipschitzGradOn U L (euc2Quad a b) := by
  rw [hasLocalUniformLipschitzGradOn_iff]
  refine ⟨hL, isGeodesicallyC1On_iff.2 ⟨(continuous_euc2Quad a b).continuousOn,
    fun u _ v _ _ ↦ isGeodesicallyC1Along_euc2Quad a b u v⟩, fun u _ v _ t ht s hs ↦ ?_⟩
  rcases eq_or_ne u v with rfl | huv
  · rw [uniqueGeodesic_self u ⟨ht.1, ht.2.le⟩, uniqueGeodesic_self u ⟨hs.1, hs.2.le⟩,
      normDirDeriv_ofEndpoint_self, sub_self, abs_zero, dist_self, mul_zero]
  set zt := uniqueGeodesic u v t; set zs := uniqueGeodesic u v s
  have hnorm (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
      normDirDeriv (ofRealFn (euc2Quad a b)) (uniqueGeodesic u v r)
          (CenteredGeodesic.ofEndpoint (uniqueGeodesic u v r) v) =
        2 * (a * (uniqueGeodesic u v r) 0 * (v 0 - u 0) +
          b * (uniqueGeodesic u v r) 1 * (v 1 - u 1)) / dist u v := by
    rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
      CenteredGeodesic.endpoint_ofEndpoint, dirDeriv_euc2Quad,
      dist_uniqueGeodesic_right u v ⟨hr.1, hr.2.le⟩,
      uniqueGeodesic_eq_lineMap u v ⟨hr.1, hr.2.le⟩]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show v 0 - ((1 - r) * u 0 + r * v 0) = (1 - r) * (v 0 - u 0) by ring,
      show v 1 - ((1 - r) * u 1 + r * v 1) = (1 - r) * (v 1 - u 1) by ring]
    field_simp [(sub_pos.2 hr.2).ne', dist_ne_zero.2 huv]
  rw [hnorm t ht, hnorm s hs,
    show ∀ A B D : ℝ, A / D - B / D = (A - B) / D from fun _ _ _ ↦ by ring]
  have hd_pos : 0 < dist u v := dist_pos.2 huv
  rw [show 2 * (a * zt 0 * (v 0 - u 0) + b * zt 1 * (v 1 - u 1)) -
      2 * (a * zs 0 * (v 0 - u 0) + b * zs 1 * (v 1 - u 1)) =
      2 * (a * (zt 0 - zs 0) * (v 0 - u 0) + b * (zt 1 - zs 1) * (v 1 - u 1)) by ring,
    abs_div, abs_of_pos hd_pos, abs_mul, Nat.abs_ofNat, div_le_iff₀ hd_pos]
  set M : ℝ := max a b
  have hM : 0 ≤ M := le_trans ha (le_max_left a b)
  have haM : a ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [le_max_left a b]) (le_max_left a b)
  have hbM : b ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [le_max_right a b]) (le_max_right a b)
  have hcs :
      (a * (zt 0 - zs 0) * (v 0 - u 0) + b * (zt 1 - zs 1) * (v 1 - u 1)) ^ 2 ≤
        (M * dist zt zs * dist u v) ^ 2 := by
    have h1 : (a * (zt 0 - zs 0) * (v 0 - u 0) + b * (zt 1 - zs 1) * (v 1 - u 1)) ^ 2 ≤
        ((a * (zt 0 - zs 0)) ^ 2 + (b * (zt 1 - zs 1)) ^ 2) *
          ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) := by
      nlinarith [sq_nonneg (a * (zt 0 - zs 0) * (v 1 - u 1) - b * (zt 1 - zs 1) * (v 0 - u 0))]
    have h2 : (a * (zt 0 - zs 0)) ^ 2 + (b * (zt 1 - zs 1)) ^ 2 ≤
        M ^ 2 * ((zt 0 - zs 0) ^ 2 + (zt 1 - zs 1) ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right haM (sq_nonneg (zt 0 - zs 0)),
        mul_le_mul_of_nonneg_right hbM (sq_nonneg (zt 1 - zs 1))]
    rw [euc2_dist_eq zt zs, euc2_dist_eq u v, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      show (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 by ring]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have habs := abs_le.2 (abs_le_of_sq_le_sq' hcs (by positivity))
  nlinarith [mul_le_mul_of_nonneg_right habL (mul_nonneg (dist_nonneg (x := zt) (y := zs))
    (dist_nonneg (x := u) (y := v)))]

private lemma isDirDiffAt_euc2Quad {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x : EuclideanSpace ℝ (Fin 2)) (γ : CenteredGeodesic (EuclideanSpace ℝ (Fin 2)) x) :
    IsDirDiffAt (ofRealFn (euc2Quad a b)) x γ :=
  (hasLocalUniformLipschitzGradOn_euc2Quad ha hb (L := max (2 * max a b) 1)
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (le_max_left _ _)
    univ).isDirDiffAt_of_mem_nhds (p := 2) (c := 2) Filter.univ_mem γ

end Helpers

section Lemma32Counterexamples

private noncomputable def ce1S (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

private noncomputable def ce1X (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 + ce1S k, (-1 : ℝ) ^ k * ce1S k]

private noncomputable def ce1Y (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  ce1X k + (((k : ℝ) + 2) ^ 2) • (ce1X (k + 1) - ce1X k)

private noncomputable def ce1Lam (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2) ^ 2

private lemma ce1X_0 (k : ℕ) : ce1X k 0 = 1 + 1 / ((k : ℝ) + 2) := rfl

private lemma ce1X_1 (k : ℕ) : ce1X k 1 = (-1 : ℝ) ^ k / ((k : ℝ) + 2) := by
  change (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 2)) = _; ring

private lemma ce1_dist_step_bounds (k : ℕ) :
    2 / ((k : ℝ) + 3) ≤ dist (ce1X k) (ce1X (k + 1)) ∧
      dist (ce1X k) (ce1X (k + 1)) ≤ 2 / ((k : ℝ) + 2) := by
  set n : ℝ := (k : ℝ) + 2
  have hn : 2 ≤ n := by dsimp only [n]; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have h0 : ce1X (k + 1) 0 - ce1X k 0 = -1 / (n * (n + 1)) := by
    rw [ce1X_0, ce1X_0, show ((k + 1 : ℕ) : ℝ) + 2 = n + 1 by dsimp only [n]; push_cast; ring,
      show (k : ℝ) + 2 = n from rfl]
    field_simp [show n ≠ 0 by linarith, show n + 1 ≠ 0 by linarith]; ring
  have h1 : ce1X (k + 1) 1 - ce1X k 1 = (-1 : ℝ) ^ (k + 1) * (2 * n + 1) / (n * (n + 1)) := by
    rw [ce1X_1, ce1X_1, show ((k + 1 : ℕ) : ℝ) + 2 = n + 1 by dsimp only [n]; push_cast; ring,
      show (k : ℝ) + 2 = n from rfl, pow_succ]
    field_simp [show n ≠ 0 by linarith, show n + 1 ≠ 0 by linarith]; ring
  have hneg1 : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by rw [pow_right_comm]; norm_num
  have hsq : dist (ce1X k) (ce1X (k + 1)) ^ 2 =
      (4 * n ^ 2 + 4 * n + 2) / (n ^ 2 * (n + 1) ^ 2) := by
    rw [euc2_dist_eq, Real.sq_sqrt (by positivity),
      show (ce1X k 0 - ce1X (k + 1) 0) ^ 2 + (ce1X k 1 - ce1X (k + 1) 1) ^ 2 =
        (ce1X (k + 1) 0 - ce1X k 0) ^ 2 + (ce1X (k + 1) 1 - ce1X k 1) ^ 2 by ring,
      h0, h1, div_pow, div_pow, mul_pow ((-1 : ℝ) ^ (k + 1)), hneg1, one_mul, neg_sq, one_pow]
    field_simp [show n ≠ 0 by linarith, show n + 1 ≠ 0 by linarith]; ring
  have hlow : (2 / (n + 1)) ^ 2 ≤ dist (ce1X k) (ce1X (k + 1)) ^ 2 := by
    rw [hsq, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg n]
  have hhigh : dist (ce1X k) (ce1X (k + 1)) ^ 2 ≤ (2 / n) ^ 2 := by
    rw [hsq, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg n]
  rw [show (k : ℝ) + 3 = n + 1 by dsimp only [n]; ring]
  refine ⟨?_, ?_⟩
  · have h := Real.sqrt_le_sqrt hlow
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq dist_nonneg] at h
  · have h := Real.sqrt_le_sqrt hhigh
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h

private lemma ce1_step_inner_eq (k : ℕ) :
    2 * (ce1X k 0 * (ce1X (k + 1) 0 - ce1X k 0) + ce1X k 1 * (ce1X (k + 1) 1 - ce1X k 1)) =
      -2 * (3 * ((k : ℝ) + 2) + 2) / (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 3)) := by
  set n : ℝ := (k : ℝ) + 2
  have hn : 2 ≤ n := by dsimp only [n]; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have h0 : ce1X (k + 1) 0 - ce1X k 0 = -1 / (n * (n + 1)) := by
    rw [ce1X_0, ce1X_0, show ((k + 1 : ℕ) : ℝ) + 2 = n + 1 by dsimp only [n]; push_cast; ring,
      show (k : ℝ) + 2 = n from rfl]
    field_simp [show n ≠ 0 by linarith, show n + 1 ≠ 0 by linarith]; ring
  have h1 : ce1X (k + 1) 1 - ce1X k 1 = (-1 : ℝ) ^ (k + 1) * (2 * n + 1) / (n * (n + 1)) := by
    rw [ce1X_1, ce1X_1, show ((k + 1 : ℕ) : ℝ) + 2 = n + 1 by dsimp only [n]; push_cast; ring,
      show (k : ℝ) + 2 = n from rfl, pow_succ]
    field_simp [show n ≠ 0 by linarith, show n + 1 ≠ 0 by linarith]; ring
  have hsq1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [show (k : ℝ) + 3 = n + 1 by dsimp only [n]; ring, h0, h1, ce1X_0, ce1X_1,
    show (k : ℝ) + 2 = n from rfl, pow_succ]
  calc 2 * ((1 + 1 / n) * (-1 / (n * (n + 1))) +
        (-1 : ℝ) ^ k / n * ((-1 : ℝ) ^ k * -1 * (2 * n + 1) / (n * (n + 1))))
      = 2 * (-1 / n ^ 2 - ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (2 * n + 1) / (n ^ 2 * (n + 1))) := by
          field_simp [show n ≠ 0 by linarith, show n + 1 ≠ 0 by linarith]; ring
    _ = -2 * (3 * n + 2) / (n ^ 2 * (n + 1)) := by
          rw [hsq1]; field_simp [show n ≠ 0 by linarith, show n + 1 ≠ 0 by linarith]; ring

private lemma ce1_inner_bounds (k : ℕ) :
    -6 ≤ 2 * (ce1X k 0 * (ce1Y k 0 - ce1X k 0) + ce1X k 1 * (ce1Y k 1 - ce1X k 1)) ∧
      2 * (ce1X k 0 * (ce1Y k 0 - ce1X k 0) + ce1X k 1 * (ce1Y k 1 - ce1X k 1)) ≤ -4 := by
  set n : ℝ := (k : ℝ) + 2
  have hn : 2 ≤ n := by dsimp only [n]; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have heq : 2 * (ce1X k 0 * (ce1Y k 0 - ce1X k 0) + ce1X k 1 * (ce1Y k 1 - ce1X k 1)) =
      -2 * (3 * n + 2) / (n + 1) := by
    have h0 : ce1Y k 0 - ce1X k 0 = n ^ 2 * (ce1X (k + 1) 0 - ce1X k 0) := by
      simp [ce1Y, n]
    have h1 : ce1Y k 1 - ce1X k 1 = n ^ 2 * (ce1X (k + 1) 1 - ce1X k 1) := by
      simp [ce1Y, n]
    rw [h0, h1, show 2 * (ce1X k 0 * (n ^ 2 * (ce1X (k + 1) 0 - ce1X k 0)) +
        ce1X k 1 * (n ^ 2 * (ce1X (k + 1) 1 - ce1X k 1))) =
      n ^ 2 * (2 * (ce1X k 0 * (ce1X (k + 1) 0 - ce1X k 0) +
        ce1X k 1 * (ce1X (k + 1) 1 - ce1X k 1))) by ring, ce1_step_inner_eq k,
      show (k : ℝ) + 2 = n from rfl, show (k : ℝ) + 3 = n + 1 by dsimp only [n]; ring]
    field_simp [show n ≠ 0 by linarith, show n + 1 ≠ 0 by linarith]
  rw [heq]
  exact ⟨(le_div_iff₀ (by linarith)).2 (by linarith), (div_le_iff₀ (by linarith)).2 (by linarith)⟩

private lemma ce1_f_dec (k : ℕ) : ‖ce1X (k + 1)‖ ^ 2 < ‖ce1X k‖ ^ 2 := by
  have hval (m : ℕ) : ‖ce1X m‖ ^ 2 = (1 + ce1S m) ^ 2 + ce1S m ^ 2 := by
    rw [euc2_norm_sq_eq, ce1X_0, ce1X_1, div_pow, pow_right_comm (-1 : ℝ) m 2]; norm_num [ce1S]
  rw [hval (k + 1), hval k]
  have hlt : ce1S (k + 1) < ce1S k :=
    one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  have hpos : 0 < ce1S (k + 1) := by dsimp only [ce1S]; positivity
  nlinarith

/-- **Lemma 3.2 / Theorem 3.6 / Theorem 1.1 Counterexample (Unbounded Steps)**:
on `EuclideanSpace ℝ (Fin 2)` with `f v = ‖v‖ ^ 2`, all hypotheses of Lemma 3.2, Theorem 3.6,
and Theorem 1.1 hold (`D⁻ → 0`), the sequence does not terminate finitely, yet `d⁻ ≤ -4` for all
`k` (disproving `d⁻ → 0` and `limsup d⁻ = 0` when `y k` is unbounded). -/
theorem lemma32_unbounded_step_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ ‖v‖ ^ 2
    let s : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ WithLp.toLp 2 ![1 + s k, (-1 : ℝ) ^ k * s k]
    let y : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ x k + (((k : ℝ) + 2) ^ 2) • (x (k + 1) - x k)
    let lam : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2) ^ 2
    IsPUniformlyConvexMetricSpace (EuclideanSpace ℝ (Fin 2)) 2 2 ∧
      HasLocalUniformLipschitzGradOn univ 2 f ∧
      (argmin (ofRealFn f)).Nonempty ∧
      argmin (ofRealFn f) ⊆ geodesicInterior univ ∧
      IsBDSequence (ofRealFn f) x y lam ∧
      (¬ ∃ xBar, ConvergesFinitely x xBar) ∧
      Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
      ¬ Summable (fun k ↦ lam k * dist (x k) (y k)) ∧
      (∀ k : ℕ, f (x (k + 1)) < f (x k)) ∧
      Tendsto (fun k ↦ normDirSubderiv (ofRealFn f) (x k)
        (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop (𝓝 0) ∧
      (∀ k : ℕ, dirSubderiv (ofRealFn f) (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) ≤
        ((-4 : ℝ) : EReal)) := by
  intro f s x y lam
  change IsPUniformlyConvexMetricSpace (EuclideanSpace ℝ (Fin 2)) 2 2 ∧
    HasLocalUniformLipschitzGradOn univ 2 f ∧ (argmin (ofRealFn f)).Nonempty ∧
    argmin (ofRealFn f) ⊆ geodesicInterior univ ∧
    IsBDSequence (ofRealFn f) ce1X ce1Y ce1Lam ∧ (¬ ∃ xBar, ConvergesFinitely ce1X xBar) ∧
    Summable (fun k ↦ (ce1Lam k * dist (ce1X k) (ce1Y k)) ^ 2) ∧
    ¬ Summable (fun k ↦ ce1Lam k * dist (ce1X k) (ce1Y k)) ∧
    (∀ k : ℕ, f (ce1X (k + 1)) < f (ce1X k)) ∧
    Tendsto (fun k ↦ normDirSubderiv (ofRealFn f) (ce1X k)
      (CenteredGeodesic.ofEndpoint (ce1X k) (ce1Y k))) atTop (𝓝 0) ∧
    (∀ k : ℕ, dirSubderiv (ofRealFn f) (ce1X k) (CenteredGeodesic.ofEndpoint (ce1X k) (ce1Y k)) ≤
      ((-4 : ℝ) : EReal))
  have hf_eq : f = euc2Quad 1 1 := euc2Quad_one_one.symm
  have hlip : HasLocalUniformLipschitzGradOn univ 2 f := hf_eq ▸
    hasLocalUniformLipschitzGradOn_euc2Quad zero_le_one zero_le_one two_pos (by norm_num) univ
  have hargmin : (0 : EuclideanSpace ℝ (Fin 2)) ∈ argmin (ofRealFn f) :=
    mem_argmin_ofRealFn_iff.2 fun v ↦ by simp [f]
  have hlam_mem (k : ℕ) : ce1Lam k ∈ Ioc (0 : ℝ) 1 := by
    have h2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    exact ⟨div_pos one_pos (by positivity), (div_le_one (by positivity)).2 (by nlinarith)⟩
  have hnext (k : ℕ) : ce1X (k + 1) = uniqueGeodesic (ce1X k) (ce1Y k) (ce1Lam k) := by
    rw [uniqueGeodesic_eq_lineMap (ce1X k) (ce1Y k) ⟨(hlam_mem k).1.le, (hlam_mem k).2⟩]
    dsimp only [ce1Y, ce1Lam]
    rw [smul_add, smul_smul, one_div, inv_mul_cancel₀ (by positivity), one_smul, ← add_assoc,
      ← add_smul, sub_add_cancel, one_smul, add_sub_cancel]
  have hdir_val (k : ℕ) :
      dirSubderiv (ofRealFn f) (ce1X k) (CenteredGeodesic.ofEndpoint (ce1X k) (ce1Y k)) ≤
        ((-4 : ℝ) : EReal) := by
    rw [hf_eq, (isDirDiffAt_euc2Quad zero_le_one zero_le_one (ce1X k)
      (CenteredGeodesic.ofEndpoint (ce1X k) (ce1Y k))).dirSubderiv_eq, dirDeriv_euc2Quad,
      EReal.coe_le_coe_iff]
    simpa only [one_mul] using (ce1_inner_bounds k).2
  have hne_step (k : ℕ) : ce1Y k ≠ ce1X k := fun heq ↦ by
    have hd := hdir_val k
    have htriv : CenteredGeodesic.ofEndpoint (ce1X k) (ce1X k) =
        CenteredGeodesic.trivial (ce1X k) := by ext; simp
    rw [heq, htriv, hf_eq,
      (isDirDiffAt_euc2Quad zero_le_one zero_le_one _ _).dirSubderiv_eq,
      dirDeriv_ofRealFn_trivial, EReal.coe_le_coe_iff] at hd
    linarith
  have hnorm_lt (k : ℕ) :
      normDirSubderiv (ofRealFn f) (ce1X k)
        (CenteredGeodesic.ofEndpoint (ce1X k) (ce1Y k)) < 0 := by
    rw [normDirSubderiv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
      CenteredGeodesic.endpoint_ofEndpoint, hf_eq,
      (isDirDiffAt_euc2Quad zero_le_one zero_le_one _ _).dirSubderiv_eq, ← EReal.coe_div,
      ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    refine div_neg_of_neg_of_pos ?_ (dist_pos.2 (hne_step k).symm)
    rw [dirDeriv_euc2Quad]; simpa only [one_mul] using (ce1_inner_bounds k).2.trans_lt (by norm_num)
  have hbd : IsBDSequence (ofRealFn f) ce1X ce1Y ce1Lam :=
    isBDSequence_iff.2 <| isBDSequenceOn_iff.2 fun k ↦
      Or.inl ⟨mem_descentSetOn_iff.2 ⟨mem_univ _, hne_step k, hnorm_lt k⟩, hlam_mem k, hnext k⟩
  have hnot_conv : ¬ ∃ xBar, ConvergesFinitely ce1X xBar :=
    (isBDSequenceOn_not_convergesFinitely_iff (isBDSequence_iff.1 hbd)).2 fun k ↦
      ⟨mem_descentSetOn_iff.2 ⟨mem_univ _, hne_step k, hnorm_lt k⟩, hlam_mem k, hnext k,
        ⟨ce1Y k, mem_descentSetOn_iff.2 ⟨mem_univ _, hne_step k, hnorm_lt k⟩⟩⟩
  have hprod_eq (k : ℕ) : ce1Lam k * dist (ce1X k) (ce1Y k) = dist (ce1X k) (ce1X (k + 1)) := by
    have hact : (descentSetOn univ (ofRealFn f) (ce1X k)).Nonempty :=
      ⟨ce1Y k, mem_descentSetOn_iff.2 ⟨mem_univ _, hne_step k, hnorm_lt k⟩⟩
    rw [← (isBDSequence_iff.1 hbd).dist_succ_eq hact, dist_comm]
  have hsum_sq : Summable (fun k ↦ (ce1Lam k * dist (ce1X k) (ce1Y k)) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((summable_one_div_add_nat_sq 2).mul_left 4)
    rw [hprod_eq k]
    exact (sq_le_sq' (le_trans (neg_nonpos.2 (by positivity)) dist_nonneg)
      (ce1_dist_step_bounds k).2).trans_eq (by rw [div_pow]; ring)
  have hnot_sum : ¬ Summable (fun k ↦ ce1Lam k * dist (ce1X k) (ce1Y k)) := fun hs ↦ by
    have hle : Summable (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 3)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun k ↦ (hprod_eq k).symm ▸ (ce1_dist_step_bounds k).1) hs
    exact not_summable_one_div_add_nat 3 ((hle.div_const 2).congr fun k ↦ by ring)
  have hnorm_tend : Tendsto (fun k ↦ normDirSubderiv (ofRealFn f) (ce1X k)
      (CenteredGeodesic.ofEndpoint (ce1X k) (ce1Y k))) atTop (𝓝 0) := by
    have hbound_k (k : ℕ) :
        |normDirDeriv (ofRealFn f) (ce1X k) (CenteredGeodesic.ofEndpoint (ce1X k) (ce1Y k))| ≤
          6 / ((k : ℝ) + 2) := by
      have hn : 2 ≤ (k : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
      have hdist_y : dist (ce1X k) (ce1Y k) = ((k : ℝ) + 2) ^ 2 * dist (ce1X k) (ce1X (k + 1)) := by
        rw [← hprod_eq k]; dsimp only [ce1Lam]
        field_simp [show ((k : ℝ) + 2) ^ 2 ≠ 0 by positivity]
      have hdx_low : 2 * ((k : ℝ) + 2) ^ 2 / ((k : ℝ) + 3) ≤ dist (ce1X k) (ce1Y k) :=
        hdist_y ▸ le_of_eq_of_le (by ring)
          (mul_le_mul_of_nonneg_left (ce1_dist_step_bounds k).1 (by positivity))
      have hdir_abs :
          |dirDeriv (ofRealFn f) (ce1X k) (CenteredGeodesic.ofEndpoint (ce1X k) (ce1Y k))| ≤ 6 := by
        rw [hf_eq, dirDeriv_euc2Quad, one_mul, one_mul]
        exact abs_le.2 ⟨(ce1_inner_bounds k).1, (ce1_inner_bounds k).2.trans (by norm_num)⟩
      rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
        CenteredGeodesic.endpoint_ofEndpoint, abs_div, abs_of_pos (dist_pos.2 (hne_step k).symm)]
      calc |dirDeriv (ofRealFn f) (ce1X k) (CenteredGeodesic.ofEndpoint (ce1X k) (ce1Y k))| /
            dist (ce1X k) (ce1Y k)
          ≤ 6 / (2 * ((k : ℝ) + 2) ^ 2 / ((k : ℝ) + 3)) :=
            div_le_div₀ (by norm_num) hdir_abs (by positivity) hdx_low
        _ = 3 * ((k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2 := by
            field_simp [show ((k : ℝ) + 2) ≠ 0 by linarith,
              show ((k : ℝ) + 3) ≠ 0 by linarith]; ring
        _ ≤ 3 * (2 * ((k : ℝ) + 2)) / ((k : ℝ) + 2) ^ 2 := by gcongr; linarith
        _ = 6 / ((k : ℝ) + 2) := by field_simp [show (k : ℝ) + 2 ≠ 0 by linarith]; ring
    have hdiv0 : Tendsto (fun k : ℕ ↦ (6 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact (EReal.tendsto_coe.2 ((tendsto_zero_iff_abs_tendsto_zero _).2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv0
        (fun _ ↦ abs_nonneg _) hbound_k))).congr fun k ↦ by
      rw [hf_eq, ← (isDirDiffAt_euc2Quad zero_le_one zero_le_one (ce1X k)
        (CenteredGeodesic.ofEndpoint (ce1X k) (ce1Y k))).normDirSubderiv_eq]
  exact ⟨isPUniformlyConvexMetricSpace_euclideanTwo, hlip, ⟨0, hargmin⟩,
    fun _ _ ↦ (geodesicInterior_univ_of_innerProductSpace (E := EuclideanSpace ℝ (Fin 2))).symm ▸
      mem_univ _,
    hbd, hnot_conv, hsum_sq, hnot_sum, ce1_f_dec, hnorm_tend, hdir_val⟩

private def ce2IsPow2 (k : ℕ) : Bool := decide (2 ≤ k ∧ 2 ^ Nat.log 2 k = k)

private def ce2P (k : ℕ) : ℕ := Nat.log 2 (k - 1)

private lemma ce2P_succ_true {k : ℕ} (hk : ce2IsPow2 k = true) :
    1 ≤ Nat.log 2 k ∧ ce2P k = Nat.log 2 k - 1 ∧ ce2P (k + 1) = Nat.log 2 k := by
  simp only [ce2IsPow2, decide_eq_true_eq] at hk
  have hm : 1 ≤ Nat.log 2 k := by
    by_contra! hm0; rw [Nat.lt_one_iff.1 hm0, pow_zero] at hk; omega
  have hlog : Nat.log 2 (k - 1) = Nat.log 2 k - 1 := by
    rw [Nat.log_eq_iff (Or.inr (by omega))]
    have hpow : 2 ^ (Nat.log 2 k - 1 + 1) = k := by rw [Nat.sub_add_cancel hm, hk.2]
    have h1 : 1 ≤ 2 ^ (Nat.log 2 k - 1) := Nat.one_le_pow _ _ (by norm_num)
    refine ⟨?_, by rw [hpow]; omega⟩
    calc 2 ^ (Nat.log 2 k - 1) ≤ 2 ^ (Nat.log 2 k - 1) * 2 - 1 := by omega
      _ = k - 1 := by rw [← pow_succ, hpow]
  exact ⟨hm, hlog, by simp [ce2P]⟩

private lemma ce2P_succ_false {k : ℕ} (hk : ce2IsPow2 k = false) : ce2P (k + 1) = ce2P k := by
  simp only [ce2IsPow2, decide_eq_false_iff_not, not_and] at hk
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k <;> simp [ce2P]
  · simp only [ce2P, Nat.add_sub_cancel]
    exact ((Nat.log_eq_iff (Or.inr (by omega))).2
      ⟨Nat.le_sub_one_of_lt (lt_of_le_of_ne (Nat.pow_log_le_self 2 (by omega)) (hk hk2)),
       lt_of_le_of_lt (Nat.sub_le k 1) (Nat.lt_pow_succ_log_self (by norm_num) k)⟩).symm

private noncomputable def ce2Tail (r : ℕ) : ℝ :=
  if r = 0 then 0 else if r = 1 then 1 / 10 else if r = 2 then 11 / 60
  else 89 / 240 - (2 : ℝ)⁻¹ ^ r

private lemma ce2Tail_le (r : ℕ) : ce2Tail r ≤ 89 / 240 := by
  rcases eq_or_ne r 0 with rfl | _
  · norm_num [ce2Tail]
  rcases eq_or_ne r 1 with rfl | _
  · norm_num [ce2Tail]
  rcases eq_or_ne r 2 with rfl | _
  · norm_num [ce2Tail]
  simp only [ce2Tail, *, ↓reduceIte]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) r]

private lemma ce2Tail_step {m : ℕ} (hm : 1 ≤ m) :
    (1 + 1 / ((2 ^ m : ℝ) + 8)) * (1 - ce2Tail m) ≤ 1 - ce2Tail (m - 1) := by
  rcases eq_or_ne m 1 with rfl | hm1; · norm_num [ce2Tail]
  rcases eq_or_ne m 2 with rfl | hm2; · norm_num [ce2Tail]
  rcases eq_or_ne m 3 with rfl | hm3; · norm_num [ce2Tail]
  have hm4 : 4 ≤ m := by omega
  have htm : ce2Tail m = 89 / 240 - (2 : ℝ)⁻¹ ^ m := by
    simp [ce2Tail, show m ≠ 0 by omega, hm1, hm2]
  have htm1 : ce2Tail (m - 1) = 89 / 240 - (2 : ℝ)⁻¹ ^ (m - 1) := by
    simp [ce2Tail, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega, show m - 1 ≠ 2 by omega]
  have hpow : (2 : ℝ)⁻¹ ^ (m - 1) = 2 * (2 : ℝ)⁻¹ ^ m := by
    conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    ring
  have hinv : 1 / ((2 ^ m : ℝ) + 8) ≤ (2 : ℝ)⁻¹ ^ m := by
    rw [inv_pow, one_div, inv_le_inv₀ (by positivity) (by positivity)]; linarith
  have hpow_le : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ 4 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hm4
  have h1m : 0 ≤ 1 - (89 / 240 - (2 : ℝ)⁻¹ ^ m) := by
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) m]
  have hle1 : 1 - (89 / 240 - (2 : ℝ)⁻¹ ^ m) ≤ 1 := by norm_num at hpow_le; linarith
  rw [htm, htm1]
  calc (1 + 1 / ((2 ^ m : ℝ) + 8)) * (1 - (89 / 240 - (2 : ℝ)⁻¹ ^ m))
      = (1 - (89 / 240 - (2 : ℝ)⁻¹ ^ m)) +
          (1 / ((2 ^ m : ℝ) + 8)) * (1 - (89 / 240 - (2 : ℝ)⁻¹ ^ m)) := by ring
    _ ≤ (1 - (89 / 240 - (2 : ℝ)⁻¹ ^ m)) + (1 / ((2 ^ m : ℝ) + 8)) * 1 := by
        nlinarith [show (0 : ℝ) ≤ 1 / ((2 ^ m : ℝ) + 8) by positivity]
    _ ≤ (1 - (89 / 240 - (2 : ℝ)⁻¹ ^ m)) + (2 : ℝ)⁻¹ ^ m := by linarith
    _ = 1 - (89 / 240 - (2 : ℝ)⁻¹ ^ (m - 1)) := by linarith

private noncomputable def ce2Step (k : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if ce2IsPow2 k then (1 - ((2 : ℝ)⁻¹ ^ (Nat.log 2 k + 3)) / ‖v‖) • v
  else WithLp.toLp 2 ![v 0 - 1 / ((k : ℝ) + 8) ^ 2, -(((k : ℝ) + 8) / ((k : ℝ) + 9)) * v 1]

private noncomputable def ce2X : ℕ → EuclideanSpace ℝ (Fin 2) :=
  Nat.rec (WithLp.toLp 2 ![2, 1 / 8]) (fun k prev ↦ ce2Step k prev)

private lemma ce2X_invariants (k : ℕ) :
    2 - (1 / 7 - 1 / ((k : ℝ) + 7)) - (1 / 8 - (2 : ℝ)⁻¹ ^ (ce2P k + 3)) ≤ ce2X k 0 ∧
      ce2X k 0 ≤ 2 ∧
      7 / 8 + (2 : ℝ)⁻¹ ^ (ce2P k + 3) ≤ ((k : ℝ) + 8) * |ce2X k 1| ∧
      ((k : ℝ) + 8) * |ce2X k 1| * (1 - ce2Tail (ce2P k)) ≤ 1 := by
  induction k with
  | zero =>
    have h0 : ce2X 0 0 = 2 := rfl
    have h1 : ce2X 0 1 = 1 / 8 := rfl
    norm_num [h0, h1, ce2P, ce2Tail]
  | succ k ih =>
    rcases ih with ⟨hx0_low, hx0_high, hx1_low, hx1_high⟩
    have hx0_17 : 17 / 10 ≤ ce2X k 0 := by
      linarith [show 1 / ((k : ℝ) + 7) > 0 by positivity,
        show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (ce2P k + 3) by positivity]
    have hx0_le_norm : ce2X k 0 ≤ ‖ce2X k‖ := by
      have hsq : (ce2X k 0) ^ 2 ≤ ‖ce2X k‖ ^ 2 := by
        rw [euc2_norm_sq_eq]; linarith [sq_nonneg (ce2X k 1)]
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by linarith), Real.sqrt_sq (norm_nonneg _)] at hs
    have hnorm_17 : 17 / 10 ≤ ‖ce2X k‖ := hx0_17.trans hx0_le_norm
    have hx1_85 : ((k : ℝ) + 8) * |ce2X k 1| ≤ 8 / 5 := by
      have h151 : (151 : ℝ) / 240 ≤ 1 - ce2Tail (ce2P k) := by linarith [ce2Tail_le (ce2P k)]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 8) (abs_nonneg (ce2X k 1))]
    cases hpow : ce2IsPow2 k
    · have hp := ce2P_succ_false hpow
      have hnext0 : ce2X (k + 1) 0 = ce2X k 0 - 1 / ((k : ℝ) + 8) ^ 2 := by
        change (ce2Step k (ce2X k)) 0 = _; simp [ce2Step, hpow]
      have hnext1 : ce2X (k + 1) 1 = -(((k : ℝ) + 8) / ((k : ℝ) + 9)) * ce2X k 1 := by
        change (ce2Step k (ce2X k)) 1 = _; simp [ce2Step, hpow]
      have htel : 1 / ((k : ℝ) + 8) ^ 2 ≤ 1 / ((k : ℝ) + 7) - 1 / ((k : ℝ) + 8) := by
        have h1 : 1 / ((k : ℝ) + 7) - 1 / ((k : ℝ) + 8) =
            1 / (((k : ℝ) + 7) * ((k : ℝ) + 8)) := by
          field_simp [show (k : ℝ) + 7 ≠ 0 by positivity, show (k : ℝ) + 8 ≠ 0 by positivity]
          ring
        rw [h1]
        exact one_div_le_one_div_of_le (by positivity)
          (by nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
      have habs1 : ((k + 1 : ℕ) + 8 : ℝ) * |ce2X (k + 1) 1| = ((k : ℝ) + 8) * |ce2X k 1| := by
        rw [hnext1, abs_mul, abs_neg, abs_of_pos (by positivity)]
        push_cast; field_simp [show (k : ℝ) + 9 ≠ 0 by positivity]; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hnext0, hp]; push_cast; rw [show (k : ℝ) + 1 + 7 = (k : ℝ) + 8 by ring]; linarith
      · rw [hnext0]; linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 8) ^ 2 by positivity]
      · rw [habs1, hp]; exact hx1_low
      · rw [habs1, hp]; exact hx1_high
    · obtain ⟨hm, hpk, hpk1⟩ := ce2P_succ_true hpow
      set m : ℕ := Nat.log 2 k
      have hk_eq : (k : ℝ) = (2 : ℝ) ^ m := by
        simp only [ce2IsPow2, decide_eq_true_eq] at hpow; exact_mod_cast hpow.2.symm
      set α : ℝ := (2 : ℝ)⁻¹ ^ (m + 3) / ‖ce2X k‖
      have hα_pos : 0 < α := div_pos (by positivity) (by linarith)
      have hα_lt : α ≤ 1 / 16 := by
        have hle : (2 : ℝ)⁻¹ ^ (m + 3) ≤ 1 / 16 :=
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (show 4 ≤ m + 3 by omega)).trans_eq
            (by norm_num)
        exact (div_le_div₀ (by positivity) hle (by positivity) hnorm_17).trans (by norm_num)
      have hnext0 : ce2X (k + 1) 0 = (1 - α) * ce2X k 0 := by
        change (ce2Step k (ce2X k)) 0 = _; dsimp only [α, m]; simp [ce2Step, hpow]
      have hnext1 : ce2X (k + 1) 1 = (1 - α) * ce2X k 1 := by
        change (ce2Step k (ce2X k)) 1 = _; dsimp only [α, m]; simp [ce2Step, hpow]
      have hpow_half : (2 : ℝ)⁻¹ ^ (ce2P k + 3) = 2 * (2 : ℝ)⁻¹ ^ (m + 3) := by
        rw [hpk, show m - 1 + 3 = m + 2 by omega, show m + 3 = (m + 2) + 1 from rfl,
          pow_succ]; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hnext0, hpk1]; push_cast; rw [show (k : ℝ) + 1 + 7 = (k : ℝ) + 8 by ring]
        have hdrop : (2 : ℝ)⁻¹ ^ (m + 3) * (ce2X k 0 / ‖ce2X k‖) ≤ (2 : ℝ)⁻¹ ^ (m + 3) :=
          mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 hx0_le_norm)
        have hmono : 1 / ((k : ℝ) + 8) ≤ 1 / ((k : ℝ) + 7) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have hx0_sub :
            (1 - α) * ce2X k 0 = ce2X k 0 - (2 : ℝ)⁻¹ ^ (m + 3) * (ce2X k 0 / ‖ce2X k‖) := by
          dsimp only [α]; ring
        linarith
      · rw [hnext0]; nlinarith
      · rw [hnext1, hpk1, abs_mul, abs_of_pos (by linarith)]
        have hge1 : (k : ℝ) + 8 ≤ ((k + 1 : ℕ) + 8 : ℝ) := by push_cast; linarith
        have h1 : (1 - α) * (((k : ℝ) + 8) * |ce2X k 1|) ≤
            ((k + 1 : ℕ) + 8 : ℝ) * ((1 - α) * |ce2X k 1|) := by
          have hnn : (0 : ℝ) ≤ (1 - α) * |ce2X k 1| := mul_nonneg (by linarith) (abs_nonneg _)
          nlinarith [mul_le_mul_of_nonneg_right hge1 hnn]
        have hfrac : ((k : ℝ) + 8) * |ce2X k 1| / ‖ce2X k‖ ≤ 1 :=
          (div_le_one (by linarith)).2 (hx1_85.trans (by norm_num) |>.trans hnorm_17)
        have hsub : (1 - α) * (((k : ℝ) + 8) * |ce2X k 1|) =
            ((k : ℝ) + 8) * |ce2X k 1| -
              (2 : ℝ)⁻¹ ^ (m + 3) * (((k : ℝ) + 8) * |ce2X k 1| / ‖ce2X k‖) := by
          dsimp only [α]; ring
        have hdrop : (2 : ℝ)⁻¹ ^ (m + 3) * (((k : ℝ) + 8) * |ce2X k 1| / ‖ce2X k‖) ≤
            (2 : ℝ)⁻¹ ^ (m + 3) := mul_le_of_le_one_right (by positivity) hfrac
        linarith
      · rw [hnext1, hpk1, abs_mul, abs_of_pos (by linarith)]
        have hle_step : ((k + 1 : ℕ) + 8 : ℝ) * ((1 - α) * |ce2X k 1|) ≤
            (1 + 1 / ((2 ^ m : ℝ) + 8)) * (((k : ℝ) + 8) * |ce2X k 1|) := by
          have hscale : ((k + 1 : ℕ) + 8 : ℝ) ≤ (1 + 1 / ((2 ^ m : ℝ) + 8)) * ((k : ℝ) + 8) := by
            rw [← hk_eq]; push_cast
            have heq : (1 + 1 / ((k : ℝ) + 8)) * ((k : ℝ) + 8) = (k : ℝ) + 9 := by
              field_simp [show (k : ℝ) + 8 ≠ 0 by positivity]; ring
            linarith
          have h1a : (1 - α) * |ce2X k 1| ≤ |ce2X k 1| := by nlinarith [abs_nonneg (ce2X k 1)]
          nlinarith [mul_le_mul_of_nonneg_right hscale (abs_nonneg (ce2X k 1))]
        have hnonneg : 0 ≤ 1 - ce2Tail m := by linarith [ce2Tail_le m]
        calc ((k + 1 : ℕ) + 8 : ℝ) * ((1 - α) * |ce2X k 1|) * (1 - ce2Tail m)
            ≤ (1 + 1 / ((2 ^ m : ℝ) + 8)) * (((k : ℝ) + 8) * |ce2X k 1|) * (1 - ce2Tail m) :=
              mul_le_mul_of_nonneg_right hle_step hnonneg
          _ = (((k : ℝ) + 8) * |ce2X k 1|) * ((1 + 1 / ((2 ^ m : ℝ) + 8)) * (1 - ce2Tail m)) := by
              ring
          _ ≤ (((k : ℝ) + 8) * |ce2X k 1|) * (1 - ce2Tail (m - 1)) :=
              mul_le_mul_of_nonneg_left (ce2Tail_step hm)
                (mul_nonneg (by positivity) (abs_nonneg _))
          _ = (((k : ℝ) + 8) * |ce2X k 1|) * (1 - ce2Tail (ce2P k)) := by rw [hpk]
          _ ≤ 1 := hx1_high

private lemma ce2_x_bounds (k : ℕ) :
    17 / 10 ≤ ce2X k 0 ∧ 17 / 10 ≤ ‖ce2X k‖ ∧
      7 / 8 ≤ ((k : ℝ) + 8) * |ce2X k 1| ∧ ((k : ℝ) + 8) * |ce2X k 1| ≤ 8 / 5 := by
  obtain ⟨hx0, _, hx1l, hx1h⟩ := ce2X_invariants k
  have hx0_17 : 17 / 10 ≤ ce2X k 0 := by
    linarith [show 1 / ((k : ℝ) + 7) > 0 by positivity,
      show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (ce2P k + 3) by positivity]
  have hsq : (ce2X k 0) ^ 2 ≤ ‖ce2X k‖ ^ 2 := by
    rw [euc2_norm_sq_eq]; linarith [sq_nonneg (ce2X k 1)]
  have hnorm : 17 / 10 ≤ ‖ce2X k‖ := hx0_17.trans <| by
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by linarith), Real.sqrt_sq (norm_nonneg _)] at hs
  have hx1_l : 7 / 8 ≤ ((k : ℝ) + 8) * |ce2X k 1| := by
    linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (ce2P k + 3) by positivity]
  have hx1_u : ((k : ℝ) + 8) * |ce2X k 1| ≤ 8 / 5 := by
    have h151 : (151 : ℝ) / 240 ≤ 1 - ce2Tail (ce2P k) := by linarith [ce2Tail_le (ce2P k)]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 8) (abs_nonneg (ce2X k 1))]
  exact ⟨hx0_17, hnorm, hx1_l, hx1_u⟩

private noncomputable def ce2Lam (k : ℕ) : ℝ :=
  if ce2IsPow2 k then (2 : ℝ)⁻¹ ^ (Nat.log 2 k + 3) else dist (ce2X k) (ce2X (k + 1))

private noncomputable def ce2Y (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if ce2IsPow2 k then ce2X k - (1 / ‖ce2X k‖) • ce2X k
  else ce2X k + (1 / dist (ce2X k) (ce2X (k + 1))) • (ce2X (k + 1) - ce2X k)

private lemma ce2_step_false {k : ℕ} (hpow : ce2IsPow2 k = false) :
    dist (ce2X k) (ce2Y k) = 1 ∧ ce2Lam k ∈ Ioc (0 : ℝ) 1 ∧
      ce2X (k + 1) = uniqueGeodesic (ce2X k) (ce2Y k) (ce2Lam k) ∧
      (7 / 8) / ((k : ℝ) + 8) ≤ ce2Lam k ∧ ce2Lam k ≤ 4 / ((k : ℝ) + 8) ∧
      ‖ce2X (k + 1)‖ ^ 2 < ‖ce2X k‖ ^ 2 ∧
      dirDeriv (ofRealFn (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ 2)) (ce2X k)
        (CenteredGeodesic.ofEndpoint (ce2X k) (ce2Y k)) < 0 := by
  obtain ⟨hx0_17, _, hx1_abs, hx1_85⟩ := ce2_x_bounds k
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hnext0 : ce2X (k + 1) 0 - ce2X k 0 = -1 / ((k : ℝ) + 8) ^ 2 := by
    change (ce2Step k (ce2X k)) 0 - _ = _; simp [ce2Step, hpow]; ring
  have hnext1 : ce2X (k + 1) 1 - ce2X k 1 = -(2 * (k : ℝ) + 17) / ((k : ℝ) + 9) * ce2X k 1 := by
    change (ce2Step k (ce2X k)) 1 - _ = _; simp [ce2Step, hpow]
    field_simp [show (k : ℝ) + 9 ≠ 0 by positivity]; ring
  have hd_pos : 0 < dist (ce2X k) (ce2X (k + 1)) := dist_pos.2 fun heq ↦ by
    have h0 : ce2X (k + 1) 0 - ce2X k 0 = 0 := by rw [heq, sub_self]
    rw [hnext0] at h0; exact (div_ne_zero (by norm_num) (by positivity)) h0
  have hd_low : (7 / 8) / ((k : ℝ) + 8) ≤ dist (ce2X k) (ce2X (k + 1)) := by
    have h1_le : |ce2X (k + 1) 1 - ce2X k 1| ≤ dist (ce2X k) (ce2X (k + 1)) := by
      rw [euc2_dist_eq, ← Real.sqrt_sq_eq_abs, show (ce2X (k + 1) 1 - ce2X k 1) ^ 2 =
        (ce2X k 1 - ce2X (k + 1) 1) ^ 2 by ring]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (ce2X k 0 - ce2X (k + 1) 0)])
    have hcoeff : 1 ≤ (2 * (k : ℝ) + 17) / ((k : ℝ) + 9) :=
      (one_le_div (by positivity)).2 (by linarith)
    have hneg_c : -(2 * (k : ℝ) + 17) / ((k : ℝ) + 9) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    rw [hnext1, abs_mul, abs_of_neg hneg_c, neg_div, neg_neg] at h1_le
    exact (le_trans ((div_le_iff₀' (by positivity)).2 hx1_abs)
      (le_mul_of_one_le_left (abs_nonneg _) hcoeff)).trans h1_le
  have hd_high : dist (ce2X k) (ce2X (k + 1)) ≤ 4 / ((k : ℝ) + 8) := by
    have h0_sq : (ce2X k 0 - ce2X (k + 1) 0) ^ 2 ≤ (1 / ((k : ℝ) + 8)) ^ 2 := by
      rw [← neg_sub, neg_sq, hnext0, neg_div, neg_sq, div_pow, div_pow, one_pow]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      rw [show (((k : ℝ) + 8) ^ 2) ^ 2 = ((k : ℝ) + 8) ^ 2 * ((k : ℝ) + 8) ^ 2 by ring]
      exact le_mul_of_one_le_right (by positivity) (by nlinarith)
    have h1_sq : (ce2X k 1 - ce2X (k + 1) 1) ^ 2 ≤ (16 / 5 / ((k : ℝ) + 8)) ^ 2 := by
      rw [← neg_sub, neg_sq, hnext1, mul_pow, neg_div, neg_sq]
      have hc2 : ((2 * (k : ℝ) + 17) / ((k : ℝ) + 9)) ^ 2 ≤ 4 := by
        rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith
      have hx1_sq : (ce2X k 1) ^ 2 ≤ (8 / 5 / ((k : ℝ) + 8)) ^ 2 := by
        rw [← sq_abs (ce2X k 1)]
        have h08 : (0 : ℝ) ≤ 8 / 5 / ((k : ℝ) + 8) := by positivity
        exact sq_le_sq' (by linarith [abs_nonneg (ce2X k 1)])
          ((le_div_iff₀' (by positivity)).2 hx1_85)
      exact (mul_le_mul hc2 hx1_sq (sq_nonneg _) (by positivity)).trans_eq (by ring)
    have hsq : dist (ce2X k) (ce2X (k + 1)) ^ 2 ≤ (4 / ((k : ℝ) + 8)) ^ 2 := by
      rw [euc2_dist_eq, Real.sq_sqrt (by positivity)]
      refine (add_le_add h0_sq h1_sq).trans ?_
      rw [div_pow, div_pow, div_pow (4 : ℝ), ← add_div]
      exact div_le_div_of_nonneg_right (show (1 : ℝ) ^ 2 + (16 / 5) ^ 2 ≤ 4 ^ 2 by norm_num)
        (sq_nonneg ((k : ℝ) + 8))
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at hs
  have hd_le1 : dist (ce2X k) (ce2X (k + 1)) ≤ 1 :=
    hd_high.trans ((div_le_one (by positivity)).2 (by linarith))
  have hdist_y : dist (ce2X k) (ce2Y k) = 1 := by
    simp only [ce2Y, hpow, Bool.false_eq_true, ↓reduceIte, dist_eq_norm_sub']
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      show ‖ce2X (k + 1) - ce2X k‖ = dist (ce2X k) (ce2X (k + 1)) from (dist_eq_norm_sub' _ _).symm,
      one_div_mul_cancel hd_pos.ne']
  have hnext_geo : ce2X (k + 1) = uniqueGeodesic (ce2X k) (ce2Y k) (ce2Lam k) := by
    simp only [ce2Y, ce2Lam, hpow, Bool.false_eq_true, ↓reduceIte]
    rw [uniqueGeodesic_eq_lineMap (ce2X k) _ ⟨hd_pos.le, hd_le1⟩, smul_add, smul_smul,
      mul_one_div_cancel hd_pos.ne', one_smul, ← add_assoc, ← add_smul, sub_add_cancel,
      one_smul, add_sub_cancel]
  have hx1_sq_pos : 0 < (ce2X k 1) ^ 2 := sq_pos_iff.2 (abs_pos.1 <| lt_of_lt_of_le (by positivity)
    ((div_le_iff₀' (by positivity)).2 hx1_abs))
  have hf_dec : ‖ce2X (k + 1)‖ ^ 2 < ‖ce2X k‖ ^ 2 := by
    have h0eq : ce2X (k + 1) 0 = ce2X k 0 - 1 / ((k : ℝ) + 8) ^ 2 := by
      change (ce2Step k (ce2X k)) 0 = _; simp [ce2Step, hpow]
    have h164 : 1 / ((k : ℝ) + 8) ^ 2 ≤ 1 / 64 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h0pos : 0 < ce2X (k + 1) 0 := by linarith
    have h0lt : ce2X (k + 1) 0 < ce2X k 0 := by
      linarith [show 0 < 1 / ((k : ℝ) + 8) ^ 2 by positivity]
    have hstep1 : ce2X (k + 1) 1 = -(((k : ℝ) + 8) / ((k : ℝ) + 9)) * ce2X k 1 := by
      change (ce2Step k (ce2X k)) 1 = _; simp [ce2Step, hpow]
    have hlt1 : (((k : ℝ) + 8) / ((k : ℝ) + 9)) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (by positivity)]; nlinarith
    rw [euc2_norm_sq_eq, euc2_norm_sq_eq, hstep1, mul_pow, neg_sq]
    nlinarith
  have hdir_neg : dirDeriv (ofRealFn (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ 2)) (ce2X k)
      (CenteredGeodesic.ofEndpoint (ce2X k) (ce2Y k)) < 0 := by
    rw [← euc2Quad_one_one, dirDeriv_euc2Quad, one_mul, one_mul]
    have hy0 : ce2Y k 0 - ce2X k 0 =
        (1 / dist (ce2X k) (ce2X (k + 1))) * (ce2X (k + 1) 0 - ce2X k 0) := by
      simp [ce2Y, hpow]
    have hy1 : ce2Y k 1 - ce2X k 1 =
        (1 / dist (ce2X k) (ce2X (k + 1))) * (ce2X (k + 1) 1 - ce2X k 1) := by
      simp [ce2Y, hpow]
    rw [hy0, hy1, hnext0, hnext1]
    have hneg_in : ce2X k 0 * (-1 / ((k : ℝ) + 8) ^ 2) +
        ce2X k 1 * (-(2 * (k : ℝ) + 17) / ((k : ℝ) + 9) * ce2X k 1) < 0 := by
      have h1 : ce2X k 0 * (-1 / ((k : ℝ) + 8) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (div_neg_of_neg_of_pos (by norm_num) (by positivity))
      have h2 : ce2X k 1 * (-(2 * (k : ℝ) + 17) / ((k : ℝ) + 9) * ce2X k 1) < 0 := by
        rw [show ce2X k 1 * (-(2 * (k : ℝ) + 17) / ((k : ℝ) + 9) * ce2X k 1) =
          -((2 * (k : ℝ) + 17) / ((k : ℝ) + 9)) * (ce2X k 1) ^ 2 by ring]
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hx1_sq_pos
      linarith
    have hsc : 2 * (ce2X k 0 * (1 / dist (ce2X k) (ce2X (k + 1)) * (-1 / ((k : ℝ) + 8) ^ 2)) +
        ce2X k 1 * (1 / dist (ce2X k) (ce2X (k + 1)) *
          (-(2 * (k : ℝ) + 17) / ((k : ℝ) + 9) * ce2X k 1))) =
        (2 / dist (ce2X k) (ce2X (k + 1))) * (ce2X k 0 * (-1 / ((k : ℝ) + 8) ^ 2) +
          ce2X k 1 * (-(2 * (k : ℝ) + 17) / ((k : ℝ) + 9) * ce2X k 1)) := by ring
    rw [hsc]; exact mul_neg_of_pos_of_neg (by positivity) hneg_in
  exact ⟨hdist_y,
    by simp only [ce2Lam, hpow, Bool.false_eq_true, ↓reduceIte]; exact ⟨hd_pos, hd_le1⟩,
    hnext_geo, by simp only [ce2Lam, hpow, Bool.false_eq_true, ↓reduceIte]; exact hd_low,
    by simp only [ce2Lam, hpow, Bool.false_eq_true, ↓reduceIte]; exact hd_high, hf_dec, hdir_neg⟩

private lemma ce2_step_true {k : ℕ} (hpow : ce2IsPow2 k = true) :
    dist (ce2X k) (ce2Y k) = 1 ∧ ce2Lam k ∈ Ioc (0 : ℝ) 1 ∧
      ce2X (k + 1) = uniqueGeodesic (ce2X k) (ce2Y k) (ce2Lam k) ∧
      ce2Lam k ≤ 4 / ((k : ℝ) + 8) ∧ ‖ce2X (k + 1)‖ ^ 2 < ‖ce2X k‖ ^ 2 ∧
      dirDeriv (ofRealFn (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ 2)) (ce2X k)
        (CenteredGeodesic.ofEndpoint (ce2X k) (ce2Y k)) ≤ -2 := by
  obtain ⟨_, hnorm_low, _, _⟩ := ce2_x_bounds k
  obtain ⟨hm, _, _⟩ := ce2P_succ_true hpow
  set m : ℕ := Nat.log 2 k
  have hk_eq : (k : ℝ) = (2 : ℝ) ^ m := by
    simp only [ce2IsPow2, decide_eq_true_eq] at hpow; exact_mod_cast hpow.2.symm
  have hlam_mem : ce2Lam k ∈ Ioc (0 : ℝ) 1 := by
    simp only [ce2Lam, hpow, ↓reduceIte]
    exact ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩
  have hlam_le : ce2Lam k ≤ 4 / ((k : ℝ) + 8) := by
    simp only [ce2Lam, hpow, ↓reduceIte]
    have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m :=
      (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hm)
    have h8k : (k : ℝ) + 8 ≤ 8 * (2 : ℝ) ^ m := by rw [hk_eq]; linarith
    rw [inv_pow, show (2 : ℝ) ^ (m + 3) = 8 * (2 : ℝ) ^ m by rw [pow_add]; norm_num; ring,
      inv_eq_one_div]
    exact (one_div_le_one_div_of_le (by positivity) h8k).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hdist_y : dist (ce2X k) (ce2Y k) = 1 := by
    simp only [ce2Y, hpow, ↓reduceIte, dist_eq_norm]
    rw [show ce2X k - (ce2X k - (1 / ‖ce2X k‖) • ce2X k) = (1 / ‖ce2X k‖) • ce2X k by abel,
      norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel (by linarith)]
  have hnext_geo : ce2X (k + 1) = uniqueGeodesic (ce2X k) (ce2Y k) (ce2Lam k) := by
    rw [uniqueGeodesic_eq_lineMap (ce2X k) (ce2Y k) ⟨hlam_mem.1.le, hlam_mem.2⟩]
    simp only [ce2Lam, ce2Y, hpow, ↓reduceIte]
    change ce2Step k (ce2X k) = _
    simp only [ce2Step, hpow, ↓reduceIte, smul_sub, sub_smul, one_smul]
    abel_nf; rw [smul_smul]; ring_nf
  have hf_dec : ‖ce2X (k + 1)‖ ^ 2 < ‖ce2X k‖ ^ 2 := by
    have hstep : ce2X (k + 1) = (1 - ce2Lam k / ‖ce2X k‖) • ce2X k := by
      change ce2Step k (ce2X k) = _; simp [ce2Step, hpow, ce2Lam]
    have h16 : ce2Lam k ≤ 1 / 16 := by
      simp only [ce2Lam, hpow, ↓reduceIte]
      exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (show 4 ≤ m + 3 by omega)).trans_eq
        (by norm_num)
    have hsc_pos : 0 < 1 - ce2Lam k / ‖ce2X k‖ := by
      have : ce2Lam k / ‖ce2X k‖ < 1 := (div_lt_one (by linarith)).2 (by linarith)
      linarith
    have hsc_lt : 1 - ce2Lam k / ‖ce2X k‖ < 1 := by
      linarith [div_pos hlam_mem.1 (by linarith : 0 < ‖ce2X k‖)]
    rw [hstep, norm_smul, Real.norm_of_nonneg hsc_pos.le, mul_pow]
    have : (1 - ce2Lam k / ‖ce2X k‖) ^ 2 < 1 := by nlinarith
    nlinarith [sq_pos_of_pos (by linarith : 0 < ‖ce2X k‖)]
  have hdir_le2 : dirDeriv (ofRealFn (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ 2)) (ce2X k)
      (CenteredGeodesic.ofEndpoint (ce2X k) (ce2Y k)) ≤ -2 := by
    rw [← euc2Quad_one_one, dirDeriv_euc2Quad, one_mul, one_mul]
    have hy0 : ce2Y k 0 - ce2X k 0 = -(1 / ‖ce2X k‖) * ce2X k 0 := by simp [ce2Y, hpow]
    have hy1 : ce2Y k 1 - ce2X k 1 = -(1 / ‖ce2X k‖) * ce2X k 1 := by simp [ce2Y, hpow]
    rw [hy0, hy1, show 2 * (ce2X k 0 * (-(1 / ‖ce2X k‖) * ce2X k 0) +
          ce2X k 1 * (-(1 / ‖ce2X k‖) * ce2X k 1)) =
        -(2 / ‖ce2X k‖) * ((ce2X k 0) ^ 2 + (ce2X k 1) ^ 2) by ring,
      ← euc2_norm_sq_eq, show -(2 / ‖ce2X k‖) * ‖ce2X k‖ ^ 2 = -2 * ‖ce2X k‖ by
        field_simp [show ‖ce2X k‖ ≠ 0 by linarith]]
    linarith
  exact ⟨hdist_y, hlam_mem, hnext_geo, hlam_le, hf_dec, hdir_le2⟩

/-- **Lemma 3.2 / Theorem 3.6 / Theorem 1.1 Counterexample (Bounded Steps, Limsup ≠ Lim)**:
on `EuclideanSpace ℝ (Fin 2)` with `f v = ‖v‖ ^ 2`, all hypotheses of Lemma 3.2, Theorem 3.6,
and Theorem 1.1 PLUS `∀ k, dist (x k) (y k) = 1` hold (`limsup d⁻ = 0`, `limsup D⁻ = 0`), yet
along `k = 2 ^ m` (`m ≥ 1`) both `d⁻ ≤ -2` and `D⁻ ≤ -2`, so neither converges to `0`. -/
theorem lemma32_bounded_step_limsup_counterexample :
    ∃ x y : ℕ → EuclideanSpace ℝ (Fin 2), ∃ lam : ℕ → ℝ,
      let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ ‖v‖ ^ 2
      IsPUniformlyConvexMetricSpace (EuclideanSpace ℝ (Fin 2)) 2 2 ∧
        HasLocalUniformLipschitzGradOn univ 2 f ∧
        (argmin (ofRealFn f)).Nonempty ∧
        argmin (ofRealFn f) ⊆ geodesicInterior univ ∧
        IsBDSequence (ofRealFn f) x y lam ∧
        (¬ ∃ xBar, ConvergesFinitely x xBar) ∧
        (∀ k : ℕ, dist (x k) (y k) = 1) ∧
        Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
        ¬ Summable (fun k ↦ lam k * dist (x k) (y k)) ∧
        (∀ k : ℕ, f (x (k + 1)) < f (x k)) ∧
        limsup (fun k ↦ normDirSubderiv (ofRealFn f) (x k)
          (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 ∧
        limsup (fun k ↦ dirSubderiv (ofRealFn f) (x k)
          (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 ∧
        (∀ m : ℕ, 1 ≤ m →
          dirSubderiv (ofRealFn f) (x (2 ^ m))
            (CenteredGeodesic.ofEndpoint (x (2 ^ m)) (y (2 ^ m))) ≤ ((-2 : ℝ) : EReal)) ∧
        ¬ Tendsto (fun k ↦ normDirSubderiv (ofRealFn f) (x k)
          (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop (𝓝 0) ∧
        ¬ Tendsto (fun k ↦ dirSubderiv (ofRealFn f) (x k)
          (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop (𝓝 0) := by
  refine ⟨ce2X, ce2Y, ce2Lam, ?_⟩
  intro f
  have hf_eq : f = euc2Quad 1 1 := euc2Quad_one_one.symm
  have hlip : HasLocalUniformLipschitzGradOn univ 2 f := hf_eq ▸
    hasLocalUniformLipschitzGradOn_euc2Quad zero_le_one zero_le_one two_pos (by norm_num) univ
  have hargmin : (0 : EuclideanSpace ℝ (Fin 2)) ∈ argmin (ofRealFn f) :=
    mem_argmin_ofRealFn_iff.2 fun v ↦ by simp [f]
  have hdist_y (k : ℕ) : dist (ce2X k) (ce2Y k) = 1 := by
    cases hpow : ce2IsPow2 k
    · exact (ce2_step_false hpow).1
    · exact (ce2_step_true hpow).1
  have hlam_mem (k : ℕ) : ce2Lam k ∈ Ioc (0 : ℝ) 1 := by
    cases hpow : ce2IsPow2 k
    · exact (ce2_step_false hpow).2.1
    · exact (ce2_step_true hpow).2.1
  have hnext_geo (k : ℕ) : ce2X (k + 1) = uniqueGeodesic (ce2X k) (ce2Y k) (ce2Lam k) := by
    cases hpow : ce2IsPow2 k
    · exact (ce2_step_false hpow).2.2.1
    · exact (ce2_step_true hpow).2.2.1
  have hlam_le (k : ℕ) : ce2Lam k ≤ 4 / ((k : ℝ) + 8) := by
    cases hpow : ce2IsPow2 k
    · exact (ce2_step_false hpow).2.2.2.2.1
    · exact (ce2_step_true hpow).2.2.2.1
  have hf_dec (k : ℕ) : f (ce2X (k + 1)) < f (ce2X k) := by
    cases hpow : ce2IsPow2 k
    · exact (ce2_step_false hpow).2.2.2.2.2.1
    · exact (ce2_step_true hpow).2.2.2.2.1
  have hdir_neg (k : ℕ) : dirDeriv (ofRealFn f) (ce2X k)
      (CenteredGeodesic.ofEndpoint (ce2X k) (ce2Y k)) < 0 := by
    cases hpow : ce2IsPow2 k
    · exact (ce2_step_false hpow).2.2.2.2.2.2
    · exact (ce2_step_true hpow).2.2.2.2.2.trans_lt (by norm_num)
  have hne_step (k : ℕ) : ce2Y k ≠ ce2X k := fun heq ↦ by
    have hd := hdist_y k; rw [heq, dist_self] at hd; norm_num at hd
  have hdir_eq (k : ℕ) :
      dirSubderiv (ofRealFn f) (ce2X k) (CenteredGeodesic.ofEndpoint (ce2X k) (ce2Y k)) =
        (dirDeriv (ofRealFn f) (ce2X k) (CenteredGeodesic.ofEndpoint (ce2X k) (ce2Y k)) : EReal) :=
    hf_eq ▸ (isDirDiffAt_euc2Quad zero_le_one zero_le_one _ _).dirSubderiv_eq
  have hnorm_eq (k : ℕ) :
      normDirSubderiv (ofRealFn f) (ce2X k) (CenteredGeodesic.ofEndpoint (ce2X k) (ce2Y k)) =
        dirSubderiv (ofRealFn f) (ce2X k) (CenteredGeodesic.ofEndpoint (ce2X k) (ce2Y k)) := by
    rw [normDirSubderiv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
      CenteredGeodesic.endpoint_ofEndpoint, hdist_y k, EReal.coe_one, div_one]
  have hnorm_lt (k : ℕ) :
      normDirSubderiv (ofRealFn f) (ce2X k)
        (CenteredGeodesic.ofEndpoint (ce2X k) (ce2Y k)) < 0 := by
    rw [hnorm_eq k, hdir_eq k, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact hdir_neg k
  have hbd : IsBDSequence (ofRealFn f) ce2X ce2Y ce2Lam :=
    isBDSequence_iff.2 <| isBDSequenceOn_iff.2 fun k ↦
      Or.inl ⟨mem_descentSetOn_iff.2 ⟨mem_univ _, hne_step k, hnorm_lt k⟩,
        hlam_mem k, hnext_geo k⟩
  have hnot_conv : ¬ ∃ xBar, ConvergesFinitely ce2X xBar :=
    (isBDSequenceOn_not_convergesFinitely_iff (isBDSequence_iff.1 hbd)).2 fun k ↦
      ⟨mem_descentSetOn_iff.2 ⟨mem_univ _, hne_step k, hnorm_lt k⟩, hlam_mem k, hnext_geo k,
        ⟨ce2Y k, mem_descentSetOn_iff.2 ⟨mem_univ _, hne_step k, hnorm_lt k⟩⟩⟩
  have hsum_sq : Summable (fun k ↦ (ce2Lam k * dist (ce2X k) (ce2Y k)) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((summable_one_div_add_nat_sq 8).mul_left 16)
    rw [hdist_y k, mul_one]
    have hk8 : (0 : ℝ) ≤ 4 / ((k : ℝ) + 8) := by positivity
    exact (sq_le_sq' (by linarith [(hlam_mem k).1]) (hlam_le k)).trans_eq (by rw [div_pow]; ring)
  have hnot_sum : ¬ Summable (fun k ↦ ce2Lam k * dist (ce2X k) (ce2Y k)) := fun hs ↦ by
    set g : ℕ → ℝ := fun k ↦ if ce2IsPow2 k then (7 / 8) / ((k : ℝ) + 8) else 0
    have hg_sum : Summable g := by
      refine summable_of_sum_range_le (c := 7 / 4)
        (fun k ↦ by dsimp only [g]; split_ifs <;> positivity) fun n ↦ ?_
      have himg : (Finset.image (Nat.log 2)
          ((Finset.range n).filter (fun k ↦ ce2IsPow2 k = true))) ⊆ Finset.range (n + 1) := by
        intro m hm
        rcases Finset.mem_image.1 hm with ⟨k, hk, rfl⟩
        exact Finset.mem_range.2 (lt_of_le_of_lt (Nat.log_le_self 2 k)
          (Nat.lt_succ_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)))
      calc ∑ k ∈ Finset.range n, g k
          = ∑ k ∈ (Finset.range n).filter (fun k ↦ ce2IsPow2 k = true),
              (7 / 8) / ((k : ℝ) + 8) := by
            simp only [g, ← Finset.sum_filter]
        _ ≤ ∑ k ∈ (Finset.range n).filter (fun k ↦ ce2IsPow2 k = true),
              (7 / 8) * (2 : ℝ)⁻¹ ^ (Nat.log 2 k) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_p : ce2IsPow2 k = true := (Finset.mem_filter.1 hk).2
            simp only [ce2IsPow2, decide_eq_true_eq] at hk_p
            have hpow_le : (2 : ℝ) ^ Nat.log 2 k ≤ (k : ℝ) + 8 := by
              have : (2 : ℝ) ^ Nat.log 2 k = k := by exact_mod_cast hk_p.2
              linarith
            rw [div_eq_mul_inv, inv_pow]
            exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow_le) (by norm_num)
        _ = ∑ m ∈ Finset.image (Nat.log 2)
              ((Finset.range n).filter (fun k ↦ ce2IsPow2 k = true)), (7 / 8) * (2 : ℝ)⁻¹ ^ m := by
            symm
            refine Finset.sum_image fun a ha b hb hab ↦ ?_
            simp only [Finset.mem_coe, Finset.mem_filter, ce2IsPow2, decide_eq_true_eq] at ha hb
            rw [← ha.2.2, ← hb.2.2, hab]
        _ ≤ ∑ m ∈ Finset.range (n + 1), (7 / 8) * (2 : ℝ)⁻¹ ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
        _ ≤ 7 / 4 := by
            rw [← Finset.mul_sum]; linarith [sum_geometric_two_le (n + 1)]
    have hcomp : Summable (fun k : ℕ ↦ (7 / 8) / ((k : ℝ) + 8)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hs.add hg_sum)
      rw [hdist_y k, mul_one]
      cases hpow : ce2IsPow2 k
      · simp [g, hpow, (ce2_step_false hpow).2.2.2.1]
      · simp [g, hpow, (hlam_mem k).1.le]
    exact not_summable_one_div_add_nat 8 ((hcomp.div_const (7 / 8)).congr fun k ↦ by ring)
  have hsuff : ∃ M > (0 : ℝ), ∃ σ ∈ Ioc (0 : ℝ) 1,
      ∀ k : ℕ, (descentSet (ofRealFn f) (ce2X k)).Nonempty →
        (ofRealFn f (ce2X (k + 1))).toEReal ≤ (ofRealFn f (ce2X k)).toEReal +
          ((ce2Lam k * σ : ℝ) : EReal) *
            dirSubderiv (ofRealFn f) (ce2X k) (CenteredGeodesic.ofEndpoint (ce2X k) (ce2Y k)) +
          ((ce2Lam k ^ 2 * M * dist (ce2X k) (ce2Y k) ^ 2 : ℝ) : EReal) := by
    refine ⟨1, one_pos, 1, ⟨zero_lt_one, le_rfl⟩, fun k _ ↦ ?_⟩
    have hgb := hlip.basic_growth_bound (mem_univ (ce2X k)) (mem_univ (ce2Y k))
      ⟨(hlam_mem k).1.le, (hlam_mem k).2⟩
    rw [← hnext_geo k] at hgb
    rw [ofRealFn_apply, ofRealFn_apply, WithTop.toEReal_coe, WithTop.toEReal_coe, hdir_eq k,
      ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [hgb]
  have hlem32 := lemma32_limsup_dirSubderiv_eq_zero_of_bdd (effDom_ofRealFn f ▸ mem_univ (ce2X 0))
    hbd ⟨0, fun z ↦ by rw [ofRealFn_apply, WithTop.coe_le_coe]; simp [f]⟩
    (fun _ ↦ ⟨hsum_sq, hnot_sum⟩)
    (fun k _ ↦ by rw [ofRealFn_apply, ofRealFn_apply, WithTop.coe_lt_coe]; exact hf_dec k)
    hsuff ⟨1, fun k ↦ (hdist_y k).le⟩
  have hsup_dir : limsup (fun k ↦ dirSubderiv (ofRealFn f) (ce2X k)
      (CenteredGeodesic.ofEndpoint (ce2X k) (ce2Y k))) atTop = 0 := by
    rcases hlem32.2 with ⟨xBar, _, hconv, _⟩ | ⟨h1, _, _⟩
    · exact absurd ⟨xBar, hconv⟩ hnot_conv
    · exact h1
  have hsup_norm : limsup (fun k ↦ normDirSubderiv (ofRealFn f) (ce2X k)
      (CenteredGeodesic.ofEndpoint (ce2X k) (ce2Y k))) atTop = 0 := by
    simpa only [hnorm_eq] using hsup_dir
  have hpow2_le2 (m : ℕ) (hm : 1 ≤ m) :
      dirSubderiv (ofRealFn f) (ce2X (2 ^ m))
        (CenteredGeodesic.ofEndpoint (ce2X (2 ^ m)) (ce2Y (2 ^ m))) ≤ ((-2 : ℝ) : EReal) := by
    rw [hdir_eq, EReal.coe_le_coe_iff]
    have hpow2 : ce2IsPow2 (2 ^ m) = true := by
      simp only [ce2IsPow2, decide_eq_true_eq, Nat.log_pow (by norm_num : 1 < 2)]
      exact ⟨(pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by norm_num) hm), trivial⟩
    exact (ce2_step_true hpow2).2.2.2.2.2
  have hnot_tend_dir : ¬ Tendsto (fun k ↦ dirSubderiv (ofRealFn f) (ce2X k)
      (CenteredGeodesic.ofEndpoint (ce2X k) (ce2Y k))) atTop (𝓝 0) := by
    intro ht
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (Ioo_mem_nhds
      (EReal.coe_lt_coe_iff.2 (by norm_num : (-1 : ℝ) < 0))
      (EReal.coe_lt_coe_iff.2 (by norm_num : (0 : ℝ) < 1))))
    have hge : N ≤ 2 ^ (N + 1) := le_trans (Nat.le_succ N) (Nat.le_of_lt Nat.lt_two_pow_self)
    exact not_lt_of_ge (hpow2_le2 (N + 1) (by omega))
      (lt_trans (EReal.coe_lt_coe_iff.2 (by norm_num : (-2 : ℝ) < -1)) (hN (2 ^ (N + 1)) hge).1)
  have hnot_tend_norm : ¬ Tendsto (fun k ↦ normDirSubderiv (ofRealFn f) (ce2X k)
      (CenteredGeodesic.ofEndpoint (ce2X k) (ce2Y k))) atTop (𝓝 0) :=
    fun ht ↦ hnot_tend_dir (ht.congr (fun k ↦ hnorm_eq k))
  exact ⟨isPUniformlyConvexMetricSpace_euclideanTwo, hlip, ⟨0, hargmin⟩,
    fun _ _ ↦ (geodesicInterior_univ_of_innerProductSpace (E := EuclideanSpace ℝ (Fin 2))).symm ▸
      mem_univ _,
    hbd, hnot_conv, hdist_y, hsum_sq, hnot_sum, hf_dec, hsup_norm, hsup_dir, hpow2_le2,
    hnot_tend_norm, hnot_tend_dir⟩

end Lemma32Counterexamples

end Papers.arxiv_2607_20677

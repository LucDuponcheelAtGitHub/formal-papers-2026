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

public import Papers.arxiv_2607_20677.SmoothDescent

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Polyak-Łojasiewicz Linear Rates and Main Smooth Convergence Theorems

Sections 3.4 (Theorems 3.12–3.13, Corollary 3.14), 3.5, and Section 1.2 (Theorem 1.2,
Corollary 3.15) of `arXiv:2607.20677v1` (*First-Order Analysis of Optimization in Uniformly
Convex Metric Spaces: Directional Subderivatives and Basic Descent* by D. Russell Luke, Titus
Pinta, and Qinyu Yan), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2607_20677`.

## Main declarations

- **Theorem 3.12 (function-value linear rate)**: `value_convergence_bounded_steps`,
  `theorem312_value_convergence`, `theorem312_value_convergence_of_bdSeq`.
- **Theorem 3.13 & non-closed counterexample (iterate linear rate)**:
  `isStepSquareBoundSeq_iff_isStableBDSeq`, `theorem313_iterate_convergence_general`,
  `theorem313_iterate_convergence`, `theorem313_nonclosed_counterexample`.
- **Corollary 3.14 (strongly convex iterate rate without completeness)**:
  `corollary314_stronglyConvex_iterate_convergence`.
- **Theorem 1.2 & Corollary 3.15**: `theorem12_main_summary_2_part1`, `theorem12_main_summary_2`,
  `theorem12_stronglyConvex_drop_completeness`, `corollary315_stronglyConvex_main_summary`,
  `corollary315_stronglyConvex_main_summary_nhds`,
  `corollary315_stronglyConvex_main_summary_complete`, `convergence_joint_satisfiability_witness`.

## Source correspondence

In `LukPinYan_arxiv.tex` (`arXiv:2607.20677v1`):
- Theorem 3.12, Eq. (32) (lines 726–743):
  `value_convergence_bounded_steps`, `theorem312_value_convergence`,
  `theorem312_value_convergence_of_bdSeq`.
- Theorem 3.13, Eq. (33) (lines 744–769):
  `isStepSquareBoundSeq_iff_isStableBDSeq`, `theorem313_iterate_convergence_general`,
  `theorem313_iterate_convergence`, `theorem313_nonclosed_counterexample`.
- Corollary 3.14, Eq. (35) (lines 771–785): `corollary314_stronglyConvex_iterate_convergence`.
- Theorem 1.2 (lines 224–250, proof lines 797–812) &
  Corollary 3.15 (lines 814–823): `theorem12_main_summary_2_part1`, `theorem12_main_summary_2`,
  `theorem12_stronglyConvex_drop_completeness`, `corollary315_stronglyConvex_main_summary`,
  `corollary315_stronglyConvex_main_summary_nhds`,
  `corollary315_stronglyConvex_main_summary_complete`.

## Formalization notes

In Theorem 3.13 and Theorem 1.2, completeness of `(U, d)` within a complete ambient metric space
`(G, d)` requires `IsClosed U` (`theorem313_nonclosed_counterexample`); see also
`Papers/arxiv_2607_20677/README.md`.
-/

public section

namespace Papers.arxiv_2607_20677

open Filter Metric Set
open scoped Topology ENNReal

section Helpers

private lemma euc2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma euc2_dist_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma euc2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

private lemma euc2_abs_snd_sub_le_dist (u v : EuclideanSpace ℝ (Fin 2)) :
    |u 1 - v 1| ≤ dist u v := by
  rw [euc2_dist_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private lemma contDiff_line (a b : ℝ) : ContDiff ℝ 1 (fun s : ℝ ↦ (1 - s) * a + s * b) :=
  (((contDiff_const (c := (1 : ℝ))).sub contDiff_id).mul (contDiff_const (c := a))).add
    (contDiff_id.mul (contDiff_const (c := b)))

private lemma ennreal_ofReal_rpow_two {r : ℝ} (hr : 0 ≤ r) :
    (ENNReal.ofReal r) ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hr (by norm_num), Real.rpow_two]

end Helpers

/-! ### 1. Theorem 3.12: Linear Convergence of Function Values -/

section Theorem312

private lemma steepness_rpow_eq_ofReal {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]
    {p : ℝ} (hp : 1 < p) {f : G → ℝ} {x : G} (hfin : steepness f x ≠ ⊤) :
    steepness f x ^ (2 / (p - 1)) = ENNReal.ofReal (steepnessReal f x ^ (2 / (p - 1))) := by
  have hq : 0 < 2 / (p - 1) := div_pos two_pos (sub_pos.2 hp)
  rw [steepnessReal_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le,
    ENNReal.ofReal_toReal hfin]

private lemma onestep_value_contract {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]
    {U : Set G} {p δ C_U : ℝ} {f : G → ℝ} {x : ℕ → G} {xStar : G} {k : ℕ}
    (hp : 1 < p) (hδ : 0 < δ) (hxk : x k ∈ U) (hPL : IsPolyakLojasiewiczOn U p C_U f xStar)
    (hfin : steepness f (x k) ≠ ⊤)
    (hdec : f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1))) :
    f (x (k + 1)) - f xStar ≤ (1 - C_U / δ) * (f (x k) - f xStar) := by
  have hpl := (isPolyakLojasiewiczOn_iff.1 hPL).2 (x k) hxk
  rw [steepness_rpow_eq_ofReal hp hfin,
    ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (steepnessReal_nonneg f (x k)) _)] at hpl
  have hneg : -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1)) ≤
      -(1 / δ) * (C_U * (f (x k) - f xStar)) :=
    mul_le_mul_of_nonpos_left hpl (neg_nonpos.2 (div_nonneg one_pos.le hδ.le))
  linarith [show (1 - C_U / δ) * (f (x k) - f xStar) =
    (f (x k) - f xStar) + -(1 / δ) * (C_U * (f (x k) - f xStar)) by ring]

/-- Finite-horizon function-value linear contraction under the Polyak-Łojasiewicz property and
`k < K` sufficient decrease steps (used in Theorem 3.12 and Section 4.2 Theorem 4.7). -/
theorem value_convergence_bounded_steps
    {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]
    {U : Set G} {p δ C_U : ℝ} {f : G → ℝ} {x : ℕ → G} {xStar : G} {K : ℕ}
    (hp : 1 < p) (hxStar : xStar ∈ argminOn U (ofRealFn f))
    (hPL : IsPolyakLojasiewiczOn U p C_U f xStar)
    (hδ : 0 < δ) (hxU : ∀ k ≤ K, x k ∈ U)
    (hdec : ∀ k < K, steepness f (x k) ≠ ⊤ ∧
      f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1))) :
    ∀ k ≤ K, f (x k) - minValOn U f ≤ (f (x 0) - minValOn U f) * (1 - C_U / δ) ^ k := by
  rw [minValOn_eq_of_mem_argminOn hxStar]
  have hstep (k : ℕ) (hk : k < K) :
      f (x (k + 1)) - f xStar ≤ (1 - C_U / δ) * (f (x k) - f xStar) :=
    onestep_value_contract hp hδ (hxU k hk.le) hPL (hdec k hk).1 (hdec k hk).2
  rcases le_or_gt C_U δ with hC_le | hC_gt
  · have hw : 0 ≤ 1 - C_U / δ := sub_nonneg.2 ((div_le_one hδ).2 hC_le)
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < K := hk
      calc f (x (k + 1)) - f xStar
          ≤ (1 - C_U / δ) * (f (x k) - f xStar) := hstep k hk_lt
        _ ≤ (1 - C_U / δ) * ((f (x 0) - f xStar) * (1 - C_U / δ) ^ k) :=
            mul_le_mul_of_nonneg_left (ih hk_lt.le) hw
        _ = (f (x 0) - f xStar) * (1 - C_U / δ) ^ (k + 1) := by ring
  · rcases Nat.eq_zero_or_pos K with rfl | hK_pos
    · intro k hk; obtain rfl := Nat.le_zero.1 hk; simp
    · have hw_neg : 1 - C_U / δ < 0 := sub_neg.2 ((one_lt_div hδ).2 hC_gt)
      have h0_ge : 0 ≤ f (x 0) - f xStar :=
        sub_nonneg.2 ((mem_argminOn_ofRealFn_iff.1 hxStar).2 (x 0) (hxU 0 (Nat.zero_le K)))
      have h1_ge : 0 ≤ f (x 1) - f xStar :=
        sub_nonneg.2 ((mem_argminOn_ofRealFn_iff.1 hxStar).2 (x 1) (hxU 1 hK_pos))
      have h0_eq : f (x 0) - f xStar = 0 := by
        have h1 := hstep 0 hK_pos
        have hmul_le : (1 - C_U / δ) * (f (x 0) - f xStar) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hw_neg.le h0_ge
        nlinarith [h1_ge, hmul_le, h0_ge]
      have hk_zero : ∀ k ≤ K, f (x k) - f xStar = 0 := by
        intro k hk
        induction k with
        | zero => exact h0_eq
        | succ k ih =>
          have hk_lt : k < K := hk
          have hge : 0 ≤ f (x (k + 1)) - f xStar :=
            sub_nonneg.2 ((mem_argminOn_ofRealFn_iff.1 hxStar).2 (x (k + 1)) (hxU (k + 1) hk))
          have hle := hstep k hk_lt
          rw [ih hk_lt.le, mul_zero] at hle
          exact le_antisymm hle hge
      intro k hk
      rw [hk_zero k hk, h0_eq, zero_mul]

/-- **Theorem 3.12**: under the
Polyak-Łojasiewicz property on `U` at `xStar ∈ argminOn U (ofRealFn f)` and
`IsSufficientDecreaseSeq p δ f x`, `f (x k) - minValOn U f ≤ (f (x 0) - minValOn U f) *
(1 - C_U / δ) ^ k` for all `k : ℕ`, with linear convergence to `minValOn U f` when
`C_U ∈ Ioo 0 δ`. -/
theorem theorem312_value_convergence
    {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]
    {U : Set G} {p δ C_U : ℝ} {f : G → ℝ} {x : ℕ → G} {xStar : G}
    (hp : 1 < p) (hxU : ∀ k : ℕ, x k ∈ U) (hxStar : xStar ∈ argminOn U (ofRealFn f))
    (hsuff : IsSufficientDecreaseSeq p δ f x)
    (hPL : IsPolyakLojasiewiczOn U p C_U f xStar) :
    (∀ k : ℕ, f (x k) - minValOn U f ≤ (f (x 0) - minValOn U f) * (1 - C_U / δ) ^ k) ∧
      (C_U ∈ Ioo 0 δ → Tendsto (fun k ↦ f (x k)) atTop (𝓝 (minValOn U f))) := by
  have hbound (k : ℕ) :
      f (x k) - minValOn U f ≤ (f (x 0) - minValOn U f) * (1 - C_U / δ) ^ k :=
    value_convergence_bounded_steps hp hxStar hPL (isSufficientDecreaseSeq_iff.1 hsuff).1
      (fun j _ ↦ hxU j) (fun j _ ↦ (isSufficientDecreaseSeq_iff.1 hsuff).2 j) k le_rfl
  refine ⟨hbound, fun hC ↦ ?_⟩
  set r : ℝ := 1 - C_U / δ
  have hr_nonneg : 0 ≤ r := sub_nonneg.2 ((div_le_one (hC.1.trans hC.2)).2 hC.2.le)
  have hr_lt : r < 1 := sub_lt_self 1 (div_pos hC.1 (hC.1.trans hC.2))
  have hr_tend : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
  have h_upper : Tendsto (fun k : ℕ ↦ minValOn U f + (f (x 0) - minValOn U f) * r ^ k)
      atTop (𝓝 (minValOn U f)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hr_tend)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
    (fun k ↦ minValOn_le_of_mem ⟨xStar, hxStar⟩ (hxU k)) fun k ↦ by linarith [hbound k]

/-- Algorithm 1 (`IsBDSequenceOn U (ofRealFn f) x y lam`) variant of **Theorem 3.12** on a
geodesically convex set `U` starting from `x 0 ∈ U`. -/
theorem theorem312_value_convergence_of_bdSeq
    {G : Type*} [MetricSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]
    {U : Set G} {δ C_U : ℝ} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ} {xStar : G}
    (hU_cvx : IsGeodesicallyConvex U) (hx0 : x 0 ∈ U)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam) (hxStar : xStar ∈ argminOn U (ofRealFn f))
    (hsuff : IsSufficientDecreaseSeq p δ f x)
    (hPL : IsPolyakLojasiewiczOn U p C_U f xStar) :
    (∀ k : ℕ, f (x k) - minValOn U f ≤ (f (x 0) - minValOn U f) * (1 - C_U / δ) ^ k) ∧
      (C_U ∈ Ioo 0 δ → Tendsto (fun k ↦ f (x k)) atTop (𝓝 (minValOn U f))) :=
  theorem312_value_convergence (IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c))
    (hbd.mem_of_isGeodesicallyConvex hU_cvx hx0) hxStar hsuff hPL

end Theorem312

/-! ### 2. Theorem 3.13: Linear Convergence of Iterates and Non-Closed `U` Counterexample -/

section Theorem313

private lemma ennreal_rpow_two_div_eq_sq (a : ℝ≥0∞) (p : ℝ) :
    a ^ (2 / (p - 1)) = (a ^ (1 / (p - 1))) ^ 2 := by
  rw [show (2 : ℝ) / (p - 1) = (1 / (p - 1)) * 2 by ring, ENNReal.rpow_mul, ENNReal.rpow_two]

/-- Equivalence between `IsStepSquareBoundSeq` (Eq. (29)) and `IsStableBDSeq`
(Eq. (9)). -/
theorem isStepSquareBoundSeq_iff_isStableBDSeq
    {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]
    {p δ : ℝ} {f : G → ℝ} {x : ℕ → G} :
    IsStepSquareBoundSeq p δ f x ↔ IsStableBDSeq p δ f x := by
  rw [isStepSquareBoundSeq_iff, isStableBDSeq_iff]
  refine and_congr_right fun hδ ↦ forall_congr' fun k ↦ ?_
  have h1 : ENNReal.ofReal (dist (x k) (x (k + 1)) ^ 2) =
      (ENNReal.ofReal (dist (x (k + 1)) (x k))) ^ 2 := by
    rw [dist_comm, sq, ENNReal.ofReal_mul dist_nonneg, ← sq]
  have h2 : ENNReal.ofReal (1 / δ) * steepness f (x k) ^ (2 / (p - 1)) =
      (ENNReal.ofReal (1 / Real.sqrt δ) * steepness f (x k) ^ (1 / (p - 1))) ^ 2 := by
    have hsq_inv : (1 / Real.sqrt δ) ^ 2 = 1 / δ := by
      rw [div_pow, one_pow, Real.sq_sqrt hδ.le]
    rw [mul_pow, ← hsq_inv, sq (1 / Real.sqrt δ),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt δ), ← sq,
      ennreal_rpow_two_div_eq_sq]
  rw [h1, h2, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ENNReal.rpow_le_rpow_iff two_pos]

private lemma iterate_convergence_of_value_rate
    {G : Type*} [MetricSpace G] [CompleteSpace G] [IsUniquelyGeodesicSpace G]
    {U : Set G} {p δ C_U : ℝ} {f : G → ℝ} {x : ℕ → G} {xStar : G}
    (hp : 1 < p) (hU_closed : IsClosed U) (hxU : ∀ k : ℕ, x k ∈ U)
    (hxStar : xStar ∈ argminOn U (ofRealFn f)) (hC : C_U ∈ Ioo 0 δ)
    (hsuff : IsSufficientDecreaseSeq p δ f x) (hstep : IsStepSquareBoundSeq p δ f x)
    (hf_cont : ContinuousOn f U)
    (hval : ∀ k : ℕ, f (x k) - f xStar ≤ (f (x 0) - f xStar) * (1 - C_U / δ) ^ k) :
    ∃ xBar ∈ argminOn U (ofRealFn f),
      Tendsto x atTop (𝓝 xBar) ∧
      ∀ k : ℕ, dist (x k) xBar ≤
        (Real.sqrt (f (x 0) - f xBar) / (1 - Real.sqrt (1 - C_U / δ))) *
          (Real.sqrt (1 - C_U / δ)) ^ k := by
  have hδ : 0 < δ := hC.1.trans hC.2
  set w : ℝ := 1 - C_U / δ
  have hw_pos : 0 < w := sub_pos.2 ((div_lt_one hδ).2 hC.2)
  have hw_lt : w < 1 := sub_lt_self 1 (div_pos hC.1 hδ)
  set r : ℝ := Real.sqrt w
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg w
  have hr_lt : r < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hw_lt)
  have hr_ne : r ≠ 1 := hr_lt.ne
  have h1r_pos : 0 < 1 - r := sub_pos.2 hr_lt
  set c : ℝ := Real.sqrt (f (x 0) - f xStar)
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hfx0_ge : 0 ≤ f (x 0) - f xStar :=
    sub_nonneg.2 ((mem_argminOn_ofRealFn_iff.1 hxStar).2 (x 0) (hxU 0))
  have hstep_dist (j : ℕ) : dist (x j) (x (j + 1)) ≤ c * r ^ j := by
    have hfin := ((isSufficientDecreaseSeq_iff.1 hsuff).2 j).1
    have hdec := ((isSufficientDecreaseSeq_iff.1 hsuff).2 j).2
    have hsq_enn := (isStepSquareBoundSeq_iff.1 hstep).2 j
    rw [steepness_rpow_eq_ofReal hp hfin, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / δ),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
        (Real.rpow_nonneg (steepnessReal_nonneg f (x j)) _))] at hsq_enn
    have hdist_sq : dist (x j) (x (j + 1)) ^ 2 ≤ f (x j) - f (x (j + 1)) := by linarith
    have hfxj1_ge : f xStar ≤ f (x (j + 1)) :=
      (mem_argminOn_ofRealFn_iff.1 hxStar).2 (x (j + 1)) (hxU (j + 1))
    have hsq_bound : dist (x j) (x (j + 1)) ^ 2 ≤ (c * r ^ j) ^ 2 := by
      have hc_sq : c ^ 2 = f (x 0) - f xStar := Real.sq_sqrt hfx0_ge
      have hr_sq : r ^ 2 = w := Real.sq_sqrt hw_pos.le
      calc dist (x j) (x (j + 1)) ^ 2
          ≤ f (x j) - f xStar := by linarith
        _ ≤ (f (x 0) - f xStar) * w ^ j := hval j
        _ = (c * r ^ j) ^ 2 := by rw [mul_pow, hc_sq, ← pow_mul, mul_comm j 2, pow_mul, hr_sq]
    have hsqrt := Real.sqrt_le_sqrt hsq_bound
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (mul_nonneg hc_nonneg (pow_nonneg hr_nonneg j))]
      at hsqrt
  have hdist_mn (m n : ℕ) : dist (x m) (x (m + n)) ≤ (c / (1 - r)) * r ^ m := by
    have htri :
        dist (x m) (x (m + n)) ≤ ∑ j ∈ Finset.range n, dist (x (m + j)) (x (m + j + 1)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← add_assoc]
        exact (dist_triangle _ _ _).trans (add_le_add ih le_rfl)
    have hsum : ∑ j ∈ Finset.range n, dist (x (m + j)) (x (m + j + 1)) ≤
        c * r ^ m * ∑ j ∈ Finset.range n, r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact (hstep_dist (m + j)).trans_eq (by rw [pow_add]; ring)
    have hgeom : ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr_ne n]
      rw [show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
        field_simp [sub_ne_zero.2 hr_ne, sub_ne_zero.2 hr_ne.symm]; ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nonneg n]) h1r_pos.le
    calc dist (x m) (x (m + n))
        ≤ c * r ^ m * ∑ j ∈ Finset.range n, r ^ j := htri.trans hsum
      _ ≤ c * r ^ m * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg hc_nonneg (pow_nonneg hr_nonneg m))
      _ = (c / (1 - r)) * r ^ m := by ring
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend0 : Tendsto (fun m : ℕ ↦ (c / (1 - r)) * r ^ m) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (htend0.eventually (Iio_mem_nhds (half_pos hε)))
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hk
    have ha : dist (x (N + a)) (x N) < ε / 2 := by
      rw [dist_comm]; exact (hdist_mn N a).trans_lt (hN N le_rfl)
    have hb : dist (x N) (x (N + b)) < ε / 2 :=
      (hdist_mn N b).trans_lt (hN N le_rfl)
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  obtain ⟨xBar, hxBar_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxBar_U : xBar ∈ U := hU_closed.mem_of_tendsto hxBar_tend (Eventually.of_forall hxU)
  have hval_tend : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xStar)) := by
    have h_up : Tendsto (fun k ↦ f xStar + (f (x 0) - f xStar) * w ^ k) atTop (𝓝 (f xStar)) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hw_pos.le hw_lt))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_up
      (fun k ↦ (mem_argminOn_ofRealFn_iff.1 hxStar).2 (x k) (hxU k))
      fun k ↦ by linarith [hval k]
  have hf_tend : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) :=
    (hf_cont xBar hxBar_U).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hxBar_tend
        (Eventually.of_forall hxU))
  have hfxBar_eq : f xBar = f xStar := tendsto_nhds_unique hf_tend hval_tend
  have hxBar_min : xBar ∈ argminOn U (ofRealFn f) := by
    rw [mem_argminOn_ofRealFn_iff]
    exact ⟨hxBar_U, fun y hy ↦ hfxBar_eq ▸ (mem_argminOn_ofRealFn_iff.1 hxStar).2 y hy⟩
  refine ⟨xBar, hxBar_min, hxBar_tend, fun m ↦ ?_⟩
  have hdist_tend : Tendsto (fun n : ℕ ↦ dist (x m) (x (m + n))) atTop (𝓝 (dist (x m) xBar)) :=
    tendsto_const_nhds.dist
      ((hxBar_tend.comp (tendsto_add_atTop_nat m)).congr fun n ↦ by dsimp; rw [add_comm])
  have hbound := le_of_tendsto hdist_tend (Eventually.of_forall (hdist_mn m))
  simpa only [c, r, w, hfxBar_eq] using hbound

/-- Generalized **Theorem 3.13** requiring only `ContinuousOn f U` on a
closed subset `U` of a complete space `(G, d)` (assuming `IsClosed U`; see
`theorem313_nonclosed_counterexample`). -/
theorem theorem313_iterate_convergence_general
    {G : Type*} [MetricSpace G] [CompleteSpace G] [IsUniquelyGeodesicSpace G]
    {U : Set G} {p δ C_U : ℝ} {f : G → ℝ} {x : ℕ → G} {xStar : G}
    (hp : 1 < p) (hU_closed : IsClosed U) (hxU : ∀ k : ℕ, x k ∈ U)
    (hxStar : xStar ∈ argminOn U (ofRealFn f)) (hC : C_U ∈ Ioo 0 δ)
    (hsuff : IsSufficientDecreaseSeq p δ f x) (hstep : IsStepSquareBoundSeq p δ f x)
    (hPL : IsPolyakLojasiewiczOn U p C_U f xStar) (hf_cont : ContinuousOn f U) :
    ∃ xBar ∈ argminOn U (ofRealFn f),
      Tendsto x atTop (𝓝 xBar) ∧
      ∀ k : ℕ, dist (x k) xBar ≤
        (Real.sqrt (f (x 0) - f xBar) / (1 - Real.sqrt (1 - C_U / δ))) *
          (Real.sqrt (1 - C_U / δ)) ^ k := by
  have hval := (theorem312_value_convergence hp hxU hxStar hsuff hPL).1
  rw [minValOn_eq_of_mem_argminOn hxStar] at hval
  exact iterate_convergence_of_value_rate hp hU_closed hxU hxStar hC hsuff hstep hf_cont hval

/-- **Theorem 3.13**: in a complete
`p`-uniformly convex space with `U` closed and convex, Assumption 3.9(a), (c)–(f) and `C_U ∈ (0, δ)`
yield R-linear convergence of iterates `(x^k)` to `xBar ∈ argminOn U (ofRealFn f)`. -/
theorem theorem313_iterate_convergence
    {G : Type*} [MetricSpace G] [CompleteSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]
    {U : Set G} {L δ C_U : ℝ} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ} {xStar : G}
    (hU_cvx : IsGeodesicallyConvex U) (hU_closed : IsClosed U) (hx0 : x 0 ∈ U)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam)
    (hxStar : xStar ∈ argminOn U (ofRealFn f)) (hf_lip : HasLocalUniformLipschitzGradOn U L f)
    (hsuff : IsSufficientDecreaseSeq p δ f x) (hPL : IsPolyakLojasiewiczOn U p C_U f xStar)
    (hstep : IsStepSquareBoundSeq p δ f x) (hC : C_U ∈ Ioo 0 δ) :
    ∃ xBar ∈ argminOn U (ofRealFn f),
      Tendsto x atTop (𝓝 xBar) ∧
      ∀ k : ℕ, dist (x k) xBar ≤
        (Real.sqrt (f (x 0) - f xBar) / (1 - Real.sqrt (1 - C_U / δ))) *
          (Real.sqrt (1 - C_U / δ)) ^ k :=
  theorem313_iterate_convergence_general
    (IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)) hU_closed
    (hbd.mem_of_isGeodesicallyConvex hU_cvx hx0) hxStar hC hsuff hstep hPL
    (isGeodesicallyC1On_iff.1 (hasLocalUniformLipschitzGradOn_iff.1 hf_lip).2.1).1

private lemma euc2_snd_sq_dirDeriv (u v : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv (ofRealFn (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 1) ^ 2)) u
        (CenteredGeodesic.ofEndpoint u v) =
      2 * u 1 * (v 1 - u 1) := by
  have hl1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * u 1 + s * v 1) (v 1 - u 1) 0 :=
    ((((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' 0)).mul_const (u 1)).fun_add
      ((hasDerivAt_id' 0).mul_const (v 1))).congr_deriv (by ring)
  have hsq : HasDerivAt (fun s : ℝ ↦ ((1 - s) * u 1 + s * v 1) ^ 2)
      (2 * u 1 * (v 1 - u 1)) 0 := by
    simpa using (hl1.fun_pow 2)
  refine (hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi (hsq.hasDerivWithinAt.congr_of_eventuallyEq
    ?_ ?_)).2
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    rw [CenteredGeodesic.ofEndpoint_apply, uniqueGeodesic_eq_lineMap u v ⟨hs.1.le, hs.2.le⟩]
    simp
  · rw [(CenteredGeodesic.ofEndpoint u v).apply_zero]; simp

private lemma euc2_snd_sq_lip (S : Set (EuclideanSpace ℝ (Fin 2))) :
    HasLocalUniformLipschitzGradOn S 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 1) ^ 2) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (w 1) ^ 2
  rw [hasLocalUniformLipschitzGradOn_iff]
  refine ⟨two_pos, isGeodesicallyC1On_iff.2 ⟨((PiLp.continuous_apply 2 _ 1).pow 2).continuousOn,
    fun u _ v _ _ ↦ ?_⟩, fun u _ v _ t ht s hs ↦ ?_⟩
  · rw [isGeodesicallyC1Along_iff]
    have hpoly : ContDiff ℝ 1 (fun s : ℝ ↦ ((1 - s) * u 1 + s * v 1) ^ 2) :=
      (contDiff_line (u 1) (v 1)).pow 2
    exact hpoly.contDiffOn.congr fun r hr ↦ by
      rw [CenteredGeodesic.ofEndpoint_apply, uniqueGeodesic_eq_lineMap u v hr]; simp
  · rcases eq_or_ne u v with rfl | huv
    · rw [uniqueGeodesic_self u ⟨ht.1, ht.2.le⟩, uniqueGeodesic_self u ⟨hs.1, hs.2.le⟩,
        normDirDeriv_ofEndpoint_self, sub_self, abs_zero, dist_self, mul_zero]
    · have hd_pos : 0 < dist u v := dist_pos.2 huv
      have hnorm_at (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
          normDirDeriv (ofRealFn f) (uniqueGeodesic u v r)
            (CenteredGeodesic.ofEndpoint (uniqueGeodesic u v r) v) =
            2 * (uniqueGeodesic u v r) 1 * (v 1 - u 1) / dist u v := by
        rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
          CenteredGeodesic.endpoint_ofEndpoint, euc2_snd_sq_dirDeriv,
          dist_uniqueGeodesic_right u v ⟨hr.1, hr.2.le⟩,
          uniqueGeodesic_eq_lineMap u v ⟨hr.1, hr.2.le⟩]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [show v 1 - ((1 - r) * u 1 + r * v 1) = (1 - r) * (v 1 - u 1) by ring]
        field_simp [(sub_pos.2 hr.2).ne', hd_pos.ne']
      rw [hnorm_at t ht, hnorm_at s hs, ← sub_div, abs_div, abs_of_pos hd_pos,
        show 2 * (uniqueGeodesic u v t) 1 * (v 1 - u 1) -
          2 * (uniqueGeodesic u v s) 1 * (v 1 - u 1) =
          2 * ((uniqueGeodesic u v t) 1 - (uniqueGeodesic u v s) 1) * (v 1 - u 1) by ring,
        abs_mul, abs_mul, Nat.abs_ofNat, div_le_iff₀ hd_pos]
      nlinarith [mul_le_mul (euc2_abs_snd_sub_le_dist (uniqueGeodesic u v t) (uniqueGeodesic u v s))
        (show |v 1 - u 1| ≤ dist u v by
          simpa only [abs_sub_comm, dist_comm] using euc2_abs_snd_sub_le_dist v u)
        (abs_nonneg _) dist_nonneg]

/-- **Theorem 3.13 Non-Closed `U` Counterexample**: on the complete `2`-uniformly convex space
`G = EuclideanSpace ℝ (Fin 2)` and open convex set `U = {v | 0 < v 0}`, `f v = (v 1) ^ 2` with
`x k = (1 / 2) ^ k • ![1, 1]`, `y k = (1 / 3) • x k`, `lam k = 3 / 4`, `C_U = 1`, `δ = 16 / 3`, and
`xStar = ![1, 0]` satisfies every hypothesis of Theorem 3.13 and Theorem 1.2 except `IsClosed U`,
yet `x k → 0 ∉ U` so no limit exists in `U`. -/
theorem theorem313_nonclosed_counterexample :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {v | 0 < v 0}
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ (v 1) ^ 2
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (1 / 2 : ℝ) ^ k • WithLp.toLp 2 ![1, 1]
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (1 / 3 : ℝ) • x k
    let lam : ℕ → ℝ := fun _ ↦ 3 / 4
    CompleteSpace (EuclideanSpace ℝ (Fin 2)) ∧
      IsPUniformlyConvexMetricSpace (EuclideanSpace ℝ (Fin 2)) 2 2 ∧
      IsGeodesicallyConvex U ∧
      ¬ IsClosed U ∧
      x 0 ∈ U ∧
      xStar ∈ argminOn U (ofRealFn f) ∧
      HasLocalUniformLipschitzGradOn U 2 f ∧
      IsPolyakLojasiewiczOn U 2 1 f xStar ∧
      IsBDSequenceOn U (ofRealFn f) x y lam ∧
      IsSufficientDecreaseSeq 2 (16 / 3) f x ∧
      IsStepSquareBoundSeq 2 (16 / 3) f x ∧
      IsStableBDSeq 2 (16 / 3) f x ∧
      (1 : ℝ) ∈ Ioo (0 : ℝ) (16 / 3) ∧
      Tendsto x atTop (𝓝 0) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ U ∧
      ¬ ∃ xBar ∈ U, Tendsto x atTop (𝓝 xBar) := by
  intro U f xStar x y lam
  have hU_cvx : IsGeodesicallyConvex U := by
    rw [isGeodesicallyConvex_iff_uniqueGeodesic]
    intro u hu v hv t ht
    rw [mem_ofPred] at hu hv ⊢
    rw [uniqueGeodesic_eq_lineMap u v ht]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hu
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) (le_of_lt hu))
        (mul_pos ht0 hv)
  have hU_not_closed : ¬ IsClosed U := by
    intro hcl
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U := by
      have ht : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • e1) atTop (𝓝 0) := by
        have ht0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using ht0.smul_const e1
      exact hcl.mem_of_tendsto ht (Eventually.of_forall fun k ↦ by
        rw [mem_ofPred]; simp only [PiLp.smul_apply, smul_eq_mul, e1]
        change 0 < (1 / ((k : ℝ) + 1)) * 1; positivity)
    simp [U] at h0_mem
  have hx_0 (k : ℕ) : (x k) 0 = (1 / 2 : ℝ) ^ k := by simp [x]
  have hx_1 (k : ℕ) : (x k) 1 = (1 / 2 : ℝ) ^ k := by simp [x]
  have hx_mem (k : ℕ) : x k ∈ U := by rw [mem_ofPred, hx_0 k]; positivity
  have hxStar_mem : xStar ∈ argminOn U (ofRealFn f) :=
    mem_argminOn_ofRealFn_iff.2 ⟨by simp [U, xStar], fun v _ ↦ by simp [f, xStar, sq_nonneg]⟩
  have hlip : HasLocalUniformLipschitzGradOn U 2 f := euc2_snd_sq_lip U
  have hlip_univ : HasLocalUniformLipschitzGradOn univ 2 f := euc2_snd_sq_lip univ
  have hdiff_all (v : EuclideanSpace ℝ (Fin 2))
      (γ : CenteredGeodesic (EuclideanSpace ℝ (Fin 2)) v) :
      IsDirDiffAt (ofRealFn f) v γ :=
    hlip_univ.isDirDiffAt_of_mem_nhds (p := 2) (c := 2) Filter.univ_mem γ
  have hsteep (v : EuclideanSpace ℝ (Fin 2)) : steepness f v = ENNReal.ofReal (2 * |v 1|) := by
    apply le_antisymm
    · rw [steepness_def]
      refine iSup₂_le fun γ hγ ↦ ?_
      rw [(hdiff_all v γ).normDirSuperderiv_eq, EReal.abs_def]
      have hne : γ.endpoint ≠ v := fun heq ↦
        (CenteredGeodesic.mem_nontrivialSet_iff.1 hγ)
          (CenteredGeodesic.ext (heq.trans (CenteredGeodesic.endpoint_trivial v).symm))
      have hof : CenteredGeodesic.ofEndpoint v γ.endpoint = γ :=
        CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint v γ.endpoint)
      have hd_pos : 0 < dist v γ.endpoint := dist_pos.2 hne.symm
      rw [← hof, normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
        CenteredGeodesic.endpoint_ofEndpoint, euc2_snd_sq_dirDeriv, abs_div,
        abs_of_pos hd_pos, abs_mul, abs_mul, Nat.abs_ofNat]
      refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hd_pos).2 ?_)
      have hle : |γ.endpoint 1 - v 1| ≤ dist v γ.endpoint := by
        simpa only [abs_sub_comm] using euc2_abs_snd_sub_le_dist v γ.endpoint
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    · let e2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)
      let w : EuclideanSpace ℝ (Fin 2) := v + e2
      have hw_ne : w ≠ v := fun heq ↦ by
        have h1 := congrArg (· 1) heq; simp [w, e2] at h1
      have hdist_vw : dist v w = 1 := by
        rw [euc2_dist_eq]
        have h0 : v 0 - w 0 = 0 := by simp [w, e2]
        have h1 : v 1 - w 1 = -1 := by simp [w, e2]
        rw [h0, h1]; norm_num
      have hw_nt : CenteredGeodesic.ofEndpoint v w ∈ CenteredGeodesic.nontrivialSet v := by
        rw [CenteredGeodesic.mem_nontrivialSet_iff]
        intro heq
        exact hw_ne (by simpa using congrArg CenteredGeodesic.endpoint heq)
      have hval : (normDirSuperderiv (ofRealFn f) v (CenteredGeodesic.ofEndpoint v w)).abs =
          ENNReal.ofReal (2 * |v 1|) := by
        rw [(hdiff_all v (CenteredGeodesic.ofEndpoint v w)).normDirSuperderiv_eq, EReal.abs_def,
          normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
          CenteredGeodesic.endpoint_ofEndpoint, euc2_snd_sq_dirDeriv, hdist_vw, div_one]
        have hw1 : w 1 - v 1 = 1 := by simp [w, e2]
        rw [hw1, mul_one, abs_mul, abs_two]
      rw [← hval, steepness_def]
      exact le_biSup (fun γ ↦ (normDirSuperderiv (ofRealFn f) v γ).abs) hw_nt
  have hsteep_ne_top (v : EuclideanSpace ℝ (Fin 2)) : steepness f v ≠ ⊤ := by
    rw [hsteep v]; exact ENNReal.ofReal_ne_top
  have hsteepReal (v : EuclideanSpace ℝ (Fin 2)) : steepnessReal f v = 2 * |v 1| := by
    rw [steepnessReal_def, hsteep v, ENNReal.toReal_ofReal (by positivity)]
  have hPL : IsPolyakLojasiewiczOn U 2 1 f xStar := by
    rw [isPolyakLojasiewiczOn_iff]
    refine ⟨one_pos, fun v _ ↦ ?_⟩
    rw [hsteep v, show (2 : ℝ) / (2 - 1) = 2 by norm_num, ennreal_ofReal_rpow_two (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : (2 * |v 1|) ^ 2 = 4 * (v 1) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
    have hfx : f xStar = 0 := by simp [f, xStar]
    rw [hfx, sub_zero, one_mul, hsq]
    dsimp only [f]
    linarith [sq_nonneg (v 1)]
  have hbd : IsBDSequenceOn U (ofRealFn f) x y lam := isBDSequenceOn_iff.2 fun k ↦ by
    refine Or.inl ⟨mem_descentSetOn_iff.2 ⟨?_, ?_, ?_⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
    · rw [mem_ofPred]; dsimp [y]; simp [hx_0 k]
    · intro h
      have h0 := congrArg (· 0) h
      simp [y, hx_0 k] at h0
    · have hdiff := hdiff_all (x k) (CenteredGeodesic.ofEndpoint (x k) (y k))
      have hd_pos : 0 < dist (x k) (y k) := dist_pos.2 fun h ↦ by
        have h0 := congrArg (· 0) h
        simp [y, hx_0 k] at h0
      rw [hdiff.normDirSubderiv_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff,
        normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
        CenteredGeodesic.endpoint_ofEndpoint, euc2_snd_sq_dirDeriv]
      refine div_neg_of_neg_of_pos ?_ hd_pos
      have hy1 : (y k) 1 - (x k) 1 = -(2 / 3) * (1 / 2 : ℝ) ^ k := by
        simp [y, hx_1 k]; ring
      rw [hy1, hx_1 k]
      have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
      nlinarith [sq_pos_of_pos hpow]
    · rw [uniqueGeodesic_eq_lineMap (x k) (y k) ⟨by norm_num, by norm_num⟩]
      refine euc2_ext ?_ ?_ <;> simp [x, y, lam, pow_succ] <;> ring
  have hsuff : IsSufficientDecreaseSeq 2 (16 / 3) f x := by
    rw [isSufficientDecreaseSeq_iff]
    refine ⟨by norm_num, fun k ↦ ⟨hsteep_ne_top (x k), ?_⟩⟩
    rw [hsteepReal, hx_1 k, abs_of_pos (pow_pos (by norm_num) k),
      show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two]
    dsimp only [f]
    rw [hx_1 (k + 1), hx_1 k, pow_succ (1 / 2 : ℝ) k]
    linarith [show ((1 / 2 : ℝ) ^ k * (1 / 2)) ^ 2 - ((1 / 2 : ℝ) ^ k) ^ 2 =
      -(1 / (16 / 3 : ℝ)) * (2 * (1 / 2 : ℝ) ^ k) ^ 2 by ring]
  have hstep : IsStepSquareBoundSeq 2 (16 / 3) f x := by
    rw [isStepSquareBoundSeq_iff]
    refine ⟨by norm_num, fun k ↦ ?_⟩
    rw [hsteep (x k), hx_1 k, abs_of_pos (pow_pos (by norm_num) k),
      show (2 : ℝ) / (2 - 1) = 2 by norm_num, ennreal_ofReal_rpow_two (by positivity),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (16 / 3))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [euc2_dist_eq, Real.sq_sqrt (by positivity), hx_0 k, hx_0 (k + 1), hx_1 k, hx_1 (k + 1),
      pow_succ (1 / 2 : ℝ) k]
    have hpow_sq : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := sq_nonneg _
    nlinarith [show ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ k * (1 / 2)) ^ 2 +
      ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ k * (1 / 2)) ^ 2 =
        1 / 2 * ((1 / 2 : ℝ) ^ k) ^ 2 by ring,
      show 1 / (16 / 3 : ℝ) * (2 * (1 / 2 : ℝ) ^ k) ^ 2 = 3 / 4 * ((1 / 2 : ℝ) ^ k) ^ 2 by ring]
  have hstab : IsStableBDSeq 2 (16 / 3) f x := isStepSquareBoundSeq_iff_isStableBDSeq.1 hstep
  have htend0 : Tendsto x atTop (𝓝 0) := by
    simpa [x] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).smul_const
      (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))
  have hnot0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ U := by simp [U]
  refine ⟨inferInstance, inferInstance, hU_cvx, hU_not_closed, hx_mem 0, hxStar_mem, hlip, hPL,
    hbd, hsuff, hstep, hstab, ⟨by norm_num, by norm_num⟩, htend0, hnot0, ?_⟩
  rintro ⟨xBar, hxBar_U, hxBar_tend⟩
  exact hnot0 ((tendsto_nhds_unique hxBar_tend htend0) ▸ hxBar_U)

end Theorem313

/-! ### 3. Corollary 3.14, Theorem 1.2, and Corollary 3.15 -/

section Corollary314AndTheorem12

/-- **Corollary 3.14**: under strong geodesic convexity with modulus
`μ > 0`, `argminOn U (ofRealFn f) = {xStar}` and the iterate distance satisfies
`d(x^k, x^*) ≤ (2 / μ (f(x^0) - f(x^*)))^(1/p) ((1 - C_U / δ)^(1/p))^k` without assuming
completeness of `(G, d)` or geodesic `L`-smoothness; when `C_U ∈ Ioo 0 δ`, `(x^k)` converges
R-linearly to `xStar`. -/
theorem corollary314_stronglyConvex_iterate_convergence
    {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]
    {U : Set G} {p μ δ C_U : ℝ} {f : G → ℝ} {x : ℕ → G} {xStar : G}
    (hp : 1 < p) (hU_cvx : IsGeodesicallyConvex U) (hxU : ∀ k : ℕ, x k ∈ U)
    (hxStar : xStar ∈ argminOn U (ofRealFn f)) (hμ : 0 < μ)
    (hf_scvx : IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f))
    (hsuff : IsSufficientDecreaseSeq p δ f x)
    (hPL : IsPolyakLojasiewiczOn U p C_U f xStar) :
    argminOn U (ofRealFn f) = {xStar} ∧
      (∀ k : ℕ, dist (x k) xStar ≤
        (2 / μ * (f (x 0) - f xStar)) ^ (1 / p) * ((1 - C_U / δ) ^ (1 / p)) ^ k) ∧
      (C_U ∈ Ioo 0 δ → Tendsto x atTop (𝓝 xStar)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have huniq : argminOn U (ofRealFn f) = {xStar} :=
    argminOn_eq_singleton_of_mem_argminOn hU_cvx hf_scvx hμ hxStar
  have hval := (theorem312_value_convergence hp hxU hxStar hsuff hPL).1
  rw [minValOn_eq_of_mem_argminOn hxStar] at hval
  have hC_pos : 0 < C_U := (isPolyakLojasiewiczOn_iff.1 hPL).1
  have hδ_pos : 0 < δ := (isSufficientDecreaseSeq_iff.1 hsuff).1
  have hgrowth (k : ℕ) : dist (x k) xStar ^ p ≤ 2 / μ * (f (x k) - f xStar) := by
    have hg := rpow_dist_le_sub_of_stronglyConvexOn_of_mem_argminOn hU_cvx hf_scvx hxStar (hxU k)
    rw [dist_comm] at hg
    have hm : 2 / μ * (μ / 2 * dist (x k) xStar ^ p) ≤ 2 / μ * (f (x k) - f xStar) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    rwa [show 2 / μ * (μ / 2 * dist (x k) xStar ^ p) = dist (x k) xStar ^ p by
      field_simp [hμ.ne']] at hm
  have hbound (k : ℕ) : dist (x k) xStar ≤
      (2 / μ * (f (x 0) - f xStar)) ^ (1 / p) * ((1 - C_U / δ) ^ (1 / p)) ^ k := by
    rcases le_or_gt C_U δ with hC_le | hC_gt
    · have hw : 0 ≤ 1 - C_U / δ := sub_nonneg.2 ((div_le_one hδ_pos).2 hC_le)
      have hfx0 : 0 ≤ f (x 0) - f xStar :=
        sub_nonneg.2 ((mem_argminOn_ofRealFn_iff.1 hxStar).2 (x 0) (hxU 0))
      have hpow : dist (x k) xStar ^ p ≤
          (2 / μ * (f (x 0) - f xStar)) * (1 - C_U / δ) ^ k :=
        (hgrowth k).trans <| (mul_le_mul_of_nonneg_left (hval k) (by positivity)).trans_eq (by ring)
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg p) hpow (inv_nonneg.2 hp_pos.le)
      rw [← Real.rpow_mul dist_nonneg, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one,
        ← one_div, Real.mul_rpow (by positivity) (pow_nonneg hw k),
        ← Real.rpow_natCast (1 - C_U / δ) k, ← Real.rpow_mul hw,
        mul_comm (k : ℝ) (1 / p), Real.rpow_mul hw, Real.rpow_natCast] at hrpow
      exact hrpow
    · have h0_ge : 0 ≤ f (x 0) - f xStar :=
        sub_nonneg.2 ((mem_argminOn_ofRealFn_iff.1 hxStar).2 (x 0) (hxU 0))
      have h1_ge : 0 ≤ f (x 1) - f xStar :=
        sub_nonneg.2 ((mem_argminOn_ofRealFn_iff.1 hxStar).2 (x 1) (hxU 1))
      have hw_neg : 1 - C_U / δ < 0 := sub_neg.2 ((one_lt_div hδ_pos).2 hC_gt)
      have h0_eq : f (x 0) - f xStar = 0 := by
        have h1 := hval 1
        rw [pow_one] at h1
        have hmul_le : (1 - C_U / δ) * (f (x 0) - f xStar) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hw_neg.le h0_ge
        nlinarith [h1_ge, hmul_le, h0_ge]
      have hk_le0 : f (x k) - f xStar ≤ 0 := by
        have hk := hval k
        rwa [h0_eq, zero_mul] at hk
      have hdist_p0 : dist (x k) xStar ^ p ≤ 0 :=
        (hgrowth k).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hk_le0)
      have hdist0 : dist (x k) xStar = 0 := by
        by_contra hne
        have hp0 : 0 < dist (x k) xStar ^ p :=
          Real.rpow_pos_of_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hne)) p
        linarith
      rw [hdist0, h0_eq, mul_zero, Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0), zero_mul]
  refine ⟨huniq, hbound, fun hC ↦ ?_⟩
  set w : ℝ := 1 - C_U / δ
  have hw_nonneg : 0 ≤ w := sub_nonneg.2 ((div_le_one (hC.1.trans hC.2)).2 hC.2.le)
  have hw_lt : w < 1 := sub_lt_self 1 (div_pos hC.1 (hC.1.trans hC.2))
  set r : ℝ := w ^ (1 / p)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg hw_nonneg _
  have hr_lt : r < 1 := Real.rpow_lt_one hw_nonneg hw_lt (div_pos one_pos hp_pos)
  have htend0 : Tendsto (fun k : ℕ ↦ (2 / μ * (f (x 0) - f xStar)) ^ (1 / p) * r ^ k)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt)
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0
    (fun _ ↦ dist_nonneg) hbound

/-- **Theorem 1.2 (Part 1)**: function-value linear convergence
for Basic Descent sequences under `IsSufficientDecreaseSeq` and `IsPolyakLojasiewiczOn` with
`C_U ∈ Ioo 0 δ`, without requiring completeness or `L`-smoothness. -/
theorem theorem12_main_summary_2_part1
    {G : Type*} [MetricSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]
    {U : Set G} {δ C_U : ℝ} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ} {xStar : G}
    (hU_cvx : IsGeodesicallyConvex U) (hx0 : x 0 ∈ U)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam) (hxStar : xStar ∈ argminOn U (ofRealFn f))
    (hsuff : IsSufficientDecreaseSeq p δ f x) (hPL : IsPolyakLojasiewiczOn U p C_U f xStar)
    (hC : C_U ∈ Ioo 0 δ) :
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xStar)) ∧
      ∀ k : ℕ, f (x k) - f xStar ≤ (f (x 0) - f xStar) * (1 - C_U / δ) ^ k := by
  have h := theorem312_value_convergence_of_bdSeq (p := p) (c := c) hU_cvx hx0 hbd hxStar
    hsuff hPL
  rw [minValOn_eq_of_mem_argminOn hxStar] at h
  exact ⟨h.2 hC, h.1⟩

/-- **Theorem 1.2**: full two-part convergence summary under
`[CompleteSpace G]`, closed convex `U`, `HasLocalUniformLipschitzGradOn U L f`,
`IsSufficientDecreaseSeq p δ f x`, `IsPolyakLojasiewiczOn U p C_U f xStar` with `C_U ∈ (0, δ)`, and
`IsStableBDSeq p δ f x`. -/
theorem theorem12_main_summary_2
    {G : Type*} [MetricSpace G] [CompleteSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c]
    {U : Set G} {L δ C_U : ℝ} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ} {xStar : G}
    (hU_cvx : IsGeodesicallyConvex U) (hU_closed : IsClosed U) (hx0 : x 0 ∈ U)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam) (hxStar : xStar ∈ argminOn U (ofRealFn f))
    (hf_lip : HasLocalUniformLipschitzGradOn U L f)
    (hsuff : IsSufficientDecreaseSeq p δ f x) (hPL : IsPolyakLojasiewiczOn U p C_U f xStar)
    (hstab : IsStableBDSeq p δ f x) (hC : C_U ∈ Ioo 0 δ) :
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xStar)) ∧
      (∀ k : ℕ, f (x k) - f xStar ≤ (f (x 0) - f xStar) * (1 - C_U / δ) ^ k) ∧
      ∃ xBar ∈ argminOn U (ofRealFn f),
        f xBar = f xStar ∧
        Tendsto x atTop (𝓝 xBar) ∧
        ∀ k : ℕ, dist (x k) xBar ≤
          (Real.sqrt (f (x 0) - f xBar) / (1 - Real.sqrt (1 - C_U / δ))) *
            (Real.sqrt (1 - C_U / δ)) ^ k := by
  have h1 := theorem12_main_summary_2_part1 (p := p) (c := c) hU_cvx hx0 hbd hxStar hsuff hPL hC
  have hstep : IsStepSquareBoundSeq p δ f x :=
    isStepSquareBoundSeq_iff_isStableBDSeq.2 hstab
  obtain ⟨xBar, hxBar_min, hxBar_tend, hrate⟩ :=
    theorem313_iterate_convergence (p := p) (c := c) hU_cvx hU_closed hx0 hbd hxStar hf_lip
      hsuff hPL hstep hC
  have hfxBar : f xBar = f xStar :=
    le_antisymm ((mem_argminOn_ofRealFn_iff.1 hxBar_min).2 xStar
        (mem_argminOn_ofRealFn_iff.1 hxStar).1)
      ((mem_argminOn_ofRealFn_iff.1 hxStar).2 xBar (mem_argminOn_ofRealFn_iff.1 hxBar_min).1)
  exact ⟨h1.1, h1.2, xBar, hxBar_min, hfxBar, hxBar_tend, hrate⟩

/-- Strongly convex companion to **Theorem 1.2** (proof lines 809–812) dropping `[CompleteSpace G]`,
`IsClosed U`, `HasLocalUniformLipschitzGradOn`, and `IsStableBDSeq`. -/
theorem theorem12_stronglyConvex_drop_completeness
    {G : Type*} [MetricSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]
    {U : Set G} {μ δ C_U : ℝ} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ} {xStar : G}
    (hU_cvx : IsGeodesicallyConvex U) (hx0 : x 0 ∈ U)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam) (hxStar : xStar ∈ argminOn U (ofRealFn f))
    (hμ : 0 < μ) (hf_scvx : IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f))
    (hsuff : IsSufficientDecreaseSeq p δ f x) (hPL : IsPolyakLojasiewiczOn U p C_U f xStar)
    (hC : C_U ∈ Ioo 0 δ) :
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xStar)) ∧
      (∀ k : ℕ, f (x k) - f xStar ≤ (f (x 0) - f xStar) * (1 - C_U / δ) ^ k) ∧
      argminOn U (ofRealFn f) = {xStar} ∧
      Tendsto x atTop (𝓝 xStar) ∧
      ∀ k : ℕ, dist (x k) xStar ≤
        (2 / μ * (f (x 0) - f xStar)) ^ (1 / p) * ((1 - C_U / δ) ^ (1 / p)) ^ k := by
  have hp : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have h1 := theorem12_main_summary_2_part1 (p := p) (c := c) hU_cvx hx0 hbd hxStar hsuff hPL hC
  obtain ⟨huniq, hbound, htend⟩ := corollary314_stronglyConvex_iterate_convergence hp hU_cvx
    (hbd.mem_of_isGeodesicallyConvex hU_cvx hx0) hxStar hμ hf_scvx hsuff hPL
  exact ⟨h1.1, h1.2, huniq, htend hC, hbound⟩

private lemma corollary315_iterates_in_geodesicInterior
    {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]
    {U : Set G} {p δ : ℝ} {f : G → ℝ} {x : ℕ → G}
    (hlev : lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ geodesicInterior U)
    (hsuff : IsSufficientDecreaseSeq p δ f x) (k : ℕ) :
    f (x k) ≤ f (x 0) ∧ x k ∈ geodesicInterior U := by
  have hdec : ∀ j : ℕ, f (x (j + 1)) ≤ f (x j) := fun j ↦ by
    have hδ := (isSufficientDecreaseSeq_iff.1 hsuff).1
    have hj := ((isSufficientDecreaseSeq_iff.1 hsuff).2 j).2
    have hnonpos : -(1 / δ) * steepnessReal f (x j) ^ (2 / (p - 1)) ≤ 0 := by
      have hr : 0 ≤ steepnessReal f (x j) ^ (2 / (p - 1)) :=
        Real.rpow_nonneg (steepnessReal_nonneg f (x j)) _
      nlinarith [div_pos one_pos hδ]
    linarith
  have hfxk : f (x k) ≤ f (x 0) := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hdec k).trans ih
  exact ⟨hfxk, hlev (by simp [hfxk])⟩

private lemma corollary315_pl_and_value_rate
    {G : Type*} [MetricSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]
    {U : Set G} {μ L δ : ℝ} {f : G → ℝ} {x : ℕ → G} {xStar : G}
    (hU_cvx : IsGeodesicallyConvex U) (hxStar : xStar ∈ argminOn U (ofRealFn f))
    (hlev : lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ geodesicInterior U)
    (hμ : 0 < μ) (hf_scvx : IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f))
    (hf_lip : HasLocalUniformLipschitzGradOn U L f)
    (hsuff : IsSufficientDecreaseSeq p δ f x) (hx0 : x 0 ∈ U)
    (hC : (2 / L) * (μ / 2) ^ (2 / (p - 1)) ∈ Ioo 0 δ) :
    let C_U := (2 / L) * (μ / 2) ^ (2 / (p - 1))
    IsPolyakLojasiewiczOn (geodesicInterior U) p C_U f xStar ∧
      argminOn (geodesicInterior U) (ofRealFn f) = {xStar} ∧
      Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xStar)) ∧
      ∀ k : ℕ, f (x k) - f xStar ≤ (f (x 0) - f xStar) * (1 - C_U / δ) ^ k := by
  intro C_U
  have hp : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hL : 0 < L := (hasLocalUniformLipschitzGradOn_iff.1 hf_lip).1
  have harg_gi : argminOn U (ofRealFn f) ⊆ geodesicInterior U := fun z hz ↦ hlev <| by
    simp only [lowerLevelSet_ofRealFn, mem_ofPred_eq]
    exact (mem_argminOn_ofRealFn_iff.1 hz).2 (x 0) hx0
  have hxStar_gi : xStar ∈ argminOn (geodesicInterior U) (ofRealFn f) :=
    mem_argminOn_ofRealFn_iff.2 ⟨harg_gi hxStar, fun z hz ↦
      (mem_argminOn_ofRealFn_iff.1 hxStar).2 z (geodesicInterior_subset U hz)⟩
  set q : ℝ := 2 / (p - 1)
  have hq : 0 < q := div_pos two_pos (sub_pos.2 hp)
  have hPL' : IsPolyakLojasiewiczOn (geodesicInterior U) p C_U f xStar := by
    rw [isPolyakLojasiewiczOn_iff]
    refine ⟨hC.1, fun z hz ↦ ?_⟩
    have hxStarU : xStar ∈ U := (mem_argminOn_ofRealFn_iff.1 hxStar).1
    have hzU : z ∈ U := geodesicInterior_subset U hz
    have hsmooth := (isLocallyLSmoothOn_iff.1 hf_lip.isLocallyLSmoothOn).2 xStar hxStarU z hzU
    rw [prop37_dirDeriv_eq_zero_of_mem_argminOn hU_cvx hf_lip hxStar (harg_gi hxStar) hzU,
      zero_add, dist_comm xStar z] at hsmooth
    have hmul : C_U * (f z - f xStar) ≤ (μ / 2) ^ q * dist z xStar ^ 2 :=
      (mul_le_mul_of_nonneg_left hsmooth hC.1.le).trans_eq
        (by dsimp only [C_U, q]; field_simp [hL.ne'])
    set A : ℝ := μ / 2 * dist z xStar ^ (p - 1)
    have hA_pow : (μ / 2) ^ q * dist z xStar ^ 2 = A ^ q := by
      dsimp only [A]
      rw [Real.mul_rpow (half_pos hμ).le (Real.rpow_nonneg dist_nonneg _),
        ← Real.rpow_mul dist_nonneg,
        show (p - 1) * q = 2 from mul_div_cancel₀ 2 (sub_pos.2 hp).ne', Real.rpow_two]
    rw [hA_pow] at hmul
    calc ENNReal.ofReal (C_U * (f z - f xStar))
        ≤ ENNReal.ofReal (A ^ q) := ENNReal.ofReal_le_ofReal hmul
      _ = ENNReal.ofReal A ^ q := (ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg (half_pos hμ).le (Real.rpow_nonneg dist_nonneg _)) hq.le).symm
      _ ≤ steepness f z ^ q := ENNReal.rpow_le_rpow
          (prop311_dist_rpow_le_steepness_of_mem_geodesicInterior (p := p) (c := c) hxStar hμ
            hf_scvx hf_lip hz)
          hq.le
  have hx_gi : ∀ k : ℕ, x k ∈ geodesicInterior U := fun k ↦
    (corollary315_iterates_in_geodesicInterior hlev hsuff k).2
  have h312 := theorem312_value_convergence hp hx_gi hxStar_gi hsuff hPL'
  rw [minValOn_eq_of_mem_argminOn hxStar_gi] at h312
  refine ⟨hPL', ?_, h312.2 hC, h312.1⟩
  refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.2 hxStar_gi)
  have hzU : z ∈ argminOn U (ofRealFn f) := mem_argminOn_ofRealFn_iff.2
    ⟨geodesicInterior_subset U (mem_argminOn_ofRealFn_iff.1 hz).1, fun w hw ↦
      ((mem_argminOn_ofRealFn_iff.1 hz).2 xStar (harg_gi hxStar)).trans
        ((mem_argminOn_ofRealFn_iff.1 hxStar).2 w hw)⟩
  rwa [argminOn_eq_singleton_of_mem_argminOn hU_cvx hf_scvx hμ hxStar] at hzU

/-- **Corollary 3.15** (without `U ∈ 𝓝 xStar`, completeness, or `IsStableBDSeq`): replacing the PŁ
assumption in Theorem 1.2 with `lev_{\le f(x^0)}(f) ⊆ geodesicInterior U` and strong geodesic
convexity with `C_U = (2 / L) (μ / 2)^{2 / (p - 1)} ∈ (0, δ)` establishes linear function-value
convergence and strongly convex R-linear iterate convergence (see
`corollary315_stronglyConvex_main_summary_nhds` when `U ∈ 𝓝 xStar`, which also establishes PŁ on
all of `U`). -/
theorem corollary315_stronglyConvex_main_summary
    {G : Type*} [MetricSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]
    {U : Set G} {L μ δ : ℝ} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ} {xStar : G}
    (hU_cvx : IsGeodesicallyConvex U) (hx0 : x 0 ∈ U)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam) (hxStar : xStar ∈ argminOn U (ofRealFn f))
    (hlev : lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ geodesicInterior U)
    (hμ : 0 < μ) (hf_scvx : IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f))
    (hf_lip : HasLocalUniformLipschitzGradOn U L f)
    (hsuff : IsSufficientDecreaseSeq p δ f x)
    (hC : (2 / L) * (μ / 2) ^ (2 / (p - 1)) ∈ Ioo 0 δ) :
    let C_U := (2 / L) * (μ / 2) ^ (2 / (p - 1))
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xStar)) ∧
      (∀ k : ℕ, f (x k) - f xStar ≤ (f (x 0) - f xStar) * (1 - C_U / δ) ^ k) ∧
      argminOn U (ofRealFn f) = {xStar} ∧
      Tendsto x atTop (𝓝 xStar) ∧
      ∀ k : ℕ, dist (x k) xStar ≤
        (2 / μ * (f (x 0) - f xStar)) ^ (1 / p) * ((1 - C_U / δ) ^ (1 / p)) ^ k := by
  intro C_U
  have hp : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  obtain ⟨_, _, htend_f, hval⟩ := corollary315_pl_and_value_rate (p := p) (c := c)
    hU_cvx hxStar hlev hμ hf_scvx hf_lip hsuff hx0 hC
  have huniq : argminOn U (ofRealFn f) = {xStar} :=
    argminOn_eq_singleton_of_mem_argminOn hU_cvx hf_scvx hμ hxStar
  have hxU := hbd.mem_of_isGeodesicallyConvex hU_cvx hx0
  have hgrowth (k : ℕ) : dist (x k) xStar ^ p ≤ 2 / μ * (f (x k) - f xStar) := by
    have hg := rpow_dist_le_sub_of_stronglyConvexOn_of_mem_argminOn hU_cvx hf_scvx hxStar (hxU k)
    rw [dist_comm] at hg
    have hm : 2 / μ * (μ / 2 * dist (x k) xStar ^ p) ≤ 2 / μ * (f (x k) - f xStar) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    rwa [show 2 / μ * (μ / 2 * dist (x k) xStar ^ p) = dist (x k) xStar ^ p by
      field_simp [hμ.ne']] at hm
  have hw : 0 ≤ 1 - C_U / δ := sub_nonneg.2 ((div_le_one (hC.1.trans hC.2)).2 hC.2.le)
  have hw_lt : 1 - C_U / δ < 1 := sub_lt_self 1 (div_pos hC.1 (hC.1.trans hC.2))
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hfx0 : 0 ≤ f (x 0) - f xStar :=
    sub_nonneg.2 ((mem_argminOn_ofRealFn_iff.1 hxStar).2 (x 0) hx0)
  have hbound (k : ℕ) : dist (x k) xStar ≤
      (2 / μ * (f (x 0) - f xStar)) ^ (1 / p) * ((1 - C_U / δ) ^ (1 / p)) ^ k := by
    have hpow : dist (x k) xStar ^ p ≤
        (2 / μ * (f (x 0) - f xStar)) * (1 - C_U / δ) ^ k :=
      (hgrowth k).trans <| (mul_le_mul_of_nonneg_left (hval k) (by positivity)).trans_eq (by ring)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg p) hpow (inv_nonneg.2 hp_pos.le)
    rw [← Real.rpow_mul dist_nonneg, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one,
      ← one_div, Real.mul_rpow (mul_nonneg (by positivity) hfx0) (pow_nonneg hw k),
      ← Real.rpow_natCast (1 - C_U / δ) k, ← Real.rpow_mul hw,
      mul_comm (k : ℝ) (1 / p), Real.rpow_mul hw, Real.rpow_natCast] at hrpow
    exact hrpow
  have htend_x : Tendsto x atTop (𝓝 xStar) := by
    set r : ℝ := (1 - C_U / δ) ^ (1 / p)
    have hr_nonneg : 0 ≤ r := Real.rpow_nonneg hw _
    have hr_lt : r < 1 := Real.rpow_lt_one hw hw_lt (div_pos one_pos hp_pos)
    have htend0 : Tendsto (fun k : ℕ ↦ (2 / μ * (f (x 0) - f xStar)) ^ (1 / p) * r ^ k)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt)
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0
      (fun _ ↦ dist_nonneg) hbound
  exact ⟨htend_f, hval, huniq, htend_x, hbound⟩

/-- **Corollary 3.15** (neighborhood form with `U ∈ 𝓝 xStar`): when `U` is a convex neighborhood
of `xStar ∈ argminOn U (ofRealFn f)` satisfying `lev_{\le f(x^0)}(f) ⊆ geodesicInterior U` and
strong geodesic convexity with `C_U = (2 / L) (μ / 2)^{2 / (p - 1)} ∈ (0, δ)`, Proposition 3.11
establishes `IsPolyakLojasiewiczOn U p C_U f xStar` on all of `U`, and Theorem 1.2 (strongly
convex form via `theorem12_stronglyConvex_drop_completeness`, and complete-space form via
`theorem12_main_summary_2`) yields all linear convergence conclusions. -/
theorem corollary315_stronglyConvex_main_summary_nhds
    {G : Type*} [MetricSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]
    {U : Set G} {L μ δ : ℝ} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ} {xStar : G}
    (hU_cvx : IsGeodesicallyConvex U) (hU_nhds : U ∈ 𝓝 xStar) (hx0 : x 0 ∈ U)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam) (hxStar : xStar ∈ argminOn U (ofRealFn f))
    (hlev : lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ geodesicInterior U)
    (hμ : 0 < μ) (hf_scvx : IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f))
    (hf_lip : HasLocalUniformLipschitzGradOn U L f)
    (hsuff : IsSufficientDecreaseSeq p δ f x)
    (hC : (2 / L) * (μ / 2) ^ (2 / (p - 1)) ∈ Ioo 0 δ) :
    let C_U := (2 / L) * (μ / 2) ^ (2 / (p - 1))
    IsPolyakLojasiewiczOn U p C_U f xStar ∧
      Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xStar)) ∧
      (∀ k : ℕ, f (x k) - f xStar ≤ (f (x 0) - f xStar) * (1 - C_U / δ) ^ k) ∧
      argminOn U (ofRealFn f) = {xStar} ∧
      Tendsto x atTop (𝓝 xStar) ∧
      ∀ k : ℕ, dist (x k) xStar ≤
        (2 / μ * (f (x 0) - f xStar)) ^ (1 / p) * ((1 - C_U / δ) ^ (1 / p)) ^ k := by
  intro C_U
  have harg_gi : argminOn U (ofRealFn f) ⊆ geodesicInterior U := fun z hz ↦ hlev <| by
    simp only [lowerLevelSet_ofRealFn, mem_ofPred_eq]
    exact (mem_argminOn_ofRealFn_iff.1 hz).2 (x 0) hx0
  have hPL : IsPolyakLojasiewiczOn U p C_U f xStar :=
    prop311_isPolyakLojasiewiczOn (p := p) (c := c) hU_cvx hU_nhds hxStar harg_gi hμ
      hf_scvx hf_lip
  exact ⟨hPL, theorem12_stronglyConvex_drop_completeness (p := p) (c := c) hU_cvx hx0 hbd hxStar
    hμ hf_scvx hsuff hPL hC⟩

/-- **Corollary 3.15** (complete-space Theorem 1.2 form with `IsClosed U` and `IsStableBDSeq`):
also yields the Theorem 1.2(ii) `√(1 - C_U / δ)^k` R-linear iterate rate. -/
theorem corollary315_stronglyConvex_main_summary_complete
    {G : Type*} [MetricSpace G] [CompleteSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c]
    {U : Set G} {L μ δ : ℝ} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ} {xStar : G}
    (hU_cvx : IsGeodesicallyConvex U) (hU_closed : IsClosed U) (hx0 : x 0 ∈ U)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam) (hxStar : xStar ∈ argminOn U (ofRealFn f))
    (hlev : lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ geodesicInterior U)
    (hμ : 0 < μ) (hf_scvx : IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f))
    (hf_lip : HasLocalUniformLipschitzGradOn U L f)
    (hsuff : IsSufficientDecreaseSeq p δ f x) (hstab : IsStableBDSeq p δ f x)
    (hC : (2 / L) * (μ / 2) ^ (2 / (p - 1)) ∈ Ioo 0 δ) :
    let C_U := (2 / L) * (μ / 2) ^ (2 / (p - 1))
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xStar)) ∧
      (∀ k : ℕ, f (x k) - f xStar ≤ (f (x 0) - f xStar) * (1 - C_U / δ) ^ k) ∧
      ∃ xBar ∈ argminOn U (ofRealFn f),
        f xBar = f xStar ∧
        Tendsto x atTop (𝓝 xBar) ∧
        ∀ k : ℕ, dist (x k) xBar ≤
          (Real.sqrt (f (x 0) - f xBar) / (1 - Real.sqrt (1 - C_U / δ))) *
            (Real.sqrt (1 - C_U / δ)) ^ k := by
  intro C_U
  have hp : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  obtain ⟨_, _, htend_f, hval⟩ := corollary315_pl_and_value_rate (p := p) (c := c)
    hU_cvx hxStar hlev hμ hf_scvx hf_lip hsuff hx0 hC
  have hstep : IsStepSquareBoundSeq p δ f x :=
    isStepSquareBoundSeq_iff_isStableBDSeq.2 hstab
  obtain ⟨xBar, hxBar_min, hxBar_tend, hrate⟩ :=
    iterate_convergence_of_value_rate hp hU_closed (hbd.mem_of_isGeodesicallyConvex hU_cvx hx0)
      hxStar hC hsuff hstep
      (isGeodesicallyC1On_iff.1 (hasLocalUniformLipschitzGradOn_iff.1 hf_lip).2.1).1 hval
  have hfxBar : f xBar = f xStar :=
    le_antisymm ((mem_argminOn_ofRealFn_iff.1 hxBar_min).2 xStar
        (mem_argminOn_ofRealFn_iff.1 hxStar).1)
      ((mem_argminOn_ofRealFn_iff.1 hxStar).2 xBar (mem_argminOn_ofRealFn_iff.1 hxBar_min).1)
  exact ⟨htend_f, hval, xBar, hxBar_min, hfxBar, hxBar_tend, hrate⟩

/-- Joint satisfiability witness for **Theorems 3.12, 3.13, Corollary 3.14, Theorem 1.2, and
Corollary 3.15** on `EuclideanSpace ℝ (Fin 2)` with `U = closedBall 0 2`, `f v = ‖v‖ ^ 2`, `L = 2`,
`μ = 2`, `C_U = 1`, `δ = 8`, `xStar = 0`, `x k = (1 / 2) ^ k • ![1, 0]`, `y k = 0`, and
`lam k = 1 / 2`. -/
theorem convergence_joint_satisfiability_witness :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ ‖v‖ ^ 2
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (1 / 2 : ℝ) ^ k • WithLp.toLp 2 ![1, 0]
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let lam : ℕ → ℝ := fun _ ↦ 1 / 2
    CompleteSpace (EuclideanSpace ℝ (Fin 2)) ∧
      IsPUniformlyConvexMetricSpace (EuclideanSpace ℝ (Fin 2)) 2 2 ∧
      IsGeodesicallyConvex U ∧
      IsClosed U ∧
      x 0 ∈ U ∧
      IsBDSequenceOn U (ofRealFn f) x y lam ∧
      xStar ∈ argminOn U (ofRealFn f) ∧
      lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ geodesicInterior U ∧
      IsStronglyGeodesicallyConvexOn U 2 2 (ofRealFn f) ∧
      HasLocalUniformLipschitzGradOn U 2 f ∧
      IsSufficientDecreaseSeq 2 8 f x ∧
      IsPolyakLojasiewiczOn U 2 1 f xStar ∧
      IsStepSquareBoundSeq 2 8 f x ∧
      IsStableBDSeq 2 8 f x ∧
      (1 : ℝ) ∈ Ioo (0 : ℝ) 8 := by
  intro U f xStar x y lam
  have hU_cvx : IsGeodesicallyConvex U := by
    rw [isGeodesicallyConvex_iff_uniqueGeodesic]
    intro u hu v hv t ht
    rw [mem_closedBall, dist_zero_right] at hu hv ⊢
    rw [uniqueGeodesic_eq_lineMap u v ht]
    calc ‖(1 - t) • u + t • v‖
        ≤ ‖(1 - t) • u‖ + ‖t • v‖ := norm_add_le _ _
      _ = (1 - t) * ‖u‖ + t * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
            Real.norm_of_nonneg ht.1]
      _ ≤ (1 - t) * 2 + t * 2 := by nlinarith [ht.1, ht.2]
      _ = 2 := by ring
  have hU_closed : IsClosed U := isClosed_closedBall
  have hfx : ∀ v : EuclideanSpace ℝ (Fin 2), f v = dist v 0 ^ (2 : ℝ) := fun v ↦ by
    simp [f, dist_zero_right]
  have hf_scvx : IsStronglyGeodesicallyConvexOn U 2 2 (ofRealFn f) := by
    have hsc := IsPUniformlyConvexMetricSpace.isStronglyGeodesicallyConvexOn_dist_rpow
      (p := 2) (c := 2) (0 : EuclideanSpace ℝ (Fin 2))
    rw [ofRealFn_def, isStronglyGeodesicallyConvexOn_ofReal_iff]
    intro u _ v _ t ht
    have h := (isStronglyGeodesicallyConvexOn_ofReal_iff.1 hsc) u (mem_univ _) v (mem_univ _) t ht
    simpa [hfx] using h
  have hf_dir (u v : EuclideanSpace ℝ (Fin 2)) :
      dirDeriv (ofRealFn f) u (CenteredGeodesic.ofEndpoint u v) =
        2 * (u 0 * (v 0 - u 0) + u 1 * (v 1 - u 1)) := by
    have hl0 : HasDerivAt (fun s : ℝ ↦ (1 - s) * u 0 + s * v 0) (v 0 - u 0) 0 :=
      ((((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' 0)).mul_const (u 0)).fun_add
        ((hasDerivAt_id' 0).mul_const (v 0))).congr_deriv (by ring)
    have hl1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * u 1 + s * v 1) (v 1 - u 1) 0 :=
      ((((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' 0)).mul_const (u 1)).fun_add
        ((hasDerivAt_id' 0).mul_const (v 1))).congr_deriv (by ring)
    have hsq0 : HasDerivAt (fun s : ℝ ↦ ((1 - s) * u 0 + s * v 0) ^ 2)
        (2 * (u 0 * (v 0 - u 0))) 0 :=
      (hl0.fun_pow 2).congr_deriv (by simp; ring)
    have hsq1 : HasDerivAt (fun s : ℝ ↦ ((1 - s) * u 1 + s * v 1) ^ 2)
        (2 * (u 1 * (v 1 - u 1))) 0 :=
      (hl1.fun_pow 2).congr_deriv (by simp; ring)
    have hsum : HasDerivAt
        (fun s : ℝ ↦ ((1 - s) * u 0 + s * v 0) ^ 2 + ((1 - s) * u 1 + s * v 1) ^ 2)
        (2 * (u 0 * (v 0 - u 0) + u 1 * (v 1 - u 1))) 0 :=
      (hsq0.fun_add hsq1).congr_deriv (by ring)
    refine (hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi
      (hsum.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_)).2
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      rw [CenteredGeodesic.ofEndpoint_apply, uniqueGeodesic_eq_lineMap u v ⟨hs.1.le, hs.2.le⟩]
      simp [f, euc2_norm_sq_eq]
    · rw [(CenteredGeodesic.ofEndpoint u v).apply_zero]; simp [f, euc2_norm_sq_eq]
  have hf_lip_on (S : Set (EuclideanSpace ℝ (Fin 2))) :
      HasLocalUniformLipschitzGradOn S 2 f := by
    rw [hasLocalUniformLipschitzGradOn_iff]
    have hf_cont : Continuous f :=
      (continuous_congr fun v ↦ euc2_norm_sq_eq v).2 <|
        ((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)
    refine ⟨two_pos, isGeodesicallyC1On_iff.2 ⟨hf_cont.continuousOn, fun u _ v _ _ ↦ ?_⟩,
      fun u _ v _ t ht s hs ↦ ?_⟩
    · rw [isGeodesicallyC1Along_iff]
      have hpoly : ContDiff ℝ 1 (fun r : ℝ ↦
          ((1 - r) * u 0 + r * v 0) ^ 2 + ((1 - r) * u 1 + r * v 1) ^ 2) :=
        ((contDiff_line (u 0) (v 0)).pow 2).add ((contDiff_line (u 1) (v 1)).pow 2)
      exact hpoly.contDiffOn.congr fun r hr ↦ by
        rw [CenteredGeodesic.ofEndpoint_apply, uniqueGeodesic_eq_lineMap u v hr]
        simp [f, euc2_norm_sq_eq]
    · rcases eq_or_ne u v with rfl | huv
      · rw [uniqueGeodesic_self u ⟨ht.1, ht.2.le⟩, uniqueGeodesic_self u ⟨hs.1, hs.2.le⟩,
          normDirDeriv_ofEndpoint_self, sub_self, abs_zero, dist_self, mul_zero]
      · have hd_pos : 0 < dist u v := dist_pos.2 huv
        have hnorm_at (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
            normDirDeriv (ofRealFn f) (uniqueGeodesic u v r)
              (CenteredGeodesic.ofEndpoint (uniqueGeodesic u v r) v) =
              2 * ((uniqueGeodesic u v r) 0 * (v 0 - u 0) +
                (uniqueGeodesic u v r) 1 * (v 1 - u 1)) / dist u v := by
          rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
            CenteredGeodesic.endpoint_ofEndpoint, hf_dir,
            dist_uniqueGeodesic_right u v ⟨hr.1, hr.2.le⟩,
            uniqueGeodesic_eq_lineMap u v ⟨hr.1, hr.2.le⟩]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [show v 0 - ((1 - r) * u 0 + r * v 0) = (1 - r) * (v 0 - u 0) by ring,
            show v 1 - ((1 - r) * u 1 + r * v 1) = (1 - r) * (v 1 - u 1) by ring]
          field_simp [(sub_pos.2 hr.2).ne', hd_pos.ne']
        set zt := uniqueGeodesic u v t; set zs := uniqueGeodesic u v s
        rw [hnorm_at t ht, hnorm_at s hs, ← sub_div, abs_div, abs_of_pos hd_pos,
          div_le_iff₀ hd_pos]
        have hnum_eq : 2 * (zt 0 * (v 0 - u 0) + zt 1 * (v 1 - u 1)) -
            2 * (zs 0 * (v 0 - u 0) + zs 1 * (v 1 - u 1)) =
            2 * ((zt 0 - zs 0) * (v 0 - u 0) + (zt 1 - zs 1) * (v 1 - u 1)) := by ring
        have hcs : ((zt 0 - zs 0) * (v 0 - u 0) + (zt 1 - zs 1) * (v 1 - u 1)) ^ 2 ≤
            (dist zt zs * dist u v) ^ 2 := by
          rw [mul_pow, euc2_dist_eq zt zs, euc2_dist_eq u v,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          nlinarith [sq_nonneg ((zt 0 - zs 0) * (v 1 - u 1) - (zt 1 - zs 1) * (v 0 - u 0)),
            show ((zt 0 - zs 0) ^ 2 + (zt 1 - zs 1) ^ 2) * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) =
              ((zt 0 - zs 0) * (v 0 - u 0) + (zt 1 - zs 1) * (v 1 - u 1)) ^ 2 +
              ((zt 0 - zs 0) * (v 1 - u 1) - (zt 1 - zs 1) * (v 0 - u 0)) ^ 2 by ring]
        have habs := Real.sqrt_le_sqrt hcs
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg dist_nonneg dist_nonneg)] at habs
        rw [hnum_eq, abs_mul, Nat.abs_ofNat]
        linarith
  have hlip : HasLocalUniformLipschitzGradOn U 2 f := hf_lip_on U
  have hlip_univ : HasLocalUniformLipschitzGradOn univ 2 f := hf_lip_on univ
  have hdiff_all (v : EuclideanSpace ℝ (Fin 2))
      (γ : CenteredGeodesic (EuclideanSpace ℝ (Fin 2)) v) :
      IsDirDiffAt (ofRealFn f) v γ :=
    hlip_univ.isDirDiffAt_of_mem_nhds (p := 2) (c := 2) Filter.univ_mem γ
  have hsteep (v : EuclideanSpace ℝ (Fin 2)) : steepness f v = ENNReal.ofReal (2 * ‖v‖) := by
    apply le_antisymm
    · rw [steepness_def]
      refine iSup₂_le fun γ hγ ↦ ?_
      rw [(hdiff_all v γ).normDirSuperderiv_eq, EReal.abs_def]
      have hne : γ.endpoint ≠ v := fun heq ↦
        (CenteredGeodesic.mem_nontrivialSet_iff.1 hγ)
          (CenteredGeodesic.ext (heq.trans (CenteredGeodesic.endpoint_trivial v).symm))
      have hof : CenteredGeodesic.ofEndpoint v γ.endpoint = γ :=
        CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint v γ.endpoint)
      have hd_pos : 0 < dist v γ.endpoint := dist_pos.2 hne.symm
      rw [← hof, normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
        CenteredGeodesic.endpoint_ofEndpoint, hf_dir, abs_div, abs_of_pos hd_pos]
      refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hd_pos).2 ?_)
      have hcs : (2 * (v 0 * (γ.endpoint 0 - v 0) + v 1 * (γ.endpoint 1 - v 1))) ^ 2 ≤
          (2 * ‖v‖ * dist v γ.endpoint) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, euc2_norm_sq_eq, euc2_dist_eq v γ.endpoint,
          Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (v 0 * (γ.endpoint 1 - v 1) - v 1 * (γ.endpoint 0 - v 0)),
          show 2 ^ 2 * (v 0 ^ 2 + v 1 ^ 2) *
              ((v 0 - γ.endpoint 0) ^ 2 + (v 1 - γ.endpoint 1) ^ 2) =
            2 ^ 2 * (v 0 * (γ.endpoint 0 - v 0) + v 1 * (γ.endpoint 1 - v 1)) ^ 2 +
            2 ^ 2 * (v 0 * (γ.endpoint 1 - v 1) - v 1 * (γ.endpoint 0 - v 0)) ^ 2 by ring]
      have habs := Real.sqrt_le_sqrt hcs
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (by positivity) dist_nonneg)] at habs
    · rcases eq_or_ne v 0 with rfl | hv0
      · simp
      · let w : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • v
        have hw_ne : w ≠ v := fun h ↦ hv0 <| by
          have h1 := congrArg (· - v) h
          simpa [w, two_smul] using h1
        have hw_nt : CenteredGeodesic.ofEndpoint v w ∈ CenteredGeodesic.nontrivialSet v := by
          rw [CenteredGeodesic.mem_nontrivialSet_iff]
          intro heq
          exact hw_ne (by simpa using congrArg CenteredGeodesic.endpoint heq)
        have hdist_vw : dist v w = ‖v‖ := by
          rw [dist_eq_norm, show v - w = -v by dsimp [w]; module, norm_neg]
        have hval : (normDirSuperderiv (ofRealFn f) v (CenteredGeodesic.ofEndpoint v w)).abs =
            ENNReal.ofReal (2 * ‖v‖) := by
          rw [(hdiff_all v (CenteredGeodesic.ofEndpoint v w)).normDirSuperderiv_eq, EReal.abs_def,
            normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
            CenteredGeodesic.endpoint_ofEndpoint, hf_dir, hdist_vw]
          have hnum : 2 * (v 0 * (w 0 - v 0) + v 1 * (w 1 - v 1)) = 2 * ‖v‖ ^ 2 := by
            simp only [w, PiLp.smul_apply, smul_eq_mul, euc2_norm_sq_eq]; ring
          rw [hnum, show 2 * ‖v‖ ^ 2 / ‖v‖ = 2 * ‖v‖ by
            have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
            field_simp [hv_pos.ne'], abs_of_nonneg (by positivity)]
        rw [← hval, steepness_def]
        exact le_biSup (fun γ ↦ (normDirSuperderiv (ofRealFn f) v γ).abs) hw_nt
  have hsteep_ne_top (v : EuclideanSpace ℝ (Fin 2)) : steepness f v ≠ ⊤ := by
    rw [hsteep v]; exact ENNReal.ofReal_ne_top
  have hsteepReal (v : EuclideanSpace ℝ (Fin 2)) : steepnessReal f v = 2 * ‖v‖ := by
    rw [steepnessReal_def, hsteep v, ENNReal.toReal_ofReal (by positivity)]
  have hx0_mem : x 0 ∈ U := by
    rw [mem_closedBall, dist_zero_right]
    have hnorm : ‖x 0‖ ^ 2 = 1 := by rw [euc2_norm_sq_eq]; simp [x]
    nlinarith [norm_nonneg (x 0)]
  have hx0_norm : ‖x 0‖ = 1 := by
    have hnorm : ‖x 0‖ ^ 2 = 1 := by rw [euc2_norm_sq_eq]; simp [x]
    nlinarith [norm_nonneg (x 0)]
  have hx_norm (k : ℕ) : ‖x k‖ = (1 / 2 : ℝ) ^ k := by
    dsimp [x]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), show (WithLp.toLp 2 ![1, 0]) = x 0 by
      simp [x], hx0_norm, mul_one]
  have hxStar_mem : xStar ∈ argminOn U (ofRealFn f) :=
    mem_argminOn_ofRealFn_iff.2 ⟨mem_closedBall_self (by norm_num), fun v _ ↦ by
      simp [f, xStar]⟩
  have hlev : lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ geodesicInterior U := by
    intro v hv
    rw [lowerLevelSet_ofRealFn, mem_ofPred_eq] at hv
    have hv_norm : ‖v‖ ≤ 1 := by
      have hv_sq : ‖v‖ ^ 2 ≤ 1 := by simpa [f, hx0_norm] using hv
      nlinarith [norm_nonneg v]
    rw [mem_geodesicInterior_iff]
    refine ⟨mem_closedBall.2 (by rw [dist_zero_right]; linarith), fun u hu huv ↦ ?_⟩
    set d := dist u v
    have hd_pos : 0 < d := dist_pos.2 huv
    set ε : ℝ := min (1 / 2) (1 / (2 * d))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos one_pos (by positivity))
    set z : EuclideanSpace ℝ (Fin 2) := v + ε • (v - u)
    have hz_mem : z ∈ U := by
      rw [mem_closedBall, dist_zero_right]
      have hvu : ‖v - u‖ = d := (dist_eq_norm' u v).symm
      have hεd : ε * d ≤ 1 / 2 := by
        calc ε * d ≤ (1 / (2 * d)) * d := mul_le_mul_of_nonneg_right (min_le_right _ _) hd_pos.le
          _ = 1 / 2 := by field_simp [hd_pos.ne']
      calc ‖v + ε • (v - u)‖
          ≤ ‖v‖ + ‖ε • (v - u)‖ := norm_add_le _ _
        _ = ‖v‖ + ε * ‖v - u‖ := by rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
        _ ≤ 1 + 1 / 2 := by rw [hvu]; linarith [hv_norm, hεd]
        _ ≤ 2 := by norm_num
    set t : ℝ := 1 / (1 + ε)
    have ht : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    refine ⟨z, hz_mem, t, ht, ?_⟩
    rw [uniqueGeodesic_eq_lineMap u z ⟨ht.1.le, ht.2.le⟩]
    have h1ε : 1 + ε ≠ 0 := by linarith
    have h1t : 1 - t = ε / (1 + ε) := by dsimp [t]; field_simp [h1ε]; ring
    rw [h1t]
    ext i
    simp only [z, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    dsimp only [t]
    field_simp [h1ε]; ring
  have hbd : IsBDSequenceOn U (ofRealFn f) x y lam := isBDSequenceOn_iff.2 fun k ↦ by
    refine Or.inl ⟨mem_descentSetOn_iff.2 ⟨mem_closedBall_self (by norm_num), ?_, ?_⟩,
      ⟨by norm_num, by norm_num⟩, ?_⟩
    · intro heq
      have hn : ‖x k‖ = 0 := by rw [← heq]; simp [y]
      rw [hx_norm k] at hn
      exact absurd hn (pow_pos (by norm_num) k).ne'
    · have hdiff := hdiff_all (x k) (CenteredGeodesic.ofEndpoint (x k) (y k))
      have hd_pos : 0 < dist (x k) (y k) := by
        rw [show y k = 0 from rfl, dist_zero_right, hx_norm k]
        positivity
      rw [hdiff.normDirSubderiv_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff,
        normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
        CenteredGeodesic.endpoint_ofEndpoint, hf_dir]
      refine div_neg_of_neg_of_pos ?_ hd_pos
      have hnum : 2 * ((x k) 0 * ((y k) 0 - (x k) 0) + (x k) 1 * ((y k) 1 - (x k) 1)) =
          -2 * ‖x k‖ ^ 2 := by
        simp only [y, PiLp.zero_apply, euc2_norm_sq_eq]; ring
      rw [hnum, hx_norm k]
      have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
      nlinarith [sq_pos_of_pos hpow]
    · rw [uniqueGeodesic_eq_lineMap (x k) (y k) ⟨by norm_num, by norm_num⟩]
      refine euc2_ext (by simp [x, y, lam, pow_succ]; ring) (by simp [x, y, lam])
  have hsuff : IsSufficientDecreaseSeq 2 8 f x := by
    rw [isSufficientDecreaseSeq_iff]
    refine ⟨by norm_num, fun k ↦ ⟨hsteep_ne_top (x k), ?_⟩⟩
    rw [hsteepReal, hx_norm k, show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two]
    dsimp only [f]
    rw [hx_norm (k + 1), hx_norm k, pow_succ (1 / 2 : ℝ) k]
    have hpow_sq : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := sq_nonneg _
    nlinarith [show ((1 / 2 : ℝ) ^ k * (1 / 2)) ^ 2 - ((1 / 2 : ℝ) ^ k) ^ 2 =
      -(3 / 4) * ((1 / 2 : ℝ) ^ k) ^ 2 by ring,
      show -(1 / (8 : ℝ)) * (2 * (1 / 2 : ℝ) ^ k) ^ 2 = -(1 / 2) * ((1 / 2 : ℝ) ^ k) ^ 2 by ring]
  have hPL : IsPolyakLojasiewiczOn U 2 1 f xStar := by
    rw [isPolyakLojasiewiczOn_iff]
    refine ⟨one_pos, fun v _ ↦ ?_⟩
    rw [hsteep v, show (2 : ℝ) / (2 - 1) = 2 by norm_num, ennreal_ofReal_rpow_two (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfxStar : f xStar = 0 := by simp [f, xStar]
    rw [hfxStar, sub_zero, one_mul, mul_pow]
    dsimp only [f]
    nlinarith [sq_nonneg ‖v‖]
  have hstep : IsStepSquareBoundSeq 2 8 f x := by
    rw [isStepSquareBoundSeq_iff]
    refine ⟨by norm_num, fun k ↦ ?_⟩
    rw [hsteep (x k), hx_norm k, show (2 : ℝ) / (2 - 1) = 2 by norm_num,
      ennreal_ofReal_rpow_two (by positivity),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 8)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdist_sq : dist (x k) (x (k + 1)) ^ 2 = ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
      rw [dist_eq_norm]
      have hx_sub : x k - x (k + 1) = ((1 / 2 : ℝ) ^ (k + 1)) • WithLp.toLp 2 ![1, 0] := by
        refine euc2_ext (by simp [x, pow_succ]; ring) (by simp [x])
      rw [hx_sub, norm_smul, Real.norm_of_nonneg (by positivity),
        show (WithLp.toLp 2 ![1, 0]) = x 0 by simp [x], hx0_norm, mul_one]
    rw [hdist_sq, pow_succ (1 / 2 : ℝ) k]
    have hpow_sq : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := sq_nonneg _
    nlinarith [show ((1 / 2 : ℝ) ^ k * (1 / 2)) ^ 2 = 1 / 4 * ((1 / 2 : ℝ) ^ k) ^ 2 by ring,
      show 1 / (8 : ℝ) * (2 * (1 / 2 : ℝ) ^ k) ^ 2 = 1 / 2 * ((1 / 2 : ℝ) ^ k) ^ 2 by ring]
  have hstab : IsStableBDSeq 2 8 f x := isStepSquareBoundSeq_iff_isStableBDSeq.1 hstep
  exact ⟨inferInstance, inferInstance, hU_cvx, hU_closed, hx0_mem, hbd, hxStar_mem, hlev,
    hf_scvx, hlip, hsuff, hPL, hstep, hstab, ⟨by norm_num, by norm_num⟩⟩

end Corollary314AndTheorem12

end Papers.arxiv_2607_20677

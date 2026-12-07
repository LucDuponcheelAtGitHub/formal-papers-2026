module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Job Feldbrugge, Christopher
   J. Howls, "Which Saddles Contribute? The South-East Rule for Multidimensional Integrals",
   arXiv:2606.28271 (v2), https://arxiv.org/abs/2606.28271. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28271.Defs
public import Papers.arxiv_2606_28271.ThimbleFlow
public import Papers.arxiv_2606_28271.SouthEastRule
public import Papers.arxiv_2606_28271.CatastropheSeriesAndWick
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Topology.Order.IntermediateValue

/-!
# Cusp ($A_3$) Unfolding and Global-Minimum Counterexample

This module formalizes Section 6.1 (the cusp $A_3$ catastrophe unfolding, fold caustic degeneracy,
Stokes-curve Borel alignment, Region 1/2/3 critical-point structure, and the global-minimum
non-adjacency counterexample) of `arXiv:2606.28271v2` under standard Lean axioms.

## Main declarations

- **Cusp ($A_3$) unfolding and global-minimum counterexample**: `cuspFoldCaustic`,
  `cuspStokesCurve`, `cuspPhaseReal`, `cuspPhaseReal_ge`, `bddBelow_range_cuspPhaseReal`,
  `cusp_cubic_factorization_of_root`, `existsUnique_cusp_real_root`, `cuspRealRoot`,
  `cuspComplexRoots`, `cusp_critical_factorization_and_borel_im`,
  `cusp_stokesCurve_borel_alignment`, `cusp_region2_vs_region3_southEast_flip`,
  `cusp_region1_three_real_saddles`, `southEastRule_cusp_region3_global_min_counterexample`,
  `exists_cusp_region3_global_min_counterexample`,
  `cuspFoldCaustic_iff_exists_degenerate_saddle`,
  `cusp_single_real_root_and_conjugate_pair_of_pos`, and
  `cusp_one_zero_real_root_and_conjugate_pair`.

## Source correspondence

- Section VI and Figure 10 (`main.tex` lines 941--1066).
-/

public section

namespace Papers.arxiv_2606_28271

open Filter MeasureTheory Set WithLp
open scoped Topology

noncomputable section

/-! ### Private Calculus and Borel-Graph Helpers -/

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  rintro ⟨_ | _ | _ | i, hi⟩; exacts [h0, h1, h2, by omega]

private lemma fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  rintro ⟨_ | _ | _ | _ | i, hi⟩; exacts [h0, h1, h2, h3, by omega]

private lemma ofReal_add_I_mul_re (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).re = a := by simp
private lemma ofReal_add_I_mul_im (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by simp
private lemma ofReal_sub_I_mul_re (a b : ℝ) : ((a : ℂ) - Complex.I * (b : ℂ)).re = a := by simp
private lemma ofReal_sub_I_mul_im (a b : ℝ) : ((a : ℂ) - Complex.I * (b : ℂ)).im = -b := by simp

private lemma isStrictSouthEast_of_lt {z w : ℂ} (hre : z.re < w.re) (him : w.im < z.im) :
    IsStrictSouthEast z w := by
  rw [isStrictSouthEast_iff, Complex.sub_re, Complex.sub_im]
  exact ⟨sub_pos.mpr hre, sub_neg.mpr him⟩

private lemma not_isStrictSouthEast_of_re_ge {z w : ℂ} (hre : w.re ≤ z.re) :
    ¬ IsStrictSouthEast z w := fun h ↦ by have := h.1; rw [Complex.sub_re] at this; linarith

private lemma not_isStrictSouthEast_of_im_le {z w : ℂ} (him : z.im ≤ w.im) :
    ¬ IsStrictSouthEast z w := fun h ↦ by have := h.2; rw [Complex.sub_im] at this; linarith

private lemma exists_root_Ioo_of_neg_pos {P : ℝ → ℝ} (hcont : Continuous P) {a b : ℝ}
    (hab : a ≤ b) (ha : P a < 0) (hb : 0 < P b) : ∃ r, a < r ∧ r < b ∧ P r = 0 := by
  obtain ⟨r, ⟨har, hrb⟩, hr⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨r, lt_of_le_of_ne har fun h ↦ by rw [← h] at hr; linarith,
    lt_of_le_of_ne hrb fun h ↦ by rw [h] at hr; linarith, hr⟩

private lemma exists_root_Ioo_of_pos_neg {P : ℝ → ℝ} (hcont : Continuous P) {a b : ℝ}
    (hab : a ≤ b) (ha : 0 < P a) (hb : P b < 0) : ∃ r, a < r ∧ r < b ∧ P r = 0 := by
  obtain ⟨r, har, hrb, hr⟩ :=
    exists_root_Ioo_of_neg_pos hcont.neg hab (neg_lt_zero.mpr ha) (neg_pos.mpr hb)
  exact ⟨r, har, hrb, neg_eq_zero.mp hr⟩

private lemma foldl_stokesAngleJump_closed_zero {I : Type*} [Fintype I] (t : I → ℂ)
    (K : I → I → ℤ) {Z : Set I}
    (hcl : ∀ j k : I, k ∈ Z → IsAdjacentStokes K j k → IsStrictSouthEast (t j) (t k) → j ∈ Z) :
    ∀ (A : List ℝ) {n : I → ℤ}, (∀ i ∈ Z, n i = 0) →
      (∀ i ∈ Z, A.foldl (fun m θ ↦ stokesAngleJump t K θ m) n i = 0) ∧
        (∀ k : I, (∀ j : I, IsAdjacentStokes K j k → IsStrictSouthEast (t j) (t k) → j ∈ Z) →
          A.foldl (fun m θ ↦ stokesAngleJump t K θ m) n k = n k)
  | [], _, hn => ⟨hn, fun _ _ ↦ rfl⟩
  | θ :: A', n, hn => by
      classical
      have hfix : ∀ k : I,
          (∀ j : I, IsAdjacentStokes K j k → IsStrictSouthEast (t j) (t k) → j ∈ Z) →
          stokesAngleJump t K θ n k = n k := fun k hk ↦ by
        rw [stokesAngleJump_apply, Finset.sum_filter, Finset.sum_eq_zero fun j _ ↦ by
          split_ifs with h
          · simp [hn j (hk j h.1 h.2.1)]
          · rfl, add_zero]
      rcases foldl_stokesAngleJump_closed_zero t K hcl A'
        (fun i hi ↦ (hfix i (hcl · i hi)).trans (hn i hi)) with ⟨hz', hfix'⟩
      exact ⟨hz', fun k hk ↦ (hfix' k hk).trans (hfix k hk)⟩

private lemma southEastRule_zero_on_closed {I : Type*} [Fintype I] (t : I → ℂ)
    (K : I → I → ℤ) (n₀ : I → ℤ) {Z : Set I}
    (hcl : ∀ j k : I, k ∈ Z → IsAdjacentStokes K j k → IsStrictSouthEast (t j) (t k) → j ∈ Z)
    (hn : ∀ i ∈ Z, n₀ i = 0) : ∀ i ∈ Z, southEastRule t K n₀ i = 0 := by
  classical
  rw [southEastRule_def]; exact (foldl_stokesAngleJump_closed_zero t K hcl _ hn).1

private lemma southEastRule_fin3_standard {t : Fin 3 → ℂ} {K : Fin 3 → Fin 3 → ℤ}
    (ht0_re : (t 0).re = 0) (ht1_re : (t 1).re < 0) (ht2_re : 0 < (t 2).re)
    (ht12_im : (t 1).im = (t 2).im) (ht20_im : (t 2).im < (t 0).im) (hK02 : K 0 2 ≠ 0) :
    let n₀ : Fin 3 → ℤ := ![1, 0, 0]
    activeStokesAngles t K = {-borelEdgeSlope (t 0) (t 2)} ∧
      southEastRule t K n₀ 0 = 1 ∧ southEastRule t K n₀ 1 = 0 ∧
      southEastRule t K n₀ 2 = K 0 2 ∧
      {j : Fin 3 | IsRelevantWeight (southEastRule t K n₀ j)} = {0, 2} := by
  classical
  intro n₀
  have hse02 : IsStrictSouthEast (t 0) (t 2) := isStrictSouthEast_of_lt (by linarith) ht20_im
  have honly : ∀ j k : Fin 3, IsStrictSouthEast (t j) (t k) → j = 0 ∧ k = 2 := by
    intro j k hse; revert j k hse
    refine fin3_forall
      (fin3_forall (fun h ↦ absurd h (not_isStrictSouthEast_self _))
        (fun h ↦ absurd h (not_isStrictSouthEast_of_re_ge (by linarith)))
        (fun _ ↦ ⟨rfl, rfl⟩))
      (fin3_forall (fun h ↦ absurd h (not_isStrictSouthEast_of_im_le (by linarith)))
        (fun h ↦ absurd h (not_isStrictSouthEast_self _))
        (fun h ↦ absurd h (not_isStrictSouthEast_of_im_le (by linarith))))
      (fin3_forall (fun h ↦ absurd h (not_isStrictSouthEast_of_re_ge (by linarith)))
        (fun h ↦ absurd h (not_isStrictSouthEast_of_re_ge (by linarith)))
        (fun h ↦ absurd h (not_isStrictSouthEast_self _)))
  have hang : activeStokesAngles t K = {-borelEdgeSlope (t 0) (t 2)} := by
    ext θ; rw [mem_activeStokesAngles_iff, Finset.mem_singleton]
    exact ⟨fun ⟨j, k, _, hse, hθ⟩ ↦ by rcases honly j k hse with ⟨rfl, rfl⟩; exact hθ.symm,
      fun hθ ↦ ⟨0, 2, hK02, hse02, hθ.symm⟩⟩
  have hseed : ∀ j : Fin 3, n₀ j ≠ 0 → (t j).re = 0 :=
    fin3_forall (fun _ ↦ ht0_re) (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h)
  have hr0 : southEastRule t K n₀ 0 = 1 := southEastRule_real_saddle_eq hseed ht0_re
  have hr1 : southEastRule t K n₀ 1 = 0 := southEastRule_left_half_plane_eq_zero hseed ht1_re
  have hr2 : southEastRule t K n₀ 2 = K 0 2 := by
    rw [southEastRule_singleton_angle hang n₀, stokesAngleJump_apply, Finset.sum_filter,
      Fin.sum_univ_three]
    have h01 : n₀ 0 = 1 := rfl; have h10 : n₀ 1 = 0 := rfl; have h20 : n₀ 2 = 0 := rfl
    simp only [h01, h10, h20, one_mul, zero_mul, ite_self, add_zero, zero_add]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hK02, hse02, (neg_neg _).symm⟩ h]
  refine ⟨hang, hr0, hr1, hr2, ?_⟩
  ext j; change IsRelevantWeight (southEastRule t K n₀ j) ↔ j ∈ ({0, 2} : Set (Fin 3))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, isRelevantWeight_iff]
  revert j; refine fin3_forall ?_ ?_ ?_ <;> simp [hr0, hr1, hr2, hK02]

private lemma isHolomorphicCriticalPoint_catastropheA3_toLp {x y u : ℂ}
    (h : 4 * u ^ 3 + 2 * y * u + x = 0) :
    IsHolomorphicCriticalPoint (catastropheA3 x y) (toLp 2 fun _ ↦ u) := by
  rw [isHolomorphicCriticalPoint_catastropheA3_iff]; exact h

private lemma isHolomorphicCriticalPoint_catastropheA3_real {x y u : ℝ}
    (h : 4 * u ^ 3 + 2 * y * u + x = 0) :
    IsHolomorphicCriticalPoint (catastropheA3 (x : ℂ) (y : ℂ))
      (realToComplex 1 (toLp 2 fun _ ↦ u)) := by
  rw [isHolomorphicCriticalPoint_catastropheA3_iff, realToComplex_apply]
  have hc := congrArg (Complex.ofReal : ℝ → ℂ) h; push_cast at hc; exact hc

private lemma borelValue_catastropheA3_real (x y u : ℝ) :
    (borelValue (catastropheA3 (x : ℂ) (y : ℂ))
      (realToComplex 1 (toLp 2 fun _ ↦ u))).re = 0 ∧
    (borelValue (catastropheA3 (x : ℂ) (y : ℂ))
      (realToComplex 1 (toLp 2 fun _ ↦ u))).im = -(u ^ 4 + y * u ^ 2 + x * u) := by
  simp [borelValue_re, borelValue_im, catastropheA3_apply, realToComplex_apply,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add]

/-! ### 1. Cusp ($A_3$) Unfolding, Caustic/Stokes Curves, and Global-Minimum Counterexample -/

/-- Fold caustic curve $27 x^2 + 8 y^3 = 0$ of the cusp ($A_3$) catastrophe unfolding. -/
def cuspFoldCaustic (x y : ℝ) : Prop := 27 * x ^ 2 + 8 * y ^ 3 = 0

/-- Definitional unfolding of `cuspFoldCaustic`. -/
theorem cuspFoldCaustic_def (x y : ℝ) : cuspFoldCaustic x y ↔ 27 * x ^ 2 + 8 * y ^ 3 = 0 := by rfl

/-- Characterization of `cuspFoldCaustic` in `simp`-normal form. -/
@[simp, grind =]
theorem cuspFoldCaustic_iff {x y : ℝ} : cuspFoldCaustic x y ↔ 27 * x ^ 2 + 8 * y ^ 3 = 0 := by rfl

/-- Stokes curve $y > 0 \wedge 27 x^2 = (10 + 6 \sqrt{3}) y^3$ of the cusp ($A_3$) unfolding. -/
def cuspStokesCurve (x y : ℝ) : Prop := 0 < y ∧ 27 * x ^ 2 = (10 + 6 * Real.sqrt 3) * y ^ 3

/-- Definitional unfolding of `cuspStokesCurve`. -/
theorem cuspStokesCurve_def (x y : ℝ) :
    cuspStokesCurve x y ↔ 0 < y ∧ 27 * x ^ 2 = (10 + 6 * Real.sqrt 3) * y ^ 3 := by rfl

/-- Characterization of `cuspStokesCurve` in `grind` form. -/
@[grind =]
theorem cuspStokesCurve_iff {x y : ℝ} :
    cuspStokesCurve x y ↔ 0 < y ∧ 27 * x ^ 2 = (10 + 6 * Real.sqrt 3) * y ^ 3 := by rfl

/-- Real-axis cusp ($A_3$) phase $f(u) = u^4 + y u^2 + x u$. -/
def cuspPhaseReal (x y u : ℝ) : ℝ := u ^ 4 + y * u ^ 2 + x * u

/-- Unapplied definitional form of `cuspPhaseReal`. -/
theorem cuspPhaseReal_def (x y : ℝ) :
    cuspPhaseReal x y = fun u ↦ u ^ 4 + y * u ^ 2 + x * u := by rfl

/-- Pointwise evaluation of `cuspPhaseReal`. -/
@[simp, grind =]
theorem cuspPhaseReal_apply (x y u : ℝ) : cuspPhaseReal x y u = u ^ 4 + y * u ^ 2 + x * u := by rfl

/-- Explicit global lower bound on `cuspPhaseReal x y` over $\mathbb{R}$. -/
theorem cuspPhaseReal_ge (x y u : ℝ) :
    -(y ^ 2 / 2 + 1 / 8 + x ^ 2 / 2) ≤ cuspPhaseReal x y u := by
  rw [cuspPhaseReal_apply]
  linarith [show 0 ≤ (1 / 2) * (u ^ 2 + y) ^ 2 + (1 / 2) * (u ^ 2 - 1 / 2) ^ 2 +
    (1 / 2) * (u + x) ^ 2 by positivity]

/-- For all $x, y \in \mathbb{R}$, `cuspPhaseReal x y` is bounded below on $\mathbb{R}$. -/
theorem bddBelow_range_cuspPhaseReal (x y : ℝ) : BddBelow (Set.range (cuspPhaseReal x y)) :=
  ⟨-(y ^ 2 / 2 + 1 / 8 + x ^ 2 / 2), by rintro _ ⟨u, rfl⟩; exact cuspPhaseReal_ge x y u⟩

/-- Exact cubic factorization of $4 u^3 + 2 y u + x$ around any root $u_1$. -/
theorem cusp_cubic_factorization_of_root {x y u₁ : ℂ} (hroot : 4 * u₁ ^ 3 + 2 * y * u₁ + x = 0)
    (u : ℂ) :
    4 * u ^ 3 + 2 * y * u + x = 4 * (u - u₁) * (u ^ 2 + u₁ * u + (u₁ ^ 2 + y / 2)) := by
  linear_combination hroot

/-- For $y > 0$ and any $x \in \mathbb{R}$, $4 u^3 + 2 y u + x = 0$ has a unique real root $u_1$. -/
theorem existsUnique_cusp_real_root (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ∃! u : ℝ, 4 * u ^ 3 + 2 * y * u + x = 0 := by
  let P : ℝ → ℝ := fun u ↦ 4 * u ^ 3 + 2 * y * u + x
  have hmono : StrictMono P := fun u v hlt ↦ by
    have hq : 0 < 4 * (v ^ 2 + v * u + u ^ 2) + 2 * y := by
      linarith [show 0 ≤ (v + u / 2) ^ 2 + 3 / 4 * u ^ 2 by positivity]
    linarith [mul_pos (sub_pos.mpr hlt) hq,
      show P v - P u = (v - u) * (4 * (v ^ 2 + v * u + u ^ 2) + 2 * y) by dsimp [P]; ring]
  let R : ℝ := |x| + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR3 : R ≤ R ^ 3 := by
    have h1 : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg x]
    nlinarith [sq_nonneg (R - 1)]
  have hPR : 0 < P R := by
    dsimp [P]; linarith [neg_abs_le x, hR3, show |x| ≤ R by dsimp [R]; linarith,
      show 0 < 2 * y * R by positivity]
  have hPnR : P (-R) < 0 := by
    dsimp [P]; linarith [le_abs_self x, hR3, show |x| ≤ R by dsimp [R]; linarith,
      show 0 < 2 * y * R by positivity]
  obtain ⟨u₁, _, hu₁⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
    (by dsimp [P]; fun_prop : Continuous P).continuousOn ⟨hPnR.le, hPR.le⟩
  exact ⟨u₁, hu₁, fun u hu ↦ hmono.injective (hu.trans hu₁.symm)⟩

/-- Unique real critical root $u_1(x, y)$ of the cusp unfolding for $y > 0$. -/
def cuspRealRoot (x : ℝ) {y : ℝ} (hy : 0 < y) : ℝ :=
  Classical.choose (existsUnique_cusp_real_root x hy).exists

private lemma cuspRealRoot_spec (x : ℝ) {y : ℝ} (hy : 0 < y) :
    4 * (cuspRealRoot x hy) ^ 3 + 2 * y * cuspRealRoot x hy + x = 0 :=
  Classical.choose_spec (existsUnique_cusp_real_root x hy).exists

private lemma cuspRealRoot_eq_of_root {x y u : ℝ} (hy : 0 < y)
    (hu : 4 * u ^ 3 + 2 * y * u + x = 0) : u = cuspRealRoot x hy :=
  (existsUnique_cusp_real_root x hy).unique hu (cuspRealRoot_spec x hy)

/-- Conjugate pair of complex critical roots $u_2, u_3$ of the cusp unfolding for $y > 0$. -/
def cuspComplexRoots (x : ℝ) {y : ℝ} (hy : 0 < y) : ℂ × ℂ :=
  let u₁ : ℝ := cuspRealRoot x hy
  let s : ℝ := Real.sqrt (3 * u₁ ^ 2 + 2 * y)
  (-((u₁ : ℂ) / 2) - Complex.I * ((s : ℝ) : ℂ) / 2,
   -((u₁ : ℂ) / 2) + Complex.I * ((s : ℝ) : ℂ) / 2)

/-- Definitional unfolding of `cuspComplexRoots`. -/
theorem cuspComplexRoots_def (x : ℝ) {y : ℝ} (hy : 0 < y) :
    cuspComplexRoots x hy =
      (-((cuspRealRoot x hy : ℂ) / 2) -
        Complex.I * ((Real.sqrt (3 * cuspRealRoot x hy ^ 2 + 2 * y) : ℝ) : ℂ) / 2,
       -((cuspRealRoot x hy : ℂ) / 2) +
        Complex.I * ((Real.sqrt (3 * cuspRealRoot x hy ^ 2 + 2 * y) : ℝ) : ℂ) / 2) := by rfl

private lemma cusp_val_at_complex_roots (x : ℝ) {y : ℝ} (hy : 0 < y) :
    let u₁ : ℝ := cuspRealRoot x hy
    let s : ℝ := Real.sqrt (3 * u₁ ^ 2 + 2 * y)
    catastropheA3Phase (x : ℂ) (y : ℂ) (cuspComplexRoots x hy).1 =
      (((3 / 2) * u₁ ^ 4 + (1 / 2) * y * u₁ ^ 2 - y ^ 2 / 4 : ℝ) : ℂ) -
        Complex.I * (((s * (-3 * u₁ ^ 3 - 2 * y * u₁) / 2 : ℝ) : ℂ)) ∧
    catastropheA3Phase (x : ℂ) (y : ℂ) (cuspComplexRoots x hy).2 =
      (((3 / 2) * u₁ ^ 4 + (1 / 2) * y * u₁ ^ 2 - y ^ 2 / 4 : ℝ) : ℂ) +
        Complex.I * (((s * (-3 * u₁ ^ 3 - 2 * y * u₁) / 2 : ℝ) : ℂ)) := by
  intro u₁ s
  have hx_c : (x : ℂ) = -4 * (u₁ : ℂ) ^ 3 - 2 * (y : ℂ) * (u₁ : ℂ) := by
    have h := congrArg (Complex.ofReal : ℝ → ℂ) (cuspRealRoot_spec x hy)
    push_cast at h; linear_combination h
  have hs2 : ((s : ℝ) : ℂ) ^ 2 = 3 * (u₁ : ℂ) ^ 2 + 2 * (y : ℂ) := by
    dsimp [s]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
  have hs3 : ((s : ℝ) : ℂ) ^ 3 = (s : ℂ) * (3 * (u₁ : ℂ) ^ 2 + 2 * (y : ℂ)) := by
    rw [pow_succ', hs2]
  have hs4 : ((s : ℝ) : ℂ) ^ 4 = (3 * (u₁ : ℂ) ^ 2 + 2 * (y : ℂ)) ^ 2 := by
    rw [(show ((s : ℝ) : ℂ) ^ 4 = (((s : ℝ) : ℂ) ^ 2) ^ 2 by ring), hs2]
  have h1 : (cuspComplexRoots x hy).1 = -((u₁ : ℂ) / 2) - Complex.I * (s : ℂ) / 2 := rfl
  have h2 : (cuspComplexRoots x hy).2 = -((u₁ : ℂ) / 2) + Complex.I * (s : ℂ) / 2 := rfl
  refine ⟨?_, ?_⟩
  · rw [hx_c, h1]; push_cast; simp only [catastropheA3Phase_apply]; ring_nf
    simp only [hs2, hs3, hs4, Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]; ring
  · rw [hx_c, h2]; push_cast; simp only [catastropheA3Phase_apply]; ring_nf
    simp only [hs2, hs3, hs4, Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]; ring

/-- Complete critical-point factorization and Borel imaginary-part identities for the cusp
unfolding with $y > 0$. -/
theorem cusp_critical_factorization_and_borel_im (x : ℝ) {y : ℝ} (hy : 0 < y) :
    let u₁ : ℝ := cuspRealRoot x hy
    let u₂ : ℂ := (cuspComplexRoots x hy).1
    let u₃ : ℂ := (cuspComplexRoots x hy).2
    let s₀ : EuclideanSpace ℂ (Fin 1) := realToComplex 1 (toLp 2 fun _ ↦ u₁)
    let s₁ : EuclideanSpace ℂ (Fin 1) := toLp 2 fun _ ↦ u₂
    let s₂ : EuclideanSpace ℂ (Fin 1) := toLp 2 fun _ ↦ u₃
    (∀ u : ℂ, 4 * u ^ 3 + 2 * (y : ℂ) * u + (x : ℂ) =
        4 * (u - (u₁ : ℂ)) * (u - u₂) * (u - u₃)) ∧
      IsHolomorphicCriticalPoint (catastropheA3 (x : ℂ) (y : ℂ)) s₀ ∧
      IsHolomorphicCriticalPoint (catastropheA3 (x : ℂ) (y : ℂ)) s₁ ∧
      IsHolomorphicCriticalPoint (catastropheA3 (x : ℂ) (y : ℂ)) s₂ ∧
      (borelValue (catastropheA3 (x : ℂ) (y : ℂ)) s₀).im = 3 * u₁ ^ 4 + y * u₁ ^ 2 ∧
      (borelValue (catastropheA3 (x : ℂ) (y : ℂ)) s₁).im =
        -(3 / 2) * u₁ ^ 4 - (1 / 2) * y * u₁ ^ 2 + y ^ 2 / 4 ∧
      (borelValue (catastropheA3 (x : ℂ) (y : ℂ)) s₂).im =
        -(3 / 2) * u₁ ^ 4 - (1 / 2) * y * u₁ ^ 2 + y ^ 2 / 4 := by
  intro u₁ u₂ u₃ s₀ s₁ s₂
  have hspec := cuspRealRoot_spec x hy
  have hspec_c : 4 * (u₁ : ℂ) ^ 3 + 2 * (y : ℂ) * (u₁ : ℂ) + (x : ℂ) = 0 := by
    have h := congrArg (Complex.ofReal : ℝ → ℂ) hspec; push_cast at h; exact h
  have hsq : ((Real.sqrt (3 * u₁ ^ 2 + 2 * y) : ℝ) : ℂ) ^ 2 =
      3 * (u₁ : ℂ) ^ 2 + 2 * (y : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
  have hu2_eq : u₂ =
      -((u₁ : ℂ) / 2) - Complex.I * ((Real.sqrt (3 * u₁ ^ 2 + 2 * y) : ℝ) : ℂ) / 2 := rfl
  have hu3_eq : u₃ =
      -((u₁ : ℂ) / 2) + Complex.I * ((Real.sqrt (3 * u₁ ^ 2 + 2 * y) : ℝ) : ℂ) / 2 := rfl
  have hfac_aux (r : ℂ) (hr : r ^ 2 = 3 * (u₁ : ℂ) ^ 2 + 2 * (y : ℂ)) (u : ℂ) :
      4 * (u - (u₁ : ℂ)) * (u ^ 2 + (u₁ : ℂ) * u + ((u₁ : ℂ) ^ 2 + (y : ℂ) / 2)) =
        4 * (u - (u₁ : ℂ)) * (u - (-((u₁ : ℂ) / 2) - Complex.I * r / 2)) *
          (u - (-((u₁ : ℂ) / 2) + Complex.I * r / 2)) := by
    ring_nf; simp only [hr, Complex.I_sq]; ring
  have hfac : ∀ u : ℂ, 4 * u ^ 3 + 2 * (y : ℂ) * u + (x : ℂ) =
      4 * (u - (u₁ : ℂ)) * (u - u₂) * (u - u₃) := fun u ↦ by
    rw [cusp_cubic_factorization_of_root hspec_c u, hu2_eq, hu3_eq]
    exact hfac_aux _ hsq u
  have hv := cusp_val_at_complex_roots x hy
  refine ⟨hfac, isHolomorphicCriticalPoint_catastropheA3_real hspec,
    isHolomorphicCriticalPoint_catastropheA3_toLp (by simp [hfac]),
    isHolomorphicCriticalPoint_catastropheA3_toLp (by simp [hfac]), ?_, ?_, ?_⟩
  · rw [(borelValue_catastropheA3_real x y u₁).2,
      show x = -4 * u₁ ^ 3 - 2 * y * u₁ by linarith]; ring
  · dsimp [s₁, u₂]; rw [borelValue_im, catastropheA3_apply, ← catastropheA3Phase_apply, hv.1,
      ofReal_sub_I_mul_re]; ring
  · dsimp [s₂, u₃]; rw [borelValue_im, catastropheA3_apply, ← catastropheA3Phase_apply, hv.2,
      ofReal_add_I_mul_re]; ring

private lemma cusp_stokes_poly_id (y : ℝ) :
    let z₀ : ℝ := (Real.sqrt 3 - 1) * y / 6
    108 * z₀ * (2 * z₀ + y) ^ 2 = (10 + 6 * Real.sqrt 3) * y ^ 3 := by
  intro z₀
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcub3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ', hsq3]; ring
  dsimp [z₀]; ring_nf; simp only [hsq3, hcub3]; ring

/-- **Exact Cusp Stokes Theorem**: along `cuspStokesCurve x y`, taking
$u_1 = -\mathrm{sign}(x)\sqrt{(\sqrt{3} - 1)y / 6}$ and its conjugate pair $u_{2, 3}$, all three
critical points solve $4 u^3 + 2 y u + x = 0$ and align horizontally in the Borel plane at
$\mathrm{Im}(t(u_1)) = \mathrm{Im}(t(u_2)) = \mathrm{Im}(t(u_3)) = y^2 / 6$. -/
theorem cusp_stokesCurve_borel_alignment {x y : ℝ} (hcurve : cuspStokesCurve x y) :
    let hy : 0 < y := (cuspStokesCurve_iff.mp hcurve).1
    let sgn : ℝ := if 0 ≤ x then 1 else -1
    let u₁ : ℝ := -sgn * Real.sqrt ((Real.sqrt 3 - 1) * y / 6)
    let u₂ : ℂ := (cuspComplexRoots x hy).1
    let u₃ : ℂ := (cuspComplexRoots x hy).2
    let s₀ : EuclideanSpace ℂ (Fin 1) := realToComplex 1 (toLp 2 fun _ ↦ u₁)
    let s₁ : EuclideanSpace ℂ (Fin 1) := toLp 2 fun _ ↦ u₂
    let s₂ : EuclideanSpace ℂ (Fin 1) := toLp 2 fun _ ↦ u₃
    cuspRealRoot x hy = u₁ ∧
      IsHolomorphicCriticalPoint (catastropheA3 (x : ℂ) (y : ℂ)) s₀ ∧
      IsHolomorphicCriticalPoint (catastropheA3 (x : ℂ) (y : ℂ)) s₁ ∧
      IsHolomorphicCriticalPoint (catastropheA3 (x : ℂ) (y : ℂ)) s₂ ∧
      (borelValue (catastropheA3 (x : ℂ) (y : ℂ)) s₀).im = y ^ 2 / 6 ∧
      (borelValue (catastropheA3 (x : ℂ) (y : ℂ)) s₁).im = y ^ 2 / 6 ∧
      (borelValue (catastropheA3 (x : ℂ) (y : ℂ)) s₂).im = y ^ 2 / 6 := by
  intro hy sgn u₁ u₂ u₃ s₀ s₁ s₂
  have hsqrt3_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let r : ℝ := Real.sqrt ((Real.sqrt 3 - 1) * y / 6)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = (Real.sqrt 3 - 1) * y / 6 := Real.sq_sqrt (by positivity)
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_cub : sgn ^ 3 = sgn := by rw [pow_succ', hsgn_sq, mul_one]
  have hsgn_abs : sgn * |x| = x := by
    dsimp [sgn]; split_ifs with hx
    · rw [one_mul, abs_of_nonneg hx]
    · rw [abs_of_neg (not_le.mp hx)]; ring
  have hcub_sq : 27 * (4 * r ^ 3 + 2 * y * r) ^ 2 = 27 * x ^ 2 := by
    rw [(cuspStokesCurve_iff.mp hcurve).2,
      show 27 * (4 * r ^ 3 + 2 * y * r) ^ 2 = 108 * r ^ 2 * (2 * r ^ 2 + y) ^ 2 by ring,
      hr_sq]; exact cusp_stokes_poly_id y
  have hx_abs : |x| = 4 * r ^ 3 + 2 * y * r :=
    (sq_eq_sq₀ (abs_nonneg x) (by positivity)).mp (by rw [sq_abs]; linarith)
  have hu₁_canon : cuspRealRoot x hy = u₁ := (cuspRealRoot_eq_of_root hy (by
    rw [show u₁ = -sgn * r from rfl, ← hsgn_abs, hx_abs]; ring_nf; simp only [hsgn_cub]; ring)).symm
  have hu₁_sq : (cuspRealRoot x hy) ^ 2 = (Real.sqrt 3 - 1) * y / 6 := by
    rw [hu₁_canon]; dsimp [u₁, r]; rw [mul_pow, neg_sq, hsgn_sq, one_mul, hr_sq]
  have him_val : 3 * (cuspRealRoot x hy) ^ 4 + y * (cuspRealRoot x hy) ^ 2 = y ^ 2 / 6 := by
    rw [show (cuspRealRoot x hy) ^ 4 = ((cuspRealRoot x hy) ^ 2) ^ 2 by ring, hu₁_sq]
    ring_nf; simp only [hsq3]; ring
  rcases cusp_critical_factorization_and_borel_im x hy with ⟨_, hc₀, hc₁, hc₂, him₀, him₁, him₂⟩
  rw [show (realToComplex 1 (toLp 2 fun _ ↦ cuspRealRoot x hy)) = s₀ by rw [hu₁_canon]] at hc₀ him₀
  exact ⟨hu₁_canon, hc₀, hc₁, hc₂, him₀.trans him_val,
    him₁.trans (by linarith), him₂.trans (by linarith)⟩

/-- **Region 2 vs. Region 3 South-East Flip**: for $y > 0$ and $x > 0$, crossing the cusp Stokes
curve $27 x^2 = (10 + 6\sqrt{3}) y^3$ flips the Borel height ordering between $t(s_0)$ and $t(s_2)$
and changes the `southEastRule` relevant saddle set between `{0, 2}` (Region 2) and `{0}`
(Region 3). -/
theorem cusp_region2_vs_region3_southEast_flip {x y : ℝ} (hy : 0 < y) (hx : 0 < x)
    {K : Fin 3 → Fin 3 → ℤ} (hK02 : K 0 2 ≠ 0) :
    let u₁ : ℝ := cuspRealRoot x hy
    let s : Fin 3 → EuclideanSpace ℂ (Fin 1) :=
      ![realToComplex 1 (toLp 2 fun _ ↦ u₁),
        toLp 2 fun _ ↦ (cuspComplexRoots x hy).1,
        toLp 2 fun _ ↦ (cuspComplexRoots x hy).2]
    let t : Fin 3 → ℂ := fun j ↦ borelValue (catastropheA3 (x : ℂ) (y : ℂ)) (s j)
    let n₀ : Fin 3 → ℤ := ![1, 0, 0]
    ((10 + 6 * Real.sqrt 3) * y ^ 3 < 27 * x ^ 2 →
        (t 2).im < (t 0).im ∧ IsStrictSouthEast (t 0) (t 2) ∧
          {j : Fin 3 | IsRelevantWeight (southEastRule t K n₀ j)} = {0, 2}) ∧
      (27 * x ^ 2 < (10 + 6 * Real.sqrt 3) * y ^ 3 →
        (t 0).im < (t 2).im ∧ ¬ IsStrictSouthEast (t 0) (t 2) ∧
          {j : Fin 3 | IsRelevantWeight (southEastRule t K n₀ j)} = {0}) := by
  intro u₁ s t n₀
  have hspec := cuspRealRoot_spec x hy
  have hu₁_neg : u₁ < 0 := by
    by_contra hge; have := not_lt.mp hge
    linarith [show 0 < 4 * u₁ ^ 3 + 2 * y * u₁ + x by positivity]
  have h27x2 : 27 * x ^ 2 = 108 * u₁ ^ 2 * (2 * u₁ ^ 2 + y) ^ 2 := by
    rw [show x = -4 * u₁ ^ 3 - 2 * y * u₁ by linarith]; ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let z₀ : ℝ := (Real.sqrt 3 - 1) * y / 6
  have hz₀_pos : 0 < z₀ := by dsimp [z₀]; positivity
  have h27_z₀ : 108 * z₀ * (2 * z₀ + y) ^ 2 = (10 + 6 * Real.sqrt 3) * y ^ 3 :=
    cusp_stokes_poly_id y
  have hprops := cusp_critical_factorization_and_borel_im x hy
  have hv := cusp_val_at_complex_roots x hy
  have ht0_re : (t 0).re = 0 := (borelValue_catastropheA3_real x y u₁).1
  have ht2_re : (t 2).re = Real.sqrt (3 * u₁ ^ 2 + 2 * y) * (-3 * u₁ ^ 3 - 2 * y * u₁) / 2 := by
    dsimp [t, s]; rw [borelValue_re, catastropheA3_apply, ← catastropheA3Phase_apply, hv.2,
      ofReal_add_I_mul_im]
  have ht1_re : (t 1).re = -(t 2).re := by
    rw [ht2_re]; dsimp [t, s]; rw [borelValue_re, catastropheA3_apply, ← catastropheA3Phase_apply,
      hv.1, ofReal_sub_I_mul_im]
  have ht2_re_pos : 0 < (t 2).re := by
    rw [ht2_re, show -3 * u₁ ^ 3 - 2 * y * u₁ = (-u₁) * (3 * u₁ ^ 2 + 2 * y) by ring]
    have : 0 < (-u₁) * (3 * u₁ ^ 2 + 2 * y) := mul_pos (neg_pos.mpr hu₁_neg) (by positivity)
    positivity
  have hdiff_im : (t 0).im - (t 2).im =
      (9 / 2) * (u₁ ^ 2 - z₀) * (u₁ ^ 2 + (Real.sqrt 3 + 1) * y / 6) := by
    dsimp [t, s]
    rw [hprops.2.2.2.2.1, hprops.2.2.2.2.2.2]; dsimp [z₀]; ring_nf; simp only [hsq3]; ring
  have hfac_pos : 0 < u₁ ^ 2 + (Real.sqrt 3 + 1) * y / 6 := by positivity
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
  · have hu_gt : z₀ < u₁ ^ 2 := by
      by_contra hle; have h1 : u₁ ^ 2 ≤ z₀ := not_lt.mp hle
      have h2 : 108 * u₁ ^ 2 * (2 * u₁ ^ 2 + y) ^ 2 ≤ 108 * z₀ * (2 * z₀ + y) ^ 2 := by gcongr
      linarith [h27x2, h27_z₀]
    have him_lt : (t 2).im < (t 0).im := by
      linarith [show 0 < (t 0).im - (t 2).im by rw [hdiff_im]; nlinarith]
    exact ⟨him_lt, isStrictSouthEast_of_lt (by linarith) him_lt,
      (southEastRule_fin3_standard ht0_re (by linarith) ht2_re_pos
        (hprops.2.2.2.2.2.1.trans hprops.2.2.2.2.2.2.symm) him_lt hK02).2.2.2.2⟩
  · have hu_lt : u₁ ^ 2 < z₀ := by
      by_contra hge; have h1 : z₀ ≤ u₁ ^ 2 := not_lt.mp hge
      have h2 : 108 * z₀ * (2 * z₀ + y) ^ 2 ≤ 108 * u₁ ^ 2 * (2 * u₁ ^ 2 + y) ^ 2 := by gcongr
      linarith [h27x2, h27_z₀]
    have him_gt : (t 0).im < (t 2).im := by
      linarith [show (t 0).im - (t 2).im < 0 by
        rw [hdiff_im]; exact mul_neg_of_neg_of_pos (by nlinarith) hfac_pos]
    have hseed : ∀ j : Fin 3, n₀ j ≠ 0 → (t j).re = 0 :=
      fin3_forall (fun _ ↦ ht0_re) (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h)
    have hr0 : southEastRule t K n₀ 0 = 1 := southEastRule_real_saddle_eq hseed ht0_re
    have hr1 : southEastRule t K n₀ 1 = 0 :=
      southEastRule_left_half_plane_eq_zero hseed (by linarith)
    have hr2 : southEastRule t K n₀ 2 = 0 := southEastRule_eq_zero_of_im_ge rfl
      (fin3_forall (fun _ ↦ him_gt.le) (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h))
    refine ⟨him_gt, not_isStrictSouthEast_of_im_le him_gt.le, ?_⟩
    ext j; change IsRelevantWeight (southEastRule t K n₀ j) ↔ j ∈ ({0} : Set (Fin 3))
    simp only [Set.mem_singleton_iff, isRelevantWeight_iff]
    revert j; refine fin3_forall ?_ ?_ ?_ <;> simp [hr0, hr1, hr2]

/-- **Region 1 Theorem (`27 x^2 + 8 y^3 < 0`)**: inside the fold caustic, $y < 0$, the cusp phase
is bounded below on $\mathbb{R}$, there exist three strictly ordered real critical points
$r_0 < r_1 < r_2$ of `catastropheA3 (x : ℂ) (y : ℂ)`, and `southEastRule` preserves all three. -/
theorem cusp_region1_three_real_saddles {x y : ℝ} (hreg1 : 27 * x ^ 2 + 8 * y ^ 3 < 0)
    (K : Fin 3 → Fin 3 → ℤ) :
    y < 0 ∧ BddBelow (Set.range (cuspPhaseReal x y)) ∧
      ∃ r : Fin 3 → ℝ, r 0 < r 1 ∧ r 1 < r 2 ∧
        (∀ j : Fin 3, IsHolomorphicCriticalPoint (catastropheA3 (x : ℂ) (y : ℂ))
          (realToComplex 1 (toLp 2 fun _ ↦ r j))) ∧
        {j : Fin 3 | IsRelevantWeight
          (southEastRule (fun j ↦ borelValue (catastropheA3 (x : ℂ) (y : ℂ))
            (realToComplex 1 (toLp 2 fun _ ↦ r j))) K ![1, 1, 1] j)} = Set.univ := by
  have hy_neg : y < 0 := by
    by_contra hge; have := not_lt.mp hge
    linarith [sq_nonneg x, show 0 ≤ 8 * y ^ 3 by positivity]
  let P : ℝ → ℝ := fun u ↦ 4 * u ^ 3 + 2 * y * u + x
  have hcont : Continuous P := by dsimp [P]; fun_prop
  let a : ℝ := Real.sqrt (-y / 6)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha_sq : a ^ 2 = -y / 6 := Real.sq_sqrt (by linarith)
  have hx_lt : |x| < 8 * a ^ 3 := by
    have hsq : |x| ^ 2 < (8 * a ^ 3) ^ 2 := by
      rw [sq_abs, show (8 * a ^ 3) ^ 2 = 64 * (a ^ 2) ^ 3 by ring, ha_sq]; linarith
    nlinarith [abs_nonneg x, show 0 < 8 * a ^ 3 by positivity]
  have hPa_neg : 0 < P (-a) := by
    have hid : P (-a) = 8 * a ^ 3 + x := by dsimp [P]; linear_combination -2 * a * (6 * ha_sq)
    linarith [neg_abs_le x]
  have hPa_pos : P a < 0 := by
    have hid : P a = -8 * a ^ 3 + x := by dsimp [P]; linear_combination 2 * a * (6 * ha_sq)
    linarith [le_abs_self x]
  let R : ℝ := |x| + (-y) + 2
  have ha_lt_R : a < R := by
    have ha_le : a ≤ (-y) / 6 + 1 := by nlinarith [sq_nonneg (a - 1)]
    dsimp [R]; linarith [abs_nonneg x]
  have hquad : 1 ≤ 4 * R ^ 2 + 2 * y := by dsimp [R]; nlinarith [abs_nonneg x]
  have hPR : 0 < P R := by
    rw [show P R = R * (4 * R ^ 2 + 2 * y) + x by dsimp [P]; ring]
    dsimp [R] at *; nlinarith [abs_nonneg x, neg_abs_le x]
  have hPnR : P (-R) < 0 := by
    rw [show P (-R) = -R * (4 * R ^ 2 + 2 * y) + x by dsimp [P]; ring]
    dsimp [R] at *; nlinarith [abs_nonneg x, le_abs_self x]
  obtain ⟨r₀, _, hr₀_lt, hr₀⟩ :=
    exists_root_Ioo_of_neg_pos hcont (by linarith : -R ≤ -a) hPnR hPa_neg
  obtain ⟨r₁, hr₁_gt, hr₁_lt, hr₁⟩ :=
    exists_root_Ioo_of_pos_neg hcont (by linarith : -a ≤ a) hPa_neg hPa_pos
  obtain ⟨r₂, hr₂_gt, _, hr₂⟩ :=
    exists_root_Ioo_of_neg_pos hcont (by linarith : a ≤ R) hPa_pos hPR
  let r : Fin 3 → ℝ := ![r₀, r₁, r₂]
  have hemp : activeStokesAngles (fun j : Fin 3 ↦ borelValue (catastropheA3 (x : ℂ) (y : ℂ))
      (realToComplex 1 (toLp 2 fun _ ↦ r j))) K = ∅ := by
    ext θ; simp only [mem_activeStokesAngles_iff, Finset.notMem_empty, iff_false]
    rintro ⟨i, j, _, hse, _⟩
    have hr := hse.1
    rw [Complex.sub_re, (borelValue_catastropheA3_real x y (r i)).1,
      (borelValue_catastropheA3_real x y (r j)).1, sub_self] at hr
    exact lt_irrefl 0 hr
  refine ⟨hy_neg, bddBelow_range_cuspPhaseReal x y, r,
    by change r₀ < r₁; linarith, by change r₁ < r₂; linarith,
    fin3_forall (isHolomorphicCriticalPoint_catastropheA3_real hr₀)
      (isHolomorphicCriticalPoint_catastropheA3_real hr₁)
      (isHolomorphicCriticalPoint_catastropheA3_real hr₂), ?_⟩
  rw [southEastRule_eq_n₀_of_empty hemp ![1, 1, 1]]
  ext j; change IsRelevantWeight (![1, 1, 1] j) ↔ j ∈ Set.univ
  simp only [Set.mem_univ, iff_true, isRelevantWeight_iff]
  revert j; refine fin3_forall ?_ ?_ ?_ <;> simp

/-- **Global-Minimum Non-Adjacency Counterexample (`main.tex` lines 1065--1066)**: adding a new
global minimum saddle `3` on the imaginary axis above `{0, 1, 2}` places saddle `2` strictly in
the green region (`0 < (t 2).re` and `(t 2).im < (t 3).im`), yet `southEastRule` still gives
weight `0` to saddle `2` when `K 3 2 = 0` (`¬ IsAdjacentStokes K 3 2`). -/
theorem southEastRule_cusp_region3_global_min_counterexample {t : Fin 4 → ℂ} {K : Fin 4 → Fin 4 → ℤ}
    {n₀ : Fin 4 → ℤ} (ht0_re : (t 0).re = 0) (ht3_re : (t 3).re = 0) (ht1_re : (t 1).re < 0)
    (ht2_re : 0 < (t 2).re) (ht02_im : (t 0).im < (t 2).im) (ht23_im : (t 2).im < (t 3).im)
    (hK32 : K 3 2 = 0) (hn1 : n₀ 1 = 0) (hn2 : n₀ 2 = 0) :
    IsStrictSouthEast (t 3) (t 2) ∧ 0 < (t 2).re ∧ (t 2).im < (t 3).im ∧
      ¬ IsAdjacentStokes K 3 2 ∧ southEastRule t K n₀ 2 = 0 := by
  let Z : Set (Fin 4) := {1, 2}
  have hZ_closed : ∀ j m : Fin 4, m ∈ Z → IsAdjacentStokes K j m →
      IsStrictSouthEast (t j) (t m) → j ∈ Z := by
    intro j m hm hadj hse; revert j
    refine fin4_forall ?_ ?_ ?_ ?_
    · rcases hm with rfl | rfl
      · exact fun _ hse ↦ absurd hse (not_isStrictSouthEast_of_re_ge (by linarith))
      · exact fun _ hse ↦ absurd hse (not_isStrictSouthEast_of_im_le ht02_im.le)
    · exact fun _ _ ↦ Or.inl rfl
    · exact fun _ _ ↦ Or.inr rfl
    · rcases hm with rfl | rfl
      · exact fun _ hse ↦ absurd hse (not_isStrictSouthEast_of_re_ge (by linarith))
      · exact fun hadj _ ↦ absurd hK32 (isAdjacentStokes_iff.mp hadj)
  exact ⟨isStrictSouthEast_of_lt (by linarith) ht23_im, ht2_re, ht23_im,
    by simp [isAdjacentStokes_iff, hK32],
    southEastRule_zero_on_closed t K n₀ hZ_closed
      (fun i hi ↦ by rcases hi with rfl | rfl <;> assumption) 2 (Or.inr rfl)⟩

/-- Concrete witness instantiating `southEastRule_cusp_region3_global_min_counterexample`. -/
theorem exists_cusp_region3_global_min_counterexample :
    ∃ (t : Fin 4 → ℂ) (K : Fin 4 → Fin 4 → ℤ) (n₀ : Fin 4 → ℤ),
      (t 0).re = 0 ∧ (t 3).re = 0 ∧ (t 1).re < 0 ∧ 0 < (t 2).re ∧
      (t 0).im < (t 2).im ∧ (t 2).im < (t 3).im ∧
      K 3 2 = 0 ∧ n₀ 1 = 0 ∧ n₀ 2 = 0 ∧
      IsStrictSouthEast (t 3) (t 2) ∧ southEastRule t K n₀ 2 = 0 := by
  let t : Fin 4 → ℂ := ![0, -1 + Complex.I, 1 + Complex.I, 2 * Complex.I]
  let K : Fin 4 → Fin 4 → ℤ := fun j k ↦
    if (j = 0 ∧ k = 1) ∨ (j = 0 ∧ k = 2) ∨ (j = 1 ∧ k = 2) then 1 else 0
  let n₀ : Fin 4 → ℤ := ![1, 0, 0, 1]
  have hc : (t 0).re = 0 ∧ (t 3).re = 0 ∧ (t 1).re < 0 ∧ 0 < (t 2).re ∧
      (t 0).im < (t 2).im ∧ (t 2).im < (t 3).im ∧ K 3 2 = 0 ∧ n₀ 1 = 0 ∧ n₀ 2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩ <;> norm_num [t]
  rcases hc with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have h := southEastRule_cusp_region3_global_min_counterexample h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨t, K, n₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h.1, h.2.2.2.2⟩

/-- **Cusp Fold-Caustic Degeneracy Equivalence (`main.tex` line 957, `fig:cusp_unfolding`)**:
a real parameter pair $(x, y) \in \mathbb{R}^2$ lies on the fold caustic $27 x^2 + 8 y^3 = 0$ if
and only if `catastropheA3 (x : ℂ) (y : ℂ)` admits a degenerate real holomorphic critical point
(where both $4 u^3 + 2 y u + x = 0$ and the Hessian entry $12 u^2 + 2 y = 0$ vanish). -/
theorem cuspFoldCaustic_iff_exists_degenerate_saddle (x y : ℝ) :
    cuspFoldCaustic x y ↔
      ∃ u : ℝ,
        IsHolomorphicCriticalPoint (catastropheA3 (x : ℂ) (y : ℂ))
            (realToComplex 1 (toLp 2 fun _ ↦ u)) ∧
          ¬ IsNondegenerateHolomorphicSaddle (catastropheA3 (x : ℂ) (y : ℂ))
            (realToComplex 1 (toLp 2 fun _ ↦ u)) := by
  have heq : ∀ u : ℝ,
      (IsHolomorphicCriticalPoint (catastropheA3 (x : ℂ) (y : ℂ))
          (realToComplex 1 (toLp 2 fun _ ↦ u)) ∧
        ¬ IsNondegenerateHolomorphicSaddle (catastropheA3 (x : ℂ) (y : ℂ))
          (realToComplex 1 (toLp 2 fun _ ↦ u))) ↔
      (4 * u ^ 3 + 2 * y * u + x = 0 ∧ 12 * u ^ 2 + 2 * y = 0) := by
    intro u
    rw [isNondegenerateHolomorphicSaddle_iff, isHolomorphicCriticalPoint_catastropheA3_iff,
      Matrix.det_fin_one, complexHessian_catastropheA3_apply, realToComplex_apply]
    change (4 * (u : ℂ) ^ 3 + 2 * (y : ℂ) * (u : ℂ) + (x : ℂ) = 0 ∧
        ¬ (4 * (u : ℂ) ^ 3 + 2 * (y : ℂ) * (u : ℂ) + (x : ℂ) = 0 ∧
          12 * (u : ℂ) ^ 2 + 2 * (y : ℂ) ≠ 0)) ↔ _
    simp only [not_and, not_not]
    have h1 : (4 * (u : ℂ) ^ 3 + 2 * (y : ℂ) * (u : ℂ) + (x : ℂ) = 0) ↔
        4 * u ^ 3 + 2 * y * u + x = 0 := by
      rw [← Complex.ofReal_inj]; push_cast; rfl
    have h2 : (12 * (u : ℂ) ^ 2 + 2 * (y : ℂ) = 0) ↔ 12 * u ^ 2 + 2 * y = 0 := by
      rw [← Complex.ofReal_inj]; push_cast; rfl
    rw [h1, h2]
    exact ⟨fun ⟨hc, hd⟩ ↦ ⟨hc, hd hc⟩, fun ⟨hc, hd⟩ ↦ ⟨hc, fun _ ↦ hd⟩⟩
  simp_rw [heq, cuspFoldCaustic_iff]
  constructor
  · intro hcaustic
    have hy_le : y ≤ 0 := by
      by_contra hgt
      have hy_pos : 0 < y := not_le.mp hgt
      have : 0 < 8 * y ^ 3 := by positivity
      linarith [sq_nonneg x]
    let a : ℝ := Real.sqrt (-y / 6)
    have ha_sq : a ^ 2 = -y / 6 := Real.sq_sqrt (by linarith)
    have h12 : 12 * a ^ 2 + 2 * y = 0 := by linarith
    have hx_sq : x ^ 2 = (8 * a ^ 3) ^ 2 := by
      have h64 : (8 * a ^ 3) ^ 2 = 64 * (a ^ 2) ^ 3 := by ring
      rw [h64, ha_sq]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx_sq with hx_pos | hx_neg
    · exact ⟨a, by rw [hx_pos]; linear_combination a * h12, h12⟩
    · refine ⟨-a, ?_, by linear_combination h12⟩
      rw [hx_neg]; linear_combination -a * h12
  · rintro ⟨u, hcrit, hhess⟩
    have hy : y = -6 * u ^ 2 := by linarith
    have hx : x = 8 * u ^ 3 := by linear_combination hcrit - u * hhess
    rw [hx, hy]; ring

/-- **Region 2/3 Exterior Root Structure (`main.tex` line 957, `fig:cusp_unfolding`)**: everywhere
outside the fold caustic ($27 x^2 + 8 y^3 > 0$, including $y \le 0$ with $27 x^2 > -8 y^3$), the
cusp critical equation $4 u^3 + 2 y u + x = 0$ has a unique real root and a non-real complex
conjugate root pair. -/
theorem cusp_single_real_root_and_conjugate_pair_of_pos (x y : ℝ)
    (hpos : 0 < 27 * x ^ 2 + 8 * y ^ 3) :
    (∃! u : ℝ, 4 * u ^ 3 + 2 * y * u + x = 0) ∧
      ∃ z : ℂ, z.im ≠ 0 ∧ 4 * z ^ 3 + 2 * (y : ℂ) * z + (x : ℂ) = 0 := by
  let P : ℝ → ℝ := fun u ↦ 4 * u ^ 3 + 2 * y * u + x
  have hcont : Continuous P := by dsimp [P]; fun_prop
  let R : ℝ := |x| + |y| + 2
  have hR_ge : 2 ≤ R := by dsimp [R]; linarith [abs_nonneg x, abs_nonneg y]
  have hquad_pos : 1 ≤ 4 * R ^ 2 + 2 * y := by
    have hy_ge : -|y| ≤ y := neg_abs_le y
    have hR_y : |y| ≤ R := by dsimp [R]; linarith [abs_nonneg x]
    nlinarith
  have hPR : 0 < P R := by
    have hx_ge : -|x| ≤ x := neg_abs_le x
    have hR_x : |x| + 2 ≤ R := by dsimp [R]; linarith [abs_nonneg y]
    rw [show P R = R * (4 * R ^ 2 + 2 * y) + x by dsimp [P]; ring]
    nlinarith
  have hPnR : P (-R) < 0 := by
    have hx_le : x ≤ |x| := le_abs_self x
    have hR_x : |x| + 2 ≤ R := by dsimp [R]; linarith [abs_nonneg y]
    rw [show P (-R) = -R * (4 * R ^ 2 + 2 * y) + x by dsimp [P]; ring]
    nlinarith
  obtain ⟨r, -, -, hr⟩ := exists_root_Ioo_of_neg_pos hcont (by linarith : -R ≤ R) hPnR hPR
  have hdisc_id : 27 * x ^ 2 + 8 * y ^ 3 = 4 * (3 * r ^ 2 + 2 * y) * (6 * r ^ 2 + y) ^ 2 := by
    have hx_eq : x = -(4 * r ^ 3 + 2 * y * r) := by dsimp [P] at hr; linarith
    rw [hx_eq]; ring
  have hdisc_pos : 0 < 3 * r ^ 2 + 2 * y := by
    nlinarith [sq_nonneg (6 * r ^ 2 + y)]
  refine ⟨⟨r, hr, fun u hu ↦ ?_⟩, ?_⟩
  · have hfac : (u - r) * (4 * u ^ 2 + 4 * r * u + 4 * r ^ 2 + 2 * y) = 0 := by
      linear_combination hu - hr
    have hq_pos : 0 < 4 * u ^ 2 + 4 * r * u + 4 * r ^ 2 + 2 * y := by
      have : 4 * u ^ 2 + 4 * r * u + 4 * r ^ 2 + 2 * y =
          (2 * u + r) ^ 2 + (3 * r ^ 2 + 2 * y) := by ring
      linarith [sq_nonneg (2 * u + r)]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hq_pos.ne')
  · let s : ℝ := Real.sqrt (3 * r ^ 2 + 2 * y)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
    have hs_sq : ((s : ℝ) : ℂ) ^ 2 = 3 * (r : ℂ) ^ 2 + 2 * (y : ℂ) := by
      dsimp [s]; rw [← Complex.ofReal_pow, Real.sq_sqrt hdisc_pos.le]; push_cast; rfl
    refine ⟨-((r : ℂ) / 2) + Complex.I * (s : ℂ) / 2, ?_, ?_⟩
    · have him : (-((r : ℂ) / 2) + Complex.I * (s : ℂ) / 2).im = s / 2 := by
        simp [Complex.add_im, Complex.div_ofNat_im, Complex.mul_im]
      rw [him]; exact (half_pos hs_pos).ne'
    · have hr_c : 4 * (r : ℂ) ^ 3 + 2 * (y : ℂ) * (r : ℂ) + (x : ℂ) = 0 := by
        have hc := congrArg (Complex.ofReal : ℝ → ℂ) hr
        dsimp [P] at hc; push_cast at hc; exact hc
      rw [cusp_cubic_factorization_of_root hr_c]
      have hquad_zero :
          (-((r : ℂ) / 2) + Complex.I * (s : ℂ) / 2) ^ 2 +
            (r : ℂ) * (-((r : ℂ) / 2) + Complex.I * (s : ℂ) / 2) +
            ((r : ℂ) ^ 2 + (y : ℂ) / 2) = 0 := by
        ring_nf; simp only [hs_sq, Complex.I_sq]; ring
      rw [hquad_zero, mul_zero]

/-- Specialization of `cusp_single_real_root_and_conjugate_pair_of_pos` to the Pearcey parameter
point $(x, y) = (1, 0)$ (corresponding to `pearceyZeroOne` via `pearceyCatastrophe 0 1 =
catastropheA3 1 0`), verifying $27 \cdot 1^2 + 8 \cdot 0^3 > 0$, identifying the unique real
critical point $u = -(1/4)^{1/3}$, proving it is a nondegenerate holomorphic saddle of
`catastropheA3 1 0`, and exhibiting a non-real complex critical point. -/
theorem cusp_one_zero_real_root_and_conjugate_pair :
    0 < 27 * (1 : ℝ) ^ 2 + 8 * (0 : ℝ) ^ 3 ∧
      (∀ u : ℝ, 4 * u ^ 3 + 2 * (0 : ℝ) * u + 1 = 0 ↔
        u = -((1 / 4 : ℝ) ^ ((1 : ℝ) / 3))) ∧
      IsNondegenerateHolomorphicSaddle (catastropheA3 (1 : ℂ) (0 : ℂ))
        (realToComplex 1 (toLp 2 fun _ ↦ -((1 / 4 : ℝ) ^ ((1 : ℝ) / 3)))) ∧
      ∃ z : ℂ, z.im ≠ 0 ∧ 4 * z ^ 3 + 2 * (0 : ℂ) * z + (1 : ℂ) = 0 := by
  have hpos : (0 : ℝ) < 27 * (1 : ℝ) ^ 2 + 8 * (0 : ℝ) ^ 3 := by norm_num
  obtain ⟨⟨u₀, hu₀, huniq⟩, hcx⟩ := cusp_single_real_root_and_conjugate_pair_of_pos 1 0 hpos
  let r₀ : ℝ := -((1 / 4 : ℝ) ^ ((1 : ℝ) / 3))
  have hr₀_pow : ((1 / 4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 1 / 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hr₀_root : 4 * r₀ ^ 3 + 2 * (0 : ℝ) * r₀ + 1 = 0 := by
    dsimp [r₀]; linear_combination -4 * hr₀_pow
  have hu₀_eq : r₀ = u₀ := huniq r₀ hr₀_root
  refine ⟨hpos, fun u ↦ ⟨fun hu ↦ (huniq u hu).trans hu₀_eq.symm, fun hu ↦ hu ▸ hr₀_root⟩,
    ?_, hcx⟩
  refine ⟨isHolomorphicCriticalPoint_catastropheA3_real hr₀_root, ?_⟩
  rw [Matrix.det_fin_one, complexHessian_catastropheA3_apply, realToComplex_apply]
  change 12 * (r₀ : ℂ) ^ 2 + 2 * (0 : ℂ) ≠ 0
  simp only [mul_zero, add_zero]
  have hr₀_ne : (r₀ : ℂ) ≠ 0 := by
    dsimp [r₀]
    exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne')
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hr₀_ne)

end

end Papers.arxiv_2606_28271

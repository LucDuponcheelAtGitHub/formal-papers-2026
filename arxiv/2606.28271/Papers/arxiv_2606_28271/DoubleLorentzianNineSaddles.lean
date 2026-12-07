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

public import Papers.arxiv_2606_28271.DoubleLorentzianExamples

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Nine-Saddle Double-Lorentzian Localization, South-East Rule, and 2D Lens Integral

This module completes Section 6.4 (Figure 11, `main.tex` lines 1068--1177) of
`arXiv:2606.28271v2` under standard Lean axioms by:

1. Localizing all nine pairwise distinct, nondegenerate complex critical points of
   `doubleLorentzianDelay · (1 / 10)` (three real classical rays and three complex conjugate
   pairs), proving exhaustiveness via degree-9 polynomial root counting, and verifying the
   Borel-plane real-part signs and imaginary-part ordering of `fig:doubleLorentzian`.
2. Applying `southEastRule` to the nine-saddle configuration to establish relevance of saddles
   `{1, 2, 3, 8}` (paper labels `2, 3, 4, 9`) and irrelevance of saddle `6` (paper label `7`)
   despite lying in the right half-plane.
3. Formalizing the two-dimensional gravitational lens potential `lens2DPhase` / `lens2DPhaseReal`,
   its lower bound, critical-point and real Fermat equations, exact complex Hessian matrix and
   determinant, and on-axis nondegeneracy.

## Main declarations

- **Nine-saddle localization and South-East Rule**:
  `exists_doubleLorentzian_nine_critical_points_tenth`,
  `southEastRule_doubleLorentzian_nine_saddles`, and `exists_doubleLorentzian_nine_saddles`.
- **Two-dimensional gravitational lens potential**: `lens2DPhase`, `lens2DPhaseReal`,
  `lens2DPhaseReal_nonneg`, `bddBelow_range_lens2DPhaseReal`,
  `isHolomorphicCriticalPoint_lens2DPhase_iff`, `lens2DPhase_real_fermat_eq_iff`,
  `complexHessian_lens2DPhase_00`, `complexHessian_lens2DPhase_01`,
  `complexHessian_lens2DPhase_10`, `complexHessian_lens2DPhase_11`, `lens2DPhase_hessianDet`,
  and `lens2DPhase_origin_isNondegenerate`.
-/

public section

namespace Papers.arxiv_2606_28271

open Filter MeasureTheory Set WithLp Polynomial
open scoped Topology

noncomputable section

/-! ### 1. Private Rational Complex-Evaluation and South-East Graph Helpers -/

private def cmulR (p q : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

private def cpowR (p : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 => cmulR (cpowR p n) p

private def ofPair (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private lemma ofPair_re (p : ℝ × ℝ) : (ofPair p).re = p.1 := by simp [ofPair]
private lemma ofPair_im (p : ℝ × ℝ) : (ofPair p).im = p.2 := by simp [ofPair]

private lemma ofPair_mul (p q : ℝ × ℝ) : ofPair p * ofPair q = ofPair (cmulR p q) := by
  simp only [ofPair, cmulR, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  ring_nf; simp [Complex.I_sq]; ring

private lemma ofPair_pow (p : ℝ × ℝ) : ∀ n : ℕ, (ofPair p) ^ n = ofPair (cpowR p n)
  | 0 => by simp [ofPair, cpowR]
  | n + 1 => by rw [pow_succ, ofPair_pow p n, ofPair_mul, cpowR]

private lemma ofPair_inv_eq {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    (ofPair (a, b))⁻¹ = ofPair (a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2)) := by
  have hne : ofPair (a, b) ≠ 0 := by
    intro h0
    have hr := congrArg Complex.re h0
    have hi := congrArg Complex.im h0
    simp only [ofPair_re, ofPair_im, Complex.zero_re, Complex.zero_im] at hr hi
    exact h (by rw [hr, hi]; norm_num)
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne, ofPair_mul]
  apply Complex.ext
  · simp only [ofPair_re, cmulR, Complex.one_re]; field_simp [h]; ring
  · simp only [ofPair_im, cmulR, Complex.one_im]; field_simp [h]; ring

private lemma ofPair_div_eq {a b c d : ℝ} (h : c ^ 2 + d ^ 2 ≠ 0) :
    ofPair (a, b) / ofPair (c, d) =
      ofPair ((a * c + b * d) / (c ^ 2 + d ^ 2), (b * c - a * d) / (c ^ 2 + d ^ 2)) := by
  rw [div_eq_mul_inv, ofPair_inv_eq h, ofPair_mul]
  congr 1; simp only [cmulR]; ext <;> ring

private lemma dl_fin9_forall {P : Fin 9 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) : ∀ i, P i := by
  rintro ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | i, hi⟩
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, by omega]

private lemma dl_fin9_sum (f : Fin 9 → ℤ) :
    ∑ j : Fin 9, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) = _; ring

private lemma dl_isStrictSouthEast_of_lt {z w : ℂ} (hre : z.re < w.re) (him : w.im < z.im) :
    IsStrictSouthEast z w := by
  rw [isStrictSouthEast_iff, Complex.sub_re, Complex.sub_im]
  exact ⟨sub_pos.mpr hre, sub_neg.mpr him⟩

private lemma dl_not_isStrictSouthEast_of_im_le {z w : ℂ} (him : z.im ≤ w.im) :
    ¬ IsStrictSouthEast z w := fun h ↦ by have := h.2; rw [Complex.sub_im] at this; linarith

private lemma dl_foldl_stokesAngleJump_closed_zero {I : Type*} [Fintype I] (t : I → ℂ)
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
      rcases dl_foldl_stokesAngleJump_closed_zero t K hcl A'
        (fun i hi ↦ (hfix i (hcl · i hi)).trans (hn i hi)) with ⟨hz', hfix'⟩
      exact ⟨hz', fun k hk ↦ (hfix' k hk).trans (hfix k hk)⟩

private lemma dl_southEastRule_zero_on_closed {I : Type*} [Fintype I] (t : I → ℂ)
    (K : I → I → ℤ) (n₀ : I → ℤ) {Z : Set I}
    (hcl : ∀ j k : I, k ∈ Z → IsAdjacentStokes K j k → IsStrictSouthEast (t j) (t k) → j ∈ Z)
    (hn : ∀ i ∈ Z, n₀ i = 0) : ∀ i ∈ Z, southEastRule t K n₀ i = 0 := by
  classical
  rw [southEastRule_def]; exact (dl_foldl_stokesAngleJump_closed_zero t K hcl _ hn).1

private lemma dl_list_sum_map_eq_finset_sum {α β : Type*} [AddCommMonoid β] (f : α → β) :
    ∀ {L : List α} {s : Finset α}, L.Nodup → (∀ x, x ∈ L ↔ x ∈ s) → (L.map f).sum = ∑ x ∈ s, f x
  | [], s, _, hmem => by
      simp [Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by simpa using (hmem x).mpr hx]
  | x :: xs, s, hnodup, hmem => by
      classical
      rw [List.nodup_cons] at hnodup
      rw [← Finset.insert_erase ((hmem x).mp List.mem_cons_self),
        Finset.sum_insert (Finset.notMem_erase x s), List.map_cons, List.sum_cons]
      refine congrArg (f x + ·) (dl_list_sum_map_eq_finset_sum f hnodup.2 fun y ↦ ?_)
      rw [Finset.mem_erase, ← hmem y, List.mem_cons]
      exact ⟨fun hy ↦ ⟨fun hyx ↦ hnodup.1 (hyx ▸ hy), Or.inr hy⟩,
        fun ⟨hne, hy⟩ ↦ hy.resolve_left hne⟩

private lemma dl_southEastRule_target_of_fixed {I : Type*} [Fintype I] (t : I → ℂ)
    (K : I → I → ℤ) (n₀ : I → ℤ) (k₀ : I)
    (hsrc : ∀ (A : List ℝ) (j : I), IsAdjacentStokes K j k₀ → IsStrictSouthEast (t j) (t k₀) →
      A.foldl (fun m θ ↦ stokesAngleJump t K θ m) n₀ j = n₀ j) :
    southEastRule t K n₀ k₀ = n₀ k₀ + ∑ j ∈ @Finset.filter I
      (fun j ↦ IsAdjacentStokes K j k₀ ∧ IsStrictSouthEast (t j) (t k₀))
      (Classical.decPred _) Finset.univ, n₀ j * K j k₀ := by
  classical
  have hfold : ∀ A : List ℝ, A.foldl (fun m θ ↦ stokesAngleJump t K θ m) n₀ k₀ =
      n₀ k₀ + (A.map fun θ ↦ ∑ j ∈ @Finset.filter I
        (fun j ↦ IsAdjacentStokes K j k₀ ∧ IsStrictSouthEast (t j) (t k₀) ∧
          borelEdgeSlope (t j) (t k₀) = -θ)
        (Classical.decPred _) Finset.univ, n₀ j * K j k₀).sum := by
    intro A; induction A using List.reverseRecOn with
    | nil => simp
    | append_singleton A' θ ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stokesAngleJump_apply, ih,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_assoc]
        congr 2; rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with h
        · rw [hsrc A' j h.1 h.2.1]
        · rfl
  rw [southEastRule_def, hfold, dl_list_sum_map_eq_finset_sum _
    ((activeStokesAngles t K).sort_nodup (· ≥ ·)) (fun θ ↦ Finset.mem_sort (r := (· ≥ ·)))]
  congr 1
  have hmaps : ∀ j ∈ @Finset.filter I (fun j ↦
      IsAdjacentStokes K j k₀ ∧ IsStrictSouthEast (t j) (t k₀))
      (Classical.decPred _) Finset.univ,
      -borelEdgeSlope (t j) (t k₀) ∈ activeStokesAngles t K := fun j hj ↦ by
    rcases ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hj).2 with ⟨h1, h2⟩
    exact mem_activeStokesAngles_iff.mpr ⟨j, k₀, h1, h2, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := activeStokesAngles t K)
    (g := fun j ↦ -borelEdgeSlope (t j) (t k₀)) hmaps]
  refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, by rw [h3, neg_neg]⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, by rw [← h3, neg_neg]⟩⟩

/-! ### 2. Degree-9 Root Localization and Nondegeneracy at `y = 1 / 10` -/

private lemma borelValue_doubleLorentzian_real (x : ℝ) :
    (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (x : ℂ))).re = 0 ∧
    (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (x : ℂ))).im =
      -doubleLorentzianDelayReal x (1 / 10) := by
  have hcast : doubleLorentzianDelay (x : ℂ) (1 / 10 : ℂ) =
      ((doubleLorentzianDelayReal x (1 / 10) : ℝ) : ℂ) := by
    simp only [doubleLorentzianDelay_apply, doubleLorentzianDelayReal_apply]
    push_cast; rfl
  rw [borelValue_re, borelValue_im, doubleLorentzianPhase_apply,
    show (toLp 2 fun _ ↦ (x : ℂ)) 0 = (x : ℂ) from rfl, hcast,
    Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, rfl⟩

private lemma hasDerivAt_doubleLorentzianTenthPoly_deriv (z : ℂ) :
    HasDerivAt doubleLorentzianTenthPoly (doubleLorentzianTenthTaylor z 1) z := by
  rw [show doubleLorentzianTenthPoly = fun w : ℂ ↦
      1000 * w ^ 9 - 8100 * w ^ 8 + 27000 * w ^ 7 - 51420 * w ^ 6 + 71090 * w ^ 5 -
        77821 * w ^ 4 + 56300 * w ^ 3 - 27062 * w ^ 2 + 13766 * w - 2481 by
    ext w; exact doubleLorentzianTenthPoly_eq_poly w]
  have h1 := ((((hasDerivAt_pow 9 z).const_mul (1000 : ℂ)).sub
    ((hasDerivAt_pow 8 z).const_mul (8100 : ℂ))).add
    ((hasDerivAt_pow 7 z).const_mul (27000 : ℂ))).sub
    ((hasDerivAt_pow 6 z).const_mul (51420 : ℂ))
  have h2 := (((h1.add ((hasDerivAt_pow 5 z).const_mul (71090 : ℂ))).sub
    ((hasDerivAt_pow 4 z).const_mul (77821 : ℂ))).add
    ((hasDerivAt_pow 3 z).const_mul (56300 : ℂ))).sub
    ((hasDerivAt_pow 2 z).const_mul (27062 : ℂ))
  have h3 := (h2.add ((hasDerivAt_id z).const_mul (13766 : ℂ))).sub (hasDerivAt_const z (2481 : ℂ))
  refine h3.congr_deriv ?_
  rw [doubleLorentzianTenthTaylor_def]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  push_cast; ring

private lemma nondegenerate_conj_of_simple_root {z : ℂ}
    (h1 : 1 + z ^ 2 ≠ 0) (h2 : 1 + 10 * (z - 2) ^ 2 ≠ 0)
    (hroot : doubleLorentzianTenthPoly z = 0)
    {P' : ℂ} (hP' : HasDerivAt doubleLorentzianTenthPoly P' z) (hP'_ne : P' ≠ 0) :
    doubleLorentzianTenthPoly (starRingEnd ℂ z) = 0 ∧
      IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ))
        (toLp 2 fun _ ↦ starRingEnd ℂ z) := by
  have hroot_c : doubleLorentzianTenthPoly (starRingEnd ℂ z) = 0 := by
    rw [doubleLorentzianTenthPoly_conj, hroot, map_zero]
  have h1c : 1 + (starRingEnd ℂ z) ^ 2 ≠ 0 := by
    intro h0
    have : starRingEnd ℂ (1 + z ^ 2) = 0 := by simpa [map_add, map_one, map_pow] using h0
    exact h1 ((map_eq_zero (starRingEnd ℂ)).mp this)
  have h2c : 1 + 10 * (starRingEnd ℂ z - 2) ^ 2 ≠ 0 := by
    intro h0
    have : starRingEnd ℂ (1 + 10 * (z - 2) ^ 2) = 0 := by
      simpa [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] using h0
    exact h2 ((map_eq_zero (starRingEnd ℂ)).mp this)
  have hP'_eq : doubleLorentzianTenthTaylor z 1 = P' :=
    (hasDerivAt_doubleLorentzianTenthPoly_deriv z).unique hP'
  have hderiv_conj : doubleLorentzianTenthTaylor (starRingEnd ℂ z) 1 = starRingEnd ℂ P' := by
    rw [← hP'_eq, doubleLorentzianTenthTaylor_def, doubleLorentzianTenthTaylor_def]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_add, map_mul, map_pow,
      map_ofNat]
  have hP'_c_ne : starRingEnd ℂ P' ≠ 0 := mt (map_eq_zero (starRingEnd ℂ)).mp hP'_ne
  refine ⟨hroot_c, (isNondegenerateHolomorphicSaddle_doubleLorentzianPhase_of_poly_deriv
    (y := (1 / 10 : ℂ)) (p := toLp 2 fun _ ↦ starRingEnd ℂ z)
    (P := doubleLorentzianTenthPoly) (P' := starRingEnd ℂ P')
    h1c h2c doubleLorentzianTenthPoly_apply hroot_c
    (hderiv_conj ▸ hasDerivAt_doubleLorentzianTenthPoly_deriv (starRingEnd ℂ z)) hP'_c_ne).1⟩

private def realTenthTaylor (x : ℝ) : Fin 10 → ℝ :=
  ![1000 * x ^ 9 - 8100 * x ^ 8 + 27000 * x ^ 7 - 51420 * x ^ 6 + 71090 * x ^ 5 -
      77821 * x ^ 4 + 56300 * x ^ 3 - 27062 * x ^ 2 + 13766 * x - 2481,
    9000 * x ^ 8 - 64800 * x ^ 7 + 189000 * x ^ 6 - 308520 * x ^ 5 + 355450 * x ^ 4 -
      311284 * x ^ 3 + 168900 * x ^ 2 - 54124 * x + 13766,
    36000 * x ^ 7 - 226800 * x ^ 6 + 567000 * x ^ 5 - 771300 * x ^ 4 + 710900 * x ^ 3 -
      466926 * x ^ 2 + 168900 * x - 27062,
    84000 * x ^ 6 - 453600 * x ^ 5 + 945000 * x ^ 4 - 1028400 * x ^ 3 + 710900 * x ^ 2 -
      311284 * x + 56300,
    126000 * x ^ 5 - 567000 * x ^ 4 + 945000 * x ^ 3 - 771300 * x ^ 2 + 355450 * x - 77821,
    126000 * x ^ 4 - 453600 * x ^ 3 + 567000 * x ^ 2 - 308520 * x + 71090,
    84000 * x ^ 3 - 226800 * x ^ 2 + 189000 * x - 51420,
    36000 * x ^ 2 - 64800 * x + 27000,
    9000 * x - 8100,
    1000]

private lemma doubleLorentzianTenthTaylor_ofReal (x : ℝ) (k : Fin 10) :
    doubleLorentzianTenthTaylor (x : ℂ) k = (realTenthTaylor x k : ℂ) := by
  rw [doubleLorentzianTenthTaylor_def]
  fin_cases k <;> simp [realTenthTaylor]

private lemma localize_real_root {x₀ r d1_lb d2_lb err lo hi im_lo im_hi : ℝ}
    (hr : 0 < r) (hc1 : realTenthTaylor x₀ 1 ≠ 0)
    (hlip :
      2 * |realTenthTaylor x₀ 2| * r + 3 * |realTenthTaylor x₀ 3| * r ^ 2 +
      4 * |realTenthTaylor x₀ 4| * r ^ 3 + 5 * |realTenthTaylor x₀ 5| * r ^ 4 +
      6 * |realTenthTaylor x₀ 6| * r ^ 5 + 7 * |realTenthTaylor x₀ 7| * r ^ 6 +
      8 * |realTenthTaylor x₀ 8| * r ^ 7 + 9 * |realTenthTaylor x₀ 9| * r ^ 8 ≤
        (1 / 10 : ℝ) * |realTenthTaylor x₀ 1|)
    (hstep : |realTenthTaylor x₀ 0| ≤ (9 / 10 : ℝ) * r * |realTenthTaylor x₀ 1|)
    (hd1_pos : 0 < d1_lb)
    (hd1 : |1 + x₀ ^ 2| - r * (r + 2 * |x₀|) ≥ d1_lb)
    (hd2_pos : 0 < d2_lb)
    (hd2 : |1 + 10 * (x₀ - 2) ^ 2| - 10 * r * (r + 2 * |x₀ - 2|) ≥ d2_lb)
    (herr :
      r * (r / 2 + |x₀ - 1 / 10|) +
      r * (r + 2 * |x₀|) / (5 * |1 + x₀ ^ 2| * d1_lb) +
      20 * r * (r + 2 * |x₀ - 2|) / (|1 + 10 * (x₀ - 2) ^ 2| * d2_lb) ≤ err)
    (hlo : lo < x₀ - r) (hhi : x₀ + r < hi)
    (him_lo : im_lo < -doubleLorentzianDelayReal x₀ (1 / 10) - err)
    (him_hi : -doubleLorentzianDelayReal x₀ (1 / 10) + err < im_hi) :
    ∃ x : ℝ, lo < x ∧ x < hi ∧ doubleLorentzianTenthPoly (x : ℂ) = 0 ∧
      IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ))
        (toLp 2 fun _ ↦ (x : ℂ)) ∧
      (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (x : ℂ))).re = 0 ∧
      im_lo < (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (x : ℂ))).im ∧
      (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (x : ℂ))).im < im_hi := by
  have hre : ∀ k : Fin 10, (doubleLorentzianTenthTaylor (x₀ : ℂ) k).re = realTenthTaylor x₀ k :=
    fun k ↦ by rw [doubleLorentzianTenthTaylor_ofReal, Complex.ofReal_re]
  have him : ∀ k : Fin 10, (doubleLorentzianTenthTaylor (x₀ : ℂ) k).im = 0 :=
    fun k ↦ by rw [doubleLorentzianTenthTaylor_ofReal, Complex.ofReal_im]
  have hc1' : doubleLorentzianTenthTaylor (x₀ : ℂ) 1 ≠ 0 := by
    rw [doubleLorentzianTenthTaylor_ofReal]; exact Complex.ofReal_ne_zero.mpr hc1
  have hmax1 : max |(doubleLorentzianTenthTaylor (x₀ : ℂ) 1).re|
      |(doubleLorentzianTenthTaylor (x₀ : ℂ) 1).im| = |realTenthTaylor x₀ 1| := by
    rw [hre, him, abs_zero, max_eq_left (abs_nonneg _)]
  have hlip' :
      2 * (|(doubleLorentzianTenthTaylor (x₀ : ℂ) 2).re| +
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 2).im|) * r +
      3 * (|(doubleLorentzianTenthTaylor (x₀ : ℂ) 3).re| +
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 3).im|) * r ^ 2 +
      4 * (|(doubleLorentzianTenthTaylor (x₀ : ℂ) 4).re| +
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 4).im|) * r ^ 3 +
      5 * (|(doubleLorentzianTenthTaylor (x₀ : ℂ) 5).re| +
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 5).im|) * r ^ 4 +
      6 * (|(doubleLorentzianTenthTaylor (x₀ : ℂ) 6).re| +
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 6).im|) * r ^ 5 +
      7 * (|(doubleLorentzianTenthTaylor (x₀ : ℂ) 7).re| +
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 7).im|) * r ^ 6 +
      8 * (|(doubleLorentzianTenthTaylor (x₀ : ℂ) 8).re| +
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 8).im|) * r ^ 7 +
      9 * (|(doubleLorentzianTenthTaylor (x₀ : ℂ) 9).re| +
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 9).im|) * r ^ 8 ≤
      (1 / 10 : ℝ) * max |(doubleLorentzianTenthTaylor (x₀ : ℂ) 1).re|
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 1).im| := by
    rw [hmax1]; simpa only [hre, him, abs_zero, add_zero] using hlip
  have hstep' : |(doubleLorentzianTenthTaylor (x₀ : ℂ) 0).re| +
      |(doubleLorentzianTenthTaylor (x₀ : ℂ) 0).im| ≤
      (9 / 10 : ℝ) * r * max |(doubleLorentzianTenthTaylor (x₀ : ℂ) 1).re|
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 1).im| := by
    rw [hmax1]; simpa only [hre, him, abs_zero, add_zero] using hstep
  obtain ⟨x, hmem, hroot, hx_lo, hx_hi, P', hP', hP'_ne⟩ :=
    exists_unique_real_doubleLorentzianTenthPoly_root_closedBall hr hc1' hlip' hstep'
  have h1c : (1 + (x₀ : ℂ) ^ 2) = ((1 + x₀ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have h2c : (1 + 10 * ((x₀ : ℂ) - 2) ^ 2) = ((1 + 10 * (x₀ - 2) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have h10c : ((x₀ : ℂ) - (1 / 10 : ℂ)) = ((x₀ - 1 / 10 : ℝ) : ℂ) := by push_cast; rfl
  have h2sub : ((x₀ : ℂ) - 2) = ((x₀ - 2 : ℝ) : ℂ) := by push_cast; rfl
  have hd1' : max |(1 + (x₀ : ℂ) ^ 2).re| |(1 + (x₀ : ℂ) ^ 2).im| -
      r * (r + 2 * (|(x₀ : ℂ).re| + |(x₀ : ℂ).im|)) ≥ d1_lb := by
    rw [h1c, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      abs_zero, add_zero, max_eq_left (abs_nonneg _)]; exact hd1
  have hd2' : max |(1 + 10 * ((x₀ : ℂ) - 2) ^ 2).re| |(1 + 10 * ((x₀ : ℂ) - 2) ^ 2).im| -
      10 * r * (r + 2 * (|((x₀ : ℂ) - 2).re| + |((x₀ : ℂ) - 2).im|)) ≥ d2_lb := by
    rw [h2c, h2sub, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      abs_zero, add_zero, max_eq_left (abs_nonneg _)]; exact hd2
  have herr' :
      r * (r / 2 + (|((x₀ : ℂ) - (1 / 10 : ℂ)).re| + |((x₀ : ℂ) - (1 / 10 : ℂ)).im|)) +
      r * (r + 2 * (|(x₀ : ℂ).re| + |(x₀ : ℂ).im|)) /
        (5 * (max |(1 + (x₀ : ℂ) ^ 2).re| |(1 + (x₀ : ℂ) ^ 2).im|) * d1_lb) +
      20 * r * (r + 2 * (|((x₀ : ℂ) - 2).re| + |((x₀ : ℂ) - 2).im|)) /
        ((max |(1 + 10 * ((x₀ : ℂ) - 2) ^ 2).re|
          |(1 + 10 * ((x₀ : ℂ) - 2) ^ 2).im|) * d2_lb) ≤ err := by
    rw [h1c, h2c, h10c, h2sub]
    simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, add_zero]
    rw [max_eq_left (abs_nonneg _), max_eq_left (abs_nonneg _)]
    exact herr
  obtain ⟨hp1, hp2, -, him_dist⟩ :=
    delay_tenth_poles_and_borel_dist hmem hr.le hd1_pos hd1' hd2_pos hd2' herr'
  have hdist := abs_le.mp him_dist
  rw [(borelValue_doubleLorentzian_real x₀).2] at hdist
  refine ⟨x, by linarith, by linarith, hroot,
    (isNondegenerateHolomorphicSaddle_doubleLorentzianPhase_of_poly_deriv
      (y := (1 / 10 : ℂ)) (p := toLp 2 fun _ ↦ (x : ℂ))
      hp1 hp2 doubleLorentzianTenthPoly_apply hroot hP' hP'_ne).1,
    (borelValue_doubleLorentzian_real x).1, by linarith, by linarith⟩

private lemma real_root_saddle2 :
    ∃ r : ℝ, 194 / 100 < r ∧ r < 196 / 100 ∧ doubleLorentzianTenthPoly (r : ℂ) = 0 ∧
      IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ))
        (toLp 2 fun _ ↦ (r : ℂ)) ∧
      (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (r : ℂ))).re = 0 ∧
      (18 / 100 : ℝ) <
        (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (r : ℂ))).im ∧
      (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (r : ℂ))).im <
        22 / 100 := by
  refine localize_real_root (x₀ := 244 / 125) (r := 1 / 500) (d1_lb := 4) (d2_lb := 1)
    (err := 1 / 100) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [realTenthTaylor, doubleLorentzianDelayReal_apply]

private lemma real_root_saddle3 :
    ∃ r : ℝ, 142 / 100 < r ∧ r < 144 / 100 ∧ doubleLorentzianTenthPoly (r : ℂ) = 0 ∧
      IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ))
        (toLp 2 fun _ ↦ (r : ℂ)) ∧
      (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (r : ℂ))).re = 0 ∧
      -(51 / 100 : ℝ) <
        (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (r : ℂ))).im ∧
      (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (r : ℂ))).im <
        -(45 / 100 : ℝ) := by
  refine localize_real_root (x₀ := 143 / 100) (r := 1 / 200) (d1_lb := 3) (d2_lb := 4)
    (err := 1 / 50) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [realTenthTaylor, doubleLorentzianDelayReal_apply]

private lemma real_root_saddle8 :
    ∃ r : ℝ, 26 / 100 < r ∧ r < 27 / 100 ∧ doubleLorentzianTenthPoly (r : ℂ) = 0 ∧
      IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ))
        (toLp 2 fun _ ↦ (r : ℂ)) ∧
      (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (r : ℂ))).re = 0 ∧
      -(14 / 100 : ℝ) <
        (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (r : ℂ))).im ∧
      (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (r : ℂ))).im <
        -(13 / 100 : ℝ) := by
  refine localize_real_root (x₀ := 33 / 125) (r := 1 / 500) (d1_lb := 1) (d2_lb := 30)
    (err := 1 / 500) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [realTenthTaylor, doubleLorentzianDelayReal_apply]

private def borelReOfPair (a b : ℝ) : ℝ :=
  (a - 1 / 10) * b -
    (2 * a * b) / (5 * ((1 + a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2)) +
    2 * (20 * (a - 2) * b) / ((1 + 10 * ((a - 2) ^ 2 - b ^ 2)) ^ 2 + (20 * (a - 2) * b) ^ 2)

private def borelImOfPair (a b : ℝ) : ℝ :=
  -(((a - 1 / 10) ^ 2 - b ^ 2) / 2 +
    (1 + a ^ 2 - b ^ 2) / (5 * ((1 + a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2)) -
    2 * (1 + 10 * ((a - 2) ^ 2 - b ^ 2)) /
      ((1 + 10 * ((a - 2) ^ 2 - b ^ 2)) ^ 2 + (20 * (a - 2) * b) ^ 2))

private lemma borelValue_doubleLorentzian_ofPair (a b : ℝ)
    (hd1 : (1 + a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2 ≠ 0)
    (hd2 : (1 + 10 * ((a - 2) ^ 2 - b ^ 2)) ^ 2 + (20 * (a - 2) * b) ^ 2 ≠ 0) :
    (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ ofPair (a, b))).re =
      borelReOfPair a b ∧
    (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ ofPair (a, b))).im =
      borelImOfPair a b := by
  let d1r := 1 + a ^ 2 - b ^ 2
  let d1i := 2 * a * b
  let d2r := 1 + 10 * ((a - 2) ^ 2 - b ^ 2)
  let d2i := 20 * (a - 2) * b
  have hofPair_sq : ∀ x y : ℝ, (ofPair (x, y)) ^ 2 = ofPair (x ^ 2 - y ^ 2, 2 * x * y) := by
    intro x y; rw [sq, ofPair_mul]; congr 1; simp only [cmulR]; ext <;> ring
  have h1 : 1 + (ofPair (a, b)) ^ 2 = ofPair (d1r, d1i) := by
    rw [hofPair_sq]; apply Complex.ext <;> simp [ofPair, d1r, d1i]; ring
  have h2 : 1 + 10 * (ofPair (a, b) - 2) ^ 2 = ofPair (d2r, d2i) := by
    have hsub : ofPair (a, b) - 2 = ofPair (a - 2, b) := by
      apply Complex.ext <;> simp [ofPair]
    rw [hsub, hofPair_sq]; apply Complex.ext <;> simp [ofPair, d2r, d2i]; ring
  have hinv1 : (1 : ℂ) / (5 * (1 + (ofPair (a, b)) ^ 2)) =
      ofPair (d1r / (5 * (d1r ^ 2 + d1i ^ 2)), -d1i / (5 * (d1r ^ 2 + d1i ^ 2))) := by
    rw [h1, show (5 : ℂ) * ofPair (d1r, d1i) = ofPair (5 * d1r, 5 * d1i) by
      apply Complex.ext <;> simp [ofPair],
      show (1 : ℂ) = ofPair (1, 0) by simp [ofPair],
      ofPair_div_eq (by
        have hpos : (5 * d1r) ^ 2 + (5 * d1i) ^ 2 = 25 * (d1r ^ 2 + d1i ^ 2) := by ring
        rw [hpos]; exact mul_ne_zero (by norm_num) hd1)]
    congr 1; ext <;> field_simp [hd1] <;> ring
  have hinv2 : (2 : ℂ) / (1 + 10 * (ofPair (a, b) - 2) ^ 2) =
      ofPair (2 * d2r / (d2r ^ 2 + d2i ^ 2), -2 * d2i / (d2r ^ 2 + d2i ^ 2)) := by
    rw [h2, show (2 : ℂ) = ofPair (2, 0) by simp [ofPair], ofPair_div_eq hd2]
    congr 1; ext <;> ring
  have hsq : (ofPair (a, b) - (1 / 10 : ℂ)) ^ 2 / 2 =
      ofPair (((a - 1 / 10) ^ 2 - b ^ 2) / 2, (a - 1 / 10) * b) := by
    have hsub : ofPair (a, b) - (1 / 10 : ℂ) = ofPair (a - 1 / 10, b) := by
      apply Complex.ext <;> simp [ofPair]
    rw [hsub, hofPair_sq]; apply Complex.ext <;> simp [ofPair]; ring
  have hval : doubleLorentzianDelay (ofPair (a, b)) (1 / 10 : ℂ) =
      ofPair (((a - 1 / 10) ^ 2 - b ^ 2) / 2, (a - 1 / 10) * b) +
        ofPair (d1r / (5 * (d1r ^ 2 + d1i ^ 2)), -d1i / (5 * (d1r ^ 2 + d1i ^ 2))) -
        ofPair (2 * d2r / (d2r ^ 2 + d2i ^ 2), -2 * d2i / (d2r ^ 2 + d2i ^ 2)) := by
    rw [doubleLorentzianDelay_apply, hsq, hinv1, hinv2]
  rw [borelValue_re, borelValue_im, doubleLorentzianPhase_apply,
    show (toLp 2 fun _ ↦ ofPair (a, b)) 0 = ofPair (a, b) from rfl, hval]
  simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, ofPair_re, ofPair_im,
    borelReOfPair, borelImOfPair]
  refine ⟨?_, rfl⟩
  dsimp only [d1r, d1i, d2r, d2i]
  simp only [neg_mul, neg_div, sub_neg_eq_add, ← sub_eq_add_neg]

private def complexTenthTaylorPair (a b : ℝ) (k : Fin 10) : ℝ × ℝ :=
  let p := (a, b)
  let p2 := cpowR p 2
  let p3 := cpowR p 3
  let p4 := cpowR p 4
  let p5 := cpowR p 5
  let p6 := cpowR p 6
  let p7 := cpowR p 7
  let p8 := cpowR p 8
  let p9 := cpowR p 9
  match k with
  | 0 => (1000 * p9.1 - 8100 * p8.1 + 27000 * p7.1 - 51420 * p6.1 + 71090 * p5.1 -
      77821 * p4.1 + 56300 * p3.1 - 27062 * p2.1 + 13766 * a - 2481,
    1000 * p9.2 - 8100 * p8.2 + 27000 * p7.2 - 51420 * p6.2 + 71090 * p5.2 -
      77821 * p4.2 + 56300 * p3.2 - 27062 * p2.2 + 13766 * b)
  | 1 => (9000 * p8.1 - 64800 * p7.1 + 189000 * p6.1 - 308520 * p5.1 + 355450 * p4.1 -
      311284 * p3.1 + 168900 * p2.1 - 54124 * a + 13766,
    9000 * p8.2 - 64800 * p7.2 + 189000 * p6.2 - 308520 * p5.2 + 355450 * p4.2 -
      311284 * p3.2 + 168900 * p2.2 - 54124 * b)
  | 2 => (36000 * p7.1 - 226800 * p6.1 + 567000 * p5.1 - 771300 * p4.1 + 710900 * p3.1 -
      466926 * p2.1 + 168900 * a - 27062,
    36000 * p7.2 - 226800 * p6.2 + 567000 * p5.2 - 771300 * p4.2 + 710900 * p3.2 -
      466926 * p2.2 + 168900 * b)
  | 3 => (84000 * p6.1 - 453600 * p5.1 + 945000 * p4.1 - 1028400 * p3.1 + 710900 * p2.1 -
      311284 * a + 56300,
    84000 * p6.2 - 453600 * p5.2 + 945000 * p4.2 - 1028400 * p3.2 + 710900 * p2.2 -
      311284 * b)
  | 4 => (126000 * p5.1 - 567000 * p4.1 + 945000 * p3.1 - 771300 * p2.1 + 355450 * a - 77821,
    126000 * p5.2 - 567000 * p4.2 + 945000 * p3.2 - 771300 * p2.2 + 355450 * b)
  | 5 => (126000 * p4.1 - 453600 * p3.1 + 567000 * p2.1 - 308520 * a + 71090,
    126000 * p4.2 - 453600 * p3.2 + 567000 * p2.2 - 308520 * b)
  | 6 => (84000 * p3.1 - 226800 * p2.1 + 189000 * a - 51420,
    84000 * p3.2 - 226800 * p2.2 + 189000 * b)
  | 7 => (36000 * p2.1 - 64800 * a + 27000, 36000 * p2.2 - 64800 * b)
  | 8 => (9000 * a - 8100, 9000 * b)
  | 9 => (1000, 0)

private lemma doubleLorentzianTenthTaylor_ofPair (a b : ℝ) (k : Fin 10) :
    doubleLorentzianTenthTaylor (ofPair (a, b)) k = ofPair (complexTenthTaylorPair a b k) := by
  rw [doubleLorentzianTenthTaylor_def]
  fin_cases k <;>
    (repeat rw [ofPair_pow]) <;>
    apply Complex.ext <;> simp [complexTenthTaylorPair, ofPair]

private lemma localize_complex_root
    {a b r d1_lb d2_lb err re_lo re_hi im_lo im_hi bre_lo bim_lo bim_hi : ℝ}
    (hr : 0 < r)
    (hc1 : (complexTenthTaylorPair a b 1).1 ≠ 0)
    (hlip :
      2 * (|(complexTenthTaylorPair a b 2).1| + |(complexTenthTaylorPair a b 2).2|) * r +
      3 * (|(complexTenthTaylorPair a b 3).1| + |(complexTenthTaylorPair a b 3).2|) * r ^ 2 +
      4 * (|(complexTenthTaylorPair a b 4).1| + |(complexTenthTaylorPair a b 4).2|) * r ^ 3 +
      5 * (|(complexTenthTaylorPair a b 5).1| + |(complexTenthTaylorPair a b 5).2|) * r ^ 4 +
      6 * (|(complexTenthTaylorPair a b 6).1| + |(complexTenthTaylorPair a b 6).2|) * r ^ 5 +
      7 * (|(complexTenthTaylorPair a b 7).1| + |(complexTenthTaylorPair a b 7).2|) * r ^ 6 +
      8 * (|(complexTenthTaylorPair a b 8).1| + |(complexTenthTaylorPair a b 8).2|) * r ^ 7 +
      9 * (|(complexTenthTaylorPair a b 9).1| + |(complexTenthTaylorPair a b 9).2|) * r ^ 8 ≤
      (1 / 10 : ℝ) * max |(complexTenthTaylorPair a b 1).1| |(complexTenthTaylorPair a b 1).2|)
    (hstep :
      |(complexTenthTaylorPair a b 0).1| + |(complexTenthTaylorPair a b 0).2| ≤
      (9 / 10 : ℝ) * r *
        max |(complexTenthTaylorPair a b 1).1| |(complexTenthTaylorPair a b 1).2|)
    (hd1_pos : 0 < d1_lb)
    (hd1 : max |1 + a ^ 2 - b ^ 2| |2 * a * b| - r * (r + 2 * (|a| + |b|)) ≥ d1_lb)
    (hd2_pos : 0 < d2_lb)
    (hd2 : max |1 + 10 * ((a - 2) ^ 2 - b ^ 2)| |20 * (a - 2) * b| -
      10 * r * (r + 2 * (|a - 2| + |b|)) ≥ d2_lb)
    (herr :
      r * (r / 2 + (|a - 1 / 10| + |b|)) +
      r * (r + 2 * (|a| + |b|)) / (5 * max |1 + a ^ 2 - b ^ 2| |2 * a * b| * d1_lb) +
      20 * r * (r + 2 * (|a - 2| + |b|)) /
        (max |1 + 10 * ((a - 2) ^ 2 - b ^ 2)| |20 * (a - 2) * b| * d2_lb) ≤ err)
    (hd1_sq : (1 + a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2 ≠ 0)
    (hd2_sq : (1 + 10 * ((a - 2) ^ 2 - b ^ 2)) ^ 2 + (20 * (a - 2) * b) ^ 2 ≠ 0)
    (hre_lo : re_lo < a - r) (hre_hi : a + r < re_hi)
    (him_lo : im_lo < b - r) (him_hi : b + r < im_hi)
    (hbre_lo : bre_lo < borelReOfPair a b - err)
    (hbim_lo : bim_lo < borelImOfPair a b - err)
    (hbim_hi : borelImOfPair a b + err < bim_hi) :
    ∃ z : ℂ, re_lo < z.re ∧ z.re < re_hi ∧ im_lo < z.im ∧ z.im < im_hi ∧
      doubleLorentzianTenthPoly z = 0 ∧
      doubleLorentzianTenthPoly (starRingEnd ℂ z) = 0 ∧
      IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z) ∧
      IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ))
        (toLp 2 fun _ ↦ starRingEnd ℂ z) ∧
      bre_lo < (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).re ∧
      bim_lo < (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).im ∧
      (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).im < bim_hi := by
  let z₀ : ℂ := ofPair (a, b)
  have htre : ∀ k : Fin 10, (doubleLorentzianTenthTaylor z₀ k).re =
    (complexTenthTaylorPair a b k).1 :=
    fun k ↦ by rw [doubleLorentzianTenthTaylor_ofPair, ofPair_re]
  have htim : ∀ k : Fin 10, (doubleLorentzianTenthTaylor z₀ k).im =
    (complexTenthTaylorPair a b k).2 :=
    fun k ↦ by rw [doubleLorentzianTenthTaylor_ofPair, ofPair_im]
  have hc1' : doubleLorentzianTenthTaylor z₀ 1 ≠ 0 := fun h0 ↦ hc1 (by rw [← htre 1, h0]; rfl)
  have hlip' :
      2 * (|(doubleLorentzianTenthTaylor z₀ 2).re| + |(doubleLorentzianTenthTaylor z₀ 2).im|) * r +
      3 * (|(doubleLorentzianTenthTaylor z₀ 3).re| + |(doubleLorentzianTenthTaylor z₀ 3).im|) *
        r ^ 2 +
      4 * (|(doubleLorentzianTenthTaylor z₀ 4).re| + |(doubleLorentzianTenthTaylor z₀ 4).im|) *
        r ^ 3 +
      5 * (|(doubleLorentzianTenthTaylor z₀ 5).re| + |(doubleLorentzianTenthTaylor z₀ 5).im|) *
        r ^ 4 +
      6 * (|(doubleLorentzianTenthTaylor z₀ 6).re| + |(doubleLorentzianTenthTaylor z₀ 6).im|) *
        r ^ 5 +
      7 * (|(doubleLorentzianTenthTaylor z₀ 7).re| + |(doubleLorentzianTenthTaylor z₀ 7).im|) *
        r ^ 6 +
      8 * (|(doubleLorentzianTenthTaylor z₀ 8).re| + |(doubleLorentzianTenthTaylor z₀ 8).im|) *
        r ^ 7 +
      9 * (|(doubleLorentzianTenthTaylor z₀ 9).re| + |(doubleLorentzianTenthTaylor z₀ 9).im|) *
        r ^ 8 ≤
      (1 / 10 : ℝ) *
        max |(doubleLorentzianTenthTaylor z₀ 1).re| |(doubleLorentzianTenthTaylor z₀ 1).im| := by
    simpa only [htre, htim] using hlip
  have hstep' :
      |(doubleLorentzianTenthTaylor z₀ 0).re| + |(doubleLorentzianTenthTaylor z₀ 0).im| ≤
      (9 / 10 : ℝ) * r *
        max |(doubleLorentzianTenthTaylor z₀ 1).re| |(doubleLorentzianTenthTaylor z₀ 1).im| := by
    simpa only [htre, htim] using hstep
  obtain ⟨z, hmem, hroot, hz_re_lo, hz_re_hi, hz_im_lo, hz_im_hi, -, P', hP', hP'_ne⟩ :=
    exists_unique_doubleLorentzianTenthPoly_root_closedBall hr hc1' hlip' hstep'
  have hofPair_sq : ∀ x y : ℝ, (ofPair (x, y)) ^ 2 = ofPair (x ^ 2 - y ^ 2, 2 * x * y) := by
    intro x y; rw [sq, ofPair_mul]; congr 1; simp only [cmulR]; ext <;> ring
  have h1c : 1 + z₀ ^ 2 = ofPair (1 + a ^ 2 - b ^ 2, 2 * a * b) := by
    dsimp only [z₀]; rw [hofPair_sq]; apply Complex.ext <;> simp [ofPair]; ring
  have hsub2 : z₀ - 2 = ofPair (a - 2, b) := by apply Complex.ext <;> simp [z₀, ofPair]
  have hsub10 : z₀ - (1 / 10 : ℂ) = ofPair (a - 1 / 10, b) := by
    apply Complex.ext <;> simp [z₀, ofPair]
  have h2c : 1 + 10 * (z₀ - 2) ^ 2 = ofPair (1 + 10 * ((a - 2) ^ 2 - b ^ 2), 20 * (a - 2) * b) := by
    rw [hsub2, hofPair_sq]; apply Complex.ext <;> simp [ofPair]; ring
  have hre0 : z₀.re = a := ofPair_re (a, b)
  have him0 : z₀.im = b := ofPair_im (a, b)
  have hd1' : max |(1 + z₀ ^ 2).re| |(1 + z₀ ^ 2).im| -
      r * (r + 2 * (|z₀.re| + |z₀.im|)) ≥ d1_lb := by
    rw [h1c, ofPair_re, ofPair_im, hre0, him0]; exact hd1
  have hd2' : max |(1 + 10 * (z₀ - 2) ^ 2).re| |(1 + 10 * (z₀ - 2) ^ 2).im| -
      10 * r * (r + 2 * (|(z₀ - 2).re| + |(z₀ - 2).im|)) ≥ d2_lb := by
    rw [h2c, hsub2, ofPair_re, ofPair_im, ofPair_re, ofPair_im]; exact hd2
  have herr' :
      r * (r / 2 + (|(z₀ - (1 / 10 : ℂ)).re| + |(z₀ - (1 / 10 : ℂ)).im|)) +
      r * (r + 2 * (|z₀.re| + |z₀.im|)) /
        (5 * (max |(1 + z₀ ^ 2).re| |(1 + z₀ ^ 2).im|) * d1_lb) +
      20 * r * (r + 2 * (|(z₀ - 2).re| + |(z₀ - 2).im|)) /
        ((max |(1 + 10 * (z₀ - 2) ^ 2).re| |(1 + 10 * (z₀ - 2) ^ 2).im|) * d2_lb) ≤ err := by
    rw [hre0, him0, h1c, h2c, hsub2, hsub10]
    simp only [ofPair_re, ofPair_im]
    exact herr
  obtain ⟨hp1, hp2, hre_dist, him_dist⟩ :=
    delay_tenth_poles_and_borel_dist hmem hr.le hd1_pos hd1' hd2_pos hd2' herr'
  obtain ⟨hbv0_re, hbv0_im⟩ := borelValue_doubleLorentzian_ofPair a b hd1_sq hd2_sq
  have hd_re := abs_le.mp hre_dist
  have hd_im := abs_le.mp him_dist
  rw [show z₀ = ofPair (a, b) from rfl, hbv0_re] at hd_re
  rw [show z₀ = ofPair (a, b) from rfl, hbv0_im] at hd_im
  obtain ⟨hroot_c, hnd_c⟩ := nondegenerate_conj_of_simple_root hp1 hp2 hroot hP' hP'_ne
  refine ⟨z, by linarith, by linarith, by linarith, by linarith, hroot, hroot_c,
    (isNondegenerateHolomorphicSaddle_doubleLorentzianPhase_of_poly_deriv
      (y := (1 / 10 : ℂ)) (p := toLp 2 fun _ ↦ z)
      hp1 hp2 doubleLorentzianTenthPoly_apply hroot hP' hP'_ne).1,
    hnd_c, by linarith, by linarith, by linarith⟩

private lemma complex_root_saddle1 :
    ∃ z : ℂ, 22 / 10 < z.re ∧ z.re < 23 / 10 ∧ 5 / 10 < z.im ∧ z.im < 6 / 10 ∧
      doubleLorentzianTenthPoly z = 0 ∧
      doubleLorentzianTenthPoly (starRingEnd ℂ z) = 0 ∧
      IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z) ∧
      IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ))
        (toLp 2 fun _ ↦ starRingEnd ℂ z) ∧
      (16 / 10 : ℝ) < (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).re ∧
      -(26 / 10 : ℝ) < (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).im ∧
      (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).im <
        -(24 / 10 : ℝ) := by
  refine localize_complex_root (a := 227 / 100) (b := 56 / 100) (r := 1 / 200)
    (d1_lb := 5) (d2_lb := 2) (err := 1 / 20)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [complexTenthTaylorPair, cpowR, cmulR, borelReOfPair, borelImOfPair]

private lemma complex_root_saddle4 :
    ∃ z : ℂ, 0 < z.re ∧ z.re < 2 / 100 ∧ -(13 / 10 : ℝ) < z.im ∧ z.im < -(12 / 10 : ℝ) ∧
      doubleLorentzianTenthPoly z = 0 ∧
      doubleLorentzianTenthPoly (starRingEnd ℂ z) = 0 ∧
      IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z) ∧
      IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ))
        (toLp 2 fun _ ↦ starRingEnd ℂ z) ∧
      (14 / 100 : ℝ) < (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).re ∧
      (113 / 100 : ℝ) <
        (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).im := by
  have h :
      ∃ z : ℂ, 0 < z.re ∧ z.re < 2 / 100 ∧ -(13 / 10 : ℝ) < z.im ∧ z.im < -(12 / 10 : ℝ) ∧
        doubleLorentzianTenthPoly z = 0 ∧ doubleLorentzianTenthPoly (starRingEnd ℂ z) = 0 ∧
        IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z) ∧
        IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ))
          (toLp 2 fun _ ↦ starRingEnd ℂ z) ∧
        (14 / 100 : ℝ) < (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).re ∧
        (113 / 100 : ℝ) < (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).im ∧
        (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).im < 116 / 100 := by
    refine localize_complex_root (a := 1 / 100) (b := -32 / 25) (r := 1 / 500)
      (d1_lb := 1 / 2) (d2_lb := 45) (err := 1 / 100)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [complexTenthTaylorPair, cpowR, cmulR, borelReOfPair, borelImOfPair]
  rcases h with ⟨z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩
  exact ⟨z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private lemma complex_root_saddle6 :
    ∃ z : ℂ, -(6 / 100 : ℝ) < z.re ∧ z.re < -(5 / 100 : ℝ) ∧
      -(62 / 100 : ℝ) < z.im ∧ z.im < -(60 / 100 : ℝ) ∧
      doubleLorentzianTenthPoly z = 0 ∧
      doubleLorentzianTenthPoly (starRingEnd ℂ z) = 0 ∧
      IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z) ∧
      IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ))
        (toLp 2 fun _ ↦ starRingEnd ℂ z) ∧
      (7 / 100 : ℝ) < (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).re ∧
      -(12 / 100 : ℝ) < (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).im ∧
      (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).im <
        -(9 / 100 : ℝ) := by
  refine localize_complex_root (a := -11 / 200) (b := -61 / 100) (r := 1 / 500)
    (d1_lb := 1 / 2) (d2_lb := 35) (err := 1 / 100)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [complexTenthTaylorPair, cpowR, cmulR, borelReOfPair, borelImOfPair]

private lemma poly9_exhausts_roots {p : Fin 9 → ℂ} (hinj : Function.Injective p)
    (hroots : ∀ i : Fin 9, doubleLorentzianTenthPoly (p i) = 0) (z : ℂ) :
    doubleLorentzianTenthPoly z = 0 ↔ ∃ i : Fin 9, z = p i := by
  classical
  let Q : Polynomial ℂ :=
    C 1000 * X ^ 9 - C 8100 * X ^ 8 + C 27000 * X ^ 7 - C 51420 * X ^ 6 + C 71090 * X ^ 5 -
      C 77821 * X ^ 4 + C 56300 * X ^ 3 - C 27062 * X ^ 2 + C 13766 * X - C 2481
  have heval : ∀ w : ℂ, Q.eval w = doubleLorentzianTenthPoly w := fun w ↦ by
    rw [doubleLorentzianTenthPoly_eq_poly]
    simp [Q]
  have hcoeff9 : Q.coeff 9 = 1000 := by
    simp [Q, coeff_C_mul, coeff_X_pow]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, coeff_zero] at hcoeff9; norm_num at hcoeff9
  have hdeg_le : Q.natDegree ≤ 9 := by
    dsimp only [Q]
    compute_degree!
  have hsub : Finset.univ.image p ⊆ Q.roots.toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, -, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def, heval]
    exact hroots i
  have hcard_le : Q.roots.toFinset.card ≤ (Finset.univ.image p).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    exact (Multiset.toFinset_card_le Q.roots).trans (Q.card_roots'.trans hdeg_le)
  have heq : Finset.univ.image p = Q.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard_le
  constructor
  · intro hz
    have hmem : z ∈ Finset.univ.image p := by
      rw [heq, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def, heval]
      exact hz
    rcases Finset.mem_image.mp hmem with ⟨i, -, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact hroots i

private def dlBucket (z : ℂ) : Fin 9 :=
  if z.im = 0 then
    if 19 / 10 < z.re then 2 else if 1 < z.re then 3 else 8
  else if z.im < 0 then
    if 1 < z.re then 0 else if z.im < -1 then 4 else 6
  else
    if 1 < z.re then 1 else if 1 < z.im then 5 else 7

private lemma dlBucket_injective {r2 r3 r8 : ℝ} {z1 z4 z6 : ℂ}
    (hr2_lo : 194 / 100 < r2) (hr3_lo : 142 / 100 < r3) (hr3_hi : r3 < 144 / 100)
    (hr8_hi : r8 < 27 / 100) (hz1_re_lo : 22 / 10 < z1.re) (hz1_im_lo : 5 / 10 < z1.im)
    (hz4_re_hi : z4.re < 2 / 100) (hz4_im_hi : z4.im < -(12 / 10 : ℝ))
    (hz6_re_hi : z6.re < -(5 / 100 : ℝ)) (hz6_im_lo : -(62 / 100 : ℝ) < z6.im)
    (hz6_im_hi : z6.im < -(60 / 100 : ℝ)) :
    Function.Injective
      (![starRingEnd ℂ z1, z1, (r2 : ℂ), (r3 : ℂ), z4, starRingEnd ℂ z4, z6, starRingEnd ℂ z6,
        (r8 : ℂ)] : Fin 9 → ℂ) := by
  refine Function.LeftInverse.injective (g := dlBucket) ?_
  refine dl_fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change dlBucket (starRingEnd ℂ z1) = 0
    dsimp only [dlBucket]; rw [Complex.conj_re, Complex.conj_im]
    rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (fun h ↦ by linarith),
      ite_eq_left_iff.mpr (fun h ↦ by linarith)]
  · change dlBucket z1 = 1
    dsimp only [dlBucket]
    rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith),
      ite_eq_left_iff.mpr (fun h ↦ by linarith)]
  · change dlBucket (r2 : ℂ) = 2
    dsimp only [dlBucket]; rw [Complex.ofReal_re, Complex.ofReal_im]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_left_iff.mpr (fun h ↦ by linarith)]
  · change dlBucket (r3 : ℂ) = 3
    dsimp only [dlBucket]; rw [Complex.ofReal_re, Complex.ofReal_im]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_right_iff.mpr (fun h ↦ by linarith),
      ite_eq_left_iff.mpr (fun h ↦ by linarith)]
  · change dlBucket z4 = 4
    dsimp only [dlBucket]
    rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (fun h ↦ by linarith),
      ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (fun h ↦ by linarith)]
  · change dlBucket (starRingEnd ℂ z4) = 5
    dsimp only [dlBucket]; rw [Complex.conj_re, Complex.conj_im]
    rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith),
      ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (fun h ↦ by linarith)]
  · change dlBucket z6 = 6
    dsimp only [dlBucket]
    rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (fun h ↦ by linarith),
      ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith)]
  · change dlBucket (starRingEnd ℂ z6) = 7
    dsimp only [dlBucket]; rw [Complex.conj_re, Complex.conj_im]
    rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith),
      ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith)]
  · change dlBucket (r8 : ℂ) = 8
    dsimp only [dlBucket]; rw [Complex.ofReal_re, Complex.ofReal_im]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_right_iff.mpr (fun h ↦ by linarith),
      ite_eq_right_iff.mpr (fun h ↦ by linarith)]

/-- **Complete Nine-Saddle Localization Theorem at `y = 1 / 10` (`fig:doubleLorentzian`)**:
`doubleLorentzianDelay · (1 / 10)` has exactly 9 pairwise distinct complex critical points
`p : Fin 9 → ℂ` (real saddles at indices `{2, 3, 8}` = paper labels `3, 4, 9`, and three
complex-conjugate pairs `(0, 1)`, `(4, 5)`, `(6, 7)`), exhausting all roots of
`doubleLorentzianCritPoly (1 / 10)`, all `HasDerivAt ... 0` points, all non-pole zeros of
`deriv (fun w ↦ doubleLorentzianDelay w (1 / 10))`, and all holomorphic critical points of
`doubleLorentzianPhase (1 / 10)`. Every saddle is nondegenerate, and its Borel value
$t_i = -i T(p_i, 1/10)$ satisfies all real-part signs and imaginary-part orderings of
`fig:doubleLorentzian`. -/
theorem exists_doubleLorentzian_nine_critical_points_tenth :
    ∃ p : Fin 9 → ℂ,
      Function.Injective p ∧
      (p 2).im = 0 ∧ (p 3).im = 0 ∧ (p 8).im = 0 ∧
      p 0 = starRingEnd ℂ (p 1) ∧ p 5 = starRingEnd ℂ (p 4) ∧ p 7 = starRingEnd ℂ (p 6) ∧
      (p 1).im ≠ 0 ∧ (p 4).im ≠ 0 ∧ (p 6).im ≠ 0 ∧
      (∀ z : ℂ, doubleLorentzianCritPoly (1 / 10 : ℂ) z = 0 ↔ ∃ i : Fin 9, z = p i) ∧
      (∀ z : ℂ, HasDerivAt (fun w ↦ doubleLorentzianDelay w (1 / 10 : ℂ)) 0 z ↔
        ∃ i : Fin 9, z = p i) ∧
      (∀ z : ℂ, 1 + z ^ 2 ≠ 0 → 1 + 10 * (z - 2) ^ 2 ≠ 0 →
        (deriv (fun w ↦ doubleLorentzianDelay w (1 / 10 : ℂ)) z = 0 ↔ ∃ i : Fin 9, z = p i)) ∧
      (∀ q : EuclideanSpace ℂ (Fin 1),
        IsHolomorphicCriticalPoint (doubleLorentzianPhase (1 / 10 : ℂ)) q ↔
          ∃ i : Fin 9, q = toLp 2 fun _ ↦ p i) ∧
      (∀ i : Fin 9, IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ))
        (toLp 2 fun _ ↦ p i)) ∧
      let t : Fin 9 → ℂ := fun i ↦
        borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ p i)
      (t 2).re = 0 ∧ (t 3).re = 0 ∧ (t 8).re = 0 ∧
      (t 0).re < 0 ∧ (t 5).re < 0 ∧ (t 7).re < 0 ∧
      0 < (t 1).re ∧ 0 < (t 4).re ∧ 0 < (t 6).re ∧
      (t 1).im < (t 3).im ∧ (t 3).im < (t 8).im ∧
      (t 8).im < (t 6).im ∧ (t 6).im < (t 2).im ∧
      (∀ j : Fin 9, (t j).im ≤ (t 4).im) := by
  obtain ⟨r2, hr2_lo, -, hr2_root, hr2_nd, ht2_re, ht2_im_lo, ht2_im_hi⟩ := real_root_saddle2
  obtain ⟨r3, hr3_lo, hr3_hi, hr3_root, hr3_nd, ht3_re, ht3_im_lo, ht3_im_hi⟩ := real_root_saddle3
  obtain ⟨r8, -, hr8_hi, hr8_root, hr8_nd, ht8_re, ht8_im_lo, ht8_im_hi⟩ := real_root_saddle8
  obtain ⟨z1, hz1_re_lo, -, hz1_im_lo, -, hz1_root, hz0_root, hz1_nd, hz0_nd,
    ht1_re, -, ht1_im_hi⟩ := complex_root_saddle1
  obtain ⟨z4, -, hz4_re_hi, -, hz4_im_hi, hz4_root, hz5_root, hz4_nd, hz5_nd,
    ht4_re, ht4_im_lo⟩ := complex_root_saddle4
  obtain ⟨z6, -, hz6_re_hi, hz6_im_lo, hz6_im_hi, hz6_root, hz7_root, hz6_nd, hz7_nd,
    ht6_re, ht6_im_lo, ht6_im_hi⟩ := complex_root_saddle6
  let p : Fin 9 → ℂ :=
    ![starRingEnd ℂ z1, z1, (r2 : ℂ), (r3 : ℂ), z4, starRingEnd ℂ z4, z6, starRingEnd ℂ z6,
      (r8 : ℂ)]
  have hinj : Function.Injective p :=
    dlBucket_injective hr2_lo hr3_lo hr3_hi hr8_hi hz1_re_lo hz1_im_lo hz4_re_hi hz4_im_hi
      hz6_re_hi hz6_im_lo hz6_im_hi
  have hroots : ∀ i : Fin 9, doubleLorentzianTenthPoly (p i) = 0 :=
    dl_fin9_forall hz0_root hz1_root hr2_root hr3_root hz4_root hz5_root hz6_root hz7_root hr8_root
  have hnd : ∀ i : Fin 9, IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ))
      (toLp 2 fun _ ↦ p i) :=
    dl_fin9_forall hz0_nd hz1_nd hr2_nd hr3_nd hz4_nd hz5_nd hz6_nd hz7_nd hr8_nd
  have hcrit_iff : ∀ z : ℂ, doubleLorentzianCritPoly (1 / 10 : ℂ) z = 0 ↔ ∃ i : Fin 9, z = p i := by
    intro z
    rw [← poly9_exhausts_roots hinj hroots z, doubleLorentzianTenthPoly_apply, mul_eq_zero]
    simp
  have hp_nonpole : ∀ i : Fin 9, 1 + (p i) ^ 2 ≠ 0 ∧ 1 + 10 * (p i - 2) ^ 2 ≠ 0 := fun i ↦ by
    have hc := (isHolomorphicCriticalPoint_doubleLorentzianPhase_iff_nonpole (1 / 10 : ℂ)
      (toLp 2 fun _ ↦ p i)).mp (hnd i).1
    exact ⟨hc.1, hc.2.1⟩
  have hhasDeriv_iff : ∀ z : ℂ,
      HasDerivAt (fun w ↦ doubleLorentzianDelay w (1 / 10 : ℂ)) 0 z ↔ ∃ i : Fin 9, z = p i := by
    intro z
    rw [hasDerivAt_doubleLorentzianDelay_zero_iff_nonpole, hcrit_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, by rintro ⟨i, rfl⟩; exact ⟨(hp_nonpole i).1, (hp_nonpole i).2, i,
      rfl⟩⟩
  have hderiv_iff : ∀ z : ℂ, 1 + z ^ 2 ≠ 0 → 1 + 10 * (z - 2) ^ 2 ≠ 0 →
      (deriv (fun w ↦ doubleLorentzianDelay w (1 / 10 : ℂ)) z = 0 ↔ ∃ i : Fin 9, z = p i) := by
    intro z h1 h2
    rw [doubleLorentzianDelay_deriv_eq_zero_iff (1 / 10 : ℂ) z h1 h2, hcrit_iff]
  have hphase_iff : ∀ q : EuclideanSpace ℂ (Fin 1),
      IsHolomorphicCriticalPoint (doubleLorentzianPhase (1 / 10 : ℂ)) q ↔
        ∃ i : Fin 9, q = toLp 2 fun _ ↦ p i := by
    intro q
    rw [isHolomorphicCriticalPoint_doubleLorentzianPhase_iff_nonpole, hcrit_iff]
    constructor
    · rintro ⟨_, _, i, hi⟩
      exact ⟨i, by ext k; fin_cases k; exact hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(hp_nonpole i).1, (hp_nonpole i).2, i, rfl⟩
  let t : Fin 9 → ℂ := fun i ↦
    borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ p i)
  have h10 : ((1 / 10 : ℝ) : ℂ) = (1 / 10 : ℂ) := by norm_num
  have ht0_conj := borelValue_doubleLorentzian_conj z1 (1 / 10)
  have ht5_conj := borelValue_doubleLorentzian_conj z4 (1 / 10)
  have ht7_conj := borelValue_doubleLorentzian_conj z6 (1 / 10)
  rw [h10] at ht0_conj ht5_conj ht7_conj
  have ht4_top : ∀ j : Fin 9, (t j).im ≤ (t 4).im := by
    intro j; revert j
    have ht4_eq : (t 4).im =
        (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z4)).im := rfl
    refine dl_fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ starRingEnd ℂ z1)).im
        ≤ (t 4).im
      rw [ht0_conj.2, ht4_eq]; linarith
    · change (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z1)).im ≤ (t 4).im
      rw [ht4_eq]; linarith
    · change (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (r2 : ℂ))).im ≤
        (t 4).im
      rw [ht4_eq]; linarith
    · change (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (r3 : ℂ))).im ≤
        (t 4).im
      rw [ht4_eq]; linarith
    · exact le_rfl
    · change (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ starRingEnd ℂ z4)).im
        ≤ (t 4).im
      rw [ht5_conj.2, ht4_eq]
    · change (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z6)).im ≤ (t 4).im
      rw [ht4_eq]; linarith
    · change (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ starRingEnd ℂ z6)).im
        ≤ (t 4).im
      rw [ht7_conj.2, ht4_eq]; linarith
    · change (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (r8 : ℂ))).im ≤
        (t 4).im
      rw [ht4_eq]; linarith
  refine ⟨p, hinj, by simp [p], by simp [p], by simp [p], rfl, rfl, rfl,
    by change z1.im ≠ 0; linarith, by change z4.im ≠ 0; linarith, by change z6.im ≠ 0; linarith,
    hcrit_iff, hhasDeriv_iff, hderiv_iff, hphase_iff, hnd,
    ht2_re, ht3_re, ht8_re,
    by change (borelValue (doubleLorentzianPhase (1 / 10 : ℂ))
      (toLp 2 fun _ ↦ starRingEnd ℂ z1)).re < 0
       rw [ht0_conj.1]; linarith,
    by change (borelValue (doubleLorentzianPhase (1 / 10 : ℂ))
      (toLp 2 fun _ ↦ starRingEnd ℂ z4)).re < 0
       rw [ht5_conj.1]; linarith,
    by change (borelValue (doubleLorentzianPhase (1 / 10 : ℂ))
      (toLp 2 fun _ ↦ starRingEnd ℂ z6)).re < 0
       rw [ht7_conj.1]; linarith,
    by change 0 < (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z1)).re
       linarith,
    by change 0 < (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z4)).re
       linarith,
    by change 0 < (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z6)).re
       linarith,
    by change (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z1)).im <
         (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (r3 : ℂ))).im; linarith,
    by change (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (r3 : ℂ))).im <
         (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (r8 : ℂ))).im; linarith,
    by change (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (r8 : ℂ))).im <
         (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z6)).im; linarith,
    by change (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z6)).im <
         (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ (r2 : ℂ))).im; linarith,
    ht4_top⟩

/-! ### 3. Nine-Saddle Double-Lorentzian South-East Rule Theorem -/

/-- **Nine-Saddle Double-Lorentzian South-East Rule Theorem (`fig:doubleLorentzian`)**: on `Fin 9`
(indices `0..8` corresponding to saddles `1..9`, with real saddles `{2, 3, 8}` = `3, 4, 9`,
left-half-plane `{0, 5, 7}` = `1, 6, 8`, and right-half-plane `{1, 4, 6}` = `2, 5, 7`),
`southEastRule` selects `{1, 2, 3, 8}` (`2, 3, 4, 9`), while saddle `6` (`7`) remains irrelevant
despite lying in the right half-plane because `(8, 6)` (`9 → 7`) runs North-East and
`K 2 6 = 0, K 3 6 = 0`. -/
theorem southEastRule_doubleLorentzian_nine_saddles {t : Fin 9 → ℂ} {K : Fin 9 → Fin 9 → ℤ}
    {n₀ : Fin 9 → ℤ}
    (ht2_re : (t 2).re = 0) (ht3_re : (t 3).re = 0) (ht8_re : (t 8).re = 0)
    (ht0_re : (t 0).re < 0) (ht5_re : (t 5).re < 0) (ht7_re : (t 7).re < 0)
    (ht1_re : 0 < (t 1).re) (ht6_re : 0 < (t 6).re)
    (ht1_im : (t 1).im < (t 3).im) (ht38_im : (t 3).im < (t 8).im)
    (ht86_im : (t 8).im < (t 6).im) (ht62_im : (t 6).im < (t 2).im)
    (ht4_top : ∀ j : Fin 9, (t j).im ≤ (t 4).im)
    (hK_6 : ∀ j : Fin 9, j ≠ 4 → j ≠ 8 → K j 6 = 0)
    (hK41 : K 4 1 = 0) (hK61 : K 6 1 = 0)
    (hn2 : n₀ 2 ≠ 0) (hn3 : n₀ 3 ≠ 0) (hn8 : n₀ 8 ≠ 0)
    (hn_other : ∀ j : Fin 9, j ≠ 2 → j ≠ 3 → j ≠ 8 → n₀ j = 0)
    (hjump1 : n₀ 2 * K 2 1 + n₀ 3 * K 3 1 + n₀ 8 * K 8 1 ≠ 0) :
    southEastRule t K n₀ 2 = n₀ 2 ∧ southEastRule t K n₀ 3 = n₀ 3 ∧
      southEastRule t K n₀ 8 = n₀ 8 ∧ southEastRule t K n₀ 6 = 0 ∧
      southEastRule t K n₀ 1 = n₀ 2 * K 2 1 + n₀ 3 * K 3 1 + n₀ 8 * K 8 1 ∧
      ¬ IsStrictSouthEast (t 8) (t 6) ∧
      {i : Fin 9 | IsRelevantWeight (southEastRule t K n₀ i)} = {1, 2, 3, 8} := by
  classical
  let Z : Set (Fin 9) := {0, 4, 5, 6, 7}
  have hnZ : ∀ i ∈ Z, n₀ i = 0 := by
    rintro i (rfl | rfl | rfl | rfl | rfl) <;> exact hn_other _ (by decide) (by decide) (by decide)
  have hseed : ∀ j : Fin 9, n₀ j ≠ 0 → (t j).re = 0 :=
    dl_fin9_forall (fun h ↦ absurd (hnZ 0 (by simp [Z])) h)
      (fun h ↦ absurd (hn_other 1 (by decide) (by decide) (by decide)) h)
      (fun _ ↦ ht2_re) (fun _ ↦ ht3_re) (fun h ↦ absurd (hnZ 4 (by simp [Z])) h)
      (fun h ↦ absurd (hnZ 5 (by simp [Z])) h) (fun h ↦ absurd (hnZ 6 (by simp [Z])) h)
      (fun h ↦ absurd (hnZ 7 (by simp [Z])) h) (fun _ ↦ ht8_re)
  have hLHP : ∀ k : Fin 9, (t k).re < 0 → k ∈ Z := by
    intro k hk; revert k hk
    refine dl_fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hk
    all_goals first | (exfalso; linarith) | simp [Z]
  have hZ_closed : ∀ j m : Fin 9, m ∈ Z → IsAdjacentStokes K j m →
      IsStrictSouthEast (t j) (t m) → j ∈ Z := fun j m hm hadj hse ↦ by
    have hr := hse.1; have hi := hse.2; rw [Complex.sub_re] at hr; rw [Complex.sub_im] at hi
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact hLHP j (by linarith)
    · linarith [ht4_top j]
    · exact hLHP j (by linarith)
    · rcases (by by_contra hnot; push Not at hnot; exact hadj (hK_6 j hnot.1 hnot.2) :
        j = 4 ∨ j = 8) with rfl | rfl
      · simp [Z]
      · linarith
    · exact hLHP j (by linarith)
  have hcl := dl_foldl_stokesAngleJump_closed_zero t K hZ_closed
  have hreal_fixed : ∀ (A : List ℝ) (r : Fin 9), (t r).re = 0 →
      A.foldl (fun m θ ↦ stokesAngleJump t K θ m) n₀ r = n₀ r := fun A r hr_re ↦
    (hcl A hnZ).2 r fun j _ hse ↦ hLHP j
      (by have := hse.1; rw [Complex.sub_re, hr_re] at this; linarith)
  have hr2 : southEastRule t K n₀ 2 = n₀ 2 := southEastRule_real_saddle_eq hseed ht2_re
  have hr3 : southEastRule t K n₀ 3 = n₀ 3 := southEastRule_real_saddle_eq hseed ht3_re
  have hr8 : southEastRule t K n₀ 8 = n₀ 8 := southEastRule_real_saddle_eq hseed ht8_re
  have hrZ : ∀ i ∈ Z, southEastRule t K n₀ i = 0 :=
    dl_southEastRule_zero_on_closed t K n₀ hZ_closed hnZ
  have hr1 : southEastRule t K n₀ 1 = n₀ 2 * K 2 1 + n₀ 3 * K 3 1 + n₀ 8 * K 8 1 := by
    have hsrc : ∀ (A : List ℝ) (j : Fin 9), IsAdjacentStokes K j 1 →
        IsStrictSouthEast (t j) (t 1) →
        A.foldl (fun m θ ↦ stokesAngleJump t K θ m) n₀ j = n₀ j := fun A j ↦ by
      revert j; refine dl_fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      exacts [fun _ _ ↦ ((hcl A hnZ).1 0 (by simp [Z])).trans (hnZ 0 (by simp [Z])).symm,
        fun _ hse ↦ absurd hse (not_isStrictSouthEast_self _),
        fun _ _ ↦ hreal_fixed A 2 ht2_re, fun _ _ ↦ hreal_fixed A 3 ht3_re,
        fun hadj _ ↦ absurd hK41 hadj,
        fun _ _ ↦ ((hcl A hnZ).1 5 (by simp [Z])).trans (hnZ 5 (by simp [Z])).symm,
        fun hadj _ ↦ absurd hK61 hadj,
        fun _ _ ↦ ((hcl A hnZ).1 7 (by simp [Z])).trans (hnZ 7 (by simp [Z])).symm,
        fun _ _ ↦ hreal_fixed A 8 ht8_re]
    have hK_if : ∀ (r : Fin 9)
        (inst : Decidable (IsAdjacentStokes K r 1 ∧ IsStrictSouthEast (t r) (t 1))),
        IsStrictSouthEast (t r) (t 1) →
        @ite ℤ (IsAdjacentStokes K r 1 ∧ IsStrictSouthEast (t r) (t 1)) inst (n₀ r * K r 1) 0 =
          n₀ r * K r 1 := fun r inst hse ↦ by
      split_ifs with h
      · rfl
      · have hK : K r 1 = 0 := by_contra fun hne ↦ h ⟨isAdjacentStokes_iff.mpr hne, hse⟩
        simp [hK]
    rw [dl_southEastRule_target_of_fixed t K n₀ 1 hsrc,
      hn_other 1 (by decide) (by decide) (by decide), zero_add, Finset.sum_filter, dl_fin9_sum,
      hK_if 2 _ (dl_isStrictSouthEast_of_lt (by linarith) (by linarith)),
      hK_if 3 _ (dl_isStrictSouthEast_of_lt (by linarith) (by linarith)),
      hK_if 8 _ (dl_isStrictSouthEast_of_lt (by linarith) (by linarith))]
    simp only [hnZ 0 (by simp [Z]), hn_other 1 (by decide) (by decide) (by decide),
      hnZ 4 (by simp [Z]), hnZ 5 (by simp [Z]), hnZ 6 (by simp [Z]), hnZ 7 (by simp [Z]),
      zero_mul, ite_self]; ring
  refine ⟨hr2, hr3, hr8, hrZ 6 (by simp [Z]), hr1, dl_not_isStrictSouthEast_of_im_le ht86_im.le, ?_⟩
  ext i; change IsRelevantWeight (southEastRule t K n₀ i) ↔ i ∈ ({1, 2, 3, 8} : Set (Fin 9))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, isRelevantWeight_iff]
  revert i; refine dl_fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [hr1, hr2, hr3, hr8, hn2, hn3, hn8, hjump1, hrZ, Z]

/-- **Genuine Nine-Saddle Double-Lorentzian South-East Instantiation (`fig:doubleLorentzian`)**:
wires the actual nine pairwise distinct nondegenerate critical points `p : Fin 9 → ℂ` of
`doubleLorentzianPhase (1 / 10)` from `exists_doubleLorentzian_nine_critical_points_tenth` into
`southEastRule_doubleLorentzian_nine_saddles`, yielding the exact relevant saddle set
`{1, 2, 3, 8}` (saddles `2, 3, 4, 9`) with saddle `6` (`7`) irrelevant in the right half-plane. -/
theorem exists_doubleLorentzian_nine_saddles :
    ∃ (p : Fin 9 → ℂ) (K : Fin 9 → Fin 9 → ℤ) (n₀ : Fin 9 → ℤ),
      Function.Injective p ∧
      (∀ q : EuclideanSpace ℂ (Fin 1),
        IsHolomorphicCriticalPoint (doubleLorentzianPhase (1 / 10 : ℂ)) q ↔
          ∃ i : Fin 9, q = toLp 2 fun _ ↦ p i) ∧
      (∀ i : Fin 9, IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase (1 / 10 : ℂ))
        (toLp 2 fun _ ↦ p i)) ∧
      let t : Fin 9 → ℂ := fun i ↦
        borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ p i)
      0 < (t 6).re ∧ southEastRule t K n₀ 6 = 0 ∧ ¬ IsStrictSouthEast (t 8) (t 6) ∧
      {i : Fin 9 | IsRelevantWeight (southEastRule t K n₀ i)} = {1, 2, 3, 8} := by
  obtain ⟨p, hinj, -, -, -, -, -, -, -, -, -, -, -, -, hphase_iff, hnd,
    ht2_re, ht3_re, ht8_re, ht0_re, ht5_re, ht7_re, ht1_re, -, ht6_re,
    ht13_im, ht38_im, ht86_im, ht62_im, ht4_top⟩ :=
    exists_doubleLorentzian_nine_critical_points_tenth
  let t : Fin 9 → ℂ := fun i ↦
    borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ p i)
  let K : Fin 9 → Fin 9 → ℤ := fun j k ↦
    if (j = 2 ∧ k = 1) ∨ (j = 3 ∧ k = 1) ∨ (j = 8 ∧ k = 1) ∨
        (j = 4 ∧ k = 6) ∨ (j = 8 ∧ k = 6) then 1 else 0
  let n₀ : Fin 9 → ℤ := ![0, 0, 1, 1, 0, 0, 0, 0, 1]
  have hK6 : ∀ j : Fin 9, j ≠ 4 → j ≠ 8 → K j 6 = 0 := by
    intro j; revert j; refine dl_fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
  have hno : ∀ j : Fin 9, j ≠ 2 → j ≠ 3 → j ≠ 8 → n₀ j = 0 := by
    intro j; revert j; refine dl_fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
  have hmain := southEastRule_doubleLorentzian_nine_saddles (t := t) (K := K) (n₀ := n₀)
    ht2_re ht3_re ht8_re ht0_re ht5_re ht7_re ht1_re ht6_re ht13_im ht38_im ht86_im ht62_im
    ht4_top hK6 (by decide) (by decide) (by decide) (by decide) (by decide) hno (by decide)
  exact ⟨p, K, n₀, hinj, hphase_iff, hnd, ht6_re, hmain.2.2.2.1, hmain.2.2.2.2.2.1,
    hmain.2.2.2.2.2.2⟩

/-! ### 4. Two-Dimensional Gravitational Lens Potential, Fermat Equations, and 2D Hessian -/

private def lensCoordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ :=
  EuclideanSpace.proj i

@[simp]
private lemma lensCoordCLM_apply {d : ℕ} (i : Fin d) (z : EuclideanSpace ℂ (Fin d)) :
    lensCoordCLM i z = z i := rfl

private lemma hasFDerivAt_lensCoord_comp {d : ℕ} (i : Fin d) {g : ℂ → ℂ} {g' : ℂ}
    {z : EuclideanSpace ℂ (Fin d)} (hg : HasDerivAt g g' (z i)) :
    HasFDerivAt (fun p : EuclideanSpace ℂ (Fin d) ↦ g (p i)) (g' • lensCoordCLM i) z :=
  (hg.comp_hasFDerivAt z (lensCoordCLM i).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp)

private lemma hasFDerivAt_lensCoord_sq {d : ℕ} (i : Fin d) (p : EuclideanSpace ℂ (Fin d)) :
    HasFDerivAt (fun r : EuclideanSpace ℂ (Fin d) ↦ (r i) ^ 2) ((2 * p i) • lensCoordCLM i) p :=
  hasFDerivAt_lensCoord_comp i ((hasDerivAt_pow 2 (p i)).congr_deriv (by simp))

private lemma hasFDerivAt_half_sub_sq {d : ℕ} (i : Fin d) (c : ℂ) (p : EuclideanSpace ℂ (Fin d)) :
    HasFDerivAt (fun r : EuclideanSpace ℂ (Fin d) ↦ (r i - c) ^ 2 / 2)
      ((p i - c) • lensCoordCLM i) p :=
  hasFDerivAt_lensCoord_comp i
    ((((hasDerivAt_id (p i)).sub_const c).pow 2).div_const 2 |>.congr_deriv (by simp))

/-- Two-dimensional lens potential
$\Phi(\bm{y}; x_1, x_2) = \frac{(x_1 - y_1)^2 + (x_2 - y_2)^2}{2} + \frac{2}{1 + x_1^2 + 2 x_2^2}$
on `EuclideanSpace ℂ (Fin 2)`. -/
def lens2DPhase (y₁ y₂ : ℂ) (p : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  ((p 0 - y₁) ^ 2 + (p 1 - y₂) ^ 2) / 2 + 2 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2)

/-- Unapplied definitional form of `lens2DPhase`. -/
theorem lens2DPhase_def (y₁ y₂ : ℂ) :
    lens2DPhase y₁ y₂ = fun p ↦
      ((p 0 - y₁) ^ 2 + (p 1 - y₂) ^ 2) / 2 + 2 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2) := by rfl

/-- Pointwise evaluation of `lens2DPhase`. -/
@[simp, grind =]
theorem lens2DPhase_apply (y₁ y₂ : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    lens2DPhase y₁ y₂ p =
      ((p 0 - y₁) ^ 2 + (p 1 - y₂) ^ 2) / 2 + 2 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2) := by rfl

/-- Real-valued two-dimensional lens potential on `EuclideanSpace ℝ (Fin 2)`. -/
def lens2DPhaseReal (y x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) / 2 + 2 / (1 + (x 0) ^ 2 + 2 * (x 1) ^ 2)

/-- Unapplied definitional form of `lens2DPhaseReal`. -/
theorem lens2DPhaseReal_def (y : EuclideanSpace ℝ (Fin 2)) :
    lens2DPhaseReal y = fun x ↦
      ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) / 2 + 2 / (1 + (x 0) ^ 2 + 2 * (x 1) ^ 2) := by rfl

/-- Pointwise evaluation of `lens2DPhaseReal`. -/
@[simp, grind =]
theorem lens2DPhaseReal_apply (y x : EuclideanSpace ℝ (Fin 2)) :
    lens2DPhaseReal y x =
      ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) / 2 + 2 / (1 + (x 0) ^ 2 + 2 * (x 1) ^ 2) := by rfl

/-- Nonnegativity $0 \le \Phi(\bm{y}; \bm{x})$ of the real 2D lens potential on $\mathbb{R}^2$. -/
theorem lens2DPhaseReal_nonneg (y x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ lens2DPhaseReal y x := by
  rw [lens2DPhaseReal_apply]; positivity

/-- For every $\bm{y} \in \mathbb{R}^2$, `lens2DPhaseReal y` is bounded below on $\mathbb{R}^2$. -/
theorem bddBelow_range_lens2DPhaseReal (y : EuclideanSpace ℝ (Fin 2)) :
    BddBelow (Set.range (lens2DPhaseReal y)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact lens2DPhaseReal_nonneg y x⟩

private lemma hasFDerivAt_lens2DPhase (y₁ y₂ : ℂ) (p : EuclideanSpace ℂ (Fin 2))
    (hden : 1 + (p 0) ^ 2 + 2 * (p 1) ^ 2 ≠ 0) :
    HasFDerivAt (lens2DPhase y₁ y₂)
      (((p 0 - y₁) - 4 * p 0 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2) ^ 2) • lensCoordCLM (0 : Fin 2) +
        ((p 1 - y₂) - 8 * p 1 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2) ^ 2) • lensCoordCLM (1 : Fin 2))
      p := by
  let D : EuclideanSpace ℂ (Fin 2) → ℂ := fun q ↦ 1 + (q 0) ^ 2 + 2 * (q 1) ^ 2
  have hD : HasFDerivAt D
      ((2 * p 0) • lensCoordCLM (0 : Fin 2) + (4 * p 1) • lensCoordCLM (1 : Fin 2)) p :=
    (((hasFDerivAt_lensCoord_sq (0 : Fin 2) p).const_add 1).add
      ((hasFDerivAt_lensCoord_sq (1 : Fin 2) p).const_mul (2 : ℂ))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp; ring)
  have hd_inv : HasDerivAt (fun w : ℂ ↦ 2 / w) (-(2 / (D p) ^ 2)) (D p) :=
    (((hasDerivAt_inv hden).const_mul (2 : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ (div_eq_mul_inv 2 w).symm)).congr_deriv (by ring)
  rw [show lens2DPhase y₁ y₂ = fun r : EuclideanSpace ℂ (Fin 2) ↦
      ((r 0 - y₁) ^ 2 / 2 + (r 1 - y₂) ^ 2 / 2) + 2 / D r by
    ext r; simp only [lens2DPhase_apply, D]; ring]
  exact (((hasFDerivAt_half_sub_sq 0 y₁ p).add (hasFDerivAt_half_sub_sq 1 y₂ p)).add
    (hd_inv.comp_hasFDerivAt p hD)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [D]; ring)

/-- Critical-point equations for the 2D lens potential `lens2DPhase y₁ y₂` away from the singular
locus $1 + p_0^2 + 2 p_1^2 = 0$. -/
theorem isHolomorphicCriticalPoint_lens2DPhase_iff (y₁ y₂ : ℂ) (p : EuclideanSpace ℂ (Fin 2))
    (hden : 1 + (p 0) ^ 2 + 2 * (p 1) ^ 2 ≠ 0) :
    IsHolomorphicCriticalPoint (lens2DPhase y₁ y₂) p ↔
      (p 0 - y₁) - 4 * p 0 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2) ^ 2 = 0 ∧
        (p 1 - y₂) - 8 * p 1 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2) ^ 2 = 0 := by
  have hp := hasFDerivAt_lens2DPhase y₁ y₂ p hden
  rw [isHolomorphicCriticalPoint_iff]
  refine ⟨fun ⟨_, h0⟩ ↦ ?_, fun ⟨hA, hB⟩ ↦ ⟨hp.differentiableAt, ?_⟩⟩
  · have hfd := hp.fderiv.symm.trans h0
    exact ⟨by simpa using ContinuousLinearMap.ext_iff.mp hfd (complexBasisVec 2 0),
      by simpa using ContinuousLinearMap.ext_iff.mp hfd (complexBasisVec 2 1)⟩
  · rw [hp.fderiv, hA, hB]; ext v; simp

/-- Real Fermat critical-point equations for the 2D gravitational lens potential
`lens2DPhase (y 0) (y 1)` along the real image plane `realToComplex 2 x` (where
$1 + x_0^2 + 2 x_1^2 \ge 1 > 0$ automatically avoids the singular locus). -/
theorem lens2DPhase_real_fermat_eq_iff (y x : EuclideanSpace ℝ (Fin 2)) :
    IsHolomorphicCriticalPoint (lens2DPhase (y 0 : ℂ) (y 1 : ℂ)) (realToComplex 2 x) ↔
      x 0 - y 0 = 4 * x 0 / (1 + (x 0) ^ 2 + 2 * (x 1) ^ 2) ^ 2 ∧
        x 1 - y 1 = 8 * x 1 / (1 + (x 0) ^ 2 + 2 * (x 1) ^ 2) ^ 2 := by
  have hden_r : (0 : ℝ) < 1 + (x 0) ^ 2 + 2 * (x 1) ^ 2 := by positivity
  have hden : 1 + (realToComplex 2 x 0) ^ 2 + 2 * (realToComplex 2 x 1) ^ 2 ≠ 0 := by
    rw [realToComplex_apply, realToComplex_apply]
    intro h0
    have hre := congrArg Complex.re h0
    norm_num [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add] at hre
    linarith
  rw [isHolomorphicCriticalPoint_lens2DPhase_iff _ _ _ hden,
    realToComplex_apply, realToComplex_apply]
  have h0 : ((x 0 : ℂ) - (y 0 : ℂ)) -
      4 * (x 0 : ℂ) / (1 + (x 0 : ℂ) ^ 2 + 2 * (x 1 : ℂ) ^ 2) ^ 2 = 0 ↔
      x 0 - y 0 = 4 * x 0 / (1 + (x 0) ^ 2 + 2 * (x 1) ^ 2) ^ 2 := by
    rw [sub_eq_zero, ← Complex.ofReal_inj]; push_cast; rfl
  have h1 : ((x 1 : ℂ) - (y 1 : ℂ)) -
      8 * (x 1 : ℂ) / (1 + (x 0 : ℂ) ^ 2 + 2 * (x 1 : ℂ) ^ 2) ^ 2 = 0 ↔
      x 1 - y 1 = 8 * x 1 / (1 + (x 0) ^ 2 + 2 * (x 1) ^ 2) ^ 2 := by
    rw [sub_eq_zero, ← Complex.ofReal_inj]; push_cast; rfl
  rw [h0, h1]

private lemma complexHessian_lens2DPhase_all (y₁ y₂ : ℂ) (p : EuclideanSpace ℂ (Fin 2))
    (hden : 1 + (p 0) ^ 2 + 2 * (p 1) ^ 2 ≠ 0) :
    let D := 1 + (p 0) ^ 2 + 2 * (p 1) ^ 2
    complexHessian (lens2DPhase y₁ y₂) p 0 0 = 1 - 4 / D ^ 2 + 16 * (p 0) ^ 2 / D ^ 3 ∧
      complexHessian (lens2DPhase y₁ y₂) p 0 1 = 32 * p 0 * p 1 / D ^ 3 ∧
      complexHessian (lens2DPhase y₁ y₂) p 1 0 = 32 * p 0 * p 1 / D ^ 3 ∧
      complexHessian (lens2DPhase y₁ y₂) p 1 1 = 1 - 8 / D ^ 2 + 64 * (p 1) ^ 2 / D ^ 3 := by
  intro D
  let Dfun : EuclideanSpace ℂ (Fin 2) → ℂ := fun q ↦ 1 + (q 0) ^ 2 + 2 * (q 1) ^ 2
  let A : EuclideanSpace ℂ (Fin 2) → ℂ := fun q ↦ (q 0 - y₁) - 4 * q 0 / (Dfun q) ^ 2
  let B : EuclideanSpace ℂ (Fin 2) → ℂ := fun q ↦ (q 1 - y₂) - 8 * q 1 / (Dfun q) ^ 2
  let L₀ : ℂ →L[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ) :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (lensCoordCLM (0 : Fin 2))
  let L₁ : ℂ →L[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ) :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (lensCoordCLM (1 : Fin 2))
  have hopen : IsOpen {q : EuclideanSpace ℂ (Fin 2) | Dfun q ≠ 0} :=
    isOpen_ne.preimage (by
      dsimp only [Dfun]
      exact (continuous_const.add ((lensCoordCLM (0 : Fin 2)).continuous.pow 2)).add
        (continuous_const.mul ((lensCoordCLM (1 : Fin 2)).continuous.pow 2)))
  have hD_ne : D ≠ 0 := hden
  have hev : fderiv ℂ (lens2DPhase y₁ y₂) =ᶠ[𝓝 p] (⇑L₀ ∘ A + ⇑L₁ ∘ B) := by
    filter_upwards [hopen.mem_nhds hden] with q hq
    exact (hasFDerivAt_lens2DPhase y₁ y₂ q hq).fderiv
  have hD : HasFDerivAt Dfun
      ((2 * p 0) • lensCoordCLM (0 : Fin 2) + (4 * p 1) • lensCoordCLM (1 : Fin 2)) p :=
    (((hasFDerivAt_lensCoord_sq (0 : Fin 2) p).const_add 1).add
      ((hasFDerivAt_lensCoord_sq (1 : Fin 2) p).const_mul (2 : ℂ))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp; ring)
  have hDsq : HasFDerivAt (fun q ↦ (Dfun q) ^ 2)
      ((4 * p 0 * D) • lensCoordCLM (0 : Fin 2) + (8 * p 1 * D) • lensCoordCLM (1 : Fin 2)) p :=
    (hD.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp only [smul_apply, add_apply, lensCoordCLM_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      change (2 : ℂ) * D * (2 * p 0 * v 0 + 4 * p 1 * v 1) = _
      ring)
  have hDinv2 : HasFDerivAt (fun q ↦ ((Dfun q) ^ 2)⁻¹)
      ((-4 * p 0 / D ^ 3) • lensCoordCLM (0 : Fin 2) +
        (-8 * p 1 / D ^ 3) • lensCoordCLM (1 : Fin 2)) p := by
    refine ((hasDerivAt_inv (pow_ne_zero 2 hD_ne)).comp_hasFDerivAt p hDsq).congr_fderiv ?_
    ext v; simp only [smul_apply, add_apply, lensCoordCLM_apply, smul_eq_mul]
    field_simp [hD_ne]; ring
  have hA : HasFDerivAt A
      ((1 - 4 / D ^ 2 + 16 * (p 0) ^ 2 / D ^ 3) • lensCoordCLM (0 : Fin 2) +
        (32 * p 0 * p 1 / D ^ 3) • lensCoordCLM (1 : Fin 2)) p := by
    have hfun : A = fun q ↦ (q 0 - y₁) - (4 * q 0) * ((Dfun q) ^ 2)⁻¹ := by
      ext q; simp only [A, div_eq_mul_inv]
    rw [hfun]
    have h1 : HasFDerivAt (fun q : EuclideanSpace ℂ (Fin 2) ↦ q 0 - y₁)
        (lensCoordCLM (0 : Fin 2)) p := (lensCoordCLM (0 : Fin 2)).hasFDerivAt.sub_const y₁
    have h2 : HasFDerivAt (fun q : EuclideanSpace ℂ (Fin 2) ↦ 4 * q 0)
        ((4 : ℂ) • lensCoordCLM (0 : Fin 2)) p :=
      (lensCoordCLM (0 : Fin 2)).hasFDerivAt.const_mul (4 : ℂ)
    refine (h1.sub (h2.mul hDinv2)).congr_fderiv ?_
    ext v; simp only [sub_apply, add_apply, smul_apply, lensCoordCLM_apply, smul_eq_mul]
    change v 0 - (4 * p 0 * (-4 * p 0 / D ^ 3 * v 0 + -8 * p 1 / D ^ 3 * v 1) +
        (D ^ 2)⁻¹ * (4 * v 0)) = _
    field_simp [hD_ne]; ring
  have hB : HasFDerivAt B
      ((32 * p 0 * p 1 / D ^ 3) • lensCoordCLM (0 : Fin 2) +
        (1 - 8 / D ^ 2 + 64 * (p 1) ^ 2 / D ^ 3) • lensCoordCLM (1 : Fin 2)) p := by
    have hfun : B = fun q ↦ (q 1 - y₂) - (8 * q 1) * ((Dfun q) ^ 2)⁻¹ := by
      ext q; simp only [B, div_eq_mul_inv]
    rw [hfun]
    have h1 : HasFDerivAt (fun q : EuclideanSpace ℂ (Fin 2) ↦ q 1 - y₂)
        (lensCoordCLM (1 : Fin 2)) p := (lensCoordCLM (1 : Fin 2)).hasFDerivAt.sub_const y₂
    have h2 : HasFDerivAt (fun q : EuclideanSpace ℂ (Fin 2) ↦ 8 * q 1)
        ((8 : ℂ) • lensCoordCLM (1 : Fin 2)) p :=
      (lensCoordCLM (1 : Fin 2)).hasFDerivAt.const_mul (8 : ℂ)
    refine (h1.sub (h2.mul hDinv2)).congr_fderiv ?_
    ext v; simp only [sub_apply, add_apply, smul_apply, lensCoordCLM_apply, smul_eq_mul]
    change v 1 - (8 * p 1 * (-4 * p 0 / D ^ 3 * v 0 + -8 * p 1 / D ^ 3 * v 1) +
        (D ^ 2)⁻¹ * (8 * v 1)) = _
    field_simp [hD_ne]; ring
  have h2 := (L₀.hasFDerivAt.comp p hA).add (L₁.hasFDerivAt.comp p hB)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [complexHessian_apply, hev.fderiv_eq, h2.fderiv]; simp [L₀, L₁, lensCoordCLM_apply]
  · rw [complexHessian_apply, hev.fderiv_eq, h2.fderiv]; simp [L₀, L₁, lensCoordCLM_apply]
  · rw [complexHessian_apply, hev.fderiv_eq, h2.fderiv]; simp [L₀, L₁, lensCoordCLM_apply]
  · rw [complexHessian_apply, hev.fderiv_eq, h2.fderiv]; simp [L₀, L₁, lensCoordCLM_apply]

/-- The $(0, 0)$ complex Hessian entry of `lens2DPhase y₁ y₂` away from the singular locus. -/
theorem complexHessian_lens2DPhase_00 (y₁ y₂ : ℂ) (p : EuclideanSpace ℂ (Fin 2))
    (hden : 1 + (p 0) ^ 2 + 2 * (p 1) ^ 2 ≠ 0) :
    complexHessian (lens2DPhase y₁ y₂) p 0 0 =
      1 - 4 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2) ^ 2 +
        16 * (p 0) ^ 2 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2) ^ 3 :=
  (complexHessian_lens2DPhase_all y₁ y₂ p hden).1

/-- The $(0, 1)$ complex Hessian entry of `lens2DPhase y₁ y₂` away from the singular locus. -/
theorem complexHessian_lens2DPhase_01 (y₁ y₂ : ℂ) (p : EuclideanSpace ℂ (Fin 2))
    (hden : 1 + (p 0) ^ 2 + 2 * (p 1) ^ 2 ≠ 0) :
    complexHessian (lens2DPhase y₁ y₂) p 0 1 =
      32 * p 0 * p 1 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2) ^ 3 :=
  (complexHessian_lens2DPhase_all y₁ y₂ p hden).2.1

/-- The $(1, 0)$ complex Hessian entry of `lens2DPhase y₁ y₂` away from the singular locus. -/
theorem complexHessian_lens2DPhase_10 (y₁ y₂ : ℂ) (p : EuclideanSpace ℂ (Fin 2))
    (hden : 1 + (p 0) ^ 2 + 2 * (p 1) ^ 2 ≠ 0) :
    complexHessian (lens2DPhase y₁ y₂) p 1 0 =
      32 * p 0 * p 1 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2) ^ 3 :=
  (complexHessian_lens2DPhase_all y₁ y₂ p hden).2.2.1

/-- The $(1, 1)$ complex Hessian entry of `lens2DPhase y₁ y₂` away from the singular locus. -/
theorem complexHessian_lens2DPhase_11 (y₁ y₂ : ℂ) (p : EuclideanSpace ℂ (Fin 2))
    (hden : 1 + (p 0) ^ 2 + 2 * (p 1) ^ 2 ≠ 0) :
    complexHessian (lens2DPhase y₁ y₂) p 1 1 =
      1 - 8 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2) ^ 2 +
        64 * (p 1) ^ 2 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2) ^ 3 :=
  (complexHessian_lens2DPhase_all y₁ y₂ p hden).2.2.2

/-- Exact two-dimensional complex Hessian determinant of `lens2DPhase y₁ y₂` away from the
singular locus $1 + p_0^2 + 2 p_1^2 = 0$ (whose vanishing defines the 2D lensing caustic). -/
theorem lens2DPhase_hessianDet (y₁ y₂ : ℂ) (p : EuclideanSpace ℂ (Fin 2))
    (hden : 1 + (p 0) ^ 2 + 2 * (p 1) ^ 2 ≠ 0) :
    (complexHessian (lens2DPhase y₁ y₂) p).det =
      (1 - 4 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2) ^ 2 +
          16 * (p 0) ^ 2 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2) ^ 3) *
        (1 - 8 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2) ^ 2 +
          64 * (p 1) ^ 2 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2) ^ 3) -
        (32 * p 0 * p 1 / (1 + (p 0) ^ 2 + 2 * (p 1) ^ 2) ^ 3) ^ 2 := by
  rw [Matrix.det_fin_two, complexHessian_lens2DPhase_00 y₁ y₂ p hden,
    complexHessian_lens2DPhase_01 y₁ y₂ p hden, complexHessian_lens2DPhase_10 y₁ y₂ p hden,
    complexHessian_lens2DPhase_11 y₁ y₂ p hden]
  ring

/-- On-axis nondegeneracy witness for the 2D gravitational lens: for source position $\bm{y} = 0$,
the origin $\bm{x} = 0$ is a nondegenerate holomorphic saddle with complex Hessian determinant
$\det \mathcal{H} \Phi(0; 0) = 21$. -/
theorem lens2DPhase_origin_isNondegenerate :
    IsNondegenerateHolomorphicSaddle (lens2DPhase 0 0) (0 : EuclideanSpace ℂ (Fin 2)) ∧
      (complexHessian (lens2DPhase 0 0) (0 : EuclideanSpace ℂ (Fin 2))).det = 21 := by
  have hden : 1 + ((0 : EuclideanSpace ℂ (Fin 2)) 0) ^ 2 +
      2 * ((0 : EuclideanSpace ℂ (Fin 2)) 1) ^ 2 ≠ 0 := by norm_num
  have hdet : (complexHessian (lens2DPhase 0 0) (0 : EuclideanSpace ℂ (Fin 2))).det = 21 := by
    rw [lens2DPhase_hessianDet 0 0 0 hden]; norm_num
  refine ⟨⟨(isHolomorphicCriticalPoint_lens2DPhase_iff 0 0 0 hden).mpr (by norm_num), ?_⟩, hdet⟩
  rw [hdet]; norm_num

end

end Papers.arxiv_2606_28271

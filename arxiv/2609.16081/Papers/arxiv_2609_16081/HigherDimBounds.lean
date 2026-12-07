module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Largest Circle Enclosing
   Exactly $n$ Interior Lattice Points. II", arXiv:2609.16081 (v1),
   https://arxiv.org/abs/2609.16081. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16081.MainTheorems
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.NumberTheory.Transcendental.Lindemann.Corollaries

/-!
# Higher-Dimensional Volume-Radius Bounds and Irrationality of $\pi^2$

Formalizes the strict lower-bound half of the higher-dimensional volume-radius theorem in
Section 7 (`arxiv2.tex:657-663`) of Jianqiang Zhao, *"Largest Circle Enclosing Exactly $n$
Interior Lattice Points. II"* (`arXiv:2609.16081v1`):

- `irrational_pi_sq`: Niven's proof that $\pi^2 \notin \mathbb{Q}$.
- `rational_sq_radius_of_mem_span_decorations`: every $(d - 1)$-sphere in $\mathbb{R}^d$ whose
  center lies in the affine span of its integer decorations has rational squared radius
  $r^2 \in \mathbb{Q}$.
- `lubor_dim_bounds_of_conjecture`: under `ExistsVolNEnclosingSphereConjecture d`, the strict
  inequality
  $$(n \Gamma(d/2 + 1))^{1/d} / \sqrt{\pi} < R_n^{(d)}
    < (n \Gamma(d/2 + 1))^{1/d} / \sqrt{\pi} + \sqrt{d}$$
  holds for every dimension $d \ge 2$ and every $n \ge 0$ under standard Lean axioms (discharging
  the transcendence of $\pi$ via `TauCeti.transcendental_pi`).

## Source correspondence

- `arxiv2.tex` (`arXiv:2609.16081v1`):
  - Section 7, Conjecture 25(a) and Theorem 26 (lines 657–663).
-/

public section

namespace Papers.arxiv_2609_16081

open Metric Matrix

/-! ### 1. Niven's proof of the irrationality of $\pi^2$ -/

private lemma polynomial_hasDerivAt (Q : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t ↦ Q.eval t) (Q.derivative.eval x) x := by
  induction Q using Polynomial.induction_on' with
  | add P R ihP ihR =>
    have h1 : (fun t ↦ (P + R).eval t) = (fun t ↦ P.eval t) + (fun t ↦ R.eval t) := by
      ext t; exact Polynomial.eval_add
    rw [h1, Polynomial.derivative_add, Polynomial.eval_add]
    exact ihP.add ihR
  | monomial k c =>
    simpa [Polynomial.eval_monomial, Polynomial.derivative_monomial, mul_assoc] using
      (hasDerivAt_pow k x).const_mul c

private noncomputable def nivenPoly (n : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ n * (1 - Polynomial.X) ^ n

private lemma nivenPoly_natDegree_le (n : ℕ) : (nivenPoly n).natDegree ≤ 2 * n := by
  dsimp [nivenPoly]
  have h1 : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp
  calc (Polynomial.X ^ n * (1 - Polynomial.X) ^ n : Polynomial ℤ).natDegree
      ≤ (Polynomial.X ^ n : Polynomial ℤ).natDegree +
          ((1 - Polynomial.X) ^ n : Polynomial ℤ).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ n + n * (1 - Polynomial.X : Polynomial ℤ).natDegree := by
        gcongr
        · exact Polynomial.natDegree_X_pow_le n
        · exact Polynomial.natDegree_pow_le
    _ ≤ n + n * 1 := by gcongr
    _ = 2 * n := by omega

private lemma nivenPoly_coeff_lt (n k : ℕ) (hk : k < n) : (nivenPoly n).coeff k = 0 := by
  dsimp [nivenPoly]
  rw [Polynomial.coeff_X_pow_mul']
  simp [hk]

private lemma nivenPoly_comp_one_sub (n : ℕ) :
    (nivenPoly n).comp (1 - Polynomial.X) = nivenPoly n := by
  dsimp [nivenPoly]
  simp [Polynomial.mul_comp, Polynomial.pow_comp, mul_comm]

private lemma iterate_derivative_eval_zero_dvd (n k : ℕ) :
    ∃ z : ℤ, (((Polynomial.derivative^[k] (nivenPoly n)).eval 0 : ℤ) : ℝ) =
      (n.factorial : ℝ) * (z : ℝ) := by
  have heval0 : (Polynomial.derivative^[k] (nivenPoly n)).eval 0 =
      (k.factorial : ℤ) * (nivenPoly n).coeff k := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul]
  by_cases hkn : k < n
  · refine ⟨0, ?_⟩
    rw [heval0, nivenPoly_coeff_lt n k hkn]
    simp
  · push Not at hkn
    obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hkn
    refine ⟨(m : ℤ) * (nivenPoly n).coeff k, ?_⟩
    rw [heval0, hm]
    push_cast
    ring

private lemma iterate_derivative_comp_one_sub (P : Polynomial ℤ) (k : ℕ) :
    Polynomial.derivative^[k] (P.comp (1 - Polynomial.X)) =
      (-1 : Polynomial ℤ) ^ k * (Polynomial.derivative^[k] P).comp (1 - Polynomial.X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_mul, Polynomial.derivative_pow]
    have hd1 : Polynomial.derivative (-1 : Polynomial ℤ) = 0 := by
      rw [Polynomial.derivative_neg, Polynomial.derivative_one, neg_zero]
    rw [hd1]
    simp only [mul_zero, zero_mul, zero_add]
    rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub, Function.iterate_succ_apply']
    ring

private lemma iterate_derivative_eval_one_dvd (n k : ℕ) :
    ∃ z : ℤ, (((Polynomial.derivative^[k] (nivenPoly n)).eval 1 : ℤ) : ℝ) =
      (n.factorial : ℝ) * (z : ℝ) := by
  obtain ⟨z₀, hz₀⟩ := iterate_derivative_eval_zero_dvd n k
  have hcomp := iterate_derivative_comp_one_sub (nivenPoly n) k
  rw [nivenPoly_comp_one_sub] at hcomp
  have hev := congr_arg (fun Q : Polynomial ℤ ↦ Q.eval 0) hcomp
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, sub_zero] at hev
  refine ⟨(-1 : ℤ) ^ k * z₀, ?_⟩
  have hevR : (((Polynomial.derivative^[k] (nivenPoly n)).eval 0 : ℤ) : ℝ) =
      ((-1 : ℤ) ^ k : ℝ) * (((Polynomial.derivative^[k] (nivenPoly n)).eval 1 : ℤ) : ℝ) := by
    exact_mod_cast hev
  have hsign : ((-1 : ℤ) ^ k : ℝ) * ((-1 : ℤ) ^ k : ℝ) = 1 := by
    rw [← pow_add, ← two_mul]; norm_num
  calc (((Polynomial.derivative^[k] (nivenPoly n)).eval 1 : ℤ) : ℝ)
      = ((-1 : ℤ) ^ k : ℝ) * (((-1 : ℤ) ^ k : ℝ) *
          (((Polynomial.derivative^[k] (nivenPoly n)).eval 1 : ℤ) : ℝ)) := by
        rw [← mul_assoc, hsign, one_mul]
    _ = ((-1 : ℤ) ^ k : ℝ) * (((Polynomial.derivative^[k] (nivenPoly n)).eval 0 : ℤ) : ℝ) := by
        rw [← hevR]
    _ = (n.factorial : ℝ) * (((-1 : ℤ) ^ k * z₀ : ℤ) : ℝ) := by
        rw [hz₀]; push_cast; ring

/-- Niven's theorem: `π ^ 2` is irrational. -/
theorem irrational_pi_sq : Irrational (Real.pi ^ 2) := by
  rw [Irrational, Set.mem_range]
  rintro ⟨q, hq⟩
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (q : ℝ) := hq ▸ hpi2_pos
    exact_mod_cast this
  let a : ℕ := q.num.natAbs
  let b : ℕ := q.den
  have hb_pos : 0 < b := q.pos
  have ha_pos : 0 < a := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq_pos.ne')
  have hpi2_eq : Real.pi ^ 2 = (a : ℝ) / (b : ℝ) := by
    rw [← hq, ← Rat.num_div_den q, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq_pos.le
    have ha_cast : (a : ℝ) = (q.num : ℝ) := by
      dsimp [a]
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_nonneg]
    rw [ha_cast]
  have hex_n : ∃ n : ℕ, Real.pi * (a : ℝ) ^ n / (n.factorial : ℝ) < 1 := by
    have htend : Filter.Tendsto (fun n : ℕ ↦ Real.pi * ((a : ℝ) ^ n / (n.factorial : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (a : ℝ)).const_mul Real.pi
    rcases (htend.eventually (gt_mem_nhds zero_lt_one)).exists with ⟨n, hn⟩
    exact ⟨n, by simpa [mul_div_assoc] using hn⟩
  obtain ⟨n, hn_small⟩ := hex_n
  let P : Polynomial ℝ := ((n.factorial : ℝ)⁻¹) • (nivenPoly n).map (Int.castRingHom ℝ)
  let dP : ℕ → Polynomial ℝ := fun k ↦ Polynomial.derivative^[k] P
  have hiter : ∀ k : ℕ, dP k = ((n.factorial : ℝ)⁻¹) •
      ((Polynomial.derivative^[k] (nivenPoly n)).map (Int.castRingHom ℝ)) := by
    intro k
    dsimp [dP, P]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_smul,
        Function.iterate_succ_apply', Polynomial.derivative_map]
  have hdP_zero : ∀ k : ℕ, ∃ z : ℤ, (dP k).eval 0 = (z : ℝ) := by
    intro k
    obtain ⟨z, hz⟩ := iterate_derivative_eval_zero_dvd n k
    refine ⟨z, ?_⟩
    rw [hiter k, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_map, Polynomial.eval₂_at_zero,
      Polynomial.coeff_zero_eq_eval_zero]
    change ((n.factorial : ℝ)⁻¹) * (((Polynomial.derivative^[k] (nivenPoly n)).eval 0 : ℤ) : ℝ) =
      (z : ℝ)
    rw [hz, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  have hdP_one : ∀ k : ℕ, ∃ z : ℤ, (dP k).eval 1 = (z : ℝ) := by
    intro k
    obtain ⟨z, hz⟩ := iterate_derivative_eval_one_dvd n k
    refine ⟨z, ?_⟩
    rw [hiter k, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_map]
    have hev1 : Polynomial.eval₂ (Int.castRingHom ℝ) 1 (Polynomial.derivative^[k] (nivenPoly n)) =
        (((Polynomial.derivative^[k] (nivenPoly n)).eval 1 : ℤ) : ℝ) := by
      induction (Polynomial.derivative^[k] (nivenPoly n)) using Polynomial.induction_on' with
      | add Q₁ Q₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | monomial m c => simp
    rw [hev1, hz, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  have hdP_top : dP (2 * n + 2) = 0 := by
    dsimp [dP, P]
    have hdeg : P.natDegree ≤ 2 * n := by
      dsimp [P]
      exact le_trans (Polynomial.natDegree_smul_le _ _)
        (le_trans (Polynomial.natDegree_map_le) (nivenPoly_natDegree_le n))
    have hlt : P.natDegree < 2 * n + 2 := by omega
    exact @Polynomial.iterate_derivative_eq_zero ℝ _ P (2 * n + 2) hlt
  let G : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k * (a : ℝ) ^ (n - k) * (b : ℝ) ^ k * (dP (2 * k)).eval x
  have hG0_int : ∃ z : ℤ, G 0 = (z : ℝ) := by
    choose z0 hz0 using hdP_zero
    refine ⟨∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * (a : ℤ) ^ (n - k) * (b : ℤ) ^ k * z0 (2 * k), ?_⟩
    dsimp [G]; push_cast; simp [hz0]
  have hG1_int : ∃ z : ℤ, G 1 = (z : ℝ) := by
    choose z1 hz1 using hdP_one
    refine ⟨∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * (a : ℤ) ^ (n - k) * (b : ℤ) ^ k * z1 (2 * k), ?_⟩
    dsimp [G]; push_cast; simp [hz1]
  let G' : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k * (a : ℝ) ^ (n - k) * (b : ℝ) ^ k * (dP (2 * k + 1)).eval x
  let G'' : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k * (a : ℝ) ^ (n - k) * (b : ℝ) ^ k * (dP (2 * k + 2)).eval x
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (G' x) x := by
    intro x
    dsimp [G, G']
    refine HasDerivAt.fun_sum (fun k _ ↦ ?_)
    have hd : HasDerivAt (fun t ↦ (dP (2 * k)).eval t) ((dP (2 * k + 1)).eval x) x := by
      simpa [dP, Function.iterate_succ_apply'] using polynomial_hasDerivAt (dP (2 * k)) x
    simpa [mul_assoc] using hd.const_mul ((-1 : ℝ) ^ k * (a : ℝ) ^ (n - k) * (b : ℝ) ^ k)
  have hG'_deriv : ∀ x : ℝ, HasDerivAt G' (G'' x) x := by
    intro x
    dsimp [G', G'']
    refine HasDerivAt.fun_sum (fun k _ ↦ ?_)
    have hd : HasDerivAt (fun t ↦ (dP (2 * k + 1)).eval t) ((dP (2 * k + 2)).eval x) x := by
      simpa [dP, Function.iterate_succ_apply'] using polynomial_hasDerivAt (dP (2 * k + 1)) x
    simpa [mul_assoc] using hd.const_mul ((-1 : ℝ) ^ k * (a : ℝ) ^ (n - k) * (b : ℝ) ^ k)
  have htelescope : ∀ x : ℝ,
      G'' x + Real.pi ^ 2 * G x = (a : ℝ) ^ (n + 1) / (b : ℝ) * P.eval x := by
    intro x
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    rw [hpi2_eq]
    suffices hmul : (b : ℝ) * (G'' x + ((a : ℝ) / (b : ℝ)) * G x) =
        (a : ℝ) ^ (n + 1) * P.eval x by
      calc G'' x + ((a : ℝ) / (b : ℝ)) * G x
          = ((b : ℝ) * (G'' x + ((a : ℝ) / (b : ℝ)) * G x)) / (b : ℝ) :=
            (mul_div_cancel_left₀ _ hb_ne).symm
        _ = (a : ℝ) ^ (n + 1) * P.eval x / (b : ℝ) := by rw [hmul]
        _ = (a : ℝ) ^ (n + 1) / (b : ℝ) * P.eval x := by ring
    have hsplit_G : (b : ℝ) * (((a : ℝ) / (b : ℝ)) * G x) = (a : ℝ) * G x := by
      rw [← mul_assoc, mul_div_cancel₀ _ hb_ne]
    rw [mul_add, hsplit_G]
    dsimp [G'', G]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ']
    have hlast : (b : ℝ) * ((-1 : ℝ) ^ n * (a : ℝ) ^ (n - n) * (b : ℝ) ^ n *
        (dP (2 * n + 2)).eval x) = 0 := by
      simp [hdP_top]
    have hfirst : (a : ℝ) * ((-1 : ℝ) ^ 0 * (a : ℝ) ^ (n - 0) * (b : ℝ) ^ 0 *
        (dP (2 * 0)).eval x) = (a : ℝ) ^ (n + 1) * P.eval x := by
      simp only [dP, Nat.mul_zero, Function.iterate_zero, id_eq, pow_zero, Nat.sub_zero,
        one_mul, mul_one]
      rw [pow_succ', mul_assoc]
    have hcancel :
        (∑ k ∈ Finset.range n, (b : ℝ) * ((-1 : ℝ) ^ k * (a : ℝ) ^ (n - k) * (b : ℝ) ^ k *
          (dP (2 * k + 2)).eval x)) +
        (∑ k ∈ Finset.range n, (a : ℝ) * ((-1 : ℝ) ^ (k + 1) * (a : ℝ) ^ (n - (k + 1)) *
          (b : ℝ) ^ (k + 1) * (dP (2 * (k + 1))).eval x)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun k hk ↦ ?_)
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hpow_a : (a : ℝ) ^ (n - k) = (a : ℝ) * (a : ℝ) ^ (n - (k + 1)) := by
        have : n - k = (n - (k + 1)) + 1 := by omega
        rw [this, pow_succ']
      have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hpow_a, hidx, pow_succ]
      ring
    rw [hlast, add_zero, hfirst]
    linarith [hcancel]
  let H : ℝ → ℝ := fun x ↦ G' x * Real.sin (Real.pi * x) - Real.pi * G x * Real.cos (Real.pi * x)
  have hH_deriv : ∀ x : ℝ,
      HasDerivAt H ((a : ℝ) ^ (n + 1) / (b : ℝ) * P.eval x * Real.sin (Real.pi * x)) x := by
    intro x
    have hsin :
        HasDerivAt (fun t ↦ Real.sin (Real.pi * t)) (Real.cos (Real.pi * x) * Real.pi) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
    have hcos :
        HasDerivAt (fun t ↦ Real.cos (Real.pi * t)) (-Real.sin (Real.pi * x) * Real.pi) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_cos (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
    have h1 := (hG'_deriv x).mul hsin
    have h2 := ((hG_deriv x).const_mul Real.pi).mul hcos
    convert h1.sub h2 using 1
    symm
    have ht := htelescope x
    calc G'' x * Real.sin (Real.pi * x) + G' x * (Real.cos (Real.pi * x) * Real.pi) -
          (Real.pi * G' x * Real.cos (Real.pi * x) +
            Real.pi * G x * (-Real.sin (Real.pi * x) * Real.pi))
        = (G'' x + Real.pi ^ 2 * G x) * Real.sin (Real.pi * x) := by ring
      _ = ((a : ℝ) ^ (n + 1) / (b : ℝ) * P.eval x) * Real.sin (Real.pi * x) := by rw [ht]
      _ = (a : ℝ) ^ (n + 1) / (b : ℝ) * P.eval x * Real.sin (Real.pi * x) := by ring
  have hint_eq : ∫ x in (0 : ℝ)..1,
      (a : ℝ) ^ (n + 1) / (b : ℝ) * P.eval x * Real.sin (Real.pi * x) =
      Real.pi * (G 1 + G 0) := by
    have hcont : Continuous
        (fun x : ℝ ↦ (a : ℝ) ^ (n + 1) / (b : ℝ) * P.eval x * Real.sin (Real.pi * x)) :=
      (continuous_const.mul P.continuous).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hH_deriv x)
      (hcont.intervalIntegrable _ _)]
    dsimp [H]
    simp [mul_zero, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero]
    ring
  have hint_pos : 0 < ∫ x in (0 : ℝ)..1,
      (a : ℝ) ^ (n + 1) / (b : ℝ) * P.eval x * Real.sin (Real.pi * x) := by
    have hcont : Continuous
        (fun x : ℝ ↦ (a : ℝ) ^ (n + 1) / (b : ℝ) * P.eval x * Real.sin (Real.pi * x)) :=
      (continuous_const.mul P.continuous).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    refine intervalIntegral.integral_pos zero_lt_one hcont.continuousOn (fun x hx ↦ ?_)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    · have hP : 0 ≤ P.eval x := by
        dsimp [P, nivenPoly]
        simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_map, Polynomial.eval₂_mul,
          Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_sub, Polynomial.eval₂_one]
        have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
        have h2 : 0 ≤ x := hx.1.le
        positivity
      have hsin : 0 ≤ Real.sin (Real.pi * x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1.le)
          (by nlinarith [hx.2, Real.pi_pos])
      positivity
    · have hP_half : 0 < P.eval (1 / 2 : ℝ) := by
        dsimp [P, nivenPoly]
        simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_map, Polynomial.eval₂_mul,
          Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_sub, Polynomial.eval₂_one]
        positivity
      have hsin_half : 0 < Real.sin (Real.pi * (1 / 2 : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      positivity
  have hint_le : ∫ x in (0 : ℝ)..1,
      (a : ℝ) ^ (n + 1) / (b : ℝ) * P.eval x * Real.sin (Real.pi * x) ≤
      ((a : ℝ) / (b : ℝ)) * ((a : ℝ) ^ n / (n.factorial : ℝ)) := by
    have hcont : Continuous
        (fun x : ℝ ↦ (a : ℝ) ^ (n + 1) / (b : ℝ) * P.eval x * Real.sin (Real.pi * x)) :=
      (continuous_const.mul P.continuous).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    calc ∫ x in (0 : ℝ)..1,
          (a : ℝ) ^ (n + 1) / (b : ℝ) * P.eval x * Real.sin (Real.pi * x)
        ≤ ∫ _x in (0 : ℝ)..1, ((a : ℝ) / (b : ℝ)) * ((a : ℝ) ^ n / (n.factorial : ℝ)) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) (fun x hx ↦ ?_)
          have hP_le : P.eval x ≤ (n.factorial : ℝ)⁻¹ := by
            dsimp [P, nivenPoly]
            simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_map, Polynomial.eval₂_mul,
              Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_sub, Polynomial.eval₂_one]
            have hxx : x * (1 - x) ≤ 1 := by nlinarith [hx.1, hx.2]
            have hpow_le : x ^ n * (1 - x) ^ n ≤ 1 := by
              rw [← mul_pow]; exact pow_le_one₀ (by nlinarith [hx.1, hx.2]) hxx
            calc (n.factorial : ℝ)⁻¹ * (x ^ n * (1 - x) ^ n) ≤ (n.factorial : ℝ)⁻¹ * 1 := by gcongr
              _ = (n.factorial : ℝ)⁻¹ := mul_one _
          have hsin_le : Real.sin (Real.pi * x) ≤ 1 := Real.sin_le_one _
          have hP_nonneg : 0 ≤ P.eval x := by
            dsimp [P, nivenPoly]
            simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_map, Polynomial.eval₂_mul,
              Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_sub, Polynomial.eval₂_one]
            have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
            have h2 : 0 ≤ x := hx.1
            positivity
          have hsin_nonneg : 0 ≤ Real.sin (Real.pi * x) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
              (by nlinarith [hx.2, Real.pi_pos])
          calc (a : ℝ) ^ (n + 1) / (b : ℝ) * P.eval x * Real.sin (Real.pi * x)
              ≤ (a : ℝ) ^ (n + 1) / (b : ℝ) * (n.factorial : ℝ)⁻¹ * 1 := by gcongr
            _ = ((a : ℝ) / (b : ℝ)) * ((a : ℝ) ^ n / (n.factorial : ℝ)) := by
                rw [pow_succ']; ring
      _ = ((a : ℝ) / (b : ℝ)) * ((a : ℝ) ^ n / (n.factorial : ℝ)) := by simp
  obtain ⟨z0, hz0⟩ := hG0_int
  obtain ⟨z1, hz1⟩ := hG1_int
  have hsum_pos : (0 : ℝ) < ((z1 + z0 : ℤ) : ℝ) := by
    have : 0 < Real.pi * (G 1 + G 0) := hint_eq ▸ hint_pos
    have : 0 < G 1 + G 0 := pos_of_mul_pos_right this Real.pi_pos.le
    push_cast; linarith
  have hsum_lt : ((z1 + z0 : ℤ) : ℝ) < 1 := by
    have hlt1 : Real.pi * (G 1 + G 0) < Real.pi * 1 := by
      have h1 : Real.pi * (G 1 + G 0) ≤
          ((a : ℝ) / (b : ℝ)) * ((a : ℝ) ^ n / (n.factorial : ℝ)) := hint_eq ▸ hint_le
      have h2 : ((a : ℝ) / (b : ℝ)) * ((a : ℝ) ^ n / (n.factorial : ℝ)) =
          Real.pi * (Real.pi * (a : ℝ) ^ n / (n.factorial : ℝ)) := by
        rw [← hpi2_eq, sq]; ring
      have h3 : Real.pi * (Real.pi * (a : ℝ) ^ n / (n.factorial : ℝ)) < Real.pi * 1 :=
        mul_lt_mul_of_pos_left hn_small Real.pi_pos
      linarith
    have : G 1 + G 0 < 1 := lt_of_mul_lt_mul_left hlt1 Real.pi_pos.le
    push_cast; linarith
  have hz_pos : (0 : ℤ) < z1 + z0 := by exact_mod_cast hsum_pos
  have hz_lt : z1 + z0 < (1 : ℤ) := by exact_mod_cast hsum_lt
  omega

/-! ### 2. Rational squared radius for lattice spheres centered in their decoration span -/

/-- If `c` is the center of a `(d - 1)`-sphere of radius `r` containing `z₀ ∈ decorations d c r`
and `c - latticePoint d z₀` lies in the `ℝ`-linear span of
`{latticePoint d z - latticePoint d z₀ | z ∈ decorations d c r}`, then `r ^ 2 ∈ ℚ`. -/
lemma rational_sq_radius_of_mem_span_decorations {d : ℕ} {c : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    {z₀ : Fin d → ℤ} (hz₀ : z₀ ∈ decorations d c r)
    (hspan : c - latticePoint d z₀ ∈ Submodule.span ℝ
      ((decorations d c r).image (fun z ↦ latticePoint d z - latticePoint d z₀))) :
    ∃ q : ℚ, r ^ 2 = (q : ℝ) := by
  classical
  let p₀ : EuclideanSpace ℝ (Fin d) := latticePoint d z₀
  let ratPt : (Fin d → ℚ) → EuclideanSpace ℝ (Fin d) :=
    fun v ↦ WithLp.toLp 2 (fun i ↦ (v i : ℝ))
  let diffRat : (Fin d → ℤ) → (Fin d → ℚ) := fun z i ↦ ((z i - z₀ i : ℤ) : ℚ)
  have hdiff_eq : ∀ z : Fin d → ℤ, latticePoint d z - p₀ = ratPt (diffRat z) := by
    intro z; ext i; simp [p₀, ratPt, diffRat, latticePoint_apply]
  let S_rat : Finset (Fin d → ℚ) := (decorations d c r).image diffRat
  obtain ⟨B, hB_sub, hB_span, hB_indep⟩ := exists_linearIndependent ℚ (S_rat : Set (Fin d → ℚ))
  have hB_fin : B.Finite := (Finset.finite_toSet S_rat).subset hB_sub
  let ι := hB_fin.toFinset
  let b : ι → (Fin d → ℚ) := fun j ↦ j.1
  have hb_indep : LinearIndependent ℚ b :=
    hB_indep.comp (fun j : ι ↦ (⟨j.1, hB_fin.mem_toFinset.mp j.2⟩ : B))
      (fun j₁ j₂ h ↦ Subtype.ext (Subtype.mk.inj h))
  have hV_sub : Submodule.span ℝ ((decorations d c r).image (fun z ↦ latticePoint d z - p₀)) ≤
      Submodule.span ℝ (Set.range (fun j : ι ↦ ratPt (b j))) := by
    rw [Submodule.span_le]
    intro v hv
    rw [Finset.mem_coe, Finset.mem_image] at hv
    rcases hv with ⟨z, hzD, rfl⟩
    rw [hdiff_eq z]
    have hzS : diffRat z ∈ (S_rat : Set (Fin d → ℚ)) := Finset.mem_image_of_mem _ hzD
    have hzB : diffRat z ∈ Submodule.span ℚ B := by rw [hB_span]; exact Submodule.subset_span hzS
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hzB
    · intro w hw
      exact Submodule.subset_span ⟨⟨w, hB_fin.mem_toFinset.mpr hw⟩, rfl⟩
    · have h0 : ratPt 0 = 0 := by ext i; simp [ratPt]
      rw [h0]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      have hadd : ratPt (x + y) = ratPt x + ratPt y := by
        ext i; simp [ratPt]
      rw [hadd]; exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      have hsmul : ratPt (a • x) = (a : ℝ) • ratPt x := by
        ext i; simp [ratPt]
      rw [hsmul]; exact Submodule.smul_mem _ _ hx
  have hc_mem : c - p₀ ∈ Submodule.span ℝ (Set.range (fun j : ι ↦ ratPt (b j))) :=
    hV_sub hspan
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hc_mem
  rcases hc_mem with ⟨α, hα⟩
  let G : Matrix ι ι ℚ := Matrix.of (fun i j : ι ↦ ∑ k : Fin d, b i k * b j k)
  have hG_det : G.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hquad : ∑ k : Fin d, (∑ j : ι, b j k * v j) ^ 2 = 0 := by
      have hvGv : dotProduct v (G *ᵥ v) = 0 := by simp [dotProduct, hGv]
      have hrearr : dotProduct v (G *ᵥ v) = ∑ k : Fin d, (∑ j : ι, b j k * v j) ^ 2 := by
        have hswap1 : ∀ i : ι, (∑ j : ι, ∑ k : Fin d, v i * (b i k * b j k * v j)) =
            ∑ k : Fin d, ∑ j : ι, v i * (b i k * b j k * v j) :=
          fun _ ↦ Finset.sum_comm
        simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul,
          hswap1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        ring
      linarith
    have hcol : ∀ k : Fin d, ∑ j : ι, b j k * v j = 0 := by
      intro k
      have hle := Finset.single_le_sum (fun k' _ ↦ sq_nonneg (∑ j : ι, b j k' * v j))
        (Finset.mem_univ k)
      have hsq0 : (∑ j : ι, b j k * v j) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hv_lin : ∑ j : ι, v j • b j = 0 := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simpa [mul_comm] using hcol k
    have hv_zero := Fintype.linearIndependent_iff.mp hb_indep v hv_lin
    exact hv_ne (funext hv_zero)
  have hG_unit : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr (Ne.isUnit hG_det)
  let GR : Matrix ι ι ℝ := G.map (algebraMap ℚ ℝ)
  have hGR_det : GR.det ≠ 0 := by
    have hmap : GR.det = ((G.det : ℚ) : ℝ) := (RingHom.map_det (algebraMap ℚ ℝ) G).symm
    rw [hmap]
    exact Rat.cast_ne_zero.mpr hG_det
  have hGR_unit : IsUnit GR := (Matrix.isUnit_iff_isUnit_det GR).mpr (Ne.isUnit hGR_det)
  let rhs : ι → ℚ := fun i ↦ (∑ k : Fin d, b i k ^ 2) / 2
  have h_eq_R : GR *ᵥ (fun j : ι ↦ α j) = fun i : ι ↦ (rhs i : ℝ) := by
    ext i
    have hi_S : b i ∈ S_rat := hB_sub (hB_fin.mem_toFinset.mp i.2)
    rcases Finset.mem_image.mp hi_S with ⟨z, hzD, hzi⟩
    have hz_sph : dist (latticePoint d z) c = r := mem_sphere.mp (mem_decorations.mp hzD)
    have hp₀_sph : dist p₀ c = r := mem_sphere.mp (mem_decorations.mp hz₀)
    rw [dist_eq_norm] at hz_sph hp₀_sph
    have hnorm_eq : ‖latticePoint d z - c‖ ^ 2 = ‖p₀ - c‖ ^ 2 := by rw [hz_sph, hp₀_sph]
    have hdecomp : latticePoint d z - c = (latticePoint d z - p₀) + (p₀ - c) := by abel
    rw [hdecomp, norm_add_sq_real] at hnorm_eq
    have hinner_eq : 2 * inner ℝ (ratPt (b i)) (c - p₀) = ‖ratPt (b i)‖ ^ 2 := by
      rw [← hzi, ← hdiff_eq z]
      have hneg : inner ℝ (latticePoint d z - p₀) (p₀ - c) =
          -inner ℝ (latticePoint d z - p₀) (c - p₀) := by
        rw [← neg_sub c p₀, inner_neg_right]
      linarith
    have hLHS : (GR *ᵥ (fun j : ι ↦ α j)) i = inner ℝ (ratPt (b i)) (c - p₀) := by
      rw [← hα, Finsupp.sum_fintype α (fun j a ↦ a • ratPt (b j)) (fun _ ↦ zero_smul _ _),
        inner_sum]
      simp only [Matrix.mulVec, dotProduct, GR, G, Matrix.map_apply, Matrix.of_apply,
        EuclideanSpace.inner_eq_star_dotProduct, inner_smul_right, ratPt, star_trivial]
      change ∑ j : ι, ((∑ k : Fin d, b i k * b j k : ℚ) : ℝ) * α j =
        ∑ j : ι, α j * ∑ k : Fin d, (b j k : ℝ) * (b i k : ℝ)
      push_cast
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      ring
    have hRHS : (rhs i : ℝ) = ‖ratPt (b i)‖ ^ 2 / 2 := by
      dsimp [rhs]
      rw [EuclideanSpace.norm_sq_eq]
      simp only [ratPt, Real.norm_eq_abs, sq_abs]
      push_cast; rfl
    rw [hLHS, hRHS]
    linarith
  let α_rat : ι → ℚ := (G⁻¹) *ᵥ rhs
  have hα_eq : ∀ j : ι, α j = (α_rat j : ℝ) := by
    have hmul_R : GR *ᵥ (fun j : ι ↦ (α_rat j : ℝ)) = fun i : ι ↦ (rhs i : ℝ) := by
      ext i
      have hQ : (G *ᵥ α_rat) i = rhs i := by
        dsimp [α_rat]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G (Ne.isUnit hG_det), Matrix.one_mulVec]
      have hQR : ((G *ᵥ α_rat) i : ℝ) = (rhs i : ℝ) := congr_arg (fun x : ℚ ↦ (x : ℝ)) hQ
      simpa [GR, Matrix.mulVec, dotProduct] using hQR
    have hdiff_mv : GR *ᵥ ((fun j : ι ↦ α j) - (fun j : ι ↦ (α_rat j : ℝ))) = 0 := by
      rw [Matrix.mulVec_sub, h_eq_R, hmul_R, sub_self]
    have hzero_vec := Matrix.eq_zero_of_mulVec_eq_zero hGR_det hdiff_mv
    intro j
    exact sub_eq_zero.mp (congr_fun hzero_vec j)
  let c_diff_rat : Fin d → ℚ := fun k ↦ ∑ j : ι, α_rat j * b j k
  have hc_eq_rat : c - p₀ = ratPt c_diff_rat := by
    rw [← hα, Finsupp.sum_fintype α (fun j a ↦ a • ratPt (b j)) (fun _ ↦ zero_smul _ _)]
    ext k
    simp [c_diff_rat, ratPt, hα_eq]
  refine ⟨∑ k : Fin d, c_diff_rat k ^ 2, ?_⟩
  have hp₀_sph : dist p₀ c = r := mem_sphere.mp (mem_decorations.mp hz₀)
  calc r ^ 2 = ‖p₀ - c‖ ^ 2 := by rw [← dist_eq_norm, hp₀_sph]
    _ = ‖c - p₀‖ ^ 2 := by rw [norm_sub_rev]
    _ = ‖ratPt c_diff_rat‖ ^ 2 := by rw [hc_eq_rat]
    _ = ((∑ k : Fin d, c_diff_rat k ^ 2 : ℚ) : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [ratPt, Real.norm_eq_abs, sq_abs]
        push_cast; rfl

private lemma rat_sq_of_vol_sphere_eq_lubor {d n : ℕ} (hd : 2 ≤ d)
    {c : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr_encl : IsNEnclosing d n c r) (hr_eq : r = lubor d n) :
    ∃ q : ℚ, r ^ 2 = (q : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hr_dmac : IsNEnclosing d n c (lubor d n) := hr_eq ▸ hr_encl
  have hlat : IsLatticeSphere d c (lubor d n) := isLatticeSphere_of_isDMAC hd hr_dmac
  rw [← hr_eq] at hlat
  have hdec_ne : (decorations d c r).Nonempty := by
    rw [← Finset.card_pos]; have := hlat.2; omega
  obtain ⟨z₀, hz₀⟩ := hdec_ne
  let p₀ := latticePoint d z₀
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ((decorations d c r).image (fun z ↦ latticePoint d z - p₀))
  refine rational_sq_radius_of_mem_span_decorations hz₀ ?_
  by_contra hnot_span
  let v_tan := V.starProjection (c - p₀)
  let v_norm := (c - p₀) - v_tan
  have hv_norm_ne : v_norm ≠ 0 := by
    intro hv0
    have : c - p₀ = v_tan := sub_eq_zero.mp hv0
    rw [this] at hnot_span
    exact hnot_span (V.starProjection_apply_mem (c - p₀))
  have hv_norm_pos : 0 < ‖v_norm‖ := norm_pos_iff.mpr hv_norm_ne
  let u : EuclideanSpace ℝ (Fin d) := -(‖v_norm‖⁻¹ • v_norm)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_norm_pos),
      inv_mul_cancel₀ hv_norm_pos.ne']
  have hu_orth : u ∈ Vᗮ := Vᗮ.neg_mem (Vᗮ.smul_mem _ (V.sub_starProjection_mem_orthogonal _))
  have hu_D : ∀ z ∈ decorations d c r, inner ℝ (latticePoint d z - p₀) u = 0 := by
    intro z hz
    have hzV : latticePoint d z - p₀ ∈ V :=
      Submodule.subset_span (Finset.mem_image_of_mem _ hz)
    exact Submodule.inner_right_of_mem_orthogonal hzV hu_orth
  have hu_p₀ : inner ℝ (p₀ - c) u = ‖v_norm‖ := by
    have hdecomp : p₀ - c = -v_tan - v_norm := by dsimp [v_norm]; abel
    have hvt : inner ℝ (-v_tan) u = 0 :=
      Submodule.inner_right_of_mem_orthogonal (V.neg_mem (V.starProjection_apply_mem _)) hu_orth
    rw [hdecomp, inner_sub_left, hvt, zero_sub]
    dsimp [u]
    rw [inner_neg_right, neg_neg, inner_smul_right, real_inner_self_eq_norm_sq,
      inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hv_norm_pos.ne']
  let S_in := interiorLatticePoints d c r
  let outer := (latticeBox d c (r + 2)).filter (fun z ↦ r < dist (latticePoint d z) c)
  let δ₁ : ℝ := if hne : S_in.Nonempty then
    min (1 / 2) ((S_in.inf' hne (fun z ↦ r - dist (latticePoint d z) c)) / 2)
  else 1 / 2
  let δ₂ : ℝ := if hne : outer.Nonempty then
    min (1 / 2) ((outer.inf' hne (fun z ↦ dist (latticePoint d z) c - r)) / 3)
  else 1 / 2
  have hδ₁_pos : 0 < δ₁ := by
    dsimp [δ₁]; split_ifs with hne
    · refine lt_min (by norm_num) (half_pos ?_)
      rw [Finset.lt_inf'_iff]; intro z hz
      exact sub_pos.mpr (mem_ball.mp (mem_interiorLatticePoints.mp hz))
    · norm_num
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]; split_ifs with hne
    · refine lt_min (by norm_num) (div_pos ?_ (by norm_num))
      rw [Finset.lt_inf'_iff]; intro z hz
      exact sub_pos.mpr (Finset.mem_filter.mp hz).2
    · norm_num
  let t : ℝ := min δ₁ δ₂
  have ht_pos : 0 < t := lt_min hδ₁_pos hδ₂_pos
  have ht_le_half : t ≤ 1 / 2 := le_trans (min_le_left _ _) (by
    dsimp [δ₁]; split_ifs <;> [exact min_le_left _ _; exact le_rfl])
  let c' := c - t • u
  let r' := √(r ^ 2 + 2 * t * ‖v_norm‖ + t ^ 2)
  have hr'_sq_gt : r ^ 2 < r ^ 2 + 2 * t * ‖v_norm‖ + t ^ 2 := by nlinarith
  have hr'_pos : 0 < r' := Real.sqrt_pos.mpr (lt_trans (sq_pos_of_pos hr_encl.1) hr'_sq_gt)
  have hr_lt_r' : r < r' := by
    rw [← Real.sqrt_sq hr_encl.1.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg r) hr'_sq_gt
  have hr'_le_add : r' ≤ r + t := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith [hr_encl.1, ht_pos], ?_⟩
    have hp₀_sph : dist p₀ c = r := mem_sphere.mp (mem_decorations.mp hz₀)
    have hcs : ‖v_norm‖ ≤ r := by
      calc ‖v_norm‖ = inner ℝ (p₀ - c) u := hu_p₀.symm
        _ ≤ |inner ℝ (p₀ - c) u| := le_abs_self _
        _ ≤ ‖p₀ - c‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ = r * 1 := by rw [← dist_eq_norm, hp₀_sph, hu_norm]
        _ = r := mul_one r
    nlinarith
  have hsame : interiorLatticePoints d c' r' = S_in := by
    ext z
    simp only [mem_interiorLatticePoints, mem_ball, S_in]
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      by_cases hmemD : z ∈ decorations d c r
      · have hdist_z : dist (latticePoint d z) c = r := mem_sphere.mp (mem_decorations.mp hmemD)
        have hnorm_sq : dist (latticePoint d z) c' ^ 2 = r' ^ 2 := by
          rw [dist_eq_norm, Real.sq_sqrt (lt_trans (sq_pos_of_pos hr_encl.1) hr'_sq_gt).le]
          have hsub : latticePoint d z - c' = (latticePoint d z - c) + t • u := by
            dsimp [c']; abel
          have hinner_z : inner ℝ (latticePoint d z - c) u = ‖v_norm‖ := by
            have hdec : latticePoint d z - c = (latticePoint d z - p₀) + (p₀ - c) := by abel
            rw [hdec, inner_add_left, hu_D z hmemD, zero_add, hu_p₀]
          rw [hsub, norm_add_sq_real, norm_smul, hu_norm, mul_one,
            Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm, hdist_z,
            inner_smul_right, hinner_z]
          ring
        have hlt_sq : dist (latticePoint d z) c' ^ 2 < r' ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_nonneg dist_nonneg, abs_of_pos hr'_pos]; exact hlt)
        linarith
      · have hne_r : dist (latticePoint d z) c ≠ r := fun heq ↦
          hmemD (mem_decorations.mpr (mem_sphere.mpr heq))
        have hgt_r : r < dist (latticePoint d z) c := lt_of_le_of_ne hge hne_r.symm
        have htri : dist (latticePoint d z) c ≤ dist (latticePoint d z) c' + dist c' c :=
          dist_triangle _ _ _
        have hcc' : dist c' c = t := by
          dsimp [c']
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu_norm, mul_one,
            Real.norm_of_nonneg ht_pos.le]
        by_cases hz_box : z ∈ latticeBox d c (r + 2)
        · have hz_out : z ∈ outer := Finset.mem_filter.mpr ⟨hz_box, hgt_r⟩
          have hne : outer.Nonempty := ⟨z, hz_out⟩
          have hδ₂_le : δ₂ ≤ (outer.inf' hne (fun w ↦ dist (latticePoint d w) c - r)) / 3 := by
            dsimp [δ₂]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
          have hinf_le : outer.inf' hne (fun w ↦ dist (latticePoint d w) c - r) ≤
              dist (latticePoint d z) c - r := Finset.inf'_le _ hz_out
          have ht_le_δ₂ : t ≤ δ₂ := min_le_right _ _
          linarith
        · have hgt_r2 : r + 2 ≤ dist (latticePoint d z) c := by
            by_contra hlt2
            push Not at hlt2
            exact hz_box (mem_latticeBox_iff.mpr (fun i ↦
              latticePoint_mem_ball_coord_bounds (mem_ball.mpr hlt2) i))
          linarith
    · intro hlt
      have hne : S_in.Nonempty := ⟨z, mem_interiorLatticePoints.mpr (mem_ball.mpr hlt)⟩
      have hδ₁_le : δ₁ ≤ (S_in.inf' hne (fun w ↦ r - dist (latticePoint d w) c)) / 2 := by
        dsimp [δ₁]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
      have hinf_le : S_in.inf' hne (fun w ↦ r - dist (latticePoint d w) c) ≤
          r - dist (latticePoint d z) c :=
        Finset.inf'_le _ (mem_interiorLatticePoints.mpr (mem_ball.mpr hlt))
      have ht_le_δ₁ : t ≤ δ₁ := min_le_left _ _
      have htri : dist (latticePoint d z) c' ≤ dist (latticePoint d z) c + dist c c' :=
        dist_triangle _ _ _
      have hcc' : dist c c' = t := by
        dsimp [c']
        rw [dist_eq_norm, sub_sub_cancel, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg ht_pos.le]
      linarith
  have hc'_encl : IsNEnclosing d n c' r' := ⟨hr'_pos, by rw [hsame]; exact hr_encl.2⟩
  have hr'_le : r' ≤ lubor d n := le_csSup (enclosingRadii_bddAbove hd) ⟨c', hc'_encl⟩
  linarith

/-! ### 3. Higher-dimensional volume-radius bounds (`arxiv2.tex:657-663`) -/

/-- Parameterized higher-dimensional volume-radius theorem (Section 7, line 657) in arbitrary
dimension `d ≥ 2`: for every `d ≥ 2` and `n ≥ 0`, assuming `Transcendental ℚ Real.pi` and
`ExistsVolNEnclosingSphereConjecture d`,
`(n Γ(d/2 + 1))^{1/d} / √π < R_n^{(d)} < (n Γ(d/2 + 1))^{1/d} / √π + √d`.
See `lubor_dim_bounds_of_conjecture` for the unconditional discharge of `Transcendental ℚ Real.pi`
via `TauCeti.transcendental_pi`. -/
theorem lubor_dim_bounds_of_transcendental_pi {d n : ℕ} (hd : 2 ≤ d)
    (hpi : Transcendental ℚ Real.pi)
    (hconj : ExistsVolNEnclosingSphereConjecture d) :
    ((n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((1 : ℝ) / d) / √Real.pi < lubor d n ∧
    lubor d n < ((n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((1 : ℝ) / d) / √Real.pi + √(d : ℝ) := by
  refine ⟨?_, lubor_lt_vol_add_sqrt hd⟩
  by_cases hn0 : n = 0
  · subst hn0
    rw [Nat.cast_zero, zero_mul,
      Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))), zero_div]
    exact lubor_pos hd
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    obtain ⟨c, r, hr_encl, hvol⟩ := hconj n hn1
    have hgamma_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hpi_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [volume_ball_eq_ofReal hd c hr_encl.1.le] at hvol
    have hpow : r ^ d = (n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1) / √Real.pi ^ d := by
      have hne : √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 := by positivity
      calc r ^ d = (r ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))) /
            (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := (mul_div_cancel_right₀ _ hne).symm
        _ = (n : ℝ) / (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by rw [hvol]
        _ = (n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1) / √Real.pi ^ d := by field_simp
    have hr_eq : r = ((n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((1 : ℝ) / d) / √Real.pi := by
      have h1 : (r ^ d) ^ ((1 : ℝ) / d) =
          ((n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1) / √Real.pi ^ d) ^ ((1 : ℝ) / d) :=
        congr_arg (· ^ ((1 : ℝ) / d)) hpow
      rw [← Real.rpow_natCast r d, ← Real.rpow_mul hr_encl.1.le,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one,
        Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (√Real.pi) d, ← Real.rpow_mul hpi_pos.le,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at h1
      exact h1
    have hr_le : r ≤ lubor d n := le_csSup (enclosingRadii_bddAbove hd) ⟨c, hr_encl⟩
    rw [← hr_eq]
    refine lt_of_le_of_ne hr_le (fun heq ↦ ?_)
    obtain ⟨q, hq⟩ := rat_sq_of_vol_sphere_eq_lubor hd hr_encl heq
    have hq_pos : 0 < q := by
      have : (0 : ℝ) < (q : ℝ) := hq ▸ sq_pos_of_pos hr_encl.1
      exact_mod_cast this
    have hpow_sq : (r ^ d) ^ 2 = ((n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1) / √Real.pi ^ d) ^ 2 :=
      congr_arg (· ^ 2) hpow
    have hLHS : (r ^ d) ^ 2 = ((q ^ d : ℚ) : ℝ) := by
      calc (r ^ d) ^ 2 = (r ^ 2) ^ d := by ring
        _ = ((q : ℝ)) ^ d := by rw [hq]
        _ = ((q ^ d : ℚ) : ℝ) := by push_cast; ring
    have hgamma_sq : ∃ (q_g : ℚ) (e : ℕ), e ≤ 1 ∧
        Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 = (q_g : ℝ) * Real.pi ^ e := by
      rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
      · have harg : (d : ℝ) / 2 + 1 = (m : ℝ) + 1 := by rw [hm]; push_cast; ring
        rw [harg, Real.Gamma_nat_eq_factorial]
        refine ⟨(((m.factorial : ℚ)) ^ 2), 0, zero_le_one, ?_⟩
        push_cast; ring
      · have harg : (d : ℝ) / 2 + 1 = ((m + 1 : ℕ) : ℝ) + 1 / 2 := by rw [hm]; push_cast; ring
        rw [harg, Real.Gamma_nat_add_half (m + 1)]
        refine ⟨((((2 * (m + 1) - 1).doubleFactorial : ℚ) / (2 : ℚ) ^ (m + 1)) ^ 2), 1, le_rfl, ?_⟩
        rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
        push_cast; ring
    obtain ⟨q_g, e, he_le, hgam⟩ := hgamma_sq
    have hsqrt_sq : (√Real.pi ^ d) ^ 2 = Real.pi ^ d := by
      calc (√Real.pi ^ d) ^ 2 = (√Real.pi ^ 2) ^ d := by ring
        _ = Real.pi ^ d := by rw [Real.sq_sqrt Real.pi_pos.le]
    have hrel : ((q ^ d : ℚ) : ℝ) * Real.pi ^ (d - e) =
        (((n : ℚ) ^ 2 * q_g : ℚ) : ℝ) := by
      have hmul : (r ^ d) ^ 2 * (√Real.pi ^ d) ^ 2 =
          (n : ℝ) ^ 2 * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 := by
        rw [hpow_sq]
        have hne : (√Real.pi ^ d) ^ 2 ≠ 0 := by positivity
        field_simp
      rw [hLHS, hsqrt_sq, hgam] at hmul
      have hd_sub : d = (d - e) + e := (Nat.sub_add_cancel (by omega)).symm
      have hsplit : Real.pi ^ d = Real.pi ^ (d - e) * Real.pi ^ e := by
        conv_lhs => rw [hd_sub, pow_add]
      rw [hsplit] at hmul
      have hpi_e_ne : Real.pi ^ e ≠ 0 := pow_ne_zero e Real.pi_pos.ne'
      have hmul' : (((q ^ d : ℚ) : ℝ) * Real.pi ^ (d - e)) * Real.pi ^ e =
          (((n : ℚ) ^ 2 * q_g : ℚ) : ℝ) * Real.pi ^ e := by
        push_cast at hmul ⊢; linarith
      exact mul_right_cancel₀ hpi_e_ne hmul'
    let poly : Polynomial ℚ :=
      Polynomial.C (q ^ d) * Polynomial.X ^ (d - e) - Polynomial.C ((n : ℚ) ^ 2 * q_g)
    have hpoly_ne : poly ≠ 0 := by
      intro hp0
      have hcoeff := congr_arg (fun P : Polynomial ℚ ↦ P.coeff (d - e)) hp0
      have hde_ne : d - e ≠ 0 := by omega
      simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, ↓reduceIte,
        Polynomial.coeff_C, hde_ne, sub_zero, Polynomial.coeff_zero] at hcoeff
      exact pow_ne_zero d hq_pos.ne' hcoeff
    have haeval : Polynomial.aeval Real.pi poly = 0 := by
      have hrel' : (algebraMap ℚ ℝ) (q ^ d) * Real.pi ^ (d - e) =
          (algebraMap ℚ ℝ) ((n : ℚ) ^ 2) * (algebraMap ℚ ℝ) q_g := by
        simpa [Rat.cast_mul] using hrel
      simp only [poly, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
      exact sub_eq_zero.mpr hrel'
    exact hpi ⟨poly, hpoly_ne, haeval⟩

/-- Higher-dimensional volume-radius theorem (Section 7, line 657) for every dimension `d ≥ 2`
and every `n ≥ 0`: assuming `ExistsVolNEnclosingSphereConjecture d`,
`(n Γ(d/2 + 1))^{1/d} / √π < R_n^{(d)} < (n Γ(d/2 + 1))^{1/d} / √π + √d`. -/
theorem lubor_dim_bounds_of_conjecture {d n : ℕ} (hd : 2 ≤ d)
    (hconj : ExistsVolNEnclosingSphereConjecture d) :
    ((n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((1 : ℝ) / d) / √Real.pi < lubor d n ∧
    lubor d n < ((n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((1 : ℝ) / d) / √Real.pi + √(d : ℝ) :=
  lubor_dim_bounds_of_transcendental_pi hd TauCeti.transcendental_pi hconj

end Papers.arxiv_2609_16081

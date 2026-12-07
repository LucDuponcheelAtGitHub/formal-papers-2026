module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu-Gabriel Marcoci, "Structural
   Properties of the Köthe Dual of the Matricial Bloch Space", arXiv:2607.17846 (v1),
   https://arxiv.org/abs/2607.17846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import PaperLib.Analysis.Polynomial.Norm
public import Papers.arxiv_2607_17846.Sufficient

import PaperLib.Analysis.Fourier.ContinuousMajorant
import PaperLib.Analysis.Polynomial.BernsteinLax
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Dyadically Band-Limited Block Polynomials, Analytic Majorants, and Scalar Bloch Bridges

This module formalizes the analytic polynomial lemmas of Section 5 of Liviu-Gabriel Marcoci's
paper *"Structural Properties of the Köthe Dual of the Matricial Bloch Space"*, together with the
bridge between `IsScalarBloch` / `scalarBlochNorm` and the Banach space `Complex.DiskBlochSpace`.

## Main declarations

* `Papers.«arxiv-2607.17846».taylorCoeff_poly_eval`, `hInftyENorm_poly_eval`,
  `isHInfty_poly_eval`, `hInftyNorm_poly_eval`: Taylor coefficients and $H^\infty(D)$ norms of
  polynomials.
* `Papers.«arxiv-2607.17846».scalarBlochNorm_sum_block_poly_le`: dyadic block polynomial bound
  (`lem:blocks`), bounding $\bigl\|\sum_{n=0}^N h_n\bigr\|_{\mathcal{B}} \le 78 M$ for dyadically
  band-limited polynomials with $\max_n \|h_n\|_{H^\infty} \le M$.
* `Papers.«arxiv-2607.17846».exists_analyticMajorant_dyadic`: analytic polynomial majorants
  (`lem:majorant`), producing dyadically band-limited analytic polynomial majorants with controlled
  $H^\infty$ norm.
* `Papers.«arxiv-2607.17846».scalarBlochNorm_nonneg`,
  `Papers.«arxiv-2607.17846».scalarBlochENorm_ofReal_scalarBlochNorm`,
  `Papers.«arxiv-2607.17846».scalarBloch_to_diskBloch`,
  `Papers.«arxiv-2607.17846».diskBloch_to_scalarBloch`: exact identification between
  `IsScalarBloch` and `Complex.DiskBlochSpace`.
-/

public section

namespace Papers.arxiv_2607_17846

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Polynomial Real

lemma scalarBlochNorm_nonneg {f : ℂ → ℂ} (hf : IsScalarBloch f) :
    0 ≤ scalarBlochNorm f := by
  rw [← blochNorm_toeplitzOfFun_eq_scalarBlochNorm hf]
  exact blochNorm_nonneg _

lemma scalarBlochENorm_ofReal_scalarBlochNorm {f : ℂ → ℂ} (hf : IsScalarBloch f) :
    ENNReal.ofReal (scalarBlochNorm f) = scalarBlochENorm f := by
  have hmem : toeplitzOfFun f ∈ MatricialBloch :=
    (toeplitzOfFun_mem_matricialBloch_iff hf.1).mpr hf
  rw [← blochNorm_toeplitzOfFun_eq_scalarBlochNorm hf, blochENorm_ofReal_blochNorm hmem,
    blochENorm_toeplitzOfFun_eq_scalarBlochENorm hf.1]

lemma scalarBlochNorm_eq_toReal {f : ℂ → ℂ} (hf : IsScalarBloch f) :
    scalarBlochNorm f = (scalarBlochENorm f).toReal := by
  rw [← scalarBlochENorm_ofReal_scalarBlochNorm hf,
    ENNReal.toReal_ofReal (scalarBlochNorm_nonneg hf)]

/-- The `k`-th Taylor coefficient of a polynomial `p` at `0` equals `p.coeff k`. -/
lemma taylorCoeff_poly_eval (p : ℂ[X]) (k : ℕ) :
    taylorCoeff (fun z : ℂ ↦ p.eval z) k = p.coeff k := by
  have hiter : ∀ (n : ℕ) (q : ℂ[X]) (z : ℂ),
      iteratedDeriv n (fun w ↦ q.eval w) z = (Polynomial.derivative^[n] q).eval z := by
    intro n
    induction n with
    | zero => intro q z; simp
    | succ n ih =>
      intro q z
      rw [iteratedDeriv_succ', Function.iterate_succ_apply]
      have hd : deriv (fun w ↦ q.eval w) = fun w ↦ q.derivative.eval w :=
        funext fun w ↦ q.deriv
      rw [hd, ih]
  rw [taylorCoeff_def, hiter k p 0, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

/-- The extended $H^\infty(D)$ norm of a polynomial equals `ENNReal.ofReal p.circleSupNorm`. -/
theorem hInftyENorm_poly_eval (p : ℂ[X]) :
    hInftyENorm (fun z ↦ p.eval z) = ENNReal.ofReal p.circleSupNorm := by
  rw [hInftyENorm_eq_iSup p.differentiable.differentiableOn]
  apply le_antisymm
  · refine iSup_le fun z ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      (p.norm_eval_le_circleSupNorm_of_norm_le_one (mem_ball_zero_iff.mp z.2).le)
  · obtain ⟨z₀, hz₀, hmax⟩ := p.exists_norm_eq_one_norm_eval_eq_circleSupNorm
    let seq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
    have hmem (k : ℕ) : (seq k : ℂ) * z₀ ∈ ball (0 : ℂ) 1 := by
      have hs0 : 0 ≤ seq k := by
        dsimp [seq]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
      have hs1 : seq k < 1 := by
        dsimp [seq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, hz₀, mul_one]
      exact hs1
    have hbd (k : ℕ) : ENNReal.ofReal ‖p.eval ((seq k : ℂ) * z₀)‖ ≤
        ⨆ z : ball (0 : ℂ) 1, ‖p.eval z.1‖ₑ := by
      rw [ofReal_norm]
      exact le_iSup (fun z : ball (0 : ℂ) 1 ↦ ‖p.eval z.1‖ₑ) ⟨_, hmem k⟩
    have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ‖p.eval ((seq k : ℂ) * z₀)‖) atTop
        (𝓝 (ENNReal.ofReal p.circleSupNorm)) := by
      rw [← hmax]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      refine (p.continuous.norm.continuousAt (x := z₀)).tendsto.comp ?_
      have hdiv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
      have hseq : Tendsto seq atTop (𝓝 1) := by
        simpa [seq] using tendsto_const_nhds.sub hdiv
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hseq).mul_const z₀
    exact le_of_tendsto htend (Eventually.of_forall hbd)

/-- Every polynomial belongs to $H^\infty(D)$. -/
theorem isHInfty_poly_eval (p : ℂ[X]) : IsHInfty (fun z ↦ p.eval z) := by
  rw [isHInfty_iff_hInftyENorm_lt_top, hInftyENorm_poly_eval]
  exact ENNReal.ofReal_lt_top

/-- The real $H^\infty(D)$ norm of a polynomial equals `p.circleSupNorm`. -/
theorem hInftyNorm_poly_eval (p : ℂ[X]) :
    hInftyNorm (fun z ↦ p.eval z) = p.circleSupNorm := by
  have hp := isHInfty_poly_eval p
  obtain ⟨M, _, hM⟩ := toeplitzOfFun_representsOp_of_isHInfty hp
  have hnn : 0 ≤ hInftyNorm (fun z ↦ p.eval z) := hM ▸ norm_nonneg M
  have he : ENNReal.ofReal (hInftyNorm (fun z ↦ p.eval z)) = ENNReal.ofReal p.circleSupNorm := by
    rw [hInftyENorm_ofReal_hInftyNorm hp, hInftyENorm_poly_eval]
  exact (ENNReal.ofReal_eq_ofReal_iff hnn p.circleSupNorm_nonneg).mp he

private lemma dyadic_pow_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j * r ^ (2 ^ j) ≤ 2 * r / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hsplit : ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j * r ^ (2 ^ j) =
      r + ∑ j ∈ Finset.range J, (2 : ℝ) ^ (j + 1) * r ^ (2 ^ (j + 1)) := by
    rw [Finset.sum_range_succ', pow_zero, pow_zero, pow_one, one_mul]; ring
  have hterm : ∀ j ∈ Finset.range J, (2 : ℝ) ^ (j + 1) * r ^ (2 ^ (j + 1)) ≤
      2 * ∑ i ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)), r ^ i := by
    intro j _
    have hcard : (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).card = 2 ^ j := by
      rw [Nat.card_Ioc, pow_succ]; omega
    have hpow2 : (2 : ℝ) ^ (j + 1) = 2 * ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).card : ℝ) := by
      rw [hcard, pow_succ]; push_cast; ring
    have hle : ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).card : ℝ) * r ^ (2 ^ (j + 1)) ≤
        ∑ i ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)), r ^ i := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact pow_le_pow_of_le_one hr0 hr1.le (Finset.mem_Ioc.mp hi).2
    calc (2 : ℝ) ^ (j + 1) * r ^ (2 ^ (j + 1))
        = 2 * (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).card : ℝ) * r ^ (2 ^ (j + 1))) := by
          rw [hpow2, mul_assoc]
      _ ≤ 2 * ∑ i ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)), r ^ i :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
  have hdisj : PairwiseDisjoint ((Finset.range J : Finset ℕ) : Set ℕ)
      (fun j ↦ Finset.Ioc (2 ^ j) (2 ^ (j + 1))) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro i hia hib
    have ha := Finset.mem_Ioc.mp hia
    have hb := Finset.mem_Ioc.mp hib
    rcases lt_or_gt_of_ne hab with h | h
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hsub : (Finset.range J).biUnion (fun j ↦ Finset.Ioc (2 ^ j) (2 ^ (j + 1))) ⊆
      Finset.Ico 2 (2 ^ J + 1) := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨j, hj, hij⟩
    have hj_mem := Finset.mem_range.mp hj
    have hi_mem := Finset.mem_Ioc.mp hij
    have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h2J : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hj_mem
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hgeom : (1 - r) * ∑ i ∈ Finset.Ico 2 (2 ^ J + 1), r ^ i ≤ r ^ 2 := by
    rcases eq_or_ne J 0 with rfl | hJ
    · simp only [pow_zero, Nat.reduceAdd, Std.le_refl, Finset.Ico_eq_empty_of_le, Finset.sum_empty,
        mul_zero]
      positivity
    · have h2le : 2 ≤ 2 ^ J + 1 := by
        have := Nat.one_le_two_pow (n := J)
        omega
      have hsub_eq : ∑ i ∈ Finset.Ico 2 (2 ^ J + 1), r ^ i =
          (∑ i ∈ Finset.range (2 ^ J + 1), r ^ i) - (1 + r) := by
        have h2 : ∑ i ∈ Finset.Ico 0 2, r ^ i + ∑ i ∈ Finset.Ico 2 (2 ^ J + 1), r ^ i =
            ∑ i ∈ Finset.Ico 0 (2 ^ J + 1), r ^ i :=
          Finset.sum_Ico_consecutive (fun i ↦ r ^ i) (by norm_num : 0 ≤ 2) h2le
        rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at h2
        have h01 : ∑ i ∈ Finset.range 2, r ^ i = 1 + r := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]; ring
        linarith
      have hgs : (1 - r) * ∑ i ∈ Finset.range (2 ^ J + 1), r ^ i = 1 - r ^ (2 ^ J + 1) := by
        have := mul_geom_sum r (2 ^ J + 1)
        nlinarith
      rw [hsub_eq, mul_sub, hgs]
      have hpow_nn : 0 ≤ r ^ (2 ^ J + 1) := pow_nonneg hr0 _
      nlinarith [sq_nonneg r]
  have hsum_ico : ∑ j ∈ Finset.range J, (2 : ℝ) ^ (j + 1) * r ^ (2 ^ (j + 1)) ≤
      2 * ∑ i ∈ Finset.Ico 2 (2 ^ J + 1), r ^ i := by
    calc ∑ j ∈ Finset.range J, (2 : ℝ) ^ (j + 1) * r ^ (2 ^ (j + 1))
        ≤ ∑ j ∈ Finset.range J, 2 * ∑ i ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)), r ^ i :=
          Finset.sum_le_sum hterm
      _ = 2 * ∑ j ∈ Finset.range J, ∑ i ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)), r ^ i :=
          (Finset.mul_sum _ _ _).symm
      _ = 2 * ∑ i ∈ (Finset.range J).biUnion (fun j ↦ Finset.Ioc (2 ^ j) (2 ^ (j + 1))), r ^ i := by
          rw [Finset.sum_biUnion hdisj]
      _ ≤ 2 * ∑ i ∈ Finset.Ico 2 (2 ^ J + 1), r ^ i :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            pow_nonneg hr0 _) (by norm_num)
  rw [le_div_iff₀ h1r, hsplit]
  have hle_sum : r + ∑ j ∈ Finset.range J, (2 : ℝ) ^ (j + 1) * r ^ (2 ^ (j + 1)) ≤
      r + 2 * ∑ i ∈ Finset.Ico 2 (2 ^ J + 1), r ^ i := add_le_add_right hsum_ico r
  calc (r + ∑ j ∈ Finset.range J, (2 : ℝ) ^ (j + 1) * r ^ (2 ^ (j + 1))) * (1 - r)
      ≤ (r + 2 * ∑ i ∈ Finset.Ico 2 (2 ^ J + 1), r ^ i) * (1 - r) :=
        mul_le_mul_of_nonneg_right hle_sum h1r.le
    _ = (1 - r) * r + 2 * ((1 - r) * ∑ i ∈ Finset.Ico 2 (2 ^ J + 1), r ^ i) := by ring
    _ ≤ (1 - r) * r + 2 * r ^ 2 := by gcongr
    _ = r + r ^ 2 := by ring
    _ ≤ 2 * r := by nlinarith [hr0, hr1]

private lemma poly_factor_X_pow {p : ℂ[X]} {m : ℕ} (hzero : ∀ k < m, p.coeff k = 0) :
    ∃ q : ℂ[X], p = Polynomial.X ^ m * q ∧ q.circleSupNorm = p.circleSupNorm := by
  let q : ℂ[X] := ∑ k ∈ p.support, Polynomial.monomial (k - m) (p.coeff k)
  have hp : p = Polynomial.X ^ m * q := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    dsimp [q]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmk : m ≤ k := by
      by_contra hlt
      exact Polynomial.mem_support_iff.mp hk (hzero k (not_le.mp hlt))
    rw [← Polynomial.smul_eq_C_mul, ← Polynomial.monomial_one_right_eq_X_pow,
      Polynomial.smul_monomial, smul_eq_mul, mul_one, Polynomial.X_pow_mul_monomial,
      Nat.sub_add_cancel hmk]
  refine ⟨q, hp, ?_⟩
  conv_rhs => rw [hp, mul_comm, Polynomial.circleSupNorm_mul_X_pow]

/-- For dyadically band-limited polynomials $h_0, \dots, h_N$ with $\max_n \|h_n\|_{H^\infty}
\le M$, the sum satisfies $\bigl\|\sum_{n=0}^N h_n\bigr\|_{\mathcal{B}} \le 78 M$. -/
theorem scalarBlochNorm_sum_block_poly_le {N : ℕ} {h : ℕ → ℂ[X]} {M : ℝ}
    (hnorm : ∀ n ≤ N, hInftyNorm (fun z ↦ (h n).eval z) ≤ M)
    (hlow : ∀ n ≤ 1, n ≤ N → ∀ k ∈ (h n).support, k < 4)
    (hhigh : ∀ n, 2 ≤ n → n ≤ N → ∀ k ∈ (h n).support, 2 ^ (n - 2) ≤ k ∧ k < 2 ^ (n + 2)) :
    IsScalarBloch (fun z ↦ (∑ n ∈ Finset.range (N + 1), h n).eval z) ∧
      scalarBlochNorm (fun z ↦ (∑ n ∈ Finset.range (N + 1), h n).eval z) ≤ 78 * M := by
  have hM : 0 ≤ M :=
    ((h 0).circleSupNorm_nonneg.trans_eq (hInftyNorm_poly_eval (h 0)).symm).trans
      (hnorm 0 (Nat.zero_le N))
  let psum : ℂ[X] := ∑ n ∈ Finset.range (N + 1), h n
  let f : ℂ → ℂ := fun z ↦ psum.eval z
  have hcirc (n : ℕ) (hn : n ≤ N) : (h n).circleSupNorm ≤ M := by
    rw [← hInftyNorm_poly_eval]; exact hnorm n hn
  have hf_diff : DifferentiableOn ℂ f (ball 0 1) := psum.differentiable.differentiableOn
  have h0_bound : ‖f 0‖ ≤ 2 * M := by
    have hev : f 0 = ∑ n ∈ Finset.range (N + 1), (h n).coeff 0 := by
      simp [f, psum, Polynomial.eval_finsetSum, ← Polynomial.coeff_zero_eq_eval_zero]
    rw [hev]
    have hge2 : ∀ n ∈ Finset.range (N + 1), 2 ≤ n → (h n).coeff 0 = 0 := fun n hn hn2 ↦ by
      by_contra hne
      have hmem := (hhigh n hn2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) 0
        (Polynomial.mem_support_iff.mpr hne)).1
      have h1 : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
      omega
    calc ‖∑ n ∈ Finset.range (N + 1), (h n).coeff 0‖
        ≤ ∑ n ∈ Finset.range (N + 1), ‖(h n).coeff 0‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range 2, M := by
          rw [← Finset.sum_subset (s₁ := (Finset.range (N + 1)).filter (· < 2))
            (Finset.filter_subset _ _)]
          · refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg
                (fun n hn ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)
                fun _ _ _ ↦ hM)
            have hn' := Finset.mem_filter.mp hn
            exact ((h n).norm_coeff_le_circleSupNorm 0).trans
              (hcirc n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn'.1)))
          · intro n hn hnf
            have hn2 : 2 ≤ n := by
              by_contra hlt
              exact hnf (Finset.mem_filter.mpr ⟨hn, not_le.mp hlt⟩)
            rw [hge2 n hn hn2, norm_zero]
      _ = 2 * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
  have hderiv_eq (w : ℂ) : deriv f w = ∑ n ∈ Finset.range (N + 1), (h n).derivative.eval w := by
    have hfeq : f = fun z ↦ ∑ n ∈ Finset.range (N + 1), (h n).eval z :=
      funext fun z ↦ by simp [f, psum, Polynomial.eval_finsetSum]
    rw [hfeq]
    exact (HasDerivAt.fun_sum fun n _ ↦ (h n).hasDerivAt w).deriv
  have hterm_low {n : ℕ} (hn1 : n ≤ 1) (hnN : n ≤ N) {w : ℂ} (hw : ‖w‖ ≤ 1) :
      ‖(h n).derivative.eval w‖ ≤ 3 * M := by
    have hdeg : ∀ k > 3, (h n).coeff k = 0 := fun k hk ↦ by
      by_contra hne
      have hk4 := hlow n hn1 hnN k (Polynomial.mem_support_iff.mpr hne)
      omega
    calc ‖(h n).derivative.eval w‖
        ≤ (3 : ℝ) * (h n).circleSupNorm :=
          Polynomial.norm_eval_derivative_le_mul_circleSupNorm_of_norm_le_one hdeg hw
      _ ≤ 3 * M := mul_le_mul_of_nonneg_left (hcirc n hnN) (by norm_num)
  have hterm_high {n : ℕ} (hn2 : 2 ≤ n) (hnN : n ≤ N) {w : ℂ} (hw : ‖w‖ ≤ 1) :
      ‖(h n).derivative.eval w‖ ≤ (2 : ℝ) ^ (n + 2) * M * ‖w‖ ^ (2 ^ (n - 2) - 1) := by
    have hdeg : ∀ k > 2 ^ (n + 2), (h n).coeff k = 0 := fun k hk ↦ by
      by_contra hne
      have hklt := (hhigh n hn2 hnN k (Polynomial.mem_support_iff.mpr hne)).2
      omega
    have hber : (h n).derivative.circleSupNorm ≤ (2 : ℝ) ^ (n + 2) * M := by
      calc (h n).derivative.circleSupNorm
          ≤ ((2 ^ (n + 2) : ℕ) : ℝ) * (h n).circleSupNorm :=
            Polynomial.circleSupNorm_derivative_le hdeg
        _ ≤ (2 : ℝ) ^ (n + 2) * M := by
            push_cast; exact mul_le_mul_of_nonneg_left (hcirc n hnN) (by positivity)
    have hzero : ∀ k < 2 ^ (n - 2) - 1, (h n).derivative.coeff k = 0 := fun k hk ↦ by
      rw [Polynomial.coeff_derivative]
      have hk1 : k + 1 < 2 ^ (n - 2) := by
        have h1 : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
        omega
      have hc0 : (h n).coeff (k + 1) = 0 := by
        by_contra hne
        have hge := (hhigh n hn2 hnN (k + 1) (Polynomial.mem_support_iff.mpr hne)).1
        omega
      rw [hc0, zero_mul]
    obtain ⟨q, hq, hqc⟩ := poly_factor_X_pow hzero
    calc ‖(h n).derivative.eval w‖
        = ‖w ^ (2 ^ (n - 2) - 1) * q.eval w‖ := by rw [hq, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X]
      _ = ‖w‖ ^ (2 ^ (n - 2) - 1) * ‖q.eval w‖ := by rw [norm_mul, norm_pow]
      _ ≤ ‖w‖ ^ (2 ^ (n - 2) - 1) * q.circleSupNorm :=
          mul_le_mul_of_nonneg_left (q.norm_eval_le_circleSupNorm_of_norm_le_one hw) (by positivity)
      _ ≤ ‖w‖ ^ (2 ^ (n - 2) - 1) * ((2 : ℝ) ^ (n + 2) * M) := by
          rw [hqc]; exact mul_le_mul_of_nonneg_left hber (by positivity)
      _ = (2 : ℝ) ^ (n + 2) * M * ‖w‖ ^ (2 ^ (n - 2) - 1) := by ring
  have hwt (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
      (1 - ‖w‖ ^ 2) * ‖deriv f w‖ ≤ 76 * M := by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w
    rw [hderiv_eq]
    rcases eq_or_lt_of_le hw_nn with hw0 | hw_pos
    · have hzero_ge3 : ∀ n ∈ Finset.range (N + 1), 3 ≤ n → (h n).derivative.eval w = 0 := by
        intro n hn hn3
        have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have hge2 : 2 ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2)
          (by omega : 1 ≤ n - 2)
        have hle := hterm_high (n := n) (by omega) hnN hw1.le
        have hpow0 : ‖w‖ ^ (2 ^ (n - 2) - 1) = 0 := by
          rw [← hw0, zero_pow (by omega)]
        rw [hpow0, mul_zero] at hle
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      have hbd : ‖∑ n ∈ Finset.range (N + 1), (h n).derivative.eval w‖ ≤ 22 * M := by
        calc ‖∑ n ∈ Finset.range (N + 1), (h n).derivative.eval w‖
            ≤ ∑ n ∈ Finset.range (N + 1), ‖(h n).derivative.eval w‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.range 3, (if n = 2 then 16 * M else 3 * M) := by
              rw [← Finset.sum_subset (s₁ := (Finset.range (N + 1)).filter (· < 3))
                (Finset.filter_subset _ _)]
              · refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg
                    (fun n hn ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)
                    fun _ _ _ ↦ by split_ifs <;> positivity)
                have hn' := Finset.mem_filter.mp hn
                have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn'.1)
                rcases lt_trichotomy n 2 with hnlt | rfl | hngt
                · have hne2 : n ≠ 2 := by omega
                  rw [ite_eq_right hne2]
                  exact hterm_low (by omega) hnN hw1.le
                · rw [ite_eq_left rfl]
                  have hle := hterm_high (n := 2) le_rfl hnN hw1.le
                  norm_num at hle
                  exact hle
                · have := hn'.2; omega
              · intro n hn hnf
                have hn3 : 3 ≤ n := by
                  by_contra hlt
                  exact hnf (Finset.mem_filter.mpr ⟨hn, not_le.mp hlt⟩)
                rw [hzero_ge3 n hn hn3, norm_zero]
          _ = 22 * M := by
              rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
              norm_num; ring
      rw [← hw0]; norm_num; linarith [hbd]
    · set r : ℝ := ‖w‖
      have h1r : 0 < 1 - r := sub_pos.mpr hw1
      have hlow_sum : ∑ n ∈ (Finset.range (N + 1)).filter (· ≤ 1),
          ‖(h n).derivative.eval w‖ ≤ 6 * M := by
        calc ∑ n ∈ (Finset.range (N + 1)).filter (· ≤ 1), ‖(h n).derivative.eval w‖
            ≤ ∑ _n ∈ Finset.range 2, (3 * M) := by
              refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg
                  (fun n hn ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hn).2))
                  fun _ _ _ ↦ by positivity)
              have hn' := Finset.mem_filter.mp hn
              exact hterm_low hn'.2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn'.1)) hw1.le
          _ = 6 * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hhigh_sum : ∑ n ∈ (Finset.range (N + 1)).filter (2 ≤ ·),
          ‖(h n).derivative.eval w‖ ≤ 32 * M / (1 - r) := by
        have hterm (n : ℕ) (hn : n ∈ (Finset.range (N + 1)).filter (2 ≤ ·)) :
            ‖(h n).derivative.eval w‖ ≤
              (16 * M * r⁻¹) * ((2 : ℝ) ^ (n - 2) * r ^ (2 ^ (n - 2))) := by
          have hn' := Finset.mem_filter.mp hn
          have hn2 : 2 ≤ n := hn'.2
          have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn'.1)
          have hpow_eq : (2 : ℝ) ^ (n + 2) * M * r ^ (2 ^ (n - 2) - 1) =
              (16 * M * r⁻¹) * ((2 : ℝ) ^ (n - 2) * r ^ (2 ^ (n - 2))) := by
            have h1 : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
            have hr_pow : r ^ (2 ^ (n - 2)) = r * r ^ (2 ^ (n - 2) - 1) := by
              conv_lhs => rw [show 2 ^ (n - 2) = (2 ^ (n - 2) - 1) + 1 by omega, pow_succ']
            have h2_pow : (2 : ℝ) ^ (n + 2) = 16 * (2 : ℝ) ^ (n - 2) := by
              conv_lhs => rw [show n + 2 = (n - 2) + 4 by omega, pow_add]
              ring
            rw [hr_pow, h2_pow]
            field_simp [hw_pos.ne']
          exact (hterm_high hn2 hnN hw1.le).trans_eq hpow_eq
        have hbij : ∑ n ∈ (Finset.range (N + 1)).filter (2 ≤ ·),
              (2 : ℝ) ^ (n - 2) * r ^ (2 ^ (n - 2)) ≤
            ∑ j ∈ Finset.range (N + 1), (2 : ℝ) ^ j * r ^ (2 ^ j) := by
          rw [← Finset.sum_image (f := fun j ↦ (2 : ℝ) ^ j * r ^ (2 ^ j))
            (g := fun n ↦ n - 2)]
          · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨n, hn, rfl⟩
            have hn' := Finset.mem_filter.mp hn
            exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hn'.1; omega)
          · intro a ha b hb hab
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            dsimp only at hab
            omega
        calc ∑ n ∈ (Finset.range (N + 1)).filter (2 ≤ ·), ‖(h n).derivative.eval w‖
            ≤ ∑ n ∈ (Finset.range (N + 1)).filter (2 ≤ ·),
                (16 * M * r⁻¹) * ((2 : ℝ) ^ (n - 2) * r ^ (2 ^ (n - 2))) :=
              Finset.sum_le_sum hterm
          _ = (16 * M * r⁻¹) * ∑ n ∈ (Finset.range (N + 1)).filter (2 ≤ ·),
                (2 : ℝ) ^ (n - 2) * r ^ (2 ^ (n - 2)) := (Finset.mul_sum _ _ _).symm
          _ ≤ (16 * M * r⁻¹) * ∑ j ∈ Finset.range (N + 1), (2 : ℝ) ^ j * r ^ (2 ^ j) :=
              mul_le_mul_of_nonneg_left hbij (by positivity)
          _ ≤ (16 * M * r⁻¹) * (2 * r / (1 - r)) :=
              mul_le_mul_of_nonneg_left (dyadic_pow_sum_le hw_nn hw1 N) (by positivity)
          _ = 32 * M / (1 - r) := by field_simp [hw_pos.ne', h1r.ne']; ring
      have hpart : ∑ n ∈ Finset.range (N + 1), ‖(h n).derivative.eval w‖ =
          ∑ n ∈ (Finset.range (N + 1)).filter (· ≤ 1), ‖(h n).derivative.eval w‖ +
            ∑ n ∈ (Finset.range (N + 1)).filter (2 ≤ ·), ‖(h n).derivative.eval w‖ := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (· ≤ 1)]
        congr 2; ext n
        simp only [Finset.mem_filter, not_le]
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      have htot : ‖∑ n ∈ Finset.range (N + 1), (h n).derivative.eval w‖ ≤
          38 * M / (1 - r) := by
        have h6 : 6 * M ≤ 6 * M / (1 - r) := by
          rw [le_div_iff₀ h1r]
          exact mul_le_of_le_one_right (by positivity) (by linarith)
        calc ‖∑ n ∈ Finset.range (N + 1), (h n).derivative.eval w‖
            ≤ ∑ n ∈ Finset.range (N + 1), ‖(h n).derivative.eval w‖ := norm_sum_le _ _
          _ ≤ 6 * M + 32 * M / (1 - r) := by rw [hpart]; exact add_le_add hlow_sum hhigh_sum
          _ ≤ 6 * M / (1 - r) + 32 * M / (1 - r) := by gcongr
          _ = 38 * M / (1 - r) := by ring
      have h1r2 : (1 - r ^ 2) * (38 * M / (1 - r)) = (1 + r) * (38 * M) := by
        rw [show 1 - r ^ 2 = (1 + r) * (1 - r) by ring]
        field_simp [h1r.ne']
      calc (1 - r ^ 2) * ‖∑ n ∈ Finset.range (N + 1), (h n).derivative.eval w‖
          ≤ (1 - r ^ 2) * (38 * M / (1 - r)) :=
            mul_le_mul_of_nonneg_left htot (by nlinarith [hw_nn, hw1])
        _ = (1 + r) * (38 * M) := h1r2
        _ ≤ 2 * (38 * M) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 76 * M := by ring
  have henorm_le : scalarBlochENorm f ≤ ENNReal.ofReal (78 * M) := by
    rw [scalarBlochENorm_eq hf_diff]
    have hsup : (⨆ z : ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖ₑ) ≤
        ENNReal.ofReal (76 * M) := by
      refine iSup_le fun z ↦ ?_
      have hz1 : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by
        have := mem_ball_zero_iff.mp z.2
        nlinarith [norm_nonneg (z : ℂ)]
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hz1]
      exact ENNReal.ofReal_le_ofReal (hwt z.1 z.2)
    calc (⨆ z : ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖ₑ) + ‖f 0‖ₑ
        ≤ ENNReal.ofReal (76 * M) + ENNReal.ofReal (2 * M) := by
          refine add_le_add hsup ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal h0_bound
      _ = ENNReal.ofReal (78 * M) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hbloch : IsScalarBloch f :=
    (isScalarBloch_iff f).mpr (henorm_le.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hbloch, ?_⟩
  rw [scalarBlochNorm_eq_toReal hbloch]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) henorm_le

/-- For every $n \ge 0$ and nonnegative reals $(t_k)_{k \in I_n}$, there exists an analytic
polynomial $g$ with $|\widehat{g}(k)| \ge t_k$ on $I_n$, $\|g\|_{H^\infty} \le 3750
\bigl(\sum_{k \in I_n} t_k^2\bigr)^{1/2}$, and spectrum in $[2^{n-2}, 2^{n+2})$ for $n \ge 2$
or $I_n \subset [0, 4)$ for $n \in \{0, 1\}$. -/
theorem exists_analyticMajorant_dyadic (n : ℕ) {t : ℕ → ℝ}
    (ht : ∀ k ∈ dyadicBlock n, 0 ≤ t k) :
    ∃ g : ℂ[X],
      (∀ k ∈ dyadicBlock n, t k ≤ ‖taylorCoeff (fun z ↦ g.eval z) k‖) ∧
      hInftyNorm (fun z ↦ g.eval z) ≤ 3750 * Real.sqrt (∑ k ∈ dyadicBlock n, t k ^ 2) ∧
      (n ≤ 1 → (∀ k ∈ g.support, k ∈ dyadicBlock n ∧ k < 4)) ∧
      (2 ≤ n → (∀ k ∈ g.support, 2 ^ (n - 2) ≤ k ∧ k < 2 ^ (n + 2))) := by
  have ht' : ∀ k ∈ Polynomial.dyadicBlock n, 0 ≤ t k := ht
  obtain ⟨g, hmaj, hcirc, _, hlow, hhigh⟩ := Polynomial.exists_analyticMajorant_dyadic_nonneg n ht'
  refine ⟨g, fun k hk ↦ ?_, ?_, fun hn k hk ↦ ?_, hhigh⟩
  · rw [taylorCoeff_poly_eval]; exact hmaj k hk
  · rw [hInftyNorm_poly_eval]; exact hcirc
  · exact ⟨(hlow hn).1 hk, (hlow hn).2 k hk⟩

lemma scalarBloch_to_diskBloch (f : ℂ → ℂ) (hf : IsScalarBloch f) :
    ∃ g : Complex.DiskBlochSpace,
      (∀ k : ℕ, Complex.DiskBlochSpace.taylorCoeffCLM k g = taylorCoeff f k) ∧
      ENNReal.ofReal ‖g‖ = scalarBlochENorm f := by
  have hlt : scalarBlochENorm f < ⊤ := hf.2
  have hsup_le : (⨆ z : ball (0 : ℂ) 1,
      ENNReal.ofReal (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖ₑ) ≤ scalarBlochENorm f := by
    rw [scalarBlochENorm_eq hf.1]
    exact le_self_add
  have hbdd : Complex.SatisfiesBlochBound f := by
    refine ⟨(scalarBlochENorm f).toReal, fun z hz ↦ ?_⟩
    have hz1 : 0 ≤ 1 - ‖z‖ ^ 2 := by
      have := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    have he : ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv f z‖) ≤
        ENNReal.ofReal (scalarBlochENorm f).toReal := by
      rw [ENNReal.ofReal_mul hz1, ofReal_norm, ENNReal.ofReal_toReal hlt.ne]
      exact (le_iSup (fun w : ball (0 : ℂ) 1 ↦
        ENNReal.ofReal (1 - ‖(w : ℂ)‖ ^ 2) * ‖deriv f w‖ₑ) ⟨z, hz⟩).trans hsup_le
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp he
  let g : Complex.DiskBlochSpace := Complex.DiskBlochSpace.mkOfDifferentiableOn f hf.1 hbdd
  have heq : (g : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] f := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1,
      isOpen_ball.mem_nhds (mem_ball_self one_pos), fun z hz ↦ ?_⟩
    exact Complex.DiskBlochSpace.mkOfDifferentiableOn_of_mem f hf.1 hbdd hz
  have hcoeff (k : ℕ) : Complex.DiskBlochSpace.taylorCoeffCLM k g = taylorCoeff f k := by
    rw [Complex.DiskBlochSpace.taylorCoeffCLM_apply, taylorCoeff_def, heq.iteratedDeriv_eq k,
      div_eq_inv_mul, mul_comm]
  have hsem : ENNReal.ofReal g.seminorm =
      ⨆ z : ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖ₑ := by
    apply le_antisymm
    · have hreal : g.seminorm ≤
          (⨆ z : ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖ₑ).toReal := by
        rw [g.seminorm_le_iff]
        intro z hz
        have hz1 : 0 ≤ 1 - ‖z‖ ^ 2 := by
          have := mem_ball_zero_iff.mp hz
          nlinarith [norm_nonneg z]
        have he : ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv g z‖) ≤
            ⨆ w : ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖(w : ℂ)‖ ^ 2) * ‖deriv f w‖ₑ := by
          rw [ENNReal.ofReal_mul hz1, ofReal_norm,
            Complex.DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem f hf.1 hbdd hz]
          exact le_iSup (fun w : ball (0 : ℂ) 1 ↦
            ENNReal.ofReal (1 - ‖(w : ℂ)‖ ^ 2) * ‖deriv f w‖ₑ) ⟨z, hz⟩
        have hsup_lt : (⨆ w : ball (0 : ℂ) 1,
            ENNReal.ofReal (1 - ‖(w : ℂ)‖ ^ 2) * ‖deriv f w‖ₑ) < ⊤ :=
          hsup_le.trans_lt hlt
        rw [← ENNReal.ofReal_toReal hsup_lt.ne] at he
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp he
      have hsup_lt : (⨆ w : ball (0 : ℂ) 1,
          ENNReal.ofReal (1 - ‖(w : ℂ)‖ ^ 2) * ‖deriv f w‖ₑ) < ⊤ :=
        hsup_le.trans_lt hlt
      calc ENNReal.ofReal g.seminorm
          ≤ ENNReal.ofReal (⨆ w : ball (0 : ℂ) 1,
              ENNReal.ofReal (1 - ‖(w : ℂ)‖ ^ 2) * ‖deriv f w‖ₑ).toReal :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ⨆ w : ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖(w : ℂ)‖ ^ 2) * ‖deriv f w‖ₑ :=
            ENNReal.ofReal_toReal hsup_lt.ne
    · refine iSup_le fun z ↦ ?_
      have hz1 : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by
        have := mem_ball_zero_iff.mp z.2
        nlinarith [norm_nonneg (z : ℂ)]
      rw [← Complex.DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem f hf.1 hbdd z.2,
        ← ofReal_norm, ← ENNReal.ofReal_mul hz1]
      exact ENNReal.ofReal_le_ofReal (g.one_sub_sq_mul_norm_deriv_le_seminorm z.2)
  have hnorm : ENNReal.ofReal ‖g‖ = scalarBlochENorm f := by
    rw [Complex.DiskBlochSpace.norm_eq_norm_zero_add_seminorm,
      ENNReal.ofReal_add (norm_nonneg _) g.seminorm_nonneg,
      Complex.DiskBlochSpace.mkOfDifferentiableOn_of_mem f hf.1 hbdd (mem_ball_self one_pos),
      ofReal_norm, hsem, scalarBlochENorm_eq hf.1, add_comm]
  exact ⟨g, hcoeff, hnorm⟩

lemma diskBloch_to_scalarBloch (g : Complex.DiskBlochSpace) :
    IsScalarBloch (g : ℂ → ℂ) ∧
      (∀ k : ℕ, taylorCoeff (g : ℂ → ℂ) k = Complex.DiskBlochSpace.taylorCoeffCLM k g) ∧
      scalarBlochNorm (g : ℂ → ℂ) = ‖g‖ := by
  have hsem : (⨆ z : ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv g z‖ₑ) =
      ENNReal.ofReal g.seminorm := by
    apply le_antisymm
    · refine iSup_le fun z ↦ ?_
      have hz1 : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by
        have := mem_ball_zero_iff.mp z.2
        nlinarith [norm_nonneg (z : ℂ)]
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hz1]
      exact ENNReal.ofReal_le_ofReal (g.one_sub_sq_mul_norm_deriv_le_seminorm z.2)
    · have hsup_lt : (⨆ z : ball (0 : ℂ) 1,
          ENNReal.ofReal (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv g z‖ₑ) < ⊤ := by
        refine lt_of_le_of_lt (iSup_le fun z ↦ ?_) (ENNReal.ofReal_lt_top (r := g.seminorm))
        have hz1 : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by
          have := mem_ball_zero_iff.mp z.2
          nlinarith [norm_nonneg (z : ℂ)]
        rw [← ofReal_norm, ← ENNReal.ofReal_mul hz1]
        exact ENNReal.ofReal_le_ofReal (g.one_sub_sq_mul_norm_deriv_le_seminorm z.2)
      have hreal : g.seminorm ≤
          (⨆ z : ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv g z‖ₑ).toReal := by
        rw [g.seminorm_le_iff]
        intro z hz
        have hz1 : 0 ≤ 1 - ‖z‖ ^ 2 := by
          have := mem_ball_zero_iff.mp hz
          nlinarith [norm_nonneg z]
        have he : ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv g z‖) ≤
            ENNReal.ofReal (⨆ w : ball (0 : ℂ) 1,
              ENNReal.ofReal (1 - ‖(w : ℂ)‖ ^ 2) * ‖deriv g w‖ₑ).toReal := by
          rw [ENNReal.ofReal_mul hz1, ofReal_norm, ENNReal.ofReal_toReal hsup_lt.ne]
          exact le_iSup (fun w : ball (0 : ℂ) 1 ↦
            ENNReal.ofReal (1 - ‖(w : ℂ)‖ ^ 2) * ‖deriv g w‖ₑ) ⟨z, hz⟩
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp he
      calc ENNReal.ofReal g.seminorm
          ≤ ENNReal.ofReal (⨆ z : ball (0 : ℂ) 1,
              ENNReal.ofReal (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv g z‖ₑ).toReal :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ⨆ z : ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv g z‖ₑ :=
            ENNReal.ofReal_toReal hsup_lt.ne
  have hen : scalarBlochENorm (g : ℂ → ℂ) = ENNReal.ofReal ‖g‖ := by
    rw [scalarBlochENorm_eq g.differentiableOn, hsem,
      Complex.DiskBlochSpace.norm_eq_norm_zero_add_seminorm,
      ENNReal.ofReal_add (norm_nonneg _) g.seminorm_nonneg, ofReal_norm, add_comm]
  have his : IsScalarBloch (g : ℂ → ℂ) :=
    ⟨g.differentiableOn, by rw [hen]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨his, fun k ↦ ?_, ?_⟩
  · rw [taylorCoeff_def, Complex.DiskBlochSpace.taylorCoeffCLM_apply, div_eq_inv_mul, mul_comm]
  · rw [scalarBlochNorm_eq_toReal his, hen, ENNReal.toReal_ofReal (norm_nonneg g)]

end Papers.arxiv_2607_17846

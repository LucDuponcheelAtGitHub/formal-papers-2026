module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides V. Doumas, S. Spektor, "Two
   Multi--Draw Coupon Collector models with different retention rules", arXiv:2607.01463,
   https://arxiv.org/abs/2607.01463. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2607_01463.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Contour.Residue.Quotient

/-!
# Pole Structure of $\phi_N(s)$ and Simplicity of Zeros of $Q_N(s)$

Complete formalization of the polynomial representation, real-root classification, derivative
identity, zero simplicity, and simple-pole residue structure of the Nørlund–Rice generating
factor $\phi_N(s) = Q_N(s)^{-1}$ and integrand $G_N(s)$ for Problem I (keep all newly observed
coupons) in Doumas and Spektor (*Two Multi--Draw Coupon Collector models with different retention
rules*, `arXiv:2607.01463`).

## Main declarations

- **Polynomial representation and root multiset**:
  `Papers.«arxiv-2607.01463».keepAllQPoly`,
  `Papers.«arxiv-2607.01463».eval_keepAllQPoly`,
  `Papers.«arxiv-2607.01463».natDegree_keepAllQPoly`,
  `Papers.«arxiv-2607.01463».keepAllQPoly_ne_zero`,
  `Papers.«arxiv-2607.01463».card_roots_keepAllQPoly`,
  `Papers.«arxiv-2607.01463».zero_mem_roots_keepAllQPoly`,
  `Papers.«arxiv-2607.01463».separable_keepAllQPoly`,
  `Papers.«arxiv-2607.01463».keepAllNonzeroZeros`,
  `Papers.«arxiv-2607.01463».mem_keepAllNonzeroZeros_iff`,
  `Papers.«arxiv-2607.01463».card_keepAllNonzeroZeros`.
- **Real-root classification**:
  `Papers.«arxiv-2607.01463».keepAllQ_ofReal_eq_zero_iff_of_odd`,
  `Papers.«arxiv-2607.01463».keepAllQ_ofReal_eq_zero_iff_of_even`,
  `Papers.«arxiv-2607.01463».keepAllQ_ofReal_eq_zero_iff`,
  `Papers.«arxiv-2607.01463».keepAllQ_natCast_ne_zero`,
  `Papers.«arxiv-2607.01463».natCast_ne_of_keepAllQ_eq_zero`.
- **Derivative formula and zero simplicity**:
  `Papers.«arxiv-2607.01463».sub_ne_zero_of_keepAllQ_eq_zero`,
  `Papers.«arxiv-2607.01463».hasDerivAt_keepAllQ`,
  `Papers.«arxiv-2607.01463».hasDerivAt_keepAllQ_of_eq_zero`,
  `Papers.«arxiv-2607.01463».deriv_keepAllQ_of_eq_zero`,
  `Papers.«arxiv-2607.01463».deriv_keepAllQ_zero`,
  `Papers.«arxiv-2607.01463».keepAllHarmSumA_pos`,
  `Papers.«arxiv-2607.01463».deriv_keepAllQ_even_second_root`,
  `Papers.«arxiv-2607.01463».deriv_keepAllQ_ne_zero_of_eq_zero`.
- **Meromorphic pole and residue structure**:
  `Papers.«arxiv-2607.01463».analyticAt_keepAllQ`,
  `Papers.«arxiv-2607.01463».analyticAt_keepAllPhi_of_ne_zero`,
  `Papers.«arxiv-2607.01463».meromorphic_keepAllPhi`,
  `Papers.«arxiv-2607.01463».meromorphicOrderAt_keepAllPhi_of_eq_zero`,
  `Papers.«arxiv-2607.01463».meromorphicOrderAt_keepAllPhi_lt_zero_iff`,
  `Papers.«arxiv-2607.01463».residue_keepAllPhi_of_eq_zero`,
  `Papers.«arxiv-2607.01463».meromorphic_keepAllIntegrand`,
  `Papers.«arxiv-2607.01463».meromorphicOrderAt_keepAllIntegrand_of_ne_zero`,
  `Papers.«arxiv-2607.01463».residue_keepAllIntegrand_of_ne_zero`,
  `Papers.«arxiv-2607.01463».residue_keepAllIntegrand_of_mem_keepAllNonzeroZeros`.

## Source correspondence

- `d_CCP_03.tex`:
  - Section 2 (`\label{thm:poles}`, `\label{00}`, `\label{3}`, lines 201–218) and Appendix
    (`\label{100}`, `\label{1020}`, `\label{04}`, `\label{1004}`, lines 1889–1927): polynomial
    structure of $Q_N(s)$, classification of real poles of $\phi_N(s)$ for odd and even $d$,
    derivative formula $Q_N'(s_0) = \sum_{j=0}^{d-1} (N - j - s_0)^{-1}$ at zeros $s_0$,
    simplicity of all poles of $\phi_N(s)$, and the $d - 1$ nonzero zeros
    $\omega_{1,N}, \dots, \omega_{d-1,N}$.
  - Section 2.1 (`\label{17}`, lines 423–432): simple-pole residue identity
    $\mathrm{Res}_{s = \omega_{j,N}} G_N(s) = (-1)^{N+1} K_N(\omega_{j,N}) / Q_N'(\omega_{j,N})$.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped Nat Polynomial

namespace Papers.arxiv_2607_01463

/-! ### 1. Polynomial Representation of $Q_N(s)$ and Basic Degree Properties -/

/-- Explicit complex polynomial
$Q_N(X) = 1 - \prod_{j=0}^{d-1} \bigl(1 - X / (N - j)\bigr)$ representing `keepAllQ N d`. -/
def keepAllQPoly (N d : ℕ) : ℂ[X] :=
  1 - ∏ j ∈ Finset.range d, (1 - Polynomial.X / Polynomial.C ((N : ℂ) - (j : ℂ)))

/-- Definitional unfolding of `keepAllQPoly`. -/
theorem keepAllQPoly_def (N d : ℕ) :
    keepAllQPoly N d =
      1 - ∏ j ∈ Finset.range d, (1 - Polynomial.X / Polynomial.C ((N : ℂ) - (j : ℂ))) :=
  rfl

/-- Evaluating `keepAllQPoly N d` at `s : ℂ` recovers `keepAllQ N d s`. -/
@[simp, grind =]
theorem eval_keepAllQPoly (N d : ℕ) (s : ℂ) :
    Polynomial.eval s (keepAllQPoly N d) = keepAllQ N d s := by
  rw [keepAllQPoly_def, keepAllQ_def, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Polynomial.div_C, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, div_eq_mul_inv]

private lemma linear_factor_natDegree_eq_one {c : ℂ} (hc : c ≠ 0) :
    (1 - Polynomial.X / Polynomial.C c).natDegree = 1 ∧
      1 - Polynomial.X / Polynomial.C c ≠ 0 := by
  have hcinv : -c⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hc)
  have hrew : (1 : ℂ[X]) - Polynomial.X / Polynomial.C c =
      Polynomial.C (-c⁻¹) * Polynomial.X + Polynomial.C 1 := by
    rw [Polynomial.div_C, Polynomial.C_neg, Polynomial.C_1]
    ring
  rw [hrew]
  have hdeg : (Polynomial.C (-c⁻¹) * Polynomial.X + Polynomial.C 1).natDegree = 1 :=
    Polynomial.natDegree_linear (b := 1) hcinv
  refine ⟨hdeg, fun h0 ↦ ?_⟩
  rw [h0, Polynomial.natDegree_zero] at hdeg
  exact zero_ne_one hdeg

/-- For `1 ≤ d` and `d ≤ N`, `keepAllQPoly N d` has exact degree `d`. -/
theorem natDegree_keepAllQPoly {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    Polynomial.natDegree (keepAllQPoly N d) = d := by
  have hfac : ∀ j ∈ Finset.range d,
      (1 - Polynomial.X / Polynomial.C ((N : ℂ) - (j : ℂ))).natDegree = 1 ∧
        1 - Polynomial.X / Polynomial.C ((N : ℂ) - (j : ℂ)) ≠ 0 := by
    intro j hj
    have hjN : j < N := (Finset.mem_range.mp hj).trans_le hdN
    have hc : (N : ℂ) - (j : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re] at hre
      have hlt : (j : ℝ) < (N : ℝ) := by exact_mod_cast hjN
      linarith
    exact linear_factor_natDegree_eq_one hc
  have hprod_deg :
      (∏ j ∈ Finset.range d,
        (1 - Polynomial.X / Polynomial.C ((N : ℂ) - (j : ℂ)))).natDegree = d := by
    rw [Polynomial.natDegree_prod _ _ fun j hj ↦ (hfac j hj).2]
    calc ∑ j ∈ Finset.range d,
          (1 - Polynomial.X / Polynomial.C ((N : ℂ) - (j : ℂ))).natDegree
        = ∑ _j ∈ Finset.range d, 1 := Finset.sum_congr rfl fun j hj ↦ (hfac j hj).1
      _ = d := by simp
  rw [keepAllQPoly_def, Polynomial.natDegree_sub_eq_right_of_natDegree_lt]
  · exact hprod_deg
  · rw [Polynomial.natDegree_one, hprod_deg]
    exact hd

/-- For `1 ≤ d` and `d ≤ N`, the polynomial `keepAllQPoly N d` is nonzero. -/
theorem keepAllQPoly_ne_zero {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    keepAllQPoly N d ≠ 0 := by
  intro h0
  have hdeg := natDegree_keepAllQPoly hd hdN
  rw [h0, Polynomial.natDegree_zero] at hdeg
  omega

/-- Root membership for `keepAllQPoly N d` when `1 ≤ d` and `d ≤ N`. -/
theorem mem_roots_keepAllQPoly_iff {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (s : ℂ) :
    s ∈ (keepAllQPoly N d).roots ↔ keepAllQ N d s = 0 := by
  rw [Polynomial.mem_roots (keepAllQPoly_ne_zero hd hdN), Polynomial.IsRoot.def,
    eval_keepAllQPoly]

/-- Zero is a root of `keepAllQPoly N d` whenever `1 ≤ d` and `d ≤ N`. -/
theorem zero_mem_roots_keepAllQPoly {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    (0 : ℂ) ∈ (keepAllQPoly N d).roots :=
  (mem_roots_keepAllQPoly_iff hd hdN 0).mpr (keepAllQ_zero N d)

/-- Over `ℂ`, `keepAllQPoly N d` has `d` roots counted with multiplicity when `1 ≤ d ≤ N`. -/
theorem card_roots_keepAllQPoly {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    (keepAllQPoly N d).roots.card = d := by
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_keepAllQPoly hd hdN]

/-! ### 2. Real-Root Classification of $Q_N(s)$ -/

/-- Real-product characterization of real roots of `keepAllQ N d` when `d ≤ N`. -/
private lemma keepAllQ_ofReal_eq_zero_iff_prod_eq {N d : ℕ} (hdN : d ≤ N) (x : ℝ) :
    keepAllQ N d (x : ℂ) = 0 ↔
      ∏ j ∈ Finset.range d, ((N : ℝ) - (j : ℝ) - x) =
        ∏ j ∈ Finset.range d, ((N : ℝ) - (j : ℝ)) := by
  have hden_pos : ∀ j ∈ Finset.range d, (0 : ℝ) < (N : ℝ) - (j : ℝ) := by
    intro j hj
    have hjN : (j : ℝ) < (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).trans_le hdN
    linarith
  have hprod_ne : (∏ j ∈ Finset.range d, ((N : ℝ) - (j : ℝ))) ≠ 0 :=
    (Finset.prod_pos hden_pos).ne'
  have hcast : keepAllQ N d (x : ℂ) =
      ((1 - ∏ j ∈ Finset.range d, (1 - x / ((N : ℝ) - (j : ℝ))) : ℝ) : ℂ) := by
    rw [keepAllQ_def]
    push_cast
    rfl
  have hfac : ∏ j ∈ Finset.range d, (1 - x / ((N : ℝ) - (j : ℝ))) =
      (∏ j ∈ Finset.range d, ((N : ℝ) - (j : ℝ) - x)) /
        ∏ j ∈ Finset.range d, ((N : ℝ) - (j : ℝ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : (N : ℝ) - (j : ℝ) ≠ 0 := (hden_pos j hj).ne'
    field_simp [hne]
  rw [hcast, Complex.ofReal_eq_zero, sub_eq_zero, eq_comm, hfac, div_eq_one_iff_eq hprod_ne]

/-- Factorial bound on $\prod_{j=0}^M |t - j|$ for every $M \in \mathbb{N}$ and $t \in [0, M]$. -/
private lemma prod_abs_sub_le_factorial :
    ∀ (M : ℕ) {t : ℝ}, 0 ≤ t → t ≤ (M : ℝ) →
      ∏ j ∈ Finset.range (M + 1), |t - (j : ℝ)| ≤ (M.factorial : ℝ)
  | 0, t, ht0, htM => by
      simp only [Nat.cast_zero] at htM
      have ht : t = 0 := le_antisymm htM ht0
      subst ht
      simp
  | M + 1, t, ht0, htM1 => by
      by_cases htM : t ≤ (M : ℝ)
      · rw [Finset.prod_range_succ, Nat.factorial_succ]
        have hih := prod_abs_sub_le_factorial M ht0 htM
        have habs : |t - ((M + 1 : ℕ) : ℝ)| ≤ ((M + 1 : ℕ) : ℝ) := by
          have hneg : t - ((M + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
          rw [abs_of_nonpos hneg]
          push_cast
          linarith
        have hprod_nn : 0 ≤ ∏ j ∈ Finset.range (M + 1), |t - (j : ℝ)| :=
          Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
        calc (∏ j ∈ Finset.range (M + 1), |t - (j : ℝ)|) * |t - ((M + 1 : ℕ) : ℝ)|
            ≤ (M.factorial : ℝ) * ((M + 1 : ℕ) : ℝ) :=
              mul_le_mul hih habs (abs_nonneg _) (Nat.cast_nonneg _)
          _ = (((M + 1) * M.factorial : ℕ) : ℝ) := by push_cast; ring
      · push Not at htM
        rcases Nat.eq_zero_or_pos M with rfl | hMpos
        · simp only [Nat.cast_zero, zero_add, Nat.cast_one] at htM htM1
          rw [Finset.prod_range_succ, Finset.prod_range_one]
          simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.reduceAdd, Nat.factorial_one]
          have h1 : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact htM1
          have h2 : |t - 1| ≤ 1 := by
            rw [abs_of_nonpos (by linarith)]
            linarith
          calc |t| * |t - 1| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = 1 := mul_one 1
        · have h1leM : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
          have ht1_nn : 0 ≤ t - 1 := by linarith
          have ht1_le : t - 1 ≤ (M : ℝ) := by push_cast at htM1; linarith
          have hih := prod_abs_sub_le_factorial M ht1_nn ht1_le
          rw [Finset.prod_range_succ', Nat.factorial_succ]
          simp only [Nat.cast_zero, sub_zero]
          have hshift : (∏ k ∈ Finset.range (M + 1), |t - ((k + 1 : ℕ) : ℝ)|) =
              ∏ k ∈ Finset.range (M + 1), |(t - 1) - (k : ℝ)| := by
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            congr 1
            push_cast
            ring
          rw [hshift]
          have habs_t : |t| ≤ ((M + 1 : ℕ) : ℝ) := by rw [abs_of_nonneg ht0]; exact htM1
          calc (∏ k ∈ Finset.range (M + 1), |(t - 1) - (k : ℝ)|) * |t|
              ≤ (M.factorial : ℝ) * ((M + 1 : ℕ) : ℝ) :=
                mul_le_mul hih habs_t (abs_nonneg _) (Nat.cast_nonneg _)
            _ = (((M + 1) * M.factorial : ℕ) : ℝ) := by push_cast; ring

/-- Lower bound $d! \le \prod_{j=0}^{d-1} (N - j)$ for $d \le N$. -/
private lemma factorial_le_prod_sub {N d : ℕ} (hdN : d ≤ N) :
    (d.factorial : ℝ) ≤ ∏ j ∈ Finset.range d, ((N : ℝ) - (j : ℝ)) := by
  have hnat : d.factorial ≤ ∏ j ∈ Finset.range d, (N - j) := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.le_mul_of_pos_right _ (Nat.choose_pos hdN)
  have hcast : (d.factorial : ℝ) ≤ ((∏ j ∈ Finset.range d, (N - j) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  refine hcast.trans_eq ?_
  push_cast
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  exact Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hdN)

/-- Strict inequality $\prod_{j=0}^{d-1} (N - j - x) \ne \prod_{j=0}^{d-1} (N - j)$ on all nonzero
$x \le N$ whenever $1 \le d \le N$. -/
private lemma prod_sub_ne_of_le_natCast {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) {x : ℝ}
    (hx0 : x ≠ 0) (hxN : x ≤ (N : ℝ)) :
    ∏ j ∈ Finset.range d, ((N : ℝ) - (j : ℝ) - x) ≠
      ∏ j ∈ Finset.range d, ((N : ℝ) - (j : ℝ)) := by
  have hne_fin : (Finset.range d).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · refine ne_of_gt ?_
    exact Finset.prod_lt_prod_of_nonempty₀ (fun j hj ↦ by
      have hjN : (j : ℝ) < (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).trans_le hdN
      linarith) (fun j _ ↦ by linarith) hne_fin
  · by_cases hx_mid : x < (N : ℝ) - (d : ℝ) + 1
    · refine ne_of_lt ?_
      exact Finset.prod_lt_prod_of_nonempty₀ (fun j hj ↦ by
        have hj_le : (j : ℝ) ≤ (d : ℝ) - 1 := by
          have hlt : j ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
          have hc : (j : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
          rwa [Nat.cast_sub hd, Nat.cast_one] at hc
        linarith) (fun j _ ↦ by linarith) hne_fin
    · push Not at hx_mid
      refine ne_of_lt ?_
      obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hd
      rcases Nat.eq_zero_or_pos M with rfl | hMpos
      · simp only [zero_add, Nat.cast_one] at hx_mid ⊢
        have hx_eq : x = (N : ℝ) := by linarith
        subst hx_eq
        simp only [Finset.prod_range_one, Nat.cast_zero, sub_zero, sub_self]
        exact_mod_cast (by omega : 0 < N)
      · have ht0 : 0 ≤ (N : ℝ) - x := by linarith
        have htM : (N : ℝ) - x ≤ (M : ℝ) := by push_cast at hx_mid; linarith
        have h1 : ∏ j ∈ Finset.range (M + 1), ((N : ℝ) - (j : ℝ) - x) ≤
            |∏ j ∈ Finset.range (M + 1), ((N : ℝ) - (j : ℝ) - x)| := le_abs_self _
        have h2 : |∏ j ∈ Finset.range (M + 1), ((N : ℝ) - (j : ℝ) - x)| =
            ∏ j ∈ Finset.range (M + 1), |((N : ℝ) - x) - (j : ℝ)| := by
          rw [Finset.abs_prod]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          ring_nf
        have h3 := prod_abs_sub_le_factorial M ht0 htM
        have h4 : (M.factorial : ℝ) < ((M + 1).factorial : ℝ) := by
          have hnat : M.factorial < (M + 1).factorial := by
            rw [Nat.factorial_succ]
            exact lt_mul_of_one_lt_left M.factorial_pos (by omega)
          exact_mod_cast hnat
        have h5 := factorial_le_prod_sub hdN
        linarith

/-- Reflection identity $\prod_{j=0}^{d-1} (N - j) = \prod_{j=0}^{d-1} ((N - d + 1) + j)$
when $1 \le d$. -/
private lemma prod_natCast_sub_eq_prod_add {N d : ℕ} (hd : 1 ≤ d) :
    ∏ j ∈ Finset.range d, ((N : ℝ) - (j : ℝ)) =
      ∏ j ∈ Finset.range d, ((N : ℝ) - (d : ℝ) + 1 + (j : ℝ)) := by
  conv_lhs => rw [← Finset.prod_range_reflect (fun j ↦ (N : ℝ) - (j : ℝ)) d]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_lt : j < d := Finset.mem_range.mp hj
  have hsub : d - 1 - j ≤ d - 1 := Nat.sub_le _ _
  rw [Nat.cast_sub (by omega : j ≤ d - 1), Nat.cast_sub hd, Nat.cast_one]
  ring

/-- Factoring out $(-1)^d$ from $\prod_{j=0}^{d-1} (N - j - x)$. -/
private lemma prod_sub_eq_neg_one_pow_mul_prod_add (N d : ℕ) (x : ℝ) :
    ∏ j ∈ Finset.range d, ((N : ℝ) - (j : ℝ) - x) =
      (-1 : ℝ) ^ d * ∏ j ∈ Finset.range d, (x - (N : ℝ) + (j : ℝ)) := by
  have hrew : (fun j : ℕ ↦ (N : ℝ) - (j : ℝ) - x) =
      fun j : ℕ ↦ (-1 : ℝ) * (x - (N : ℝ) + (j : ℝ)) :=
    funext fun _ ↦ by ring
  rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- **Real poles of $\phi_N$ for odd $d$**: when $d \le N$ and $d$ is odd, $s = 0$ is the unique
real zero of `keepAllQ N d`. -/
theorem keepAllQ_ofReal_eq_zero_iff_of_odd {N d : ℕ} (hdN : d ≤ N) (hodd : Odd d) (x : ℝ) :
    keepAllQ N d (x : ℂ) = 0 ↔ x = 0 := by
  have hd : 1 ≤ d := by obtain ⟨r, rfl⟩ := hodd; omega
  constructor
  · intro hx
    rw [keepAllQ_ofReal_eq_zero_iff_prod_eq hdN] at hx
    by_contra hx0
    rcases le_or_gt x (N : ℝ) with hxN | hxN
    · exact prod_sub_ne_of_le_natCast hd hdN hx0 hxN hx
    · have hpos_lhs : 0 < ∏ j ∈ Finset.range d, (x - (N : ℝ) + (j : ℝ)) :=
        Finset.prod_pos fun j _ ↦ by
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith
      have hpos_rhs : 0 < ∏ j ∈ Finset.range d, ((N : ℝ) - (j : ℝ)) :=
        Finset.prod_pos fun j hj ↦ by
          have hjN : (j : ℝ) < (N : ℝ) := by
            exact_mod_cast (Finset.mem_range.mp hj).trans_le hdN
          linarith
      rw [prod_sub_eq_neg_one_pow_mul_prod_add, hodd.neg_one_pow] at hx
      linarith
  · rintro rfl
    simp

/-- **Real poles of $\phi_N$ for even $d$**: when $1 \le d \le N$ and $d$ is even, the real zeros
of `keepAllQ N d` are precisely $s = 0$ and $s = 2N - d + 1$. -/
theorem keepAllQ_ofReal_eq_zero_iff_of_even {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (heven : Even d) (x : ℝ) :
    keepAllQ N d (x : ℂ) = 0 ↔ x = 0 ∨ x = (2 * N - d + 1 : ℝ) := by
  have hne_fin : (Finset.range d).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  rw [keepAllQ_ofReal_eq_zero_iff_prod_eq hdN]
  constructor
  · intro hx
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hx0, hx2⟩
    rcases le_or_gt x (N : ℝ) with hxN | hxN
    · exact prod_sub_ne_of_le_natCast hd hdN hx0 hxN hx
    · rw [prod_sub_eq_neg_one_pow_mul_prod_add, heven.neg_one_pow, one_mul,
        prod_natCast_sub_eq_prod_add hd] at hx
      have hne_w : x - (N : ℝ) ≠ (N : ℝ) - (d : ℝ) + 1 := by
        intro heq
        exact hx2 (by linarith)
      rcases lt_or_gt_of_ne hne_w with hlt | hgt
      · refine absurd hx (ne_of_lt ?_)
        exact Finset.prod_lt_prod_of_nonempty₀ (fun j _ ↦ by
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith) (fun j _ ↦ by linarith) hne_fin
      · have hdNR : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
        refine absurd hx (ne_of_gt ?_)
        exact Finset.prod_lt_prod_of_nonempty₀ (fun j _ ↦ by
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith) (fun j _ ↦ by linarith) hne_fin
  · rintro (rfl | rfl)
    · simp
    · rw [prod_sub_eq_neg_one_pow_mul_prod_add, heven.neg_one_pow, one_mul,
        prod_natCast_sub_eq_prod_add hd]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      ring

/-- Combined real-root classification of `keepAllQ N d` for `1 ≤ d` and `d ≤ N`. -/
theorem keepAllQ_ofReal_eq_zero_iff {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (x : ℝ) :
    keepAllQ N d (x : ℂ) = 0 ↔
      x = 0 ∨ (Even d ∧ x = (2 * N - d + 1 : ℝ)) := by
  rcases Nat.even_or_odd d with heven | hodd
  · rw [keepAllQ_ofReal_eq_zero_iff_of_even hd hdN heven]
    exact ⟨fun h ↦ h.imp_right fun hx ↦ ⟨heven, hx⟩, fun h ↦ h.imp_right And.right⟩
  · rw [keepAllQ_ofReal_eq_zero_iff_of_odd hdN hodd]
    have hneven : ¬Even d := Nat.not_even_iff_odd.mpr hodd
    simp [hneven]

/-- No integer $m \in \{1, \dots, N\}$ is a root of `keepAllQ N d` when $1 \le d \le N$. -/
theorem keepAllQ_natCast_ne_zero {N d m : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hm1 : 1 ≤ m)
    (hmN : m ≤ N) :
    keepAllQ N d (m : ℂ) ≠ 0 := by
  intro h
  have hm_real : ((m : ℝ) : ℂ) = (m : ℂ) := Complex.ofReal_natCast m
  rw [← hm_real, keepAllQ_ofReal_eq_zero_iff hd hdN] at h
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm_le : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
  have hd_le : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
  rcases h with h0 | ⟨_, h2⟩
  · linarith
  · linarith

/-- Every nonzero root `s₀` of `keepAllQ N d` avoids `{0, 1, ..., N}` when `1 ≤ d ≤ N`. -/
theorem natCast_ne_of_keepAllQ_eq_zero {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) {s₀ : ℂ}
    (hs₀ : keepAllQ N d s₀ = 0) (hs₀_ne : s₀ ≠ 0) {m : ℕ} (hmN : m ≤ N) :
    s₀ ≠ (m : ℂ) := by
  rintro rfl
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact hs₀_ne (by simp)
  · exact keepAllQ_natCast_ne_zero hd hdN hm_pos hmN hs₀

/-! ### 3. Derivative Identity, Simplicity of All Zeros, and Nonzero Zeros -/

/-- At any zero `s₀` of `keepAllQ N d` (`d ≤ N`), every factor denominator `N - j - s₀` (`j < d`)
is nonzero. -/
theorem sub_ne_zero_of_keepAllQ_eq_zero {N d : ℕ} (hdN : d ≤ N) {s₀ : ℂ}
    (hs₀ : keepAllQ N d s₀ = 0) {j : ℕ} (hj : j < d) :
    (N : ℂ) - (j : ℂ) - s₀ ≠ 0 := by
  intro hsub
  have hjN : j < N := hj.trans_le hdN
  have hden_ne : (N : ℂ) - (j : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re] at hre
    have hlt : (j : ℝ) < (N : ℝ) := by exact_mod_cast hjN
    linarith
  have hs₀_eq : s₀ = (N : ℂ) - (j : ℂ) := by linear_combination -hsub
  have hprod0 : ∏ i ∈ Finset.range d, (1 - s₀ / ((N : ℂ) - (i : ℂ))) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hj) ?_
    rw [hs₀_eq, div_self hden_ne, sub_self]
  rw [keepAllQ_def, hprod0, sub_zero] at hs₀
  exact one_ne_zero hs₀

/-- Product-rule `HasDerivAt` formula for `keepAllQ N d` at an arbitrary `s : ℂ`. -/
theorem hasDerivAt_keepAllQ (N d : ℕ) (s : ℂ) :
    HasDerivAt (keepAllQ N d)
      (∑ i ∈ Finset.range d,
        (∏ j ∈ (Finset.range d).erase i, (1 - s / ((N : ℂ) - (j : ℂ)))) *
          ((N : ℂ) - (i : ℂ))⁻¹) s := by
  have hfac : ∀ i ∈ Finset.range d,
      HasDerivAt (fun z : ℂ ↦ 1 - z / ((N : ℂ) - (i : ℂ))) (-((N : ℂ) - (i : ℂ))⁻¹) s := by
    intro i _
    have hd1 : HasDerivAt (fun z : ℂ ↦ z / ((N : ℂ) - (i : ℂ))) (((N : ℂ) - (i : ℂ))⁻¹) s := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (((N : ℂ) - (i : ℂ))⁻¹)
    simpa using hd1.const_sub (1 : ℂ)
  have hprod := HasDerivAt.fun_finsetProd hfac
  have hsub := hprod.const_sub (1 : ℂ)
  have hrew : (fun z : ℂ ↦ 1 - ∏ i ∈ Finset.range d, (1 - z / ((N : ℂ) - (i : ℂ)))) =
      keepAllQ N d := funext fun z ↦ (keepAllQ_def N d z).symm
  rw [hrew] at hsub
  refine hsub.congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_eq_mul]
  ring

/-- At any root `s₀` of `keepAllQ N d` (`d ≤ N`), `keepAllQ N d` has derivative
`∑ j ∈ Finset.range d, (N - j - s₀)⁻¹`. -/
theorem hasDerivAt_keepAllQ_of_eq_zero {N d : ℕ} (hdN : d ≤ N) {s₀ : ℂ}
    (hs₀ : keepAllQ N d s₀ = 0) :
    HasDerivAt (keepAllQ N d)
      (∑ j ∈ Finset.range d, ((N : ℂ) - (j : ℂ) - s₀)⁻¹) s₀ := by
  have hprod_one : ∏ j ∈ Finset.range d, (1 - s₀ / ((N : ℂ) - (j : ℂ))) = 1 := by
    rw [keepAllQ_def, sub_eq_zero] at hs₀
    exact hs₀.symm
  refine (hasDerivAt_keepAllQ N d s₀).congr_deriv ?_
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < d := Finset.mem_range.mp hi
  have hiN : i < N := hi_lt.trans_le hdN
  have hden_ne : (N : ℂ) - (i : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re] at hre
    have hlt : (i : ℝ) < (N : ℝ) := by exact_mod_cast hiN
    linarith
  have hsub_ne : (N : ℂ) - (i : ℂ) - s₀ ≠ 0 := sub_ne_zero_of_keepAllQ_eq_zero hdN hs₀ hi_lt
  have hfac_eq : 1 - s₀ / ((N : ℂ) - (i : ℂ)) =
      ((N : ℂ) - (i : ℂ) - s₀) / ((N : ℂ) - (i : ℂ)) := by
    field_simp [hden_ne]
  have hfac_ne : 1 - s₀ / ((N : ℂ) - (i : ℂ)) ≠ 0 := by
    rw [hfac_eq]
    exact div_ne_zero hsub_ne hden_ne
  have herase :
      (∏ j ∈ (Finset.range d).erase i, (1 - s₀ / ((N : ℂ) - (j : ℂ)))) *
        (1 - s₀ / ((N : ℂ) - (i : ℂ))) = 1 := by
    rw [Finset.prod_erase_mul _ _ hi]
    exact hprod_one
  have herase_val :
      ∏ j ∈ (Finset.range d).erase i, (1 - s₀ / ((N : ℂ) - (j : ℂ))) =
        ((N : ℂ) - (i : ℂ)) / ((N : ℂ) - (i : ℂ) - s₀) := by
    have hinv : ∏ j ∈ (Finset.range d).erase i, (1 - s₀ / ((N : ℂ) - (j : ℂ))) =
        (1 - s₀ / ((N : ℂ) - (i : ℂ)))⁻¹ :=
      mul_eq_one_iff_eq_inv₀ hfac_ne |>.mp herase
    rw [hinv, hfac_eq, inv_div]
  rw [herase_val]
  field_simp [hden_ne, hsub_ne]

/-- Explicit formula for `deriv (keepAllQ N d) s₀` at any zero `s₀` of `keepAllQ N d` (`d ≤ N`). -/
theorem deriv_keepAllQ_of_eq_zero {N d : ℕ} (hdN : d ≤ N) {s₀ : ℂ}
    (hs₀ : keepAllQ N d s₀ = 0) :
    deriv (keepAllQ N d) s₀ = ∑ j ∈ Finset.range d, ((N : ℂ) - (j : ℂ) - s₀)⁻¹ :=
  (hasDerivAt_keepAllQ_of_eq_zero hdN hs₀).deriv

/-- Derivative of `keepAllQ N d` at `s = 0` equals `keepAllHarmSumA N d`. -/
@[simp]
theorem deriv_keepAllQ_zero (N d : ℕ) :
    deriv (keepAllQ N d) 0 = (keepAllHarmSumA N d : ℂ) := by
  rw [(hasDerivAt_keepAllQ N d 0).deriv, keepAllHarmSumA_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Positivity of $A_N = \sum_{j=0}^{d-1} (N - j)^{-1}$ when $1 \le d \le N$. -/
theorem keepAllHarmSumA_pos {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    0 < keepAllHarmSumA N d := by
  rw [keepAllHarmSumA_def]
  refine Finset.sum_pos (fun j hj ↦ ?_) (Finset.nonempty_range_iff.mpr (by omega))
  have hjN : (j : ℝ) < (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).trans_le hdN
  exact inv_pos.mpr (by linarith)

/-- Derivative of `keepAllQ N d` at the second even-$d$ real root $s_0 = 2N - d + 1$
equals $-\sum_{j=0}^{d-1} (N - d + 1 + j)^{-1}$. -/
theorem deriv_keepAllQ_even_second_root {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (heven : Even d) :
    deriv (keepAllQ N d) ((2 * (N : ℝ) - (d : ℝ) + 1 : ℝ) : ℂ) =
      -∑ j ∈ Finset.range d, (((N : ℝ) - (d : ℝ) + 1 + (j : ℝ) : ℝ) : ℂ)⁻¹ := by
  have hs₀ : keepAllQ N d ((2 * (N : ℝ) - (d : ℝ) + 1 : ℝ) : ℂ) = 0 :=
    (keepAllQ_ofReal_eq_zero_iff_of_even hd hdN heven _).mpr (Or.inr rfl)
  rw [deriv_keepAllQ_of_eq_zero hdN hs₀, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrew : (N : ℂ) - (j : ℂ) - ((2 * (N : ℝ) - (d : ℝ) + 1 : ℝ) : ℂ) =
      -(((N : ℝ) - (d : ℝ) + 1 + (j : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hrew, inv_neg]

/-- Imaginary part of $((N - j - s_0)^{-1})$ for any $N, j \in \mathbb{N}$ and $s_0 \in \mathbb{C}$.
-/
theorem im_inv_natCast_sub_sub (N j : ℕ) (s₀ : ℂ) :
    (((N : ℂ) - (j : ℂ) - s₀)⁻¹).im =
      s₀.im / (((N : ℝ) - (j : ℝ) - s₀.re) ^ 2 + s₀.im ^ 2) := by
  rw [Complex.inv_im]
  have hre : ((N : ℂ) - (j : ℂ) - s₀).re = (N : ℝ) - (j : ℝ) - s₀.re := by simp
  have him : ((N : ℂ) - (j : ℂ) - s₀).im = -s₀.im := by simp
  rw [Complex.normSq_apply, hre, him]
  ring

/-- **Simplicity of all zeros of $Q_N(s)$**: for $1 \le d \le N$ and every complex root $s_0$ of
`keepAllQ N d`, `deriv (keepAllQ N d) s₀ ≠ 0`. -/
theorem deriv_keepAllQ_ne_zero_of_eq_zero {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) {s₀ : ℂ}
    (hs₀ : keepAllQ N d s₀ = 0) :
    deriv (keepAllQ N d) s₀ ≠ 0 := by
  have hne_fin : (Finset.range d).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  by_cases him : s₀.im = 0
  · have hs₀_real : ((s₀.re : ℝ) : ℂ) = s₀ := Complex.ext rfl (by simp [him])
    have hroot_re : keepAllQ N d (s₀.re : ℂ) = 0 := hs₀_real.symm ▸ hs₀
    rcases (keepAllQ_ofReal_eq_zero_iff hd hdN s₀.re).mp hroot_re with h0 | ⟨heven, h2⟩
    · have hs₀_zero : s₀ = 0 := by rw [← hs₀_real, h0, Complex.ofReal_zero]
      rw [hs₀_zero, deriv_keepAllQ_zero]
      exact Complex.ofReal_ne_zero.mpr (keepAllHarmSumA_pos hd hdN).ne'
    · rw [← hs₀_real, h2, deriv_keepAllQ_even_second_root hd hdN heven]
      have hpos : 0 < ∑ j ∈ Finset.range d, ((N : ℝ) - (d : ℝ) + 1 + (j : ℝ))⁻¹ := by
        refine Finset.sum_pos (fun j _ ↦ ?_) hne_fin
        have hdNR : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        exact inv_pos.mpr (by linarith)
      intro hzero
      have hre := congrArg Complex.re hzero
      simp only [Complex.neg_re, Complex.re_sum, Complex.inv_re, Complex.ofReal_re,
        Complex.normSq_ofReal, Complex.zero_re] at hre
      have hsum_eq :
          (∑ j ∈ Finset.range d,
            ((N : ℝ) - (d : ℝ) + 1 + (j : ℝ)) /
              (((N : ℝ) - (d : ℝ) + 1 + (j : ℝ)) *
                ((N : ℝ) - (d : ℝ) + 1 + (j : ℝ)))) =
          ∑ j ∈ Finset.range d, ((N : ℝ) - (d : ℝ) + 1 + (j : ℝ))⁻¹ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdNR : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have hne : (N : ℝ) - (d : ℝ) + 1 + (j : ℝ) ≠ 0 := by linarith
        field_simp [hne]
      rw [hsum_eq] at hre
      linarith
  · rw [deriv_keepAllQ_of_eq_zero hdN hs₀]
    intro hzero
    have him_sum := congrArg Complex.im hzero
    rw [Complex.im_sum, Complex.zero_im] at him_sum
    rcases lt_or_gt_of_ne him with hlt | hgt
    · have hneg : ∑ j ∈ Finset.range d, (((N : ℂ) - (j : ℂ) - s₀)⁻¹).im < 0 := by
        refine Finset.sum_neg (fun j _ ↦ ?_) hne_fin
        rw [im_inv_natCast_sub_sub]
        have hden : 0 < ((N : ℝ) - (j : ℝ) - s₀.re) ^ 2 + s₀.im ^ 2 :=
          add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero him)
        exact div_neg_of_neg_of_pos hlt hden
      exact hneg.ne him_sum
    · have hpos : 0 < ∑ j ∈ Finset.range d, (((N : ℂ) - (j : ℂ) - s₀)⁻¹).im := by
        refine Finset.sum_pos (fun j _ ↦ ?_) hne_fin
        rw [im_inv_natCast_sub_sub]
        have hden : 0 < ((N : ℝ) - (j : ℝ) - s₀.re) ^ 2 + s₀.im ^ 2 :=
          add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero him)
        exact div_pos hgt hden
      exact hpos.ne' him_sum

/-- The root multiset of `keepAllQPoly N d` has no duplicate roots when `1 ≤ d ≤ N`. -/
theorem nodup_roots_keepAllQPoly {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    (keepAllQPoly N d).roots.Nodup := by
  have hp_ne : keepAllQPoly N d ≠ 0 := keepAllQPoly_ne_zero hd hdN
  rw [Multiset.nodup_iff_count_le_one]
  intro s₀
  rw [Polynomial.count_roots]
  by_contra hgt
  push Not at hgt
  obtain ⟨hroot, hderiv_root⟩ :=
    (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp_ne).mp hgt
  rw [Polynomial.IsRoot.def, eval_keepAllQPoly] at hroot
  have hderiv_eval :
      Polynomial.eval s₀ (Polynomial.derivative (keepAllQPoly N d)) =
        deriv (keepAllQ N d) s₀ := by
    have heq : (fun z ↦ Polynomial.eval z (keepAllQPoly N d)) = keepAllQ N d :=
      funext (eval_keepAllQPoly N d)
    simpa [heq] using ((keepAllQPoly N d).hasDerivAt s₀).deriv.symm
  rw [Polynomial.IsRoot.def, hderiv_eval] at hderiv_root
  exact deriv_keepAllQ_ne_zero_of_eq_zero hd hdN hroot hderiv_root

/-- For `1 ≤ d` and `d ≤ N`, the polynomial `keepAllQPoly N d` is separable. -/
theorem separable_keepAllQPoly {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    Polynomial.Separable (keepAllQPoly N d) :=
  (Polynomial.nodup_roots_iff_of_splits (keepAllQPoly_ne_zero hd hdN)
    (IsAlgClosed.splits (keepAllQPoly N d))).mp (nodup_roots_keepAllQPoly hd hdN)

/-- The finite set of $d - 1$ nonzero complex roots $\omega_{1,N}, \dots, \omega_{d-1,N}$ of
`keepAllQPoly N d`. -/
def keepAllNonzeroZeros (N d : ℕ) : Finset ℂ :=
  (keepAllQPoly N d).roots.toFinset.erase 0

/-- Definitional unfolding of `keepAllNonzeroZeros`. -/
theorem keepAllNonzeroZeros_def (N d : ℕ) :
    keepAllNonzeroZeros N d = (keepAllQPoly N d).roots.toFinset.erase 0 :=
  rfl

/-- Membership characterization for `keepAllNonzeroZeros N d` when `1 ≤ d ≤ N`. -/
@[simp, grind =]
theorem mem_keepAllNonzeroZeros_iff {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (s : ℂ) :
    s ∈ keepAllNonzeroZeros N d ↔ keepAllQ N d s = 0 ∧ s ≠ 0 := by
  rw [keepAllNonzeroZeros_def, Finset.mem_erase, Multiset.mem_toFinset,
    mem_roots_keepAllQPoly_iff hd hdN, and_comm]

/-- There are exactly `d - 1` nonzero complex roots of `keepAllQPoly N d` when `1 ≤ d ≤ N`. -/
theorem card_keepAllNonzeroZeros {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    (keepAllNonzeroZeros N d).card = d - 1 := by
  have h0_mem : (0 : ℂ) ∈ (keepAllQPoly N d).roots.toFinset :=
    Multiset.mem_toFinset.mpr (zero_mem_roots_keepAllQPoly hd hdN)
  rw [keepAllNonzeroZeros_def, Finset.card_erase_of_mem h0_mem,
    Multiset.toFinset_card_of_nodup (nodup_roots_keepAllQPoly hd hdN),
    card_roots_keepAllQPoly hd hdN]

/-- When `d = 1`, `keepAllNonzeroZeros N 1` is empty ($s = 0$ is the sole pole). -/
@[simp]
theorem keepAllNonzeroZeros_one (N : ℕ) : keepAllNonzeroZeros N 1 = ∅ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hp0 : keepAllQPoly 0 1 = 0 := by simp [keepAllQPoly_def]
    simp [keepAllNonzeroZeros_def, hp0]
  · exact Finset.card_eq_zero.mp (card_keepAllNonzeroZeros le_rfl hN)

/-- Reinserting `0` into `keepAllNonzeroZeros N d` recovers the full root finset of
`keepAllQPoly N d` (`1 ≤ d ≤ N`). -/
theorem insert_zero_keepAllNonzeroZeros {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    insert (0 : ℂ) (keepAllNonzeroZeros N d) = (keepAllQPoly N d).roots.toFinset :=
  Finset.insert_erase (Multiset.mem_toFinset.mpr (zero_mem_roots_keepAllQPoly hd hdN))

/-- The root finset of `keepAllQPoly N d` is disjoint from `{1, ..., N}` when `1 ≤ d ≤ N`. -/
theorem disjoint_roots_keepAllQPoly_Icc {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    Disjoint (keepAllQPoly N d).roots.toFinset ((Finset.Icc 1 N).image (Nat.cast : ℕ → ℂ)) := by
  rw [Finset.disjoint_right]
  intro s hs_img hs_root
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hs_img
  rw [Multiset.mem_toFinset, mem_roots_keepAllQPoly_iff hd hdN] at hs_root
  exact keepAllQ_natCast_ne_zero hd hdN (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2 hs_root

/-! ### 4. Pole Structure of `keepAllPhi` and `keepAllIntegrand` -/

/-- `keepAllQ N d` is complex-analytic everywhere on `ℂ`. -/
theorem analyticAt_keepAllQ (N d : ℕ) (s : ℂ) : AnalyticAt ℂ (keepAllQ N d) s := by
  have heq : keepAllQ N d =
      fun z : ℂ ↦ 1 - ∏ j ∈ Finset.range d, (1 - z * ((N : ℂ) - (j : ℂ))⁻¹) :=
    funext fun z ↦ by simp only [keepAllQ_def, div_eq_mul_inv]
  rw [heq]
  exact analyticAt_const.sub (Finset.analyticAt_fun_prod _ fun _ _ ↦
    analyticAt_const.sub (analyticAt_id.mul analyticAt_const))

/-- `keepAllPhi N d` is complex-analytic at every point `s` where `keepAllQ N d s ≠ 0`. -/
theorem analyticAt_keepAllPhi_of_ne_zero {N d : ℕ} {s : ℂ} (hs : keepAllQ N d s ≠ 0) :
    AnalyticAt ℂ (keepAllPhi N d) s := by
  have heq : keepAllPhi N d = fun z ↦ (keepAllQ N d z)⁻¹ := funext (keepAllPhi_def N d)
  rw [heq]
  exact (analyticAt_keepAllQ N d s).inv hs

/-- `keepAllPhi N d` is analytic on the open zero-free set `{s : ℂ | keepAllQ N d s ≠ 0}`. -/
theorem analyticOnNhd_keepAllPhi (N d : ℕ) :
    AnalyticOnNhd ℂ (keepAllPhi N d) {s : ℂ | keepAllQ N d s ≠ 0} :=
  fun _s hs ↦ analyticAt_keepAllPhi_of_ne_zero hs

/-- `keepAllPhi N d` is complex-differentiable on `{s : ℂ | keepAllQ N d s ≠ 0}`. -/
theorem differentiableOn_keepAllPhi (N d : ℕ) :
    DifferentiableOn ℂ (keepAllPhi N d) {s : ℂ | keepAllQ N d s ≠ 0} :=
  (analyticOnNhd_keepAllPhi N d).differentiableOn

/-- `keepAllPhi N d` is meromorphic at every complex point `s : ℂ`. -/
theorem meromorphicAt_keepAllPhi (N d : ℕ) (s : ℂ) : MeromorphicAt (keepAllPhi N d) s := by
  have heq : keepAllPhi N d = fun z ↦ (keepAllQ N d z)⁻¹ := funext (keepAllPhi_def N d)
  rw [heq]
  exact (analyticAt_keepAllQ N d s).meromorphicAt.inv

/-- `keepAllPhi N d` is globally meromorphic on `ℂ`. -/
theorem meromorphic_keepAllPhi (N d : ℕ) : Meromorphic (keepAllPhi N d) :=
  meromorphicAt_keepAllPhi N d

/-- Every zero `s₀` of `keepAllQ N d` (`1 ≤ d ≤ N`) is a simple pole (`meromorphicOrderAt = -1`)
of `keepAllPhi N d`. -/
theorem meromorphicOrderAt_keepAllPhi_of_eq_zero {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) {s₀ : ℂ}
    (hs₀ : keepAllQ N d s₀ = 0) :
    meromorphicOrderAt (keepAllPhi N d) s₀ = -1 := by
  have heq : keepAllPhi N d = fun z ↦ (1 : ℂ) / keepAllQ N d z :=
    funext fun z ↦ by rw [keepAllPhi_def, one_div]
  rw [heq]
  exact TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one analyticAt_const one_ne_zero
    (analyticAt_keepAllQ N d s₀) hs₀ (deriv_keepAllQ_ne_zero_of_eq_zero hd hdN hs₀)

/-- The poles of `keepAllPhi N d` (`meromorphicOrderAt < 0`) coincide with the zeros of
`keepAllQ N d` when `1 ≤ d ≤ N`. -/
theorem meromorphicOrderAt_keepAllPhi_lt_zero_iff {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (s : ℂ) :
    meromorphicOrderAt (keepAllPhi N d) s < 0 ↔ keepAllQ N d s = 0 := by
  constructor
  · intro hlt
    by_contra hne
    have hge := (analyticAt_keepAllPhi_of_ne_zero hne).meromorphicOrderAt_nonneg
    exact not_lt_of_ge hge hlt
  · intro hs₀
    rw [meromorphicOrderAt_keepAllPhi_of_eq_zero hd hdN hs₀]
    decide

/-- Residue of `keepAllPhi N d` at any zero `s₀` of `keepAllQ N d` (`1 ≤ d ≤ N`). -/
theorem residue_keepAllPhi_of_eq_zero {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) {s₀ : ℂ}
    (hs₀ : keepAllQ N d s₀ = 0) :
    TauCeti.Contour.residue (keepAllPhi N d) s₀ = (deriv (keepAllQ N d) s₀)⁻¹ := by
  have heq : keepAllPhi N d = fun z ↦ (keepAllQ N d z)⁻¹ := funext (keepAllPhi_def N d)
  rw [heq]
  exact TauCeti.Contour.residue_inv_of_zero_deriv_ne_zero (analyticAt_keepAllQ N d s₀) hs₀
    (deriv_keepAllQ_ne_zero_of_eq_zero hd hdN hs₀)

private lemma analyticAt_riceKernel_of_forall_ne (N : ℕ) {s₀ : ℂ}
    (hs₀ : ∀ m ≤ N, s₀ ≠ (m : ℂ)) :
    AnalyticAt ℂ (Complex.riceKernel N) s₀ ∧ Complex.riceKernel N s₀ ≠ 0 := by
  have heq : Complex.riceKernel N =
      fun s ↦ (N.factorial : ℂ) / ∏ j ∈ Finset.range (N + 1), (s - (j : ℂ)) :=
    funext (Complex.riceKernel_def N)
  have hprod_ne : ∏ j ∈ Finset.range (N + 1), (s₀ - (j : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hs₀ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have hden_an : AnalyticAt ℂ (fun s ↦ ∏ j ∈ Finset.range (N + 1), (s - (j : ℂ))) s₀ :=
    Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_id.sub analyticAt_const
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact analyticAt_const.div hden_an hprod_ne
  · rw [Complex.riceKernel_def]
    exact div_ne_zero (Nat.cast_ne_zero.mpr N.factorial_ne_zero) hprod_ne

/-- `keepAllIntegrand N d` is meromorphic at every complex point `s : ℂ`. -/
theorem meromorphicAt_keepAllIntegrand (N d : ℕ) (s : ℂ) :
    MeromorphicAt (keepAllIntegrand N d) s := by
  have hK : MeromorphicAt (Complex.riceKernel N) s := by
    have heq : Complex.riceKernel N =
        fun z ↦ (N.factorial : ℂ) / ∏ j ∈ Finset.range (N + 1), (z - (j : ℂ)) :=
      funext (Complex.riceKernel_def N)
    rw [heq]
    exact analyticAt_const.meromorphicAt.div
      (Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_id.sub analyticAt_const).meromorphicAt
  have heq : keepAllIntegrand N d =
      fun z ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N z * keepAllPhi N d z :=
    funext (keepAllIntegrand_def N d)
  rw [heq]
  exact ((MeromorphicAt.const _ s).mul hK).mul (meromorphicAt_keepAllPhi N d s)

/-- `keepAllIntegrand N d` is globally meromorphic on `ℂ`. -/
theorem meromorphic_keepAllIntegrand (N d : ℕ) : Meromorphic (keepAllIntegrand N d) :=
  meromorphicAt_keepAllIntegrand N d

/-- Every nonzero zero `s₀` of `keepAllQ N d` (`1 ≤ d ≤ N`) is a simple pole
(`meromorphicOrderAt = -1`) of `keepAllIntegrand N d`. -/
theorem meromorphicOrderAt_keepAllIntegrand_of_ne_zero {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    {s₀ : ℂ} (hs₀ : keepAllQ N d s₀ = 0) (hs₀_ne : s₀ ≠ 0) :
    meromorphicOrderAt (keepAllIntegrand N d) s₀ = -1 := by
  obtain ⟨hK_an, hK_ne⟩ := analyticAt_riceKernel_of_forall_ne N
    (fun _ hm ↦ natCast_ne_of_keepAllQ_eq_zero hd hdN hs₀ hs₀_ne hm)
  have heq : keepAllIntegrand N d =
      fun z ↦ ((-1 : ℂ) ^ (N + 1) * Complex.riceKernel N z) / keepAllQ N d z :=
    funext fun z ↦ by rw [keepAllIntegrand_def, keepAllPhi_def, div_eq_mul_inv]
  have hnum_ne : (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N s₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hK_ne
  rw [heq]
  exact TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one (analyticAt_const.mul hK_an) hnum_ne
    (analyticAt_keepAllQ N d s₀) hs₀ (deriv_keepAllQ_ne_zero_of_eq_zero hd hdN hs₀)

/-- Simple-pole residue formula for `keepAllIntegrand N d` at any zero `s₀` of `keepAllQ N d`
(`1 ≤ d ≤ N`) avoiding `{0, 1, ..., N}`. -/
theorem residue_keepAllIntegrand_of_forall_ne_natCast {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    {s₀ : ℂ} (hs₀ : keepAllQ N d s₀ = 0) (hnat : ∀ m ≤ N, s₀ ≠ (m : ℂ)) :
    TauCeti.Contour.residue (keepAllIntegrand N d) s₀ =
      (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N s₀ / deriv (keepAllQ N d) s₀ := by
  obtain ⟨hK_an, _⟩ := analyticAt_riceKernel_of_forall_ne N hnat
  have heq : keepAllIntegrand N d =
      fun z ↦ ((-1 : ℂ) ^ (N + 1) * Complex.riceKernel N z) / keepAllQ N d z :=
    funext fun z ↦ by rw [keepAllIntegrand_def, keepAllPhi_def, div_eq_mul_inv]
  rw [heq]
  exact TauCeti.Contour.residue_div_of_zero_deriv_ne_zero (analyticAt_const.mul hK_an)
    (analyticAt_keepAllQ N d s₀) hs₀ (deriv_keepAllQ_ne_zero_of_eq_zero hd hdN hs₀)

/-- Simple-pole residue formula for `keepAllIntegrand N d` at any nonzero zero `s₀` of
`keepAllQ N d` (`1 ≤ d ≤ N`). -/
theorem residue_keepAllIntegrand_of_ne_zero {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) {s₀ : ℂ}
    (hs₀ : keepAllQ N d s₀ = 0) (hs₀_ne : s₀ ≠ 0) :
    TauCeti.Contour.residue (keepAllIntegrand N d) s₀ =
      (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N s₀ / deriv (keepAllQ N d) s₀ :=
  residue_keepAllIntegrand_of_forall_ne_natCast hd hdN hs₀
    (fun _ hm ↦ natCast_ne_of_keepAllQ_eq_zero hd hdN hs₀ hs₀_ne hm)

/-- Simple-pole residue formula for `keepAllIntegrand N d` at every element `s₀` of
`keepAllNonzeroZeros N d` (`1 ≤ d ≤ N`). -/
theorem residue_keepAllIntegrand_of_mem_keepAllNonzeroZeros {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    {s₀ : ℂ} (hs₀ : s₀ ∈ keepAllNonzeroZeros N d) :
    TauCeti.Contour.residue (keepAllIntegrand N d) s₀ =
      (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N s₀ / deriv (keepAllQ N d) s₀ := by
  obtain ⟨hQ, hne⟩ := (mem_keepAllNonzeroZeros_iff hd hdN s₀).mp hs₀
  exact residue_keepAllIntegrand_of_ne_zero hd hdN hQ hne

end Papers.arxiv_2607_01463

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyush Kumar Jha, R. Thangadurai, "On
   Lehmer's Problem", arXiv:2610.33631, https://arxiv.org/abs/2610.33631. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33631.IrreducibleFamilies
public import Papers.arxiv_2610_33631.ResidueTwoAndThree
public import Papers.arxiv_2610_33631.SmallMahlerEquidistribution

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Mahler-Measure Lower Bounds for Single-Residue-Class Polynomials

This module formalizes Section 3, Theorem 1.1, and Corollary 1.1 of Piyush Kumar Jha and
R. Thangadurai, "On Lehmer's Problem" (`arXiv:2610.33631v1`), establishing both qualitative and
explicit uniform Mahler-measure lower bounds $M(P) \ge c_{r, m} > 1$ across every residue class
$\mathscr{P}_{m, r}$ ($m \ge 2$, $0 \le r < m$).

## Main declarations

* `Papers.arxiv_2610_33631.mod_X_pow_add_one_iff_forall_coeff`,
  `Papers.arxiv_2610_33631.mahlerMeasure_ge_of_mod_X_pow_add_one_zmod`,
  `Papers.arxiv_2610_33631.mahlerMeasure_ge_of_mod_X_pow_add_one`:
  Lemma 3.1, $M(P) \ge \sqrt{m^2 + 1} / 2 > 1$ for monic reciprocal
  cyclotomic-free $P \in \mathbb{Z}[X]$ of degree $d$ with $P(X) \equiv X^d + 1 \pmod m$
  ($m \ge 2$).
* `Papers.arxiv_2610_33631.resultant_comparisonPoly_and_auxSparsePoly_ge_of_modEq`,
  `Papers.arxiv_2610_33631.resultant_comparisonPoly_and_auxSparsePoly_ge`:
  Lemma 3.2, $|\mathrm{Res}(P, R_{d, c})| \ge m^d$ and
  $|\mathrm{Res}(P, A_{d, c})| \ge m^d$ when $P \in \mathscr{P}_{m, r}$ and $P \ne R_{d, c}$.
* `Papers.arxiv_2610_33631.mahlerMeasure_comparisonPoly_ge_three_div_two`:
  Lemma 3.3, $M(R_{d, c}) \ge 3 / 2$ when $|c| \ge 2$ and $R_{d, c}$ is
  irreducible and non-cyclotomic of even degree $d \ge 2$.
* `Papers.arxiv_2610_33631.log_resultant_auxSparsePoly_bounds`:
  Lemma 3.4, the reciprocal-pair resultant sandwich (Equation (3.12)) when
  $|c| = \delta \ge 2$ and $\log M(P) < \log(3 / 2)$.
* `Papers.arxiv_2610_33631.sInf_mahlerMeasure_singleResidueClass_gt_one`:
  Proposition 3.1, qualitative gap
  $\inf_{P \in \mathscr{P}_{m, r}} M(P) > 1$ for $\delta \ge 2$ and $2 \delta < m$ via
  Theorem 2.6 and Jensen's circle integral.
* `Papers.arxiv_2610_33631.mahlerMeasure_ge_exp_eta`:
  Proposition 3.2, explicit bound $M(P) \ge \exp(\eta(m, \delta))$ for
  $\delta \ge 2$ and $2 \delta < m$ via quantitative 1D equidistribution and Voutier's bound.
* `Papers.arxiv_2610_33631.singleResidueBound_le_mahlerMeasure`,
  `Papers.arxiv_2610_33631.single_residue_class_mahler_inf_ge`,
  `Papers.arxiv_2610_33631.exists_gt_one_le_mahlerMeasure_singleResidueClass`:
  Corollary 1.1 and Theorem 1.1.

## Source correspondence

* `Piyush-Thanga-corrected.tex`, Lemma 3.1 (lines 596–631):
  `mod_X_pow_add_one_iff_forall_coeff`, `mahlerMeasure_ge_of_mod_X_pow_add_one_zmod`,
  `mahlerMeasure_ge_of_mod_X_pow_add_one`.
* `Piyush-Thanga-corrected.tex`, Lemma 3.2 (lines 674–688):
  `resultant_comparisonPoly_and_auxSparsePoly_ge_of_modEq`,
  `resultant_comparisonPoly_and_auxSparsePoly_ge`.
* `Piyush-Thanga-corrected.tex`, Lemma 3.3 (lines 692–710):
  `mahlerMeasure_comparisonPoly_ge_three_div_two`.
* `Piyush-Thanga-corrected.tex`, Lemma 3.4 (lines 713–813):
  `log_resultant_auxSparsePoly_bounds`.
* `Piyush-Thanga-corrected.tex`, Proposition 3.1 (lines 815–866):
  `sInf_mahlerMeasure_singleResidueClass_gt_one`.
* `Piyush-Thanga-corrected.tex`, Proposition 3.2 (lines 868–954):
  `mahlerMeasure_ge_exp_eta`.
* `Piyush-Thanga-corrected.tex`, Theorem 1.1 and Corollary 1.1 (lines 129–177 and 958–974):
  `singleResidueBound_le_mahlerMeasure`, `single_residue_class_mahler_inf_ge`,
  `exists_gt_one_le_mahlerMeasure_singleResidueClass`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_33631

open Filter MeasureTheory NumberField Polynomial

/-! ### Shared polynomial, resultant, and norm helpers -/

private lemma exists_C_mul_of_forall_dvd {Q : ℤ[X]} {m : ℤ}
    (h : ∀ k : ℕ, m ∣ Q.coeff k) : ∃ S : ℤ[X], Q = C m * S := by
  refine ⟨∑ k ∈ Q.support, monomial k (Q.coeff k / m), ?_⟩
  ext k
  rw [coeff_C_mul, finsetSum_coeff]
  simp_rw [coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  by_cases hk : k ∈ Q.support
  · simp only [hk, ↓reduceIte]; exact (Int.mul_ediv_cancel' (h k)).symm
  · simp [hk, notMem_support_iff.mp hk]

private lemma int_le_abs_of_dvd {a b : ℤ} (hdvd : a ∣ b) (hne : b ≠ 0) : a ≤ |b| :=
  Int.le_natAbs.trans (Int.natCast_natAbs b ▸ Int.ofNat_le.mpr
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hdvd)))

private lemma dvd_of_monic_irreducible_resultant_eq_zero_int {P G : ℤ[X]} (hP : P.Monic)
    (hirr : Irreducible P) (hres : P.resultant G = 0) : P ∣ G := by
  rcases eq_or_ne G 0 with rfl | hG0
  · exact dvd_zero P
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  have hP_deg := natDegree_map_eq_of_injective (RingHom.injective_int φ) P
  have hG_deg := natDegree_map_eq_of_injective (RingHom.injective_int φ) G
  have hres_rat : (P.map φ).resultant (G.map φ) = 0 := by
    rw [resultant_map_of_natDegree_eq φ hP_deg hG_deg, hres, map_zero]
  have hnot_cop := (Polynomial.resultant_eq_zero_iff.mp hres_rat).2
  have hirr_rat : Irreducible (P.map φ) := (monic_irreducible_int_iff_irreducible_rat hP).mp hirr
  have hdvd_rat : P.map φ ∣ G.map φ :=
    not_not.mp fun hndvd ↦ hnot_cop (hirr_rat.coprime_iff_not_dvd.mpr hndvd)
  exact (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P G hP.isPrimitive).mpr hdvd_rat

private lemma eq_of_monic_dvd_of_natDegree_eq {P Q : ℤ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hdeg : P.natDegree = Q.natDegree) (hdvd : P ∣ Q) : P = Q := by
  obtain ⟨U, hU⟩ := hdvd
  have hU_ne : U ≠ 0 := fun h0 ↦ hQ.ne_zero (by simp [hU, h0])
  have hdeg_sum : Q.natDegree = P.natDegree + U.natDegree := by
    rw [hU, natDegree_mul hP.ne_zero hU_ne]
  have hU_deg : U.natDegree = 0 := by omega
  have hlc : U.leadingCoeff = 1 := by
    have h1 := congrArg leadingCoeff hU
    rw [leadingCoeff_mul, hP.leadingCoeff, one_mul, hQ.leadingCoeff] at h1
    exact h1.symm
  have hU_eq : U = 1 := by
    rw [eq_C_of_natDegree_eq_zero hU_deg, ← hU_deg, ← leadingCoeff, hlc, C_1]
  rw [hU, hU_eq, mul_one]

/-! ### Part 1: Lemma 3.1 (the residue class `r = 0`) -/

/-- For any polynomial $P \in \mathbb{Z}[X]$ of degree $d$, reducing to $X^d + 1$ in
$(\mathbb{Z} / m \mathbb{Z})[X]$ is equivalent to coefficientwise congruence
$P_j \equiv (X^d + 1)_j \pmod m$ for all $0 \le j \le d$. -/
theorem mod_X_pow_add_one_iff_forall_coeff {m d : ℕ} {P : ℤ[X]} (hdeg : P.natDegree = d) :
    P.map (Int.castRingHom (ZMod m)) = X ^ d + 1 ↔
      ∀ j ≤ d, P.coeff j ≡ (X ^ d + 1 : ℤ[X]).coeff j [ZMOD (m : ℤ)] := by
  let φ : ℤ →+* ZMod m := Int.castRingHom (ZMod m)
  have hmap_rhs : (X ^ d + 1 : ℤ[X]).map φ = X ^ d + 1 := by simp [φ]
  refine ⟨fun h j _ ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrArg (fun q : (ZMod m)[X] ↦ q.coeff j) (h.trans hmap_rhs.symm)
    simp only [coeff_map, φ, Int.coe_castRingHom] at hc
    exact (ZMod.intCast_eq_intCast_iff _ _ m).mp hc
  · rw [← hmap_rhs]; ext j; simp only [coeff_map, φ, Int.coe_castRingHom]
    rcases le_or_gt j d with hj | hj
    · exact (ZMod.intCast_eq_intCast_iff _ _ m).mpr (h j hj)
    · have hP0 : P.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hX0 : (X ^ d + 1 : ℤ[X]).coeff j = 0 := by
        simp [coeff_X_pow, coeff_one, show j ≠ d by omega, show j ≠ 0 by omega]
      rw [hP0, hX0]

private lemma bernoulli_prod_pow_le {k : ℕ} (hk : 1 ≤ k) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((k : ℝ) + 1) ^ (k + 1) * (x * y ^ k) ≤ (k : ℝ) ^ k * (x + y) ^ (k + 1) := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · rw [zero_pow (by omega), mul_zero, mul_zero]; positivity
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    let s : ℝ := ((k : ℝ) * (x / y) - 1) / ((k : ℝ) + 1)
    have hs_ge : -2 ≤ s := by
      dsimp only [s]; rw [le_div_iff₀ hk1_pos]
      have : 0 ≤ (k : ℝ) * (x / y) := by positivity
      linarith
    have hbern := one_add_mul_le_pow hs_ge (k + 1)
    have hlhs : 1 + ((k + 1 : ℕ) : ℝ) * s = (k : ℝ) * (x / y) := by
      dsimp only [s]; push_cast; rw [mul_div_cancel₀ _ hk1_pos.ne']; ring
    rw [hlhs] at hbern
    have hmul := mul_le_mul_of_nonneg_left hbern
      (by positivity : 0 ≤ (((k : ℝ) + 1) * y) ^ (k + 1))
    have hleft : (((k : ℝ) + 1) * y) ^ (k + 1) * ((k : ℝ) * (x / y)) =
        (k : ℝ) * (((k : ℝ) + 1) ^ (k + 1) * (x * y ^ k)) := by
      rw [mul_pow, pow_succ y k]
      calc ((k : ℝ) + 1) ^ (k + 1) * (y ^ k * y) * ((k : ℝ) * (x / y))
          = (k : ℝ) * ((k : ℝ) + 1) ^ (k + 1) * y ^ k * (y * (x / y)) := by ring
        _ = (k : ℝ) * (((k : ℝ) + 1) ^ (k + 1) * (x * y ^ k)) := by
            rw [mul_div_cancel₀ _ hy_pos.ne']; ring
    have hbase : ((k : ℝ) + 1) * y * (1 + s) = (k : ℝ) * (x + y) := by
      dsimp only [s]
      calc ((k : ℝ) + 1) * y * (1 + ((k : ℝ) * (x / y) - 1) / ((k : ℝ) + 1))
          = y * (((k : ℝ) + 1) + ((k : ℝ) + 1) * (((k : ℝ) * (x / y) - 1) / ((k : ℝ) + 1))) := by
              ring
        _ = y * (((k : ℝ) + 1) + ((k : ℝ) * (x / y) - 1)) := by rw [mul_div_cancel₀ _ hk1_pos.ne']
        _ = (k : ℝ) * (y * (x / y) + y) := by ring
        _ = (k : ℝ) * (x + y) := by rw [mul_div_cancel₀ _ hy_pos.ne']
    have hright : (((k : ℝ) + 1) * y) ^ (k + 1) * (1 + s) ^ (k + 1) =
        (k : ℝ) * ((k : ℝ) ^ k * (x + y) ^ (k + 1)) := by
      rw [← mul_pow, hbase, mul_pow, pow_succ' (k : ℝ) k]; ring
    rw [hleft, hright] at hmul
    exact le_of_mul_le_mul_left hmul hk_pos

private lemma unitCircle_prod_pow_bound {k : ℕ} (hk : 1 ≤ k) {w : ℂ} (hw : ‖w‖ = 1) :
    Real.sqrt ((k : ℝ) + 1) ^ (k + 1) * ‖(w - 1) * (w + 1) ^ k‖ ≤
      2 ^ (k + 1) * Real.sqrt (k : ℝ) ^ k := by
  have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hw
    rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    linarith [sq w.re, sq w.im]
  have hpar : ‖w - 1‖ ^ 2 + ‖w + 1‖ ^ 2 = 4 := by
    have h1 : ‖w - 1‖ ^ 2 = w.re ^ 2 - 2 * w.re + 1 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have h2 : ‖w + 1‖ ^ 2 = w.re ^ 2 + 2 * w.re + 1 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    linarith
  have hbern := bernoulli_prod_pow_le hk (sq_nonneg ‖w - 1‖) (sq_nonneg ‖w + 1‖)
  rw [hpar] at hbern
  have hlhs_sq : (Real.sqrt ((k : ℝ) + 1) ^ (k + 1) * ‖(w - 1) * (w + 1) ^ k‖) ^ 2 =
      ((k : ℝ) + 1) ^ (k + 1) * (‖w - 1‖ ^ 2 * (‖w + 1‖ ^ 2) ^ k) := by
    rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul, Real.sq_sqrt (by positivity),
      norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
  have hrhs_sq : (2 ^ (k + 1) * Real.sqrt (k : ℝ) ^ k) ^ 2 =
      (k : ℝ) ^ k * (4 : ℝ) ^ (k + 1) := by
    rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
      ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by positivity), mul_comm]
  exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2

private lemma monic_and_natDegree_X_pow_add_one_pow {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ((X ^ d + 1 : ℤ[X]) ^ k).Monic ∧ ((X ^ d + 1 : ℤ[X]) ^ k).natDegree = d * k := by
  have hmon1 : (X ^ d + 1 : ℤ[X]).Monic := by
    simpa [sub_neg_eq_add] using monic_X_pow_sub_C (-1 : ℤ) (by omega : d ≠ 0)
  have hdeg1 : (X ^ d + 1 : ℤ[X]).natDegree = d := by
    rw [← sub_neg_eq_add, ← C_1 (R := ℤ), ← C_neg]
    exact natDegree_X_pow_sub_C (a := (-1 : ℤ))
  refine ⟨hmon1.pow k, ?_⟩
  rw [hmon1.natDegree_pow k, hdeg1, mul_comm]

private lemma resultant_X_pow_add_one_pow (P : ℤ[X]) {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    P.resultant ((X ^ d + 1) ^ k) = (P.resultant (X ^ d + 1)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hmon_k, _⟩ := monic_and_natDegree_X_pow_add_one_pow hd k
    obtain ⟨hmon_1, _⟩ := monic_and_natDegree_X_pow_add_one_pow hd 1
    rw [pow_one] at hmon_1
    have hdeg_succ : ((X ^ d + 1 : ℤ[X]) ^ (k + 1)).natDegree =
        ((X ^ d + 1 : ℤ[X]) ^ k).natDegree + (X ^ d + 1 : ℤ[X]).natDegree := by
      rw [pow_succ, hmon_k.natDegree_mul hmon_1]
    have hmul := resultant_mul_right P ((X ^ d + 1) ^ k) (X ^ d + 1) P.natDegree le_rfl
    rw [← pow_succ, ← hdeg_succ] at hmul
    rw [hmul, ih, pow_succ]

/-- **Lemma 3.1** (integer-congruence form): let $m \ge 2$, and let
$P \in \mathbb{Z}[X]$ be a monic, reciprocal polynomial of degree $d$ with no cyclotomic factors.
If $P_j \equiv (X^d + 1)_j \pmod m$ for all $0 \le j \le d$, then
$$M(P) \ge \frac{\sqrt{m^2 + 1}}{2} > 1.$$ -/
theorem mahlerMeasure_ge_of_mod_X_pow_add_one {m d : ℕ} (hm : 2 ≤ m) {P : ℤ[X]}
    (hmon : P.Monic) (hrec : IsReciprocal P) (hdeg : P.natDegree = d)
    (hnocyc : HasNoCyclotomicFactors P)
    (hcong : ∀ j ≤ d, P.coeff j ≡ (X ^ d + 1 : ℤ[X]).coeff j [ZMOD (m : ℤ)]) :
    1 < Real.sqrt ((m : ℝ) ^ 2 + 1) / 2 ∧
      Real.sqrt ((m : ℝ) ^ 2 + 1) / 2 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  subst hdeg
  set d := P.natDegree
  have hgt_one : 1 < Real.sqrt ((m : ℝ) ^ 2 + 1) / 2 := by
    have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hsqrt : (2 : ℝ) < Real.sqrt ((m : ℝ) ^ 2 + 1) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    linarith
  have hd2 : 2 ≤ d := by
    have hd1_aux : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hP1 : P = 1 := by
        rw [eq_C_of_natDegree_eq_zero hd0, ← hd0, ← leadingCoeff, hmon.leadingCoeff, C_1]
      have hc0 := hcong 0 (by omega)
      rw [hP1, hd0] at hc0
      simp only [pow_zero, coeff_add, coeff_one, ↓reduceIte] at hc0
      have hdvd : (m : ℤ) ∣ (1 + 1 - 1) := Int.modEq_iff_dvd.mp hc0
      norm_num at hdvd
      have hm_le1 : m ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd one_pos hdvd)
      omega
    exact two_le_natDegree_of_monic_reciprocal_hasNoCyclotomicFactors hmon hrec hnocyc hd1_aux
  have hd1 : 1 ≤ d := by omega
  have hdvd_diff : ∀ j : ℕ, (m : ℤ) ∣ ((X ^ d + 1 : ℤ[X]) - P).coeff j := fun j ↦ by
    rw [coeff_sub]
    rcases le_or_gt j d with hj | hj
    · exact Int.ModEq.dvd (hcong j hj)
    · have hP0 : P.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hX0 : (X ^ d + 1 : ℤ[X]).coeff j = 0 := by
        simp [coeff_X_pow, coeff_one, show j ≠ d by omega, show j ≠ 0 by omega]
      rw [hP0, hX0, sub_self]; exact dvd_zero _
  obtain ⟨S, hS⟩ := exists_C_mul_of_forall_dvd hdvd_diff
  have hX_decomp : (X ^ d + 1 : ℤ[X]) = 1 * P + C (m : ℤ) * S := by linear_combination hS
  have hm_dvd : (m : ℤ) ^ d ∣ P.resultant (X ^ d + 1) :=
    Polynomial.pow_dvd_resultant_of_sub_eq_mul hmon (m : ℤ) hX_decomp
  have hne_sub : P.resultant (X ^ d - 1) ≠ 0 :=
    Polynomial.resultant_X_pow_sub_one_ne_zero hmon (hasNoCyclotomicFactors_iff.mp hnocyc) hd1
  have hne_add : P.resultant (X ^ d + 1) ≠ 0 :=
    Polynomial.resultant_X_pow_add_one_ne_zero hmon (hasNoCyclotomicFactors_iff.mp hnocyc) hd1
  have hres_sub_ge : (1 : ℤ) ≤ |P.resultant (X ^ d - 1)| := Int.one_le_abs hne_sub
  have hres_add_ge : (m : ℤ) ^ d ≤ |P.resultant (X ^ d + 1)| := int_le_abs_of_dvd hm_dvd hne_add
  let k : ℕ := m ^ 2
  have hk1 : 1 ≤ k := by dsimp [k]; nlinarith
  let D : ℕ := k + 1
  let H_Z : ℤ[X] := (X ^ d - 1) * (X ^ d + 1) ^ k
  have hXd_sub_mon : (X ^ d - 1 : ℤ[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : ℤ) (by omega : d ≠ 0)
  have hXd_sub_deg : (X ^ d - 1 : ℤ[X]).natDegree = d := by
    rw [← C_1 (R := ℤ)]; exact natDegree_X_pow_sub_C (a := (1 : ℤ))
  obtain ⟨hpow_mon, hpow_deg⟩ := monic_and_natDegree_X_pow_add_one_pow hd1 k
  have hHZ_deg : H_Z.natDegree = d * D := by
    dsimp [H_Z, D]; rw [hXd_sub_mon.natDegree_mul hpow_mon, hXd_sub_deg, hpow_deg]; ring
  have hres_HZ : P.resultant H_Z = P.resultant (X ^ d - 1) * (P.resultant (X ^ d + 1)) ^ k := by
    have hmul := resultant_mul_right P (X ^ d - 1) ((X ^ d + 1) ^ k) P.natDegree le_rfl
    have hdeg_eq : (X ^ d - 1 : ℤ[X]).natDegree + ((X ^ d + 1 : ℤ[X]) ^ k).natDegree =
        H_Z.natDegree := by dsimp [H_Z]; rw [hXd_sub_mon.natDegree_mul hpow_mon]
    dsimp [H_Z] at hmul ⊢
    rw [hdeg_eq] at hmul
    rw [hmul, resultant_X_pow_add_one_pow P hd1 k]
  have hres_lower : (m : ℝ) ^ (d * k) ≤ |(P.resultant H_Z : ℝ)| := by
    have hsubR : (1 : ℝ) ≤ |(P.resultant (X ^ d - 1) : ℝ)| := by exact_mod_cast hres_sub_ge
    have haddR : (m : ℝ) ^ d ≤ |(P.resultant (X ^ d + 1) : ℝ)| := by exact_mod_cast hres_add_ge
    rw [hres_HZ, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow, pow_mul]
    calc ((m : ℝ) ^ d) ^ k = 1 * ((m : ℝ) ^ d) ^ k := (one_mul _).symm
      _ ≤ |(P.resultant (X ^ d - 1) : ℝ)| * |(P.resultant (X ^ d + 1) : ℝ)| ^ k :=
          mul_le_mul hsubR (pow_le_pow_left₀ (by positivity) haddR k)
            (by positivity) (by positivity)
  have hres_upper := abs_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow_int hmon (H := H_Z)
  conv_rhs at hres_upper => rw [hHZ_deg]
  have hsup_bound : Real.sqrt (D : ℝ) ^ D *
      (H_Z.map (Int.castRingHom ℂ)).circleSupNorm ≤ 2 ^ D * (m : ℝ) ^ k := by
    have hpos_sqrt : 0 < Real.sqrt (D : ℝ) ^ D := by positivity
    rw [← le_div_iff₀' hpos_sqrt]
    refine Polynomial.circleSupNorm_le_iff.mpr fun z hz ↦ ?_
    have hw : ‖z ^ d‖ = 1 := by rw [norm_pow, hz, one_pow]
    have hbd := unitCircle_prod_pow_bound hk1 hw
    have heval : (H_Z.map (Int.castRingHom ℂ)).eval z = (z ^ d - 1) * (z ^ d + 1) ^ k := by
      simp [H_Z]
    have hsqrt_k : Real.sqrt (k : ℝ) = (m : ℝ) := by
      dsimp [k]; rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]
    have hcast_D : ((k : ℝ) + 1) = (D : ℝ) := by dsimp [D]; push_cast; rfl
    rw [heval, le_div_iff₀' hpos_sqrt]
    rwa [hcast_D, hsqrt_k] at hbd
  set MP : ℝ := (P.map (Int.castRingHom ℂ)).mahlerMeasure
  have hMP_nonneg : 0 ≤ MP := Polynomial.mahlerMeasure_nonneg _
  have hcomb : Real.sqrt (D : ℝ) ^ (d * D) * (m : ℝ) ^ (d * k) ≤
      (2 * MP) ^ (d * D) * (m : ℝ) ^ (d * k) := by
    have h1 := mul_le_mul_of_nonneg_left (hres_lower.trans hres_upper)
      (by positivity : 0 ≤ Real.sqrt (D : ℝ) ^ (d * D))
    have h2 : Real.sqrt (D : ℝ) ^ (d * D) *
        ((H_Z.map (Int.castRingHom ℂ)).circleSupNorm ^ d * MP ^ (d * D)) =
        (Real.sqrt (D : ℝ) ^ D * (H_Z.map (Int.castRingHom ℂ)).circleSupNorm) ^ d *
          MP ^ (d * D) := by rw [mul_comm d D, pow_mul, mul_pow]; ring
    have h3 : (2 ^ D * (m : ℝ) ^ k) ^ d * MP ^ (d * D) =
        (2 * MP) ^ (d * D) * (m : ℝ) ^ (d * k) := by
      rw [mul_pow, ← pow_mul, mul_comm D d, ← pow_mul, mul_comm k d, mul_pow]; ring
    calc Real.sqrt (D : ℝ) ^ (d * D) * (m : ℝ) ^ (d * k)
        ≤ Real.sqrt (D : ℝ) ^ (d * D) *
            ((H_Z.map (Int.castRingHom ℂ)).circleSupNorm ^ d * MP ^ (d * D)) := h1
      _ = (Real.sqrt (D : ℝ) ^ D * (H_Z.map (Int.castRingHom ℂ)).circleSupNorm) ^ d *
            MP ^ (d * D) := h2
      _ ≤ (2 ^ D * (m : ℝ) ^ k) ^ d * MP ^ (d * D) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg (by positivity) (Polynomial.circleSupNorm_nonneg _))
              hsup_bound d)
            (by positivity)
      _ = (2 * MP) ^ (d * D) * (m : ℝ) ^ (d * k) := h3
  have hm_pow_pos : (0 : ℝ) < (m : ℝ) ^ (d * k) :=
    pow_pos (Nat.cast_pos.mpr (by omega)) (d * k)
  have hpow_le : Real.sqrt (D : ℝ) ^ (d * D) ≤ (2 * MP) ^ (d * D) :=
    le_of_mul_le_mul_right hcomb hm_pow_pos
  have hdD_ne : d * D ≠ 0 := by
    have : 1 ≤ D := by dsimp [D]; omega
    exact mul_ne_zero (by omega) (by omega)
  have hbase_le : Real.sqrt (D : ℝ) ≤ 2 * MP :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) hdD_ne).mp hpow_le
  rw [show (D : ℝ) = (m : ℝ) ^ 2 + 1 by dsimp [D, k]; push_cast; ring] at hbase_le
  exact ⟨hgt_one, by linarith⟩

/-- **Lemma 3.1** (`ZMod m` polynomial form): let $m \ge 2$, and let
$P \in \mathbb{Z}[X]$ be a monic, reciprocal polynomial of degree $d$ with no cyclotomic factors.
If $P(X) \equiv X^d + 1 \pmod m$ in $(\mathbb{Z} / m \mathbb{Z})[X]$, then
$$M(P) \ge \frac{\sqrt{m^2 + 1}}{2} > 1.$$ -/
theorem mahlerMeasure_ge_of_mod_X_pow_add_one_zmod {m d : ℕ} (hm : 2 ≤ m) {P : ℤ[X]}
    (hmon : P.Monic) (hrec : IsReciprocal P) (hdeg : P.natDegree = d)
    (hnocyc : HasNoCyclotomicFactors P)
    (hmod : P.map (Int.castRingHom (ZMod m)) = X ^ d + 1) :
    1 < Real.sqrt ((m : ℝ) ^ 2 + 1) / 2 ∧
      Real.sqrt ((m : ℝ) ^ 2 + 1) / 2 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
  mahlerMeasure_ge_of_mod_X_pow_add_one hm hmon hrec hdeg hnocyc
    ((mod_X_pow_add_one_iff_forall_coeff hdeg).mp hmod)

/-! ### Part 2: Lemma 3.2 and Lemma 3.3 -/

private lemma monic_comparisonPoly {d : ℕ} (hd : 1 ≤ d) (c : ℤ) :
    (comparisonPoly d c).Monic := by
  rw [comparisonPoly_def]; exact monic_singleClassFamilyPoly hd (1 + c)

private lemma natDegree_comparisonPoly {d : ℕ} (hd : 1 ≤ d) (c : ℤ) :
    (comparisonPoly d c).natDegree = d := by
  rw [comparisonPoly_def]; exact natDegree_singleClassFamilyPoly hd (1 + c)

private lemma isReciprocal_comparisonPoly {d : ℕ} (hd : 1 ≤ d) (c : ℤ) :
    IsReciprocal (comparisonPoly d c) := by
  rw [comparisonPoly_def]; exact isReciprocal_singleClassFamilyPoly hd (1 + c)

private lemma monic_and_natDegree_auxSparsePoly {d : ℕ} (hd : 1 ≤ d) (c : ℤ) :
    (auxSparsePoly d c).Monic ∧ (auxSparsePoly d c).natDegree = d + 1 := by
  have hX1_mon : (X - 1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1 : ℤ)
  have hX1_deg : (X - 1 : ℤ[X]).natDegree = 1 := by
    rw [← C_1 (R := ℤ)]; exact natDegree_X_sub_C (1 : ℤ)
  have hR_mon := monic_comparisonPoly hd c
  have hR_deg := natDegree_comparisonPoly hd c
  rw [← mul_X_sub_one_comparisonPoly hd c]
  refine ⟨hX1_mon.mul hR_mon, ?_⟩
  rw [hX1_mon.natDegree_mul hR_mon, hX1_deg, hR_deg, add_comm]

/-- **Lemma 3.2** (general representative $c \equiv r - 1 \pmod m$):
for $P \in \mathscr{P}_{m, r}$ of degree $d$ and any $c \in \mathbb{Z}$ with
$c \equiv r - 1 \pmod m$, if $P \ne R_{d, c}$, then
$$|\mathrm{Res}(P, R_{d, c})| \ge m^d \quad \text{and} \quad
  |\mathrm{Res}(P, A_{d, c})| \ge m^d.$$ -/
theorem resultant_comparisonPoly_and_auxSparsePoly_ge_of_modEq {m : ℕ} {r c : ℤ}
    (hc : c ≡ r - 1 [ZMOD (m : ℤ)]) {P : ℤ[X]} (hP : P ∈ singleResidueClass m r)
    (hne : P ≠ comparisonPoly P.natDegree c) :
    (m : ℤ) ^ P.natDegree ≤ |P.resultant (comparisonPoly P.natDegree c)| ∧
      (m : ℤ) ^ P.natDegree ≤ |P.resultant (auxSparsePoly P.natDegree c)| := by
  set d := P.natDegree
  rcases mem_singleResidueClass_iff.mp hP with ⟨hP_class, hcong⟩
  have hnc := hasNoCyclotomicFactors_of_mem_classP hP_class
  have hP0 := coeff_zero_eq_one_of_mem_classP hP_class
  rcases mem_classP_iff.mp hP_class with ⟨hmon, hirr, -, -, hd2⟩
  have hd1 : 1 ≤ d := by omega
  have hR_mon := monic_comparisonPoly hd1 c
  have hR_deg := natDegree_comparisonPoly hd1 c
  have hdvd_coeff : ∀ j : ℕ, (m : ℤ) ∣ (comparisonPoly d c - P).coeff j := fun j ↦ by
    rw [coeff_sub, comparisonPoly_def]
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [coeff_singleClassFamilyPoly_zero hd1, hP0, sub_self]; exact dvd_zero _
    · rcases lt_trichotomy j d with hj_lt | rfl | hj_gt
      · rw [coeff_singleClassFamilyPoly_interior (by omega) (by omega)]
        have h1c : 1 + c ≡ r [ZMOD (m : ℤ)] := by simpa using (Int.ModEq.refl 1).add hc
        exact Int.ModEq.dvd ((hcong j (by omega) (by omega)).trans h1c.symm)
      · rw [coeff_singleClassFamilyPoly_self hd1, hmon.coeff_natDegree, sub_self]
        exact dvd_zero _
      · rw [coeff_singleClassFamilyPoly_of_gt hj_gt, coeff_eq_zero_of_natDegree_lt hj_gt,
          sub_self]
        exact dvd_zero _
  obtain ⟨S, hS⟩ := exists_C_mul_of_forall_dvd hdvd_coeff
  have hR_decomp : comparisonPoly d c = 1 * P + C (m : ℤ) * S := by linear_combination hS
  have hm_dvd_R : (m : ℤ) ^ d ∣ P.resultant (comparisonPoly d c) :=
    Polynomial.pow_dvd_resultant_of_sub_eq_mul hmon (m : ℤ) hR_decomp
  have hres_R_ne : P.resultant (comparisonPoly d c) ≠ 0 := fun hres0 ↦
    hne (eq_of_monic_dvd_of_natDegree_eq hmon hR_mon hR_deg.symm
      (dvd_of_monic_irreducible_resultant_eq_zero_int hmon hirr hres0))
  have hge_R : (m : ℤ) ^ d ≤ |P.resultant (comparisonPoly d c)| :=
    int_le_abs_of_dvd hm_dvd_R hres_R_ne
  have hX1_deg : (X - 1 : ℤ[X]).natDegree = 1 := by
    rw [← C_1 (R := ℤ)]; exact natDegree_X_sub_C (1 : ℤ)
  have hres_A : P.resultant (auxSparsePoly d c) =
      P.resultant (X - 1) * P.resultant (comparisonPoly d c) := by
    obtain ⟨_, hA_deg⟩ := monic_and_natDegree_auxSparsePoly hd1 c
    have hmul := resultant_mul_right P (X - 1) (comparisonPoly d c) P.natDegree le_rfl
    have hdeg_eq : (X - 1 : ℤ[X]).natDegree + (comparisonPoly d c).natDegree =
        (auxSparsePoly d c).natDegree := by rw [hX1_deg, hR_deg, hA_deg, add_comm]
    rwa [mul_X_sub_one_comparisonPoly hd1 c, hdeg_eq] at hmul
  have hres_X1_ne : P.resultant (X - 1) ≠ 0 := by
    have h := Polynomial.resultant_X_pow_sub_one_ne_zero hmon
      (hasNoCyclotomicFactors_iff.mp hnc) one_pos
    rwa [pow_one] at h
  have hX1_ge1 : (1 : ℤ) ≤ |P.resultant (X - 1)| := Int.one_le_abs hres_X1_ne
  refine ⟨hge_R, ?_⟩
  rw [hres_A, abs_mul]
  calc (m : ℤ) ^ d = 1 * (m : ℤ) ^ d := (one_mul _).symm
    _ ≤ |P.resultant (X - 1)| * |P.resultant (comparisonPoly d c)| :=
        mul_le_mul hX1_ge1 hge_R (by positivity) (by positivity)

/-- **Lemma 3.2**: for $P \in \mathscr{P}_{m, r}$ of degree $d$ and
$c = \mathrm{minModRep}(m, r)$, if $P \ne R_{d, c}$, then
$$|\mathrm{Res}(P, R_{d, c})| \ge m^d \quad \text{and} \quad
  |\mathrm{Res}(P, A_{d, c})| \ge m^d.$$ -/
theorem resultant_comparisonPoly_and_auxSparsePoly_ge {m : ℕ} {r : ℤ} {P : ℤ[X]}
    (hP : P ∈ singleResidueClass m r)
    (hne : P ≠ comparisonPoly P.natDegree (minModRep m r)) :
    (m : ℤ) ^ P.natDegree ≤ |P.resultant (comparisonPoly P.natDegree (minModRep m r))| ∧
      (m : ℤ) ^ P.natDegree ≤ |P.resultant (auxSparsePoly P.natDegree (minModRep m r))| :=
  resultant_comparisonPoly_and_auxSparsePoly_ge_of_modEq (minModRep_modEq m r) hP hne

private lemma real_root_mem_comparisonPoly_aroots {d : ℕ} (hd : 1 ≤ d) {c : ℤ} {x : ℝ}
    (hx1 : x ≠ 1) (hroot : aeval x (auxSparsePoly d c) = 0) :
    (x : ℂ) ∈ (comparisonPoly d c).aroots ℂ := by
  have hR_mon := monic_comparisonPoly hd c
  have hfac := congrArg (aeval (x : ℂ)) (mul_X_sub_one_comparisonPoly hd c)
  have hAc_zero : aeval (x : ℂ) (auxSparsePoly d c) = 0 := by
    have hmap : aeval (x : ℂ) (auxSparsePoly d c) = ((aeval x (auxSparsePoly d c) : ℝ) : ℂ) := by
      simp [auxSparsePoly_def]
    rw [hmap, hroot, Complex.ofReal_zero]
  rw [map_mul, hAc_zero, show aeval (x : ℂ) (X - 1 : ℤ[X]) = (x : ℂ) - 1 by simp] at hfac
  have hx1_c : (x : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx1)
  exact mem_aroots.mpr ⟨hR_mon.ne_zero, (mul_eq_zero.mp hfac).resolve_left hx1_c⟩

private lemma norm_le_mahlerMeasure_int_aroots {Q : ℤ[X]} (hm : Q.Monic) {z : ℂ}
    (hz : z ∈ Q.aroots ℂ) : ‖z‖ ≤ (Q.map (Int.castRingHom ℂ)).mahlerMeasure := by
  let Qc : ℂ[X] := Q.map (Int.castRingHom ℂ)
  have hQc_mon : Qc.Monic := hm.map (Int.castRingHom ℂ)
  have hz_roots : z ∈ Qc.roots := by simpa [aroots_def, Qc] using hz
  rw [show Qc.mahlerMeasure = (Qc.roots.map fun a ↦ max 1 ‖a‖).prod by
    simp [Qc.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hQc_mon.leadingCoeff]]
  exact (le_max_right 1 ‖z‖).trans
    (Multiset.mem_le_prod_of_one_le (fun a ↦ le_max_left 1 ‖a‖) hz_roots)

/-- **Lemma 3.3**: for an even integer $d \ge 2$ and
$c \in \mathbb{Z}$ with $|c| \ge 2$, if $R_{d, c}$ is irreducible and non-cyclotomic, then
$M(R_{d, c}) \ge 3 / 2$. -/
theorem mahlerMeasure_comparisonPoly_ge_three_div_two {d : ℕ} (hd : 2 ≤ d) (heven : Even d)
    {c : ℤ} (hc : 2 ≤ |c|) (hirr : Irreducible (comparisonPoly d c))
    (hnc : IsNonCyclotomic (comparisonPoly d c)) :
    (3 / 2 : ℝ) ≤ ((comparisonPoly d c).map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hd1 : 1 ≤ d := by omega
  have hR_mon := monic_comparisonPoly hd1 c
  have hR_rec := isReciprocal_comparisonPoly hd1 c
  have hR_deg := natDegree_comparisonPoly hd1 c
  have hR_nocyc : HasNoCyclotomicFactors (comparisonPoly d c) :=
    (hasNoCyclotomicFactors_iff_isNonCyclotomic hR_mon hirr).mpr hnc
  have haeval_A : ∀ x : ℝ,
      aeval x (auxSparsePoly d c) = x ^ (d + 1) + (c : ℝ) * x ^ d - (c : ℝ) * x - 1 := fun x ↦ by
    simp [auxSparsePoly_def]
  have hcont_A : Continuous fun x : ℝ ↦ aeval x (auxSparsePoly d c) := by
    simp_rw [haeval_A]; fun_prop
  rcases le_or_gt 0 c with hc_nonneg | hc_neg
  · have hc_real : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (abs_of_nonneg hc_nonneg ▸ hc)
    have hval_negc : 0 < aeval (-(c : ℝ)) (auxSparsePoly d c) := by
      rw [haeval_A, (heven.add_one).neg_pow, heven.neg_pow, pow_succ' (c : ℝ) d]; nlinarith
    set y : ℝ := (c : ℝ) + 1
    have hval_negy : aeval (-y) (auxSparsePoly d c) < 0 := by
      rw [haeval_A, (heven.add_one).neg_pow, heven.neg_pow]
      have hpow_ge : y ^ 2 ≤ y ^ d := pow_le_pow_right₀ (by dsimp [y]; linarith) hd
      have hid : -(y ^ (d + 1)) + (c : ℝ) * y ^ d - (c : ℝ) * (-y) - 1 =
          -y ^ d + (c : ℝ) * y - 1 := by rw [pow_succ' y d]; dsimp [y]; ring
      rw [hid]
      have hquad : (c : ℝ) * y - 1 < y ^ 2 := by dsimp [y]; nlinarith
      linarith
    obtain ⟨x₀, hx₀_Icc, hx₀_zero⟩ := intermediate_value_Icc (by dsimp [y]; linarith)
      hcont_A.continuousOn ⟨hval_negy.le, hval_negc.le⟩
    have hx₀_root := real_root_mem_comparisonPoly_aroots hd1 (by linarith [hx₀_Icc.2]) hx₀_zero
    have hnorm_le := norm_le_mahlerMeasure_int_aroots hR_mon hx₀_root
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hx₀_Icc.2])] at hnorm_le
    linarith [hx₀_Icc.2]
  · have hc_le_neg2 : c ≤ -2 := by have : 2 ≤ -c := abs_of_neg hc_neg ▸ hc; omega
    rcases eq_or_ne d 2 with rfl | hd_ne2
    · have hquad := eq_quadratic_of_monic_reciprocal_natDegree_two hR_mon hR_rec hR_deg
      rw [hquad] at hR_nocyc ⊢
      linarith [three_add_sqrt_five_div_two_le_mahlerMeasure_quadratic hR_nocyc,
        Real.sqrt_nonneg 5]
    · obtain ⟨k, rfl⟩ := heven
      have hd4 : 4 ≤ k + k := by omega
      set b : ℝ := -(c : ℝ)
      have hb2 : (2 : ℝ) ≤ b := by
        have : (c : ℝ) ≤ -2 := by exact_mod_cast hc_le_neg2
        dsimp [b]; linarith
      have hval_32 : aeval (3 / 2 : ℝ) (auxSparsePoly (k + k) c) < 0 := by
        rw [haeval_A, show (c : ℝ) = -b by dsimp [b]; ring]
        have hpow4 : (81 / 16 : ℝ) ≤ (3 / 2 : ℝ) ^ (k + k) :=
          (by norm_num : (81 / 16 : ℝ) = (3 / 2 : ℝ) ^ 4).trans_le
            (pow_le_pow_right₀ (by norm_num) hd4)
        have hstep1 : (3 / 2 : ℝ) ^ (k + k + 1) + -b * (3 / 2 : ℝ) ^ (k + k) -
            -b * (3 / 2 : ℝ) - 1 ≤
            (3 / 2 : ℝ) ^ (k + k + 1) - 2 * (3 / 2 : ℝ) ^ (k + k) + 2 := by nlinarith
        have hstep2 : (3 / 2 : ℝ) ^ (k + k + 1) - 2 * (3 / 2 : ℝ) ^ (k + k) + 2 =
            -(1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (k + k) + 2 := by rw [pow_succ]; ring
        linarith
      set x₁ : ℝ := b + 1
      have hval_x₁ : 0 < aeval x₁ (auxSparsePoly (k + k) c) := by
        rw [haeval_A, show (c : ℝ) = -b by dsimp [b]; ring, pow_succ' x₁ (k + k)]
        rw [show x₁ * x₁ ^ (k + k) + -b * x₁ ^ (k + k) - -b * x₁ - 1 =
          x₁ ^ (k + k) + b * x₁ - 1 by dsimp [x₁]; ring]
        have hx₁_ge3 : (3 : ℝ) ≤ x₁ := by dsimp [x₁]; linarith
        have hx₁_pow_pos : 0 < x₁ ^ (k + k) := by positivity
        nlinarith
      obtain ⟨r₀, hr₀_Icc, hr₀_zero⟩ := intermediate_value_Icc (by dsimp [x₁]; linarith)
        hcont_A.continuousOn ⟨hval_32.le, hval_x₁.le⟩
      have hr₀_root := real_root_mem_comparisonPoly_aroots hd1 (by linarith [hr₀_Icc.1]) hr₀_zero
      have hnorm_le := norm_le_mahlerMeasure_int_aroots hR_mon hr₀_root
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hr₀_Icc.1])] at hnorm_le
      exact hr₀_Icc.1.trans hnorm_le

/-! ### Part 3: Lemma 3.4 -/

private lemma blaschke_ratio_bounds {c : ℝ} (hc : 2 ≤ |c|) {α : ℂ} (hα1 : 1 ≤ ‖α‖)
    (hα2 : ‖α‖ < 3 / 2) :
    0 < ‖α + (c : ℂ)‖ ∧
      ‖α + (c : ℂ)‖ ≤ ‖1 + (c : ℂ) * α‖ ∧
      ‖1 + (c : ℂ) * α‖ ≤ ‖α + (c : ℂ)‖ * ‖α‖ ^ 8 := by
  set r : ℝ := ‖α‖
  have hlo_den : |c| - r ≤ ‖α + (c : ℂ)‖ := by
    have h := norm_sub_norm_le (c : ℂ) (-α)
    simpa [sub_neg_eq_add, add_comm (c : ℂ) α, Complex.norm_real, r] using h
  have hden_pos : 0 < ‖α + (c : ℂ)‖ := by linarith
  have hlo_num : |c| * r - 1 ≤ ‖1 + (c : ℂ) * α‖ := by
    have h := norm_sub_norm_le ((c : ℂ) * α) (-1)
    simpa [sub_neg_eq_add, add_comm ((c : ℂ) * α) 1, norm_mul, Complex.norm_real, r] using h
  have hsq_diff : ‖1 + (c : ℂ) * α‖ ^ 2 - ‖α + (c : ℂ)‖ ^ 2 =
      (|c| - 1) * (|c| + 1) * (r + 1) * (r - 1) := by
    have hc_sq : |c| ^ 2 = c ^ 2 := sq_abs c
    have hr_sq : r ^ 2 = α.re * α.re + α.im * α.im := by
      dsimp only [r]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1 : ‖1 + (c : ℂ) * α‖ ^ 2 = (1 + c * α.re) ^ 2 + (c * α.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have h2 : ‖α + (c : ℂ)‖ ^ 2 = (α.re + c) ^ 2 + α.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have hrhs : (|c| - 1) * (|c| + 1) * (r + 1) * (r - 1) =
        (c ^ 2 - 1) * (α.re * α.re + α.im * α.im - 1) := by
      calc (|c| - 1) * (|c| + 1) * (r + 1) * (r - 1)
          = (|c| ^ 2 - 1) * (r ^ 2 - 1) := by ring
        _ = (c ^ 2 - 1) * (α.re * α.re + α.im * α.im - 1) := by rw [hc_sq, hr_sq]
    rw [h1, h2, hrhs]; ring
  have hle_norm : ‖α + (c : ℂ)‖ ≤ ‖1 + (c : ℂ) * α‖ := by
    have hnn : 0 ≤ ‖1 + (c : ℂ) * α‖ ^ 2 - ‖α + (c : ℂ)‖ ^ 2 := by
      rw [hsq_diff]
      have h1 : 0 ≤ |c| - 1 := by linarith
      have h2 : 0 ≤ r - 1 := by linarith
      positivity
    nlinarith [norm_nonneg (1 + (c : ℂ) * α), norm_nonneg (α + (c : ℂ))]
  have hsum_lo : (|c| - 1) * (r + 1) ≤ ‖1 + (c : ℂ) * α‖ + ‖α + (c : ℂ)‖ := by linarith
  have hdiff_le : ‖1 + (c : ℂ) * α‖ - ‖α + (c : ℂ)‖ ≤ (|c| + 1) * (r - 1) := by
    have hpos_fac : 0 < (|c| - 1) * (r + 1) := by
      have : 0 < |c| - 1 := by linarith
      positivity
    have hmul : (‖1 + (c : ℂ) * α‖ - ‖α + (c : ℂ)‖) * ((|c| - 1) * (r + 1)) ≤
        (|c| + 1) * (r - 1) * ((|c| - 1) * (r + 1)) :=
      calc (‖1 + (c : ℂ) * α‖ - ‖α + (c : ℂ)‖) * ((|c| - 1) * (r + 1))
          ≤ (‖1 + (c : ℂ) * α‖ - ‖α + (c : ℂ)‖) * (‖1 + (c : ℂ) * α‖ + ‖α + (c : ℂ)‖) :=
            mul_le_mul_of_nonneg_left hsum_lo (sub_nonneg.mpr hle_norm)
        _ = ‖1 + (c : ℂ) * α‖ ^ 2 - ‖α + (c : ℂ)‖ ^ 2 := by ring
        _ = (|c| + 1) * (r - 1) * ((|c| - 1) * (r + 1)) := by rw [hsq_diff]; ring
    exact le_of_mul_le_mul_right hmul hpos_fac
  have hsix : |c| + 1 ≤ 6 * (|c| - r) := by linarith
  have hdiff_six : ‖1 + (c : ℂ) * α‖ - ‖α + (c : ℂ)‖ ≤ 6 * (r - 1) * ‖α + (c : ℂ)‖ :=
    calc ‖1 + (c : ℂ) * α‖ - ‖α + (c : ℂ)‖ ≤ (|c| + 1) * (r - 1) := hdiff_le
      _ ≤ 6 * (|c| - r) * (r - 1) := mul_le_mul_of_nonneg_right hsix (by linarith)
      _ = 6 * (r - 1) * (|c| - r) := by ring
      _ ≤ 6 * (r - 1) * ‖α + (c : ℂ)‖ := mul_le_mul_of_nonneg_left hlo_den (by linarith)
  have hbern : 1 + 6 * (r - 1) ≤ r ^ 8 := by
    have h8 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) 8
    rw [show 1 + (r - 1) = r by ring] at h8; push_cast at h8; linarith
  refine ⟨hden_pos, hle_norm, ?_⟩
  exact (by linarith : ‖1 + (c : ℂ) * α‖ ≤ ‖α + (c : ℂ)‖ * (1 + 6 * (r - 1))).trans
    (mul_le_mul_of_nonneg_left hbern hden_pos.le)

private lemma pairwise_auxSparsePoly_norm_bound {d : ℕ} (hd : 2 ≤ d) {c : ℤ} (hc : 2 ≤ |c|)
    {α : ℂ} (hα1 : 1 ≤ ‖α‖) (hα2 : ‖α‖ < 3 / 2) :
    ‖((auxSparsePoly d c).map (Int.castRingHom ℂ)).eval α *
        ((auxSparsePoly d c).map (Int.castRingHom ℂ)).eval α⁻¹‖ ≤
      4 * ‖α‖ ^ (d + 8) * ‖α + (c : ℂ)‖ * ‖α⁻¹ + (c : ℂ)‖ := by
  have hc_real : (2 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast hc
  obtain ⟨_, hle_norm, hpow8⟩ := blaschke_ratio_bounds hc_real hα1 hα2
  have hα_pos : 0 < ‖α‖ := zero_lt_one.trans_le hα1
  have hα_ne : α ≠ 0 := norm_pos_iff.mp hα_pos
  let Ac : ℂ[X] := (auxSparsePoly d c).map (Int.castRingHom ℂ)
  have heval : ∀ z : ℂ, Ac.eval z = z ^ d * (z + (c : ℂ)) - (1 + (c : ℂ) * z) := fun z ↦ by
    simp only [Ac, auxSparsePoly_def, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_mul, map_X, map_C, Polynomial.map_one, Int.coe_castRingHom, eval_sub,
      eval_add, eval_pow, eval_mul, eval_X, eval_C, eval_one]; ring
  have hAc_upper : ‖Ac.eval α‖ ≤ 2 * ‖α‖ ^ d * ‖1 + (c : ℂ) * α‖ := by
    rw [heval α]
    have h1 : ‖α ^ d * (α + (c : ℂ))‖ ≤ ‖α‖ ^ d * ‖1 + (c : ℂ) * α‖ := by
      rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left hle_norm (by positivity)
    have h2 : ‖1 + (c : ℂ) * α‖ ≤ ‖α‖ ^ d * ‖1 + (c : ℂ) * α‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hα1)
    exact (norm_sub_le _ _).trans (by linarith)
  have hmul_inv : α ^ (d + 1) * Ac.eval α⁻¹ = -Ac.eval α := by
    rw [heval α⁻¹, heval α, pow_succ α d]
    have h1 : α ^ d * α * ((α⁻¹) ^ d * (α⁻¹ + (c : ℂ)) - (1 + (c : ℂ) * α⁻¹)) =
        (α * α⁻¹) ^ d * (α * α⁻¹ + (c : ℂ) * α) - α ^ d * (α + (c : ℂ) * (α * α⁻¹)) := by
      rw [mul_pow]; ring
    rw [h1, mul_inv_cancel₀ hα_ne, one_pow]; ring
  have hAc_inv : Ac.eval α⁻¹ = -(α ^ (d + 1))⁻¹ * Ac.eval α :=
    calc Ac.eval α⁻¹ = (α ^ (d + 1))⁻¹ * (α ^ (d + 1) * Ac.eval α⁻¹) :=
          (inv_mul_cancel_left₀ (pow_ne_zero _ hα_ne) _).symm
      _ = -(α ^ (d + 1))⁻¹ * Ac.eval α := by rw [hmul_inv]; ring
  have hinv_add : ‖1 + (c : ℂ) * α‖ = ‖α‖ * ‖α⁻¹ + (c : ℂ)‖ := by
    have hid : α⁻¹ + (c : ℂ) = (1 + (c : ℂ) * α) / α := by field_simp [hα_ne]
    rw [hid, norm_div, mul_div_cancel₀ _ hα_pos.ne']
  rw [norm_mul, hAc_inv, norm_mul, norm_neg, norm_inv, norm_pow]
  have hprod_le : ‖Ac.eval α‖ * ((‖α‖ ^ (d + 1))⁻¹ * ‖Ac.eval α‖) ≤
      (‖α‖ ^ (d + 1))⁻¹ * (2 * ‖α‖ ^ d * ‖1 + (c : ℂ) * α‖) ^ 2 := by
    have hsq : ‖Ac.eval α‖ * ‖Ac.eval α‖ ≤ (2 * ‖α‖ ^ d * ‖1 + (c : ℂ) * α‖) ^ 2 := by
      rw [sq]; exact mul_le_mul hAc_upper hAc_upper (norm_nonneg _) (by positivity)
    calc ‖Ac.eval α‖ * ((‖α‖ ^ (d + 1))⁻¹ * ‖Ac.eval α‖)
        = (‖α‖ ^ (d + 1))⁻¹ * (‖Ac.eval α‖ * ‖Ac.eval α‖) := by ring
      _ ≤ (‖α‖ ^ (d + 1))⁻¹ * (2 * ‖α‖ ^ d * ‖1 + (c : ℂ) * α‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  refine hprod_le.trans ?_
  have hpow_cancel : (‖α‖ ^ (d + 1))⁻¹ * (‖α‖ ^ d) ^ 2 = ‖α‖ ^ (d - 1) := by
    have hexp : d * 2 = (d + 1) + (d - 1) := by omega
    rw [← pow_mul, hexp, pow_add ‖α‖ (d + 1) (d - 1),
      inv_mul_cancel_left₀ (pow_ne_zero _ hα_pos.ne')]
  have hsplit : (‖α‖ ^ (d + 1))⁻¹ * (2 * ‖α‖ ^ d * ‖1 + (c : ℂ) * α‖) ^ 2 =
      4 * ‖α‖ ^ (d - 1) * (‖α‖ * ‖α⁻¹ + (c : ℂ)‖) * ‖1 + (c : ℂ) * α‖ := by
    calc (‖α‖ ^ (d + 1))⁻¹ * (2 * ‖α‖ ^ d * ‖1 + (c : ℂ) * α‖) ^ 2
        = 4 * ((‖α‖ ^ (d + 1))⁻¹ * (‖α‖ ^ d) ^ 2) * ‖1 + (c : ℂ) * α‖ *
            ‖1 + (c : ℂ) * α‖ := by ring
      _ = 4 * ‖α‖ ^ (d - 1) * ‖1 + (c : ℂ) * α‖ * ‖1 + (c : ℂ) * α‖ := by rw [hpow_cancel]
      _ = 4 * ‖α‖ ^ (d - 1) * (‖α‖ * ‖α⁻¹ + (c : ℂ)‖) * ‖1 + (c : ℂ) * α‖ := by rw [← hinv_add]
  rw [hsplit]
  calc 4 * ‖α‖ ^ (d - 1) * (‖α‖ * ‖α⁻¹ + (c : ℂ)‖) * ‖1 + (c : ℂ) * α‖
      ≤ 4 * ‖α‖ ^ (d - 1) * (‖α‖ * ‖α⁻¹ + (c : ℂ)‖) * (‖α + (c : ℂ)‖ * ‖α‖ ^ 8) :=
        mul_le_mul_of_nonneg_left hpow8 (by positivity)
    _ = 4 * ‖α‖ ^ (d + 8) * ‖α + (c : ℂ)‖ * ‖α⁻¹ + (c : ℂ)‖ := by
        rw [show d + 8 = (d - 1) + 1 + 8 by omega, pow_add, pow_add, pow_one]; ring

/-- **Lemma 3.4**: let $m \ge 2$, let $P \in \mathscr{P}_{m, r}$ have degree
$d$, let $c = \mathrm{minModRep}(m, r)$ and $\delta = \mathrm{minModDist}(m, r) = |c| \ge 2$, and
let $H = \log M(P)$. If $H < \log(3 / 2)$, then
$$\log m \le \frac{1}{d} \log |\mathrm{Res}(P, A_{d, c})| \le
  \left(1 + \frac{8}{d}\right) H + \frac{1}{d} \sum_{\beta \in R(P)} \log |\beta + c| +
  \log 2.$$ -/
theorem log_resultant_auxSparsePoly_bounds {m : ℕ} (hm : 2 ≤ m) {r : ℤ}
    (hδ : 2 ≤ minModDist m r) {P : ℤ[X]} (hP : P ∈ singleResidueClass m r)
    (hH : Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) < Real.log (3 / 2)) :
    Real.log (m : ℝ) ≤
        (1 / (P.natDegree : ℝ)) *
          Real.log |(P.resultant (auxSparsePoly P.natDegree (minModRep m r)) : ℝ)| ∧
      (1 / (P.natDegree : ℝ)) *
          Real.log |(P.resultant (auxSparsePoly P.natDegree (minModRep m r)) : ℝ)| ≤
        (1 + 8 / (P.natDegree : ℝ)) * Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) +
          (1 / (P.natDegree : ℝ)) *
            (∑ β ∈ (P.aroots ℂ).toFinset, Real.log ‖β + (minModRep m r : ℂ)‖) +
          Real.log 2 := by
  set d := P.natDegree
  set c := minModRep m r
  set MP := (P.map (Int.castRingHom ℂ)).mahlerMeasure
  set H := Real.log MP
  have hP_class : P ∈ classP := (mem_singleResidueClass_iff.mp hP).1
  have heven : Even d := even_natDegree_of_mem_classP hP_class
  rcases mem_classP_iff.mp hP_class with ⟨hmon, hirr, hrec, hnc, hd2⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hc_abs : 2 ≤ |c| := by rw [Int.abs_eq_natAbs, ← minModDist_def]; exact_mod_cast hδ
  have hc_real : (2 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast hc_abs
  have hMP_pos : 0 < MP :=
    zero_lt_one.trans (one_lt_mahlerMeasure_of_monic_reciprocal_hasNoCyclotomicFactors hmon hrec
      (by omega) (hasNoCyclotomicFactors_of_mem_classP hP_class))
  have hMP_lt : MP < 3 / 2 := by
    have hexp := Real.exp_lt_exp.mpr hH
    rwa [Real.exp_log hMP_pos, Real.exp_log (by norm_num)] at hexp
  have hne_R : P ≠ comparisonPoly d c := fun hEq ↦ by
    have hge := mahlerMeasure_comparisonPoly_ge_three_div_two hd2 heven hc_abs
      (hEq ▸ hirr) (hEq ▸ hnc)
    rw [← hEq] at hge; linarith
  have hres_ge_int : (m : ℤ) ^ d ≤ |P.resultant (auxSparsePoly d c)| :=
    (resultant_comparisonPoly_and_auxSparsePoly_ge hP hne_R).2
  have hm_pos : (0 : ℝ) < m := by positivity
  have hres_ge_real : (m : ℝ) ^ d ≤ |(P.resultant (auxSparsePoly d c) : ℝ)| := by
    exact_mod_cast hres_ge_int
  have hres_pos : 0 < |(P.resultant (auxSparsePoly d c) : ℝ)| :=
    (pow_pos hm_pos d).trans_le hres_ge_real
  have hfirst : Real.log (m : ℝ) ≤
      (1 / (d : ℝ)) * Real.log |(P.resultant (auxSparsePoly d c) : ℝ)| := by
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log (pow_pos hm_pos d) hres_ge_real)
      (by positivity : 0 ≤ 1 / (d : ℝ))
    rwa [Real.log_pow, ← mul_assoc, one_div_mul_cancel hd_pos.ne', one_mul] at hlog
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  let Ac : ℂ[X] := (auxSparsePoly d c).map (Int.castRingHom ℂ)
  have hPc_mon : Pc.Monic := hmon.map (Int.castRingHom ℂ)
  have hPc_deg : Pc.natDegree = d := hmon.natDegree_map (Int.castRingHom ℂ)
  obtain ⟨hA_mon, _⟩ := monic_and_natDegree_auxSparsePoly (by omega : 1 ≤ d) c
  have hAc_deg : Ac.natDegree = (auxSparsePoly d c).natDegree :=
    hA_mon.natDegree_map (Int.castRingHom ℂ)
  have hnodup : Pc.roots.Nodup := by
    have hirr_rat : Irreducible (P.map (Int.castRingHom ℚ)) :=
      (monic_irreducible_int_iff_irreducible_rat hmon).mp hirr
    have hmap_eq : Pc = (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]; congr 1
    rw [hmap_eq]; exact nodup_roots (hirr_rat.separable.map)
  set S : Finset ℂ := (P.aroots ℂ).toFinset
  have hS_val : S.val = Pc.roots := by
    have hset : S = Pc.roots.toFinset := by simp [S, aroots_def, Pc]
    rw [hset, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  have hS_card : S.card = d := by
    rw [Finset.card_def, hS_val, ← (IsAlgClosed.splits Pc).natDegree_eq_card_roots, hPc_deg]
  have hres_prod : |(P.resultant (auxSparsePoly d c) : ℝ)| = ∏ β ∈ S, ‖Ac.eval β‖ := by
    have hmap_res := resultant_map_of_natDegree_eq (Int.castRingHom ℂ) hPc_deg hAc_deg
    have hnorm_eq : |(P.resultant (auxSparsePoly d c) : ℝ)| = ‖Pc.resultant Ac‖ := by
      rw [hmap_res, Int.coe_castRingHom, Complex.norm_intCast]
    have hprod_eval : Pc.resultant Ac = (Pc.roots.map Ac.eval).prod := by
      simpa [hPc_mon.leadingCoeff] using
        resultant_eq_prod_eval Pc Ac Ac.natDegree le_rfl (IsAlgClosed.splits Pc)
    rw [hnorm_eq, hprod_eval, Multiset.norm_prod_map]
    change _ = (S.val.map fun β ↦ ‖Ac.eval β‖).prod; rw [hS_val]
  have hAc_ne : ∀ β ∈ S, ‖Ac.eval β‖ ≠ 0 := fun β hβ h0 ↦ by
    have hprod0 : ∏ γ ∈ S, ‖Ac.eval γ‖ = 0 := Finset.prod_eq_zero hβ h0
    linarith [hres_pos, hres_prod]
  have hlog_res : Real.log |(P.resultant (auxSparsePoly d c) : ℝ)| =
      ∑ β ∈ S, Real.log ‖Ac.eval β‖ := by rw [hres_prod, Real.log_prod hAc_ne]
  have hinv_mem : ∀ β ∈ S, β⁻¹ ∈ S := fun β hβ ↦ by
    have hβ_aroots : β ∈ P.aroots ℂ := Multiset.mem_toFinset.mp hβ
    have hβ_ne : β ≠ 0 := (root_properties_of_mem_classP hP_class hβ_aroots).2.2.1
    have hroot_inv : Pc.IsRoot β⁻¹ := by
      rw [hrec.isRoot_inv_iff hβ_ne, IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def]
      exact (mem_aroots.mp hβ_aroots).2
    refine Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hmon.ne_zero, ?_⟩)
    rwa [aeval_def, algebraMap_int_eq, ← eval_map]
  have hsum_inv : ∀ g : ℂ → ℝ, ∑ β ∈ S, g β⁻¹ = ∑ β ∈ S, g β := fun g ↦
    Finset.sum_bij (fun β _ ↦ β⁻¹) (fun β hβ ↦ hinv_mem β hβ) (fun _ _ _ _ h ↦ inv_inj.mp h)
      (fun γ hγ ↦ ⟨γ⁻¹, hinv_mem γ hγ, inv_inv γ⟩) (fun _ _ ↦ rfl)
  have hbeta_annulus : ∀ β ∈ S, 2 / 3 < ‖β‖ ∧ ‖β‖ < 3 / 2 ∧ 0 < ‖β + (c : ℂ)‖ := fun β hβ ↦ by
    obtain ⟨hlo, hhi⟩ := inv_mahlerMeasure_le_norm_and_norm_le_mahlerMeasure_of_mem_classP
      hP_class (Multiset.mem_toFinset.mp hβ)
    have hgt : 2 / 3 < ‖β‖ :=
      calc (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ := by norm_num
        _ < MP⁻¹ := inv_strictAnti₀ hMP_pos hMP_lt
        _ ≤ ‖β‖ := hlo
    have hlo_c : |(c : ℝ)| - ‖β‖ ≤ ‖β + (c : ℂ)‖ := by
      simpa [sub_neg_eq_add, add_comm (c : ℂ) β, Complex.norm_real] using
        norm_sub_norm_le (c : ℂ) (-β)
    exact ⟨hgt, hhi.trans_lt hMP_lt, by linarith⟩
  have hpair_log : ∀ β ∈ S, Real.log ‖Ac.eval β‖ + Real.log ‖Ac.eval β⁻¹‖ ≤
      ((d : ℝ) + 8) * |Real.log ‖β‖| +
        Real.log ‖β + (c : ℂ)‖ + Real.log ‖β⁻¹ + (c : ℂ)‖ + 2 * Real.log 2 := by
    intro β hβ
    have hβ_inv_S : β⁻¹ ∈ S := hinv_mem β hβ
    let α : ℂ := if 1 ≤ ‖β‖ then β else β⁻¹
    have hα_S : α ∈ S := by dsimp [α]; split_ifs <;> assumption
    have hα_ge1 : 1 ≤ ‖α‖ := by
      dsimp [α]; split_ifs with h1
      · exact h1
      · push Not at h1
        have hβ_pos : 0 < ‖β‖ := (by norm_num : (0 : ℝ) < 2 / 3).trans (hbeta_annulus β hβ).1
        rw [norm_inv]; exact (one_le_inv₀ hβ_pos).mpr h1.le
    have hα_lt : ‖α‖ < 3 / 2 := (hbeta_annulus α hα_S).2.1
    have hαc_pos : 0 < ‖α + (c : ℂ)‖ := (hbeta_annulus α hα_S).2.2
    have hαinvc_pos : 0 < ‖α⁻¹ + (c : ℂ)‖ := (hbeta_annulus α⁻¹ (hinv_mem α hα_S)).2.2
    have hprod_pos : 0 < ‖Ac.eval α * Ac.eval α⁻¹‖ := by
      rw [norm_mul]
      exact mul_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hAc_ne α hα_S)))
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hAc_ne α⁻¹ (hinv_mem α hα_S))))
    have hlog_bd := Real.log_le_log hprod_pos
      (pairwise_auxSparsePoly_norm_bound hd2 hc_abs hα_ge1 hα_lt)
    have hlhs_eq : Real.log ‖Ac.eval α * Ac.eval α⁻¹‖ =
        Real.log ‖Ac.eval β‖ + Real.log ‖Ac.eval β⁻¹‖ := by
      rw [norm_mul, Real.log_mul (hAc_ne α hα_S) (hAc_ne α⁻¹ (hinv_mem α hα_S))]
      dsimp [α]; split_ifs
      · rfl
      · rw [inv_inv, add_comm]
    have hlog_α : Real.log ‖α‖ = |Real.log ‖β‖| := by
      dsimp [α]; split_ifs with h1
      · exact (abs_of_nonneg (Real.log_nonneg h1)).symm
      · push Not at h1
        have hβ_pos : 0 < ‖β‖ := (by norm_num : (0 : ℝ) < 2 / 3).trans (hbeta_annulus β hβ).1
        rw [norm_inv, Real.log_inv, abs_of_nonpos (Real.log_nonpos hβ_pos.le h1.le)]
    have hsum_c : Real.log ‖α + (c : ℂ)‖ + Real.log ‖α⁻¹ + (c : ℂ)‖ =
        Real.log ‖β + (c : ℂ)‖ + Real.log ‖β⁻¹ + (c : ℂ)‖ := by
      dsimp [α]; split_ifs
      · rfl
      · rw [inv_inv, add_comm]
    have hrhs_eq : Real.log (4 * ‖α‖ ^ (d + 8) * ‖α + (c : ℂ)‖ * ‖α⁻¹ + (c : ℂ)‖) =
        ((d : ℝ) + 8) * |Real.log ‖β‖| +
          Real.log ‖β + (c : ℂ)‖ + Real.log ‖β⁻¹ + (c : ℂ)‖ + 2 * Real.log 2 := by
      have hα_pos : 0 < ‖α‖ := zero_lt_one.trans_le hα_ge1
      rw [Real.log_mul (by positivity) hαinvc_pos.ne',
        Real.log_mul (by positivity) hαc_pos.ne',
        Real.log_mul (by norm_num) (pow_ne_zero _ hα_pos.ne'),
        Real.log_pow, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, hlog_α]
      push_cast; linarith [hsum_c]
    rwa [hlhs_eq, hrhs_eq] at hlog_bd
  have hsum_all := Finset.sum_le_sum hpair_log
  have hlhs_2 : (∑ β ∈ S, (Real.log ‖Ac.eval β‖ + Real.log ‖Ac.eval β⁻¹‖)) =
      2 * Real.log |(P.resultant (auxSparsePoly d c) : ℝ)| := by
    rw [Finset.sum_add_distrib, hsum_inv (fun β ↦ Real.log ‖Ac.eval β‖), ← hlog_res]; ring
  have hrhs_2 : (∑ β ∈ S, (((d : ℝ) + 8) * |Real.log ‖β‖| +
      Real.log ‖β + (c : ℂ)‖ + Real.log ‖β⁻¹ + (c : ℂ)‖ + 2 * Real.log 2)) =
      2 * ((d : ℝ) + 8) * H + 2 * (∑ β ∈ S, Real.log ‖β + (c : ℂ)‖) +
        2 * (d : ℝ) * Real.log 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_inv (fun β ↦ Real.log ‖β + (c : ℂ)‖), Finset.sum_const, hS_card, nsmul_eq_mul]
    rw [show S = (P.aroots ℂ).toFinset from rfl,
      sum_aroots_abs_log_norm_eq_two_mul_log_mahlerMeasure hP_class]
    dsimp [H, MP]; ring
  rw [hlhs_2, hrhs_2] at hsum_all
  refine ⟨hfirst, ?_⟩
  let LR : ℝ := Real.log |(P.resultant (auxSparsePoly d c) : ℝ)|
  have hmul2 : ((1 / (d : ℝ)) * LR) * (2 * (d : ℝ)) ≤
      ((1 + 8 / (d : ℝ)) * H + (1 / (d : ℝ)) * (∑ β ∈ S, Real.log ‖β + (c : ℂ)‖) + Real.log 2) *
        (2 * (d : ℝ)) := by
    have hl : ((1 / (d : ℝ)) * LR) * (2 * (d : ℝ)) = 2 * LR := by field_simp [hd_pos.ne']
    have hr : ((1 + 8 / (d : ℝ)) * H + (1 / (d : ℝ)) * (∑ β ∈ S, Real.log ‖β + (c : ℂ)‖) +
          Real.log 2) * (2 * (d : ℝ)) =
        2 * ((d : ℝ) + 8) * H + 2 * (∑ β ∈ S, Real.log ‖β + (c : ℂ)‖) +
          2 * (d : ℝ) * Real.log 2 := by field_simp [hd_pos.ne']
    dsimp only [LR] at hl
    linarith
  exact le_of_mul_le_mul_right hmul2 (by positivity)

/-! ### Part 4: Proposition 3.1 (qualitative gap via Theorem 2.6) -/

/-- **Proposition 3.1**: for every modulus $m$ and residue
$r \in \mathbb{Z}$ whose minimal modular distance $\delta = \mathrm{minModDist}(m, r)$ satisfies
$\delta \ge 2$ and $2 \delta < m$, one has $\inf_{P \in \mathscr{P}_{m, r}} M(P) > 1$. -/
theorem sInf_mahlerMeasure_singleResidueClass_gt_one {m : ℕ} {r : ℤ}
    (hδ : 2 ≤ minModDist m r) (hm : 2 * minModDist m r < m) :
    1 < sInf ((fun P : ℤ[X] ↦ (P.map (Int.castRingHom ℂ)).mahlerMeasure) ''
      singleResidueClass m r) := by
  have hm2 : 2 ≤ m := by omega
  set S_poly : Set ℤ[X] := singleResidueClass m r
  let mVal : ℤ[X] → ℝ := fun P ↦ (P.map (Int.castRingHom ℂ)).mahlerMeasure
  have hS_sub : S_poly ⊆ classP := fun _ hP ↦ (mem_singleResidueClass_iff.mp hP).1
  have hS_inf : S_poly.Infinite := singleResidueClass_infinite hm2 r
  have h1_le_sInf : 1 ≤ sInf (mVal '' S_poly) := by
    refine le_csInf (hS_inf.nonempty.image mVal) ?_
    rintro _ ⟨P, hP, rfl⟩
    exact one_le_mahlerMeasure_of_ne_zero (mem_classP_iff.mp (hS_sub hP)).1.ne_zero
  refine lt_of_le_of_ne h1_le_sInf fun heq ↦ ?_
  obtain ⟨P, -, hP_S, hM, -, -, -⟩ :=
    exists_small_mahler_seq_with_tendsto hS_sub hS_inf heq.symm
  set c := minModRep m r
  set δ := minModDist m r
  have hc_abs : |(c : ℝ)| = (δ : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, ← minModDist_def, Int.cast_natCast]
  have hc_norm : ‖(c : ℂ)‖ = (δ : ℝ) := by rw [Complex.norm_intCast, hc_abs]
  have hδ_real : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  obtain ⟨hχ_cont, -, -, -, hχ_one, -, hχ_zero_ge⟩ :=
    proposition_annularCutoff (ρ₀ := 1 / 2) (ρ₁ := 2 / 3) (ρ₂ := 3 / 2) (ρ₃ := 7 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set χ : ℂ → ℝ := annularCutoff (1 / 2) (2 / 3) (3 / 2) (7 / 4)
  let φ : ℂ → ℝ := fun z ↦ χ z * Real.log ‖z + (c : ℂ)‖
  have hnorm_add_cont : Continuous (fun z : ℂ ↦ ‖z + (c : ℂ)‖) := by fun_prop
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro z₀
    rcases lt_or_ge ‖z₀‖ (15 / 8 : ℝ) with hlt | hge
    · have hne0 : z₀ + (c : ℂ) ≠ 0 := fun h0 ↦ by
        have h := congrArg norm (eq_neg_of_add_eq_zero_right h0)
        rw [Complex.norm_intCast, hc_abs, norm_neg] at h
        linarith
      have hlog_at : ContinuousAt (fun z : ℂ ↦ Real.log ‖z + (c : ℂ)‖) z₀ :=
        ContinuousAt.comp (g := Real.log) (f := fun z : ℂ ↦ ‖z + (c : ℂ)‖)
          (Real.continuousAt_log (norm_ne_zero_iff.mpr hne0)) hnorm_add_cont.continuousAt
      exact hχ_cont.continuousAt.mul hlog_at
    · have hout : {z : ℂ | (7 / 4 : ℝ) < ‖z‖} ∈ nhds z₀ :=
        IsOpen.mem_nhds (isOpen_lt continuous_const continuous_norm)
          (show (7 / 4 : ℝ) < ‖z₀‖ by linarith)
      have hev0 : φ =ᶠ[nhds z₀] fun _ ↦ 0 := by
        filter_upwards [hout] with z hz
        dsimp only [φ]
        rw [hχ_zero_ge z (le_of_lt hz), zero_mul]
      exact continuousAt_const.congr hev0.symm
  have hP_class : ∀ ν, P ν ∈ classP := fun ν ↦ hS_sub (hP_S ν)
  have hφ_lim := tendsto_one_dim_of_mem_classP_tendsto_mahlerMeasure hP_class hM hφ_cont
  have hint_jensen : (2 * Real.pi)⁻¹ *
      (∫ t in (0)..(2 * Real.pi), φ (Complex.exp (Complex.I * t))) = Real.log (δ : ℝ) := by
    rw [← integral_unitAddCircle_eq_circle_intervalIntegral]
    have hcongr : (fun θ : UnitAddCircle ↦ φ (fourier 1 θ)) =
        fun θ : UnitAddCircle ↦ TorusEquidistribution.shiftedCircleLog (c : ℂ) (fourier 1 θ) := by
      ext θ
      have hn : ‖(fourier 1 θ : ℂ)‖ = 1 := by rw [fourier_apply]; exact Circle.norm_coe _
      dsimp only [φ]
      rw [hχ_one (fourier 1 θ) (by linarith) (by linarith), one_mul,
        TorusEquidistribution.shiftedCircleLog_of_norm_eq_one hn, add_comm]
    rw [hcongr,
      TorusEquidistribution.integral_shiftedCircleLog_eq_log_norm (by linarith [hc_norm]),
      hc_norm]
  rw [hint_jensen] at hφ_lim
  have hsum_lim : Tendsto
      (fun ν ↦ (((P ν).natDegree : ℝ)⁻¹ *
        ∑ β ∈ ((P ν).aroots ℂ).toFinset, Real.log ‖β + (c : ℂ)‖))
      atTop (nhds (Real.log (δ : ℝ))) := by
    refine hφ_lim.congr' ?_
    filter_upwards [hM.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))] with ν hν
    congr 1
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβ_aroots : β ∈ (P ν).aroots ℂ := Multiset.mem_toFinset.mp hβ
    obtain ⟨hlo, hhi⟩ :=
      inv_mahlerMeasure_le_norm_and_norm_le_mahlerMeasure_of_mem_classP (hP_class ν) hβ_aroots
    have hMP_pos : 0 < mVal (P ν) :=
      zero_lt_one.trans_le
        (one_le_mahlerMeasure_of_ne_zero (mem_classP_iff.mp (hP_class ν)).1.ne_zero)
    have hge_23 : (2 / 3 : ℝ) ≤ ‖β‖ :=
      calc (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ := by norm_num
        _ ≤ (mVal (P ν))⁻¹ := inv_anti₀ hMP_pos hν.le
        _ ≤ ‖β‖ := hlo
    dsimp only [φ]
    rw [hχ_one β hge_23 (hhi.trans hν.le), one_mul]
  have hH_zero : Tendsto (fun ν ↦ Real.log (mVal (P ν))) atTop (nhds 0) := by
    have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp hM
    rwa [Real.log_one] at h1
  have hterm1_zero : Tendsto
      (fun ν ↦ (1 + 8 / ((P ν).natDegree : ℝ)) * Real.log (mVal (P ν))) atTop (nhds 0) := by
    have h5 : Tendsto (fun ν ↦ 5 * Real.log (mVal (P ν))) atTop (nhds 0) := by
      simpa using hH_zero.const_mul 5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5
      (fun ν ↦ ?_) (fun ν ↦ ?_)
    · have hlog_nn : 0 ≤ Real.log (mVal (P ν)) :=
        Real.log_nonneg
          (one_le_mahlerMeasure_of_ne_zero (mem_classP_iff.mp (hP_class ν)).1.ne_zero)
      positivity
    · rcases mem_classP_iff.mp (hP_class ν) with ⟨hm_ν, -, -, -, hd2_ν⟩
      have hlog_nn : 0 ≤ Real.log (mVal (P ν)) :=
        Real.log_nonneg (one_le_mahlerMeasure_of_ne_zero hm_ν.ne_zero)
      have hd_ge2 : (2 : ℝ) ≤ (P ν).natDegree := by exact_mod_cast hd2_ν
      have hdiv : 8 / ((P ν).natDegree : ℝ) ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      exact mul_le_mul_of_nonneg_right (by linarith) hlog_nn
  have hrhs_lim : Tendsto
      (fun ν ↦ (1 + 8 / ((P ν).natDegree : ℝ)) * Real.log (mVal (P ν)) +
        (1 / ((P ν).natDegree : ℝ)) *
          (∑ β ∈ ((P ν).aroots ℂ).toFinset, Real.log ‖β + (c : ℂ)‖) + Real.log 2)
      atTop (nhds (Real.log (δ : ℝ) + Real.log 2)) := by
    have hsum' : Tendsto
        (fun ν ↦ (1 / ((P ν).natDegree : ℝ)) *
          (∑ β ∈ ((P ν).aroots ℂ).toFinset, Real.log ‖β + (c : ℂ)‖))
        atTop (nhds (Real.log (δ : ℝ))) := by simpa only [one_div] using hsum_lim
    simpa using (hterm1_zero.add hsum').add tendsto_const_nhds
  have hev_pair : ∀ᶠ ν in atTop, Real.log (m : ℝ) ≤
      (1 + 8 / ((P ν).natDegree : ℝ)) * Real.log (mVal (P ν)) +
        (1 / ((P ν).natDegree : ℝ)) *
          (∑ β ∈ ((P ν).aroots ℂ).toFinset, Real.log ‖β + (c : ℂ)‖) + Real.log 2 := by
    have hevH := hH_zero.eventually (gt_mem_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)))
    filter_upwards [hevH] with ν hν
    exact (log_resultant_auxSparsePoly_bounds hm2 hδ (hP_S ν) hν).1.trans
      (log_resultant_auxSparsePoly_bounds hm2 hδ (hP_S ν) hν).2
  have hlog_le : Real.log (m : ℝ) ≤ Real.log (δ : ℝ) + Real.log 2 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim hev_pair
  rw [← Real.log_mul (by positivity) (by norm_num), mul_comm (δ : ℝ) 2] at hlog_le
  have hlt_real : 2 * (δ : ℝ) < (m : ℝ) := by exact_mod_cast hm
  linarith [Real.log_lt_log (by positivity) hlt_real]

/-! ### Part 5: Proposition 3.2 (explicit generic bound) -/

private lemma sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have hsq : Real.sqrt (x + y) ^ 2 ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg x))
      (Real.sqrt_nonneg y)]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- **Proposition 3.2**: for every modulus $m$ and residue
$r \in \mathbb{Z}$ with $\delta = \mathrm{minModDist}(m, r) \ge 2$ and $2 \delta < m$, every
polynomial $P \in \mathscr{P}_{m, r}$ satisfies $M(P) \ge \exp(\eta(m, \delta))$. -/
theorem mahlerMeasure_ge_exp_eta {m : ℕ} {r : ℤ} (hδ : 2 ≤ minModDist m r)
    (hm : 2 * minModDist m r < m) {P : ℤ[X]} (hP : P ∈ singleResidueClass m r) :
    Real.exp (eta m (minModDist m r)) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hm2 : 2 ≤ m := by omega
  set δ := minModDist m r
  set c := minModRep m r
  set d := P.natDegree
  set MP := (P.map (Int.castRingHom ℂ)).mahlerMeasure
  set H := Real.log MP
  have hP_class : P ∈ classP := (mem_singleResidueClass_iff.mp hP).1
  have hnc := hasNoCyclotomicFactors_of_mem_classP hP_class
  have heven : Even d := even_natDegree_of_mem_classP hP_class
  have hc0 : P.coeff 0 = 1 := coeff_zero_eq_one_of_mem_classP hP_class
  rcases mem_classP_iff.mp hP_class with ⟨hmon, hirr, hrec, -, hd2⟩
  have hMP_gt1 : 1 < MP :=
    one_lt_mahlerMeasure_of_monic_reciprocal_hasNoCyclotomicFactors hmon hrec (by omega) hnc
  have hMP_pos : 0 < MP := zero_lt_one.trans hMP_gt1
  have hH_nonneg : 0 ≤ H := Real.log_nonneg hMP_gt1.le
  suffices heta_le : eta m δ ≤ H by
    exact (Real.exp_le_exp.mpr heta_le).trans_eq (Real.exp_log hMP_pos)
  rcases le_or_gt (Real.log (3 / 2)) H with hH_ge | hH_lt
  · exact (eta_le_log_three_div_two m δ).trans hH_ge
  rcases eq_or_ne d 2 with hd_eq2 | hd_ne2
  · have hquad := eq_quadratic_of_monic_reciprocal_natDegree_two hmon hrec hd_eq2
    have hnc_quad : HasNoCyclotomicFactors (X ^ 2 + C (P.coeff 1) * X + 1) := hquad ▸ hnc
    have hMP_ge := three_add_sqrt_five_div_two_le_mahlerMeasure_quadratic hnc_quad
    rw [← hquad] at hMP_ge
    have hlog_ge : Real.log ((3 + Real.sqrt 5) / 2) ≤ H :=
      Real.log_le_log (by linarith [Real.sqrt_nonneg 5]) hMP_ge
    exact (eta_le_log_three_add_sqrt_five_div_two m δ).trans hlog_ge
  have hd4 : 4 ≤ d := by obtain ⟨k, hk⟩ := heven; omega
  rcases lt_or_ge d (etaD0 m δ) with hd_lt_D0 | hd_ge_D0
  · have hd_mem : d ∈ etaVSet (etaD0 m δ) := mem_etaVSet_iff.mpr ⟨hd4, hd_lt_D0, heven⟩
    have hvout : etaVTerm d < H := by
      rw [etaVTerm_def]; exact voutier_mahler_lower_bound_of_mem_classP hP_class
    exact (eta_le_etaVTerm hd_mem).trans hvout.le
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hd_real_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hδ_real : (2 : ℝ) ≤ δ := by exact_mod_cast hδ
    have hc_abs_real : |(c : ℝ)| = (δ : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, ← minModDist_def, Int.cast_natCast]
    have hlog32_lt1 : Real.log (3 / 2 : ℝ) < 1 := by
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      simpa using Real.log_lt_log (by norm_num) (by linarith : (3 / 2 : ℝ) < Real.exp 1)
    have hdns := TorusEquidistribution.dandrea_narvaez_sombra_shiftedCircleLog_int_poly
      hmon hirr (by omega) (by rw [hc0]; exact one_ne_zero) (by linarith)
      (by linarith : 1 < |(c : ℝ)|)
    rw [hc_abs_real, show 36 * Real.pi / ((δ : ℝ) - 1) = etaK δ from (etaK_def δ).symm] at hdns
    have hFc_upper : (d : ℝ)⁻¹ *
        (∑ β ∈ (P.aroots ℂ).toFinset,
          TorusEquidistribution.shiftedCircleLog ((c : ℝ) : ℂ) β) ≤
        Real.log (δ : ℝ) +
          etaK δ * Real.sqrt ((4 * H + 64 * Real.log ((d : ℝ) + 1)) / (d : ℝ)) := by
      linarith [(abs_le.mp hdns).2]
    have hMP_lt : MP < 3 / 2 := by
      have hexp := Real.exp_lt_exp.mpr hH_lt
      rwa [Real.exp_log hMP_pos, Real.exp_log (by norm_num)] at hexp
    set Rδ : ℝ := 3 / (2 * (δ : ℝ) - 3)
    have hRδ_le3 : Rδ ≤ 3 := by dsimp [Rδ]; rw [div_le_iff₀ (by linarith)]; linarith
    have hrad_term : ∀ β ∈ (P.aroots ℂ).toFinset, Real.log ‖β + (c : ℂ)‖ ≤
        TorusEquidistribution.shiftedCircleLog ((c : ℝ) : ℂ) β + Rδ * |Real.log ‖β‖| := by
      intro β hβ
      obtain ⟨hlo, hhi⟩ := inv_mahlerMeasure_le_norm_and_norm_le_mahlerMeasure_of_mem_classP
        hP_class (Multiset.mem_toFinset.mp hβ)
      have hgt : 2 / 3 < ‖β‖ :=
        calc (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ := by norm_num
          _ < MP⁻¹ := inv_strictAnti₀ hMP_pos hMP_lt
          _ ≤ ‖β‖ := hlo
      have habs := TorusEquidistribution.abs_log_norm_add_sub_shiftedCircleLog_le
        (by linarith : 2 ≤ |(c : ℝ)|) hgt (hhi.trans_lt hMP_lt)
      rw [hc_abs_real, Complex.ofReal_intCast] at habs
      rw [Complex.ofReal_intCast c]; linarith [(abs_le.mp habs).2]
    have hsum_rad : (d : ℝ)⁻¹ * (∑ β ∈ (P.aroots ℂ).toFinset, Real.log ‖β + (c : ℂ)‖) ≤
        Real.log (δ : ℝ) + (2 * Rδ / (d : ℝ)) * H +
          etaK δ * Real.sqrt ((4 * H + 64 * Real.log ((d : ℝ) + 1)) / (d : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrad_term)
        (by positivity : 0 ≤ (d : ℝ)⁻¹)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_aroots_abs_log_norm_eq_two_mul_log_mahlerMeasure hP_class, mul_add] at h1
      have h2 : (d : ℝ)⁻¹ * (Rδ * (2 * H)) = (2 * Rδ / (d : ℝ)) * H := by ring
      linarith
    obtain ⟨hlo_pair, hhi_pair⟩ := log_resultant_auxSparsePoly_bounds hm2 hδ hP hH_lt
    have hlog_m : Real.log (m : ℝ) ≤ (1 + 8 / (d : ℝ)) * H +
        (Real.log (δ : ℝ) + (2 * Rδ / (d : ℝ)) * H +
          etaK δ * Real.sqrt ((4 * H + 64 * Real.log ((d : ℝ) + 1)) / (d : ℝ))) + Real.log 2 := by
      have hpair := hlo_pair.trans hhi_pair
      rw [one_div] at hpair; linarith
    have hΔ_eq : etaDelta m δ = Real.log (m : ℝ) - Real.log (δ : ℝ) - Real.log 2 := by
      rw [etaDelta_def, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity)]; ring
    have heq611 : etaDelta m δ ≤ (1 + (8 + 2 * Rδ) / (d : ℝ)) * H +
        etaK δ * Real.sqrt ((4 * H + 64 * Real.log ((d : ℝ) + 1)) / (d : ℝ)) := by
      have hid : (1 + 8 / (d : ℝ)) * H + (2 * Rδ / (d : ℝ)) * H =
          (1 + (8 + 2 * Rδ) / (d : ℝ)) * H := by ring
      linarith
    have hcoef_le15 : (1 + (8 + 2 * Rδ) / (d : ℝ)) * H ≤ 15 * H := by
      have hdiv_le : (8 + 2 * Rδ) / (d : ℝ) ≤ 14 := (div_le_iff₀ hd_pos).mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_right (by linarith) hH_nonneg
    have hsqrt_split : Real.sqrt ((4 * H + 64 * Real.log ((d : ℝ) + 1)) / (d : ℝ)) ≤
        2 * Real.sqrt (H / (d : ℝ)) + 8 * Real.sqrt (Real.log ((d : ℝ) + 1) / (d : ℝ)) := by
      have hlogd1_nn : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hs64 : Real.sqrt 64 = 8 := by
        rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show (4 * H + 64 * Real.log ((d : ℝ) + 1)) / (d : ℝ) =
        4 * (H / (d : ℝ)) + 64 * (Real.log ((d : ℝ) + 1) / (d : ℝ)) by ring]
      refine (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), hs4, hs64]
    have hK_pos : 0 < etaK δ := etaK_pos hδ
    have hD0_bd := etaD0_bound_of_le hδ hm hd_ge_D0
    have heq612 : 3 * etaDelta m δ / 4 ≤ 15 * H + 2 * etaK δ * Real.sqrt (H / (d : ℝ)) := by
      linarith [mul_le_mul_of_nonneg_left hsqrt_split hK_pos.le]
    rcases le_or_gt (etaDelta m δ / 40) H with hH_40 | hH_lt_40
    · exact (eta_le_etaDelta_div_forty m δ).trans hH_40
    · have hΔ_pos : 0 < etaDelta m δ := etaDelta_pos (by omega) hm
      have hsq : (3 * etaDelta m δ / 8) ^ 2 ≤ (2 * etaK δ * Real.sqrt (H / (d : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have hH_ge_sq : 9 * etaDelta m δ ^ 2 / (128 * etaK δ ^ 2) ≤ H := by
        rw [div_le_iff₀ (by positivity)]
        have hmul_d := mul_le_mul_of_nonneg_right hsq hd_pos.le
        have hcancel : 4 * etaK δ ^ 2 * (H / (d : ℝ)) * (d : ℝ) = 4 * etaK δ ^ 2 * H := by
          field_simp [hd_pos.ne']
        have h1 : 9 * etaDelta m δ ^ 2 * (d : ℝ) ≤ 256 * etaK δ ^ 2 * H := by linarith
        nlinarith
      exact (eta_le_nine_mul_etaDelta_sq m δ).trans hH_ge_sq

/-! ### Part 6: Corollary 1.1 and Theorem 1.1 -/

private lemma mahlerMeasure_ge_of_mem_singleResidueClass_one {m : ℕ} (hm : 2 ≤ m) {P : ℤ[X]}
    (hP : P ∈ singleResidueClass m 1) :
    (Real.sqrt ((m : ℝ) ^ 2 + 1) / 2) ^ (2 / 3 : ℝ) ≤
      (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  rcases mem_singleResidueClass_iff.mp hP with ⟨hP_class, hcong_int⟩
  have hnc := hasNoCyclotomicFactors_of_mem_classP hP_class
  have hc0 := coeff_zero_eq_one_of_mem_classP hP_class
  rcases mem_classP_iff.mp hP_class with ⟨hmon, -, hrec, -, hd2⟩
  have hcong_all : ∀ j ≤ P.natDegree, P.coeff j ≡ 1 [ZMOD (m : ℤ)] := fun j hj ↦ by
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [hc0]
    · rcases eq_or_lt_of_le hj with rfl | hj_lt
      · rw [hmon.coeff_natDegree]
      · exact hcong_int j (by omega) (by omega)
  have hbdm := borwein_congruence_bound hm hmon hnc hcong_all
  set b : ℝ := Real.sqrt ((m : ℝ) ^ 2 + 1) / 2
  have hb_gt1 : 1 < b := by
    have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hsqrt : (2 : ℝ) < Real.sqrt ((m : ℝ) ^ 2 + 1) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    dsimp only [b]; linarith
  have hb_pos : 0 < b := zero_lt_one.trans hb_gt1
  have hlog_le_borwein : Real.log b ≤ Polynomial.borweinConst m := by
    rcases eq_or_ne m 2 with rfl | hm_ne2
    · rw [Polynomial.borweinConst_two]
      have hb4 : b ^ 4 < 5 := by
        have hsq : (Real.sqrt ((2 : ℝ) ^ 2 + 1)) ^ 2 = 5 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        have hpow4 : b ^ 4 = ((Real.sqrt ((2 : ℝ) ^ 2 + 1)) ^ 2) ^ 2 / 16 := by dsimp [b]; ring
        rw [hpow4, hsq]; norm_num
      have hlog4 := Real.log_lt_log (pow_pos hb_pos 4) hb4
      rw [Real.log_pow] at hlog4; push_cast at hlog4; linarith
    · rw [Polynomial.borweinConst_of_ne_two hm_ne2]
  have hd_ratio : (2 / 3 : ℝ) ≤ (P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1) := by
    have hd_real : (2 : ℝ) ≤ P.natDegree := by exact_mod_cast hd2
    rw [le_div_iff₀ (by linarith)]; linarith
  have hlog_ge : (2 / 3 : ℝ) * Real.log b ≤
      Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) :=
    (mul_le_mul hd_ratio hlog_le_borwein (Real.log_pos hb_gt1).le (by positivity)).trans hbdm
  have hMP_pos : 0 < (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
    zero_lt_one.trans (one_lt_mahlerMeasure_of_monic_reciprocal_hasNoCyclotomicFactors hmon hrec
      (by omega) hnc)
  rw [Real.rpow_def_of_pos hb_pos, mul_comm (Real.log b) (2 / 3)]
  exact (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log hMP_pos)

private lemma mahlerMeasure_ge_of_mem_singleResidueClass_two {m : ℕ} (hm : 3 ≤ m) {P : ℤ[X]}
    (hP : P ∈ singleResidueClass m 2) :
    (m : ℝ) ^ (1 / 123341 : ℝ) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  rcases mem_singleResidueClass_iff.mp hP with ⟨hP_class, hcong⟩
  have hnc := hasNoCyclotomicFactors_of_mem_classP hP_class
  rcases mem_classP_iff.mp hP_class with ⟨hmon, -, hrec, -, hd2⟩
  have h17 := log_mahlerMeasure_ge_of_mod_eq_two (by omega : 2 ≤ m) hd2 (by decide : 1 ≤ 17)
    hmon hrec rfl hcong hnc
  have hd_half : (1 / 2 : ℝ) ≤ ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) := by
    have hd_real : (2 : ℝ) ≤ P.natDegree := by exact_mod_cast hd2
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hm_pos : (0 : ℝ) < m := by positivity
  have hexp_lt3 : Real.exp 1 < 3 := by
    have h1 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-(1 / 6 : ℝ)) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]) 6
    rw [← Real.exp_nat_mul, show (6 : ℕ) * -(1 / 6 : ℝ) = -1 by norm_num, Real.exp_neg] at h1
    have h2 : (3 : ℝ)⁻¹ < (Real.exp 1)⁻¹ := by
      simpa only [one_div] using lt_of_lt_of_le (by norm_num : (1 / 3 : ℝ) < (5 / 6) ^ 6) h1
    exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 3) (Real.exp_pos 1)).mp h2
  have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
    have hm_real : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have h := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp_lt3 hm_real)
    rwa [Real.log_exp] at h
  have hlog19_2_le4 : Real.log (19 / 2 : ℝ) ≤ 4 := by
    have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h16_le_exp4 : (16 : ℝ) ≤ Real.exp 4 := by
      calc
        (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h2_le_exp1 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h := Real.log_le_log (by norm_num)
      ((by norm_num : (19 / 2 : ℝ) ≤ 16).trans h16_le_exp4)
    rwa [Real.log_exp] at h
  have hcast : ((17 : ℕ) : ℝ) + 2 = 19 ∧ ((17 : ℕ) : ℝ) / 2 + 1 = 19 / 2 ∧
      ((17 : ℕ) : ℝ) = 17 := by norm_num
  rw [hcast.1, hcast.2.1, hcast.2.2] at h17
  have hmul_logm : Real.log (m : ℝ) / 2 ≤
      (((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ)) * Real.log (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hd_half (zero_lt_one.trans hlogm_gt1).le
    linarith
  have hlog_ge : (1 / 123341 : ℝ) * Real.log (m : ℝ) ≤
      Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) := by
    linarith
  have hMP_pos : 0 < (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
    zero_lt_one.trans (one_lt_mahlerMeasure_of_monic_reciprocal_hasNoCyclotomicFactors hmon hrec
      (by omega) hnc)
  rw [Real.rpow_def_of_pos hm_pos, mul_comm (Real.log (m : ℝ)) (1 / 123341)]
  exact (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log hMP_pos)

/-- **Corollary 1.1**: for every integer $m \ge 2$, every residue
$0 \le r < m$, and every polynomial $P \in \mathscr{P}_{m, r}$, we have
$$c_{r, m} \le M(P).$$ -/
theorem singleResidueBound_le_mahlerMeasure {m r : ℕ} (hm : 2 ≤ m) (hr : r < m) {P : ℤ[X]}
    (hP : P ∈ singleResidueClass m (r : ℤ)) :
    singleResidueBound m r ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  rcases singleResidue_five_cases hm hr with
    rfl | rfl | ⟨rfl, hm3⟩ | ⟨hm4, heven, hδ⟩ | ⟨_, hδ2, h2δ⟩
  · rw [singleResidueBound_zero]
    rcases mem_singleResidueClass_iff.mp hP with ⟨hP_class, hcong⟩
    have hnc := hasNoCyclotomicFactors_of_mem_classP hP_class
    have hc0 := coeff_zero_eq_one_of_mem_classP hP_class
    rcases mem_classP_iff.mp hP_class with ⟨hmon, -, hrec, -, hd2⟩
    refine (mahlerMeasure_ge_of_mod_X_pow_add_one hm hmon hrec rfl hnc fun j hj ↦ ?_).2
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [hc0]
      simp [coeff_X_pow, show (0 : ℕ) ≠ P.natDegree by omega]
    · rcases eq_or_lt_of_le hj with rfl | hj_lt
      · rw [hmon.coeff_natDegree]
        simp [coeff_one, show P.natDegree ≠ 0 by omega]
      · have h0_coeff : (X ^ P.natDegree + 1 : ℤ[X]).coeff j = 0 := by
          simp [coeff_X_pow, coeff_one, show j ≠ P.natDegree by omega, hj0]
        rw [h0_coeff]
        exact hcong j (by omega) (by omega)
  · rw [singleResidueBound_one]
    exact mahlerMeasure_ge_of_mem_singleResidueClass_one hm hP
  · rw [singleResidueBound_two hm3]
    exact mahlerMeasure_ge_of_mem_singleResidueClass_two hm3 hP
  · rw [singleResidueBound_of_even_half hm4 heven hδ]
    let q : ℕ := m / 2
    obtain ⟨k, hk⟩ := heven
    have hmq : m = 2 * q := by dsimp [q]; omega
    have hq2 : 2 ≤ q := by dsimp [q]; omega
    have hq_dvd_rep : (q : ℤ) ∣ minModRep m (r : ℤ) := by
      have habs : (minModRep m (r : ℤ)).natAbs = q := by
        rw [← minModDist_def, hδ]
      rcases Int.natAbs_eq (minModRep m (r : ℤ)) with hpos | hneg
      · rw [hpos, habs]
      · rw [hneg, habs]
        exact dvd_neg.mpr dvd_rfl
    have hq_dvd_m : (q : ℤ) ∣ (m : ℤ) := ⟨2, by exact_mod_cast (mul_comm 2 q ▸ hmq)⟩
    have hr_mod_q : (r : ℤ) ≡ 1 [ZMOD (q : ℤ)] := by
      have hmod_m := (minModRep_modEq m (r : ℤ)).symm
      have hmod_q : (r : ℤ) - 1 ≡ minModRep m (r : ℤ) [ZMOD (q : ℤ)] :=
        Int.ModEq.of_dvd hq_dvd_m hmod_m
      have hrep_zero : minModRep m (r : ℤ) ≡ 0 [ZMOD (q : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr hq_dvd_rep
      have hsub := hmod_q.trans hrep_zero
      have hadd := hsub.add (Int.ModEq.refl 1)
      simpa using hadd
    have hP_q : P ∈ singleResidueClass q 1 := by
      rcases mem_singleResidueClass_iff.mp hP with ⟨hP_class, hcong⟩
      refine mem_singleResidueClass_iff.mpr ⟨hP_class, fun j hj1 hj2 ↦ ?_⟩
      exact (Int.ModEq.of_dvd hq_dvd_m (hcong j hj1 hj2)).trans hr_mod_q
    have hq_cast : (m : ℝ) / 2 = (q : ℝ) := by
      have hm_cast : (m : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hmq
      linarith
    rw [hq_cast]
    exact mahlerMeasure_ge_of_mem_singleResidueClass_one hq2 hP_q
  · rw [singleResidueBound_of_generic hδ2 h2δ]
    exact mahlerMeasure_ge_exp_eta hδ2 h2δ hP

/-- **Theorem 1.1**: for every integer $m \ge 2$ and every residue
$0 \le r < m$, the explicit constant $c_{r, m}$ satisfies $c_{r, m} > 1$ and
$$\inf_{P \in \mathscr{P}_{m, r}} M(P) \ge c_{r, m} > 1.$$ -/
theorem single_residue_class_mahler_inf_ge {m r : ℕ} (hm : 2 ≤ m) (hr : r < m) :
    1 < singleResidueBound m r ∧
      singleResidueBound m r ≤
        sInf ((fun P : ℤ[X] ↦ (P.map (Int.castRingHom ℂ)).mahlerMeasure) ''
          singleResidueClass m (r : ℤ)) := by
  refine ⟨one_lt_singleResidueBound hm hr, ?_⟩
  refine le_csInf ((singleResidueClass_nonempty hm (r : ℤ)).image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact singleResidueBound_le_mahlerMeasure hm hr hP

/-- Existential formulation of Theorem 1.1: for every integer $m \ge 2$ and
every residue $0 \le r < m$, there exists a constant $c > 1$ bounding $M(P)$ below across all
$P \in \mathscr{P}_{m, r}$ and hence bounding $\inf_{P \in \mathscr{P}_{m, r}} M(P)$. -/
theorem exists_gt_one_le_mahlerMeasure_singleResidueClass {m r : ℕ} (hm : 2 ≤ m) (hr : r < m) :
    ∃ c : ℝ,
      1 < c ∧
      c ≤ sInf ((fun P : ℤ[X] ↦ (P.map (Int.castRingHom ℂ)).mahlerMeasure) ''
        singleResidueClass m (r : ℤ)) ∧
      ∀ P ∈ singleResidueClass m (r : ℤ),
        c ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
  ⟨singleResidueBound m r, (single_residue_class_mahler_inf_ge hm hr).1,
    (single_residue_class_mahler_inf_ge hm hr).2,
    fun _ hP ↦ singleResidueBound_le_mahlerMeasure hm hr hP⟩

end Papers.arxiv_2610_33631

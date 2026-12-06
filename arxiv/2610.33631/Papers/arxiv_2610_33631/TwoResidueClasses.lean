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

public import PaperLib.Analysis.MvPolynomial.TorusGelfond.MahlerMeasure
public import Papers.arxiv_2610_33631.IrreducibleFamilies
public import Papers.arxiv_2610_33631.SmallMahlerEquidistribution

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.FieldTheory.Separable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Mahler-Measure Bounds for Alternating Two-Residue Polynomial Classes

This module formalizes Sections 7 and 8 and Theorem 1.3 of Piyush Kumar Jha
and R. Thangadurai, "On Lehmer's Problem" (`arXiv:2610.33631v1`), establishing:

1. **Section 7 (Lemma 7.1 and Theorem 7.1)**: for the alternating modulo-$5$ class
   $(m, a, b) = (5, 4, 2)$ ($a_i \equiv -1 \pmod 5$ at odd interior indices and
   $a_j \equiv 2 \pmod 5$ at even interior indices), the auxiliary polynomials
   $A_d(z) = (1 - z + z^2)(1 - z^d)$ and $B_d(z) = (-3 - 2 z + 2 z^2) - z^d(2 - 2 z - 3 z^2)$
   satisfy $\|A_d B_d\|_\infty \le 25 \cdot \frac{975}{976} < 25$, yielding the explicit
   unconditional bound $M(P) \ge (976 / 975)^{d / (2 d + 4)} \ge (976 / 975)^{1 / 3} > 1$ under
   standard Lean axioms.
2. **Section 8 and Theorem 1.3 (Equation (8.1), Lemma 8.1, Equation (8.8), and
   Theorem 1.3)**: for every modulus $m \ge 3$ and residues $a, b$, the finite candidate
   pair construction $\mathcal{S} = \mathrm{candidatePairs}(m, a, b)$ of cardinality at most $2$
   with $M(X^2 + A X + E) < m$, the two-variable Mahler-measure slice identity
   $m(w G(z) - G^*(z)) = \log M(G)$, and Bilu's two-dimensional torus equidistribution yield
   $\inf_{P \in \mathscr{P}_{m, a, b}} M(P) > 1$.

## Main declarations

* `Papers.arxiv_2610_33631.auxAlt5A`, `Papers.arxiv_2610_33631.auxAlt5B`,
  `Papers.arxiv_2610_33631.circleSupNorm_auxAlt5A_mul_B_le`:
  Lemma 7.1, giving $\|A_d B_d\|_\infty \le 25 \cdot 975 / 976 < 25$.
* `Papers.arxiv_2610_33631.mahlerMeasure_ge_of_mod_five_alt_deg_ge_four`,
  `Papers.arxiv_2610_33631.mahlerMeasure_ge_of_mod_five_alt`:
  Theorem 7.1, proving $M(P) \ge (976 / 975)^{d / (2 d + 4)}$ for $d \ge 4$ and
  $M(P) \ge (976 / 975)^{1 / 3} > 1$ for all even $d \ge 2$.
* `Papers.arxiv_2610_33631.quadG`, `Papers.arxiv_2610_33631.quadGRev`,
  `Papers.arxiv_2610_33631.altComparisonPoly`,
  `Papers.arxiv_2610_33631.mul_X_sq_sub_one_altComparisonPoly`:
  the quadratic $G_{A, E}$, its reciprocal $G_{A, E}^*$, the comparison polynomial $Q_{d, A, E}$,
  and the sparse identity (Equation (8.1)).
* `Papers.arxiv_2610_33631.candidatePairs`,
  `Papers.arxiv_2610_33631.card_candidatePairs_le_two`,
  `Papers.arxiv_2610_33631.mem_candidatePairs_spec`,
  `Papers.arxiv_2610_33631.exists_mem_candidatePairs_nonzero_rem`,
  `Papers.arxiv_2610_33631.exists_quadratic_mahler_lt_and_nonzero_rem`:
  Lemma 8.1 and its uniform finite-candidate-set refinement.
* `Papers.arxiv_2610_33631.twoVarAuxPoly`,
  `Papers.arxiv_2610_33631.logMahlerMeasure_twoVarAuxPoly`,
  `Papers.arxiv_2610_33631.two_residue_classes_mahler_inf_gt_one`:
  the two-variable polynomial $F(z, w) = w G(z) - G^*(z)$, the slice identity (Equation (8.8)), and
  Theorem 1.3.

## Source correspondence

* `Piyush-Thanga-corrected.tex`, Theorem 1.3 (lines 206–215), Section 7 (Lemma 7.1 and
  Theorem 7.1; lines 1548–1728), and Section 8 (Equation (8.1), Lemma 8.1, Equation (8.8), and
  Proof of Theorem 1.3; lines 1730–1994).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_33631

open Filter MeasureTheory Polynomial

/-! ### Shared resultant and polynomial division helpers -/

private lemma exists_C_mul_of_forall_dvd_coeff {P : ℤ[X]} {m : ℤ}
    (h : ∀ k : ℕ, m ∣ P.coeff k) : ∃ S : ℤ[X], P = C m * S := by
  refine ⟨∑ k ∈ P.support, monomial k (P.coeff k / m), ?_⟩
  ext k; rw [coeff_C_mul, finsetSum_coeff]; simp_rw [coeff_monomial_apply]; rw [Finset.sum_ite_eq']
  by_cases hk : k ∈ P.support
  · simp only [hk, ↓reduceIte]; exact (Int.mul_ediv_cancel' (h k)).symm
  · simp [hk, notMem_support_iff.mp hk]

private lemma int_le_abs_of_dvd_ne_zero {a b : ℤ} (hdvd : a ∣ b) (hne : b ≠ 0) : a ≤ |b| :=
  Int.le_natAbs.trans (Int.natCast_natAbs b ▸ Int.ofNat_le.mpr
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hdvd)))

private lemma norm_resultant_map_int_eq_abs (P G : ℤ[X]) :
    ‖(P.map (Int.castRingHom ℂ)).resultant (G.map (Int.castRingHom ℂ))‖ =
      |(P.resultant G : ℝ)| := by
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  rw [resultant_map_of_natDegree_eq φ (natDegree_map_eq_of_injective (RingHom.injective_int φ) P)
    (natDegree_map_eq_of_injective (RingHom.injective_int φ) G),
    Int.coe_castRingHom, Complex.norm_intCast]

private lemma dvd_of_monic_irreducible_resultant_eq_zero {P G : ℤ[X]} (hP : P.Monic)
    (hirr : Irreducible P) (hres : P.resultant G = 0) : P ∣ G := by
  rcases eq_or_ne G 0 with rfl | hG0
  · exact dvd_zero P
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  have hres_rat : (P.map φ).resultant (G.map φ) = 0 := by
    rw [resultant_map_of_natDegree_eq φ
      (natDegree_map_eq_of_injective (RingHom.injective_int φ) P)
      (natDegree_map_eq_of_injective (RingHom.injective_int φ) G), hres, map_zero]
  have hnot_cop : ¬ IsCoprime (P.map φ) (G.map φ) :=
    (Polynomial.resultant_eq_zero_iff.mp hres_rat).2
  have hirr_rat : Irreducible (P.map φ) := (monic_irreducible_int_iff_irreducible_rat hP).mp hirr
  have hdvd_rat : P.map φ ∣ G.map φ :=
    not_not.mp fun hndvd ↦ hnot_cop (hirr_rat.coprime_iff_not_dvd.mpr hndvd)
  exact (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P G hP.isPrimitive).mpr hdvd_rat

private lemma resultant_mul_right_int (P : ℤ[X]) {F G : ℤ[X]} (hF : F ≠ 0) (hG : G ≠ 0) :
    P.resultant (F * G) = P.resultant F * P.resultant G := by
  have hr := resultant_mul_right P F G P.natDegree le_rfl
  rwa [← natDegree_mul hF hG] at hr

/-! ### Part 1: Section 7 — $m = 5, a = 4, b = 2$ (Lemma 7.1 and Theorem 7.1) -/

/-- First auxiliary polynomial $A_d(z) = (1 - z + z^2)(1 - z^d) \in \mathbb{C}[X]$ from Section 7
(`Piyush-Thanga-corrected.tex`, line 1553). -/
noncomputable def auxAlt5A (d : ℕ) : ℂ[X] := (1 - X + X ^ 2) * (1 - X ^ d)

/-- Unfolding equation for `auxAlt5A`. -/
theorem auxAlt5A_def (d : ℕ) : auxAlt5A d = (1 - X + X ^ 2) * (1 - X ^ d) := by rfl

/-- Second auxiliary polynomial
$B_d(z) = (-3 - 2 z + 2 z^2) - z^d (2 - 2 z - 3 z^2) \in \mathbb{C}[X]$ from Section 7
(`Piyush-Thanga-corrected.tex`, line 1553). -/
noncomputable def auxAlt5B (d : ℕ) : ℂ[X] :=
  (-3 - 2 * X + 2 * X ^ 2) - X ^ d * (2 - 2 * X - 3 * X ^ 2)

/-- Unfolding equation for `auxAlt5B`. -/
theorem auxAlt5B_def (d : ℕ) :
    auxAlt5B d = (-3 - 2 * X + 2 * X ^ 2) - X ^ d * (2 - 2 * X - 3 * X ^ 2) := by rfl

/-- For every $d \ge 1$, $\deg A_d = d + 2$. -/
theorem natDegree_auxAlt5A {d : ℕ} (hd : 1 ≤ d) : (auxAlt5A d).natDegree = d + 2 := by
  rw [auxAlt5A_def]
  have hU_deg : (1 - X + X ^ 2 : ℂ[X]).natDegree = 2 := by
    refine le_antisymm ((natDegree_add_le _ _).trans
      (max_le ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp))) (by simp)))
      (le_natDegree_of_ne_zero ?_)
    simp only [coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]; norm_num
  have hV_deg : (1 - X ^ d : ℂ[X]).natDegree = d := by
    refine le_antisymm ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
      (le_natDegree_of_ne_zero ?_)
    rw [coeff_sub, coeff_one, coeff_X_pow]; split_ifs <;> first | omega | norm_num at *
  have hU_ne : (1 - X + X ^ 2 : ℂ[X]) ≠ 0 := fun h ↦ by simp [h] at hU_deg
  have hV_ne : (1 - X ^ d : ℂ[X]) ≠ 0 := fun h ↦ by simp [h] at hV_deg; omega
  rw [natDegree_mul hU_ne hV_ne, hU_deg, hV_deg]; omega

/-- For every $d \in \mathbb{N}$, $\deg B_d = d + 2$. -/
theorem natDegree_auxAlt5B (d : ℕ) : (auxAlt5B d).natDegree = d + 2 := by
  rw [auxAlt5B_def]
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans
        (max_le ?_ ((natDegree_C_mul_le 2 (X ^ 2)).trans (by simp)))
      exact (natDegree_sub_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le 2 X).trans (by simp)))
    · refine natDegree_mul_le.trans ?_
      have h2 : (2 - 2 * X - 3 * X ^ 2 : ℂ[X]).natDegree ≤ 2 :=
        (natDegree_sub_le _ _).trans (max_le
          ((natDegree_sub_le _ _).trans
            (max_le (by simp) ((natDegree_C_mul_le 2 X).trans (by simp))))
          ((natDegree_C_mul_le 3 (X ^ 2)).trans (by simp)))
      rw [natDegree_X_pow]; omega
  · have hexp : (-3 - 2 * X + 2 * X ^ 2) - X ^ d * (2 - 2 * X - 3 * X ^ 2 : ℂ[X]) =
        C (-3) - C 2 * X + C 2 * X ^ 2 - C 2 * X ^ d + C 2 * X ^ (d + 1) + C 3 * X ^ (d + 2) := by
      simp only [map_neg, map_ofNat]; ring
    rw [hexp]; simp only [coeff_add, coeff_sub, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
    rcases eq_or_ne d 0 with rfl | hd0
    · norm_num
    · split_ifs <;> first | omega | norm_num at *

/-- **Lemma 7.1**: for every $d \in \mathbb{N}$,
$\|A_d B_d\|_\infty \le 25 \cdot \frac{975}{976} < 25$. -/
theorem circleSupNorm_auxAlt5A_mul_B_le (d : ℕ) :
    (auxAlt5A d * auxAlt5B d).circleSupNorm ≤ 25 * (975 / 976 : ℝ) ∧
      25 * (975 / 976 : ℝ) < 25 := by
  refine ⟨circleSupNorm_le_iff.mpr fun z hz ↦ ?_, by norm_num⟩
  let u : ℂ := z ^ d
  have hu : ‖u‖ = 1 := by simp [u, hz]
  let c : ℝ := z.re
  let s : ℝ := z.im
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    have hns : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
    rw [Complex.normSq_apply] at hns; dsimp [c, s]; nlinarith
  have hc_lo : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc_hi : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hz_eq : z = (c : ℂ) + (s : ℂ) * Complex.I := by apply Complex.ext <;> simp [c, s]
  have hsz_eq : star z = (c : ℂ) - (s : ℂ) * Complex.I := by apply Complex.ext <;> simp [c, s]
  have hzz : z * star z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', hz, Complex.ofReal_one, one_pow]
  have huu : u * star u = 1 := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', hu, Complex.ofReal_one, one_pow]
  let w : ℂ := (-(c + 2) : ℂ) + 5 * (s : ℂ) * Complex.I
  have hU : (1 - z + z ^ 2) * star z = 2 * (c : ℂ) - 1 := by
    have h1 : (1 - z + z ^ 2) * star z = star z - z * star z + z * (z * star z) := by ring
    rw [h1, hzz, hsz_eq, hz_eq]; ring
  have hV : (-3 - 2 * z + 2 * z ^ 2) * star z = w := by
    have h1 : (-3 - 2 * z + 2 * z ^ 2) * star z =
        -3 * star z - 2 * (z * star z) + 2 * z * (z * star z) := by ring
    rw [h1, hzz, hsz_eq, hz_eq]; dsimp [w]; ring
  have hVstar : (2 - 2 * z - 3 * z ^ 2) * star z = star w := by
    have h1 : (2 - 2 * z - 3 * z ^ 2) * star z =
        2 * star z - 2 * (z * star z) - 3 * z * (z * star z) := by ring
    have hsw : star w = (-(c + 2) : ℂ) - 5 * (s : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [w]
    rw [h1, hzz, hsz_eq, hz_eq, hsw]; ring
  have hshift : ((auxAlt5A d * auxAlt5B d).eval z) * star z * star z * star u =
      (2 * (c : ℂ) - 1) * (w * star u + u * star w + 2 * ((c : ℂ) + 2)) := by
    have hev : (auxAlt5A d * auxAlt5B d).eval z =
        ((1 - z + z ^ 2) * (1 - u)) *
          ((-3 - 2 * z + 2 * z ^ 2) - u * (2 - 2 * z - 3 * z ^ 2)) := by
      rw [auxAlt5A_def, auxAlt5B_def]; simp [u]
    have hfactor : (((1 - z + z ^ 2) * (1 - u)) *
          ((-3 - 2 * z + 2 * z ^ 2) - u * (2 - 2 * z - 3 * z ^ 2))) * star z * star z * star u =
        ((1 - z + z ^ 2) * star z) *
          ((1 - u) * (((-3 - 2 * z + 2 * z ^ 2) * star z) -
            u * ((2 - 2 * z - 3 * z ^ 2) * star z)) * star u) := by ring
    have hu_id : (1 - u) * (w - u * star w) * star u =
        w * star u + u * star w * (u * star u) - (w + star w) * (u * star u) := by ring
    have hw_sum : w + star w = -2 * ((c : ℂ) + 2) := by apply Complex.ext <;> simp [w]; ring
    rw [hev, hfactor, hU, hV, hVstar, hu_id, huu, hw_sum]; ring
  have hrad_nn : 0 ≤ 29 + 4 * c - 24 * c ^ 2 := by
    rw [show 29 + 4 * c - 24 * c ^ 2 = (c + 2) ^ 2 + 25 * s ^ 2 by nlinarith]; positivity
  have hnorm_w : ‖w‖ = Real.sqrt (29 + 4 * c - 24 * c ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hre : w.re = -(c + 2) := by simp [w]
    have him : w.im = 5 * s := by simp [w]
    rw [hre, him]; congr 1; nlinarith
  let t : ℝ := |2 * c - 1|
  let Y : ℝ := 2 * t * Real.sqrt (29 + 4 * c - 24 * c ^ 2)
  let Fc : ℝ := 2 * t * (c + 2) + Y
  have hnorm_le_Fc : ‖(auxAlt5A d * auxAlt5B d).eval z‖ ≤ Fc := by
    have hnorm_shift : ‖(auxAlt5A d * auxAlt5B d).eval z‖ =
        ‖(2 * (c : ℂ) - 1) * (w * star u + u * star w + 2 * ((c : ℂ) + 2))‖ := by
      rw [← hshift, norm_mul, norm_mul, norm_mul, norm_star, norm_star, hz, hu,
        mul_one, mul_one, mul_one]
    have h2c1 : ‖(2 * (c : ℂ) - 1)‖ = t := by
      rw [show (2 * (c : ℂ) - 1) = ((2 * c - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    have hc2 : ‖(2 * ((c : ℂ) + 2))‖ = 2 * (c + 2) := by
      rw [show (2 * ((c : ℂ) + 2)) = ((2 * (c + 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hinner : ‖w * star u + u * star w + 2 * ((c : ℂ) + 2)‖ ≤
        2 * Real.sqrt (29 + 4 * c - 24 * c ^ 2) + 2 * (c + 2) := by
      calc ‖w * star u + u * star w + 2 * ((c : ℂ) + 2)‖
          ≤ ‖w * star u + u * star w‖ + ‖2 * ((c : ℂ) + 2)‖ := norm_add_le _ _
        _ ≤ ‖w * star u‖ + ‖u * star w‖ + ‖2 * ((c : ℂ) + 2)‖ := by gcongr; exact norm_add_le _ _
        _ = 2 * Real.sqrt (29 + 4 * c - 24 * c ^ 2) + 2 * (c + 2) := by
              rw [norm_mul, norm_star, hu, mul_one, norm_mul, norm_star, hu, one_mul, hnorm_w,
                hc2]
              ring
    rw [hnorm_shift, norm_mul, h2c1]
    exact (mul_le_mul_of_nonneg_left hinner (abs_nonneg _)).trans_eq (by dsimp [Fc, Y]; ring)
  have hdiff_ge : 25 / 16 ≤ (25 - 2 * t * (c + 2)) ^ 2 - Y ^ 2 := by
    have hY_sq : Y ^ 2 = 4 * t ^ 2 * (29 + 4 * c - 24 * c ^ 2) := by
      dsimp [Y]; rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn]; ring
    rw [hY_sq]
    rcases le_or_gt (1 / 2 : ℝ) c with hc_half | hc_half
    · rw [show t = 2 * c - 1 from abs_of_nonneg (by linarith),
        show (25 - 2 * (2 * c - 1) * (c + 2)) ^ 2 -
            4 * (2 * c - 1) ^ 2 * (29 + 4 * c - 24 * c ^ 2) =
          25 * ((4 * c ^ 2 - 2 * c - 5) ^ 2 + (4 * c - 2) ^ 2) by ring]
      have hquad : 4 * c ^ 2 - 2 * c - 5 ≤ -3 := by nlinarith
      nlinarith [sq_nonneg (4 * c - 2)]
    · have ht_eq : t = 1 - 2 * c := by
        dsimp [t]; rw [abs_of_nonpos (by linarith)]; ring
      rw [ht_eq, show (25 - 2 * (1 - 2 * c) * (c + 2)) ^ 2 -
            4 * (1 - 2 * c) ^ 2 * (29 + 4 * c - 24 * c ^ 2) =
          25 * ((4 * c ^ 2 - 2 * c - 3) ^ 2 + (4 * c + 2) ^ 2) by ring]
      rcases le_or_gt ((1 / 4 : ℝ) ^ 2) ((4 * c + 2) ^ 2) with hbig | hsmall
      · nlinarith [sq_nonneg (4 * c ^ 2 - 2 * c - 3)]
      · have hlo4 : -(1 / 4 : ℝ) < 4 * c + 2 := by nlinarith
        have hhi4 : 4 * c + 2 < 1 / 4 := by nlinarith
        have hquad : 4 * c ^ 2 - 2 * c - 3 ≤ -(39 / 64 : ℝ) := by nlinarith
        nlinarith [sq_nonneg (4 * c + 2)]
  have ht_nn : 0 ≤ t := abs_nonneg _
  have ht_le3 : t ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hY_nn : 0 ≤ Y := by dsimp [Y]; positivity
  have hY_le36 : Y ≤ 36 := by
    have hsqrt_le : Real.sqrt (29 + 4 * c - 24 * c ^ 2) ≤ 6 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c])
    dsimp [Y]; nlinarith
  have hpos_den : 0 < 25 - 2 * t * (c + 2) + Y := by nlinarith
  have hden_le61 : 25 - 2 * t * (c + 2) + Y ≤ 61 := by nlinarith
  have hprod_eq : (25 - Fc) * (25 - 2 * t * (c + 2) + Y) =
      (25 - 2 * t * (c + 2)) ^ 2 - Y ^ 2 := by dsimp [Fc]; ring
  have h25_sub_nn : 0 ≤ 25 - Fc := by
    by_contra! hneg
    linarith [mul_neg_of_neg_of_pos hneg hpos_den]
  have h61 : (25 / 16 : ℝ) ≤ (25 - Fc) * 61 := by
    calc (25 / 16 : ℝ) ≤ (25 - Fc) * (25 - 2 * t * (c + 2) + Y) := by linarith
      _ ≤ (25 - Fc) * 61 := mul_le_mul_of_nonneg_left hden_le61 h25_sub_nn
  exact hnorm_le_Fc.trans (by linarith)

private lemma resultant_auxAlt5A_ne_zero {d : ℕ} (hd : 1 ≤ d) {P : ℤ[X]} (hmon : P.Monic)
    (hnc : HasNoCyclotomicFactors P) :
    P.resultant ((1 - X + X ^ 2) * (1 - X ^ d)) ≠ 0 := by
  have hnc' := hasNoCyclotomicFactors_iff.mp hnc
  have hU_ne : (1 - X + X ^ 2 : ℤ[X]) ≠ 0 := fun h ↦ by
    have hc0 := congrArg (fun q : ℤ[X] ↦ q.coeff 0) h; simp at hc0
  have h1Xd_ne : (1 - X ^ d : ℤ[X]) ≠ 0 := fun h ↦ by
    have hc0 := congrArg (fun q : ℤ[X] ↦ q.coeff 0) h
    rw [coeff_sub, coeff_one, coeff_X_pow] at hc0
    split_ifs at hc0 <;> first | omega | norm_num at hc0
  have hX1_ne : (X + 1 : ℤ[X]) ≠ 0 := by simpa using X_add_C_ne_zero (1 : ℤ)
  have hres_U : P.resultant (1 - X + X ^ 2) ≠ 0 := by
    have hne3 := Polynomial.resultant_X_pow_add_one_ne_zero hmon hnc' (by omega : 0 < 3)
    rw [show (X ^ 3 + 1 : ℤ[X]) = (X + 1) * (1 - X + X ^ 2) by ring,
      resultant_mul_right_int P hX1_ne hU_ne] at hne3
    exact right_ne_zero_of_mul hne3
  have hres_1Xd : P.resultant (1 - X ^ d) ≠ 0 := by
    have hne_d := Polynomial.resultant_X_pow_sub_one_ne_zero hmon hnc' (by omega : 0 < d)
    rw [show (X ^ d - 1 : ℤ[X]) = (1 - X ^ d) * (-1) by ring,
      resultant_mul_right_int P h1Xd_ne (by norm_num)] at hne_d
    exact left_ne_zero_of_mul hne_d
  rw [resultant_mul_right_int P hU_ne h1Xd_ne]
  exact mul_ne_zero hres_U hres_1Xd

private lemma resultant_auxAlt5B_ne_zero {d : ℕ} (hd : 4 ≤ d) {P : ℤ[X]} (hmon : P.Monic)
    (hirr : Irreducible P) (hrec : IsReciprocal P) (hdeg : P.natDegree = d) :
    P.resultant ((-3 - 2 * X + 2 * X ^ 2) - X ^ d * (2 - 2 * X - 3 * X ^ 2)) ≠ 0 := by
  intro hres
  let B_Z : ℤ[X] := (-3 - 2 * X + 2 * X ^ 2) - X ^ d * (2 - 2 * X - 3 * X ^ 2)
  obtain ⟨Q, hBQ⟩ := dvd_of_monic_irreducible_resultant_eq_zero hmon hirr hres
  change B_Z = P * Q at hBQ
  have hB_exp : B_Z =
      C (-3) - C 2 * X + C 2 * X ^ 2 - C 2 * X ^ d + C 2 * X ^ (d + 1) + C 3 * X ^ (d + 2) := by
    dsimp [B_Z]; simp only [map_neg, map_ofNat]; ring
  have hB_coeff : ∀ k : ℕ, B_Z.coeff k =
      (if k = 0 then -3 else 0) - 2 * (if k = 1 then 1 else 0) + 2 * (if k = 2 then 1 else 0) -
        2 * (if k = d then 1 else 0) + 2 * (if k = d + 1 then 1 else 0) +
        3 * (if k = d + 2 then 1 else 0) := fun k ↦ by
    rw [hB_exp]; simp only [coeff_add, coeff_sub, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
    split_ifs <;> omega
  have hB_c0 : B_Z.coeff 0 = -3 := by rw [hB_coeff]; split_ifs <;> first | omega | norm_num at *
  have hB_c1 : B_Z.coeff 1 = -2 := by rw [hB_coeff]; split_ifs <;> first | omega | norm_num at *
  have hB_cd1 : B_Z.coeff (d + 1) = 2 := by
    rw [hB_coeff]; split_ifs <;> first | omega | norm_num at *
  have hB_cd2 : B_Z.coeff (d + 2) = 3 := by
    rw [hB_coeff]; split_ifs <;> first | omega | norm_num at *
  have hB_deg : B_Z.natDegree = d + 2 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
      (by rw [hB_cd2]; norm_num)
    rw [hB_coeff]; split_ifs <;> omega
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hBQ; rw [hBQ] at hB_c0; norm_num at hB_c0
  have hQ_deg : Q.natDegree = 2 := by
    have hmul_deg := natDegree_mul hmon.ne_zero hQ_ne
    rw [← hBQ, hB_deg, hdeg] at hmul_deg; omega
  have hP0 : P.coeff 0 = 1 := hrec.coeff_zero_eq_one hmon
  have hQ0 : Q.coeff 0 = -3 := by
    have hc0 := congrArg (fun q : ℤ[X] ↦ q.coeff 0) hBQ
    rw [hB_c0, mul_coeff_zero, hP0, one_mul] at hc0; exact hc0.symm
  have hQ2 : Q.coeff 2 = 3 := by
    have hlc := congrArg leadingCoeff hBQ
    have hB_lc : B_Z.leadingCoeff = 3 := by rw [leadingCoeff, hB_deg, hB_cd2]
    rw [hB_lc, leadingCoeff_mul, hmon.leadingCoeff, one_mul, leadingCoeff, hQ_deg] at hlc
    exact hlc.symm
  let b : ℤ := Q.coeff 1
  have hQ_eq : Q = C 3 * X ^ 2 + C b * X - C 3 := by
    ext k; simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases k with _ | _ | _ | k
    · simp [hQ0]
    · simp [b]
    · simp [hQ2]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < k + 3)]; simp
  have hBQ_exp : B_Z = C 3 * (X ^ 2 * P) + C b * (X * P) - C 3 * P := by rw [hBQ, hQ_eq]; ring
  have heq1 : -2 = b - 3 * P.coeff 1 := by
    have hc1 := congrArg (fun q : ℤ[X] ↦ q.coeff 1) hBQ_exp
    rw [hB_c1, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      show (2 : ℕ) = 1 + 1 from rfl, pow_add, pow_one, mul_assoc, coeff_X_mul, coeff_X_mul_zero,
      coeff_X_mul, hP0] at hc1
    linarith
  have hPsym : P.coeff (d - 1) = P.coeff 1 := (hdeg ▸ hrec.coeff_symm (j := 1) (by omega)).symm
  have heqd1 : 2 = 3 * P.coeff 1 + b := by
    have hcd1 := congrArg (fun q : ℤ[X] ↦ q.coeff (d + 1)) hBQ_exp
    have hP_cd : P.coeff d = 1 := hdeg ▸ hmon.coeff_natDegree
    have hP_cd1 : P.coeff (d + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hX2P : (X ^ 2 * P).coeff (d + 1) = P.coeff (d - 1) := by
      rw [show d + 1 = (d - 1) + 2 by omega, mul_comm, coeff_mul_X_pow]
    rw [hB_cd1, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      hX2P, coeff_X_mul P d, hPsym, hP_cd, hP_cd1] at hcd1
    linarith
  omega

/-- **Theorem 7.1 (`d ≥ 4` bound)** (lines 1656–1714): for every monic
irreducible reciprocal non-cyclotomic polynomial $P \in \mathbb{Z}[X]$ of even degree $d \ge 4$
satisfying $a_j \equiv 2 \pmod 5$ for even $1 \le j \le d - 1$ and $a_i \equiv -1 \pmod 5$ for odd
$1 \le i \le d - 1$,
$$M(P) \ge \left(\frac{976}{975}\right)^{d / (2 d + 4)}.$$ -/
theorem mahlerMeasure_ge_of_mod_five_alt_deg_ge_four {d : ℕ} (hd : 4 ≤ d) (heven : Even d)
    {P : ℤ[X]} (hmon : P.Monic) (hirr : Irreducible P) (hrec : IsReciprocal P)
    (hdeg : P.natDegree = d) (hnc : HasNoCyclotomicFactors P)
    (heven_mod : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → Even j → P.coeff j ≡ 2 [ZMOD 5])
    (hodd_mod : ∀ i : ℕ, 1 ≤ i → i ≤ d - 1 → Odd i → P.coeff i ≡ -1 [ZMOD 5]) :
    ((976 : ℝ) / 975) ^ ((d : ℝ) / (2 * (d : ℝ) + 4)) ≤
      (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨k, hk_eq⟩ := heven
  have hd_eq : d = 2 * k := by omega
  have hk2 : 2 ≤ k := by omega
  let R : ℤ[X] := twoClassFamilyPoly k (-1) 2
  have hc0 : P.coeff 0 = 1 := hrec.coeff_zero_eq_one hmon
  have hP_top : P.coeff (2 * k) = 1 := by rw [← hd_eq, ← hdeg, hmon.coeff_natDegree]
  have hdvd : ∀ n : ℕ, (5 : ℤ) ∣ (P - R).coeff n := fun n ↦ by
    rw [coeff_sub]
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [hc0, coeff_twoClassFamilyPoly_zero (by omega) (-1) 2, sub_self]; exact dvd_zero 5
    rcases lt_trichotomy n (2 * k) with hlt | rfl | hgt
    · rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [show j + j = 2 * j by omega,
          coeff_twoClassFamilyPoly_even (by omega) (by omega) (-1) 2]
        exact (heven_mod (2 * j) (by omega) (by omega) ⟨j, by omega⟩).symm.dvd
      · rw [coeff_twoClassFamilyPoly_odd (by omega) (-1) 2]
        exact (hodd_mod (2 * j + 1) (by omega) (by omega) ⟨j, rfl⟩).symm.dvd
    · rw [hP_top, coeff_twoClassFamilyPoly_top (by omega) (-1) 2, sub_self]; exact dvd_zero 5
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_twoClassFamilyPoly_of_gt hgt (-1) 2, sub_self]; exact dvd_zero 5
  obtain ⟨S, hS⟩ := exists_C_mul_of_forall_dvd_coeff hdvd
  have hP_eq : P = R + C 5 * S := by linear_combination hS
  let A_Z : ℤ[X] := (1 - X + X ^ 2) * (1 - X ^ d)
  let B_Z : ℤ[X] := (-3 - 2 * X + 2 * X ^ 2) - X ^ d * (2 - 2 * X - 3 * X ^ 2)
  have hA_R : A_Z = (1 - X ^ 2) * R := by
    have hid := mul_X_sq_sub_one_twoClassFamilyPoly (by omega : 1 ≤ k) (-1) 2
    rw [show C (-1 : ℤ) = (-1 : ℤ[X]) by simp, show C ((2 : ℤ) - 1) = (1 : ℤ[X]) by norm_num]
      at hid
    calc A_Z = -(X ^ (2 * k) * (X ^ 2 + (-1) * X + 1) - (1 * X ^ 2 + (-1) * X + 1)) := by
          dsimp [A_Z]; rw [hd_eq]; ring
      _ = -((X ^ 2 - 1) * R) := by dsimp [R]; rw [hid]
      _ = (1 - X ^ 2) * R := by ring
  have hA_cong : A_Z = (1 - X ^ 2) * P + C 5 * (-(1 - X ^ 2) * S) := by rw [hA_R, hP_eq]; ring
  have hB_cong :
      B_Z = (2 * (1 - X ^ 2)) * P + C 5 * ((X ^ (d + 2) - 1) - 2 * (1 - X ^ 2) * S) := by
    have hBA : B_Z - 2 * A_Z = C 5 * (X ^ (d + 2) - 1) := by
      dsimp [A_Z, B_Z]; simp only [map_ofNat]; ring
    linear_combination hBA + 2 * hA_cong
  have hdvd_A : (5 : ℤ) ^ d ∣ P.resultant A_Z :=
    hdeg ▸ Polynomial.pow_dvd_resultant_of_sub_eq_mul hmon 5 hA_cong
  have hdvd_B : (5 : ℤ) ^ d ∣ P.resultant B_Z :=
    hdeg ▸ Polynomial.pow_dvd_resultant_of_sub_eq_mul hmon 5 hB_cong
  have hne_A : P.resultant A_Z ≠ 0 := resultant_auxAlt5A_ne_zero (by omega) hmon hnc
  have hne_B : P.resultant B_Z ≠ 0 := resultant_auxAlt5B_ne_zero hd hmon hirr hrec hdeg
  have hAZ_ne : A_Z ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : ℤ[X] ↦ q.coeff 0) h0
    dsimp [A_Z] at hc; rw [mul_coeff_zero] at hc
    simp only [coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow] at hc
    split_ifs at hc <;> omega
  have hBZ_ne : B_Z ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : ℤ[X] ↦ q.eval 0) h0
    simp [B_Z, show d ≠ 0 by omega] at hc
  have hres_AB_ne : P.resultant (A_Z * B_Z) ≠ 0 := by
    rw [resultant_mul_right_int P hAZ_ne hBZ_ne]; exact mul_ne_zero hne_A hne_B
  have hdvd_AB : (25 : ℤ) ^ d ∣ P.resultant (A_Z * B_Z) := by
    rw [show (25 : ℤ) ^ d = (5 : ℤ) ^ d * (5 : ℤ) ^ d by rw [← mul_pow]; norm_num,
      resultant_mul_right_int P hAZ_ne hBZ_ne]
    exact mul_dvd_mul hdvd_A hdvd_B
  have hmap_AB : (A_Z * B_Z).map (Int.castRingHom ℂ) = auxAlt5A d * auxAlt5B d := by
    dsimp [A_Z, B_Z]; rw [auxAlt5A_def, auxAlt5B_def]; simp
  have hdeg_AB : (auxAlt5A d * auxAlt5B d).natDegree = 2 * d + 4 := by
    have hA_deg := natDegree_auxAlt5A (by omega : 1 ≤ d)
    have hB_deg := natDegree_auxAlt5B d
    rw [natDegree_mul (fun h ↦ by simp [h] at hA_deg) (fun h ↦ by simp [h] at hB_deg),
      hA_deg, hB_deg]; omega
  set MP : ℝ := (P.map (Int.castRingHom ℂ)).mahlerMeasure
  have hMP_nn : 0 ≤ MP := Polynomial.mahlerMeasure_nonneg _
  have hineq : (25 : ℝ) ^ d ≤ (25 * (975 / 976 : ℝ)) ^ d * MP ^ (2 * d + 4) := by
    calc (25 : ℝ) ^ d
        ≤ |(P.resultant (A_Z * B_Z) : ℝ)| := by
          exact_mod_cast int_le_abs_of_dvd_ne_zero hdvd_AB hres_AB_ne
      _ = ‖(P.map (Int.castRingHom ℂ)).resultant ((A_Z * B_Z).map (Int.castRingHom ℂ))‖ :=
          (norm_resultant_map_int_eq_abs P (A_Z * B_Z)).symm
      _ = ‖(P.map (Int.castRingHom ℂ)).resultant (auxAlt5A d * auxAlt5B d)‖ := by rw [hmap_AB]
      _ ≤ (auxAlt5A d * auxAlt5B d).circleSupNorm ^ P.natDegree *
            MP ^ (auxAlt5A d * auxAlt5B d).natDegree :=
          Polynomial.norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow hmon _
      _ = (auxAlt5A d * auxAlt5B d).circleSupNorm ^ d * MP ^ (2 * d + 4) := by rw [hdeg, hdeg_AB]
      _ ≤ (25 * (975 / 976 : ℝ)) ^ d * MP ^ (2 * d + 4) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (circleSupNorm_nonneg _) (circleSupNorm_auxAlt5A_mul_B_le d).1 d)
            (pow_nonneg hMP_nn _)
  have hpow_ge : ((976 : ℝ) / 975) ^ d ≤ MP ^ (2 * d + 4) := by
    rw [mul_pow] at hineq
    have h25_pos : (0 : ℝ) < (25 : ℝ) ^ d := by positivity
    have h1 : 1 ≤ (975 / 976 : ℝ) ^ d * MP ^ (2 * d + 4) :=
      le_of_mul_le_mul_left (by linarith) h25_pos
    have hinv := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((976 : ℝ) / 975) ^ d)
    have hcancel : ((976 : ℝ) / 975) ^ d * (975 / 976 : ℝ) ^ d = 1 := by
      rw [← mul_pow]; norm_num
    rwa [mul_one, ← mul_assoc, hcancel, one_mul] at hinv
  have hexp_pos : (0 : ℝ) < 2 * (d : ℝ) + 4 := by positivity
  have hrpow := Real.rpow_le_rpow (by positivity) hpow_ge (inv_nonneg.mpr hexp_pos.le)
  have hlhs : (((976 : ℝ) / 975) ^ d) ^ ((2 * (d : ℝ) + 4)⁻¹) =
      ((976 : ℝ) / 975) ^ ((d : ℝ) / (2 * (d : ℝ) + 4)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← div_eq_mul_inv]
  have hrhs : (MP ^ (2 * d + 4)) ^ ((2 * (d : ℝ) + 4)⁻¹) = MP := by
    rw [← Real.rpow_natCast, show ((2 * d + 4 : ℕ) : ℝ) = 2 * (d : ℝ) + 4 by push_cast; ring,
      ← Real.rpow_mul hMP_nn, mul_inv_cancel₀ hexp_pos.ne', Real.rpow_one]
  rwa [hlhs, hrhs] at hrpow

/-- **Theorem 7.1** (lines 1651–1728): for every monic irreducible reciprocal
non-cyclotomic polynomial $P \in \mathbb{Z}[X]$ of even degree $d \ge 2$ satisfying
$a_j \equiv 2 \pmod 5$ for even $1 \le j \le d - 1$ and $a_i \equiv -1 \pmod 5$ for odd
$1 \le i \le d - 1$,
$$M(P) \ge \left(\frac{976}{975}\right)^{1 / 3} > 1.$$ -/
theorem mahlerMeasure_ge_of_mod_five_alt {d : ℕ} (hd : 2 ≤ d) (heven : Even d)
    {P : ℤ[X]} (hmon : P.Monic) (hirr : Irreducible P) (hrec : IsReciprocal P)
    (hdeg : P.natDegree = d) (hnc : HasNoCyclotomicFactors P)
    (heven_mod : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → Even j → P.coeff j ≡ 2 [ZMOD 5])
    (hodd_mod : ∀ i : ℕ, 1 ≤ i → i ≤ d - 1 → Odd i → P.coeff i ≡ -1 [ZMOD 5]) :
    1 < ((976 : ℝ) / 975) ^ (1 / 3 : ℝ) ∧
      ((976 : ℝ) / 975) ^ (1 / 3 : ℝ) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  refine ⟨Real.one_lt_rpow (by norm_num) (by norm_num), ?_⟩
  obtain ⟨k, hk_eq⟩ := heven
  rcases eq_or_lt_of_le (by omega : 1 ≤ k) with rfl | hk_gt
  · have hd2 : d = 2 := by omega
    subst hd2
    have hP_quad := eq_quadratic_of_monic_reciprocal_natDegree_two hmon hrec hdeg
    let a₁ : ℤ := P.coeff 1
    have hnc_quad : HasNoCyclotomicFactors (X ^ 2 + C a₁ * X + 1) := by rwa [← hP_quad]
    have habs3 : 3 ≤ |a₁| := three_le_abs_of_quadratic_hasNoCyclotomicFactors hnc_quad
    have hmod1 : a₁ ≡ -1 [ZMOD 5] := hodd_mod 1 le_rfl le_rfl ⟨0, rfl⟩
    have habs4 : 4 ≤ |a₁| := by
      obtain ⟨t, ht⟩ := hmod1.symm.dvd
      have ha₁_eq : a₁ = -1 + 5 * t := by linarith
      rcases eq_or_ne t 0 with rfl | ht0
      · simp [ha₁_eq] at habs3
      · rw [ha₁_eq]
        rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
    have hM_quad : 2 + Real.sqrt 3 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
      rw [hP_quad, mahlerMeasure_quadratic_of_two_le_abs (a := a₁) (by omega)]
      have ha_real : (4 : ℝ) ≤ |(a₁ : ℝ)| := by exact_mod_cast habs4
      have hsq : (16 : ℝ) ≤ (a₁ : ℝ) ^ 2 := by nlinarith [sq_abs (a₁ : ℝ)]
      have h12 : (2 * Real.sqrt 3) ^ 2 ≤ (a₁ : ℝ) ^ 2 - 4 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
      have hsqrt : 2 * Real.sqrt 3 ≤ Real.sqrt ((a₁ : ℝ) ^ 2 - 4) :=
        (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h12)
      linarith
    have hle2 : ((976 : ℝ) / 975) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc ((976 : ℝ) / 975) ^ (1 / 3 : ℝ)
          ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact (by linarith [Real.sqrt_nonneg 3] :
      ((976 : ℝ) / 975) ^ (1 / 3 : ℝ) ≤ 2 + Real.sqrt 3).trans hM_quad
  · have hd4 : 4 ≤ d := by omega
    have hM4 := mahlerMeasure_ge_of_mod_five_alt_deg_ge_four hd4 ⟨k, hk_eq⟩ hmon hirr hrec hdeg
      hnc heven_mod hodd_mod
    have hexp_ge : (1 / 3 : ℝ) ≤ (d : ℝ) / (2 * (d : ℝ) + 4) := by
      have hd_real : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge).trans hM4

/-- Explicit lower bound for every $P \in \mathscr{P}_{5, 4, 2}$ from Theorem 7.1 and Theorem 1.3
(line 213). -/
theorem twoResidueClass_five_four_two_mahlerMeasure_ge {P : ℤ[X]}
    (hP : P ∈ twoResidueClass 5 4 2) :
    ((976 : ℝ) / 975) ^ (1 / 3 : ℝ) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨d, hd1, hPd⟩ := mem_twoResidueClass_iff.mp hP
  obtain ⟨hP_class, hdeg, hodd, heven⟩ := mem_twoResidueClassDeg_iff.mp hPd
  obtain ⟨hmon, hirr, hrec, _, _⟩ := mem_classP_iff.mp hP_class
  refine (mahlerMeasure_ge_of_mod_five_alt (d := 2 * d) (by omega) ⟨d, by omega⟩ hmon hirr hrec
    hdeg (hasNoCyclotomicFactors_of_mem_classP hP_class) ?_ ?_).2
  · intro j hj1 hj2 ⟨t, ht⟩
    rw [show j = 2 * t by omega]; exact heven t (by omega) (by omega)
  · intro i hi1 hi2 ⟨t, ht⟩
    rw [ht]; exact (hodd t (by omega)).trans (by decide : (4 : ℤ) ≡ -1 [ZMOD 5])

/-! ### Part 2: Section 8a — Comparison polynomials and Lemma 8.1 -/

/-- Auxiliary monic quadratic $G_{A, E}(X) = X^2 + A X + E \in \mathbb{Z}[X]$ from Section 8
(`Piyush-Thanga-corrected.tex`, line 1738). -/
noncomputable def quadG (A E : ℤ) : ℤ[X] := X ^ 2 + C A * X + C E

/-- Unfolding equation for `quadG`. -/
theorem quadG_def (A E : ℤ) : quadG A E = X ^ 2 + C A * X + C E := by rfl

/-- Reciprocal companion $G_{A, E}^*(X) = 1 + A X + E X^2 \in \mathbb{Z}[X]$ from Section 8
(`Piyush-Thanga-corrected.tex`, line 1738). -/
noncomputable def quadGRev (A E : ℤ) : ℤ[X] := 1 + C A * X + C E * X ^ 2

/-- Unfolding equation for `quadGRev`. -/
theorem quadGRev_def (A E : ℤ) : quadGRev A E = 1 + C A * X + C E * X ^ 2 := by rfl

/-- Two-residue comparison polynomial
$$Q_{d, A, E}(X) = X^{2 d} + 1 + A \sum_{j=0}^{d-1} X^{2 j + 1} +
  (E + 1) \sum_{j=1}^{d-1} X^{2 j} \in \mathbb{Z}[X]$$
from Section 8 (`Piyush-Thanga-corrected.tex`, line 1742). -/
noncomputable def altComparisonPoly (d : ℕ) (A E : ℤ) : ℤ[X] :=
  X ^ (2 * d) + 1 + C A * (∑ j ∈ Finset.range d, X ^ (2 * j + 1)) +
    C (E + 1) * (∑ j ∈ Finset.Icc 1 (d - 1), X ^ (2 * j))

/-- Unfolding equation for `altComparisonPoly`. -/
theorem altComparisonPoly_def (d : ℕ) (A E : ℤ) :
    altComparisonPoly d A E =
      X ^ (2 * d) + 1 + C A * (∑ j ∈ Finset.range d, X ^ (2 * j + 1)) +
        C (E + 1) * (∑ j ∈ Finset.Icc 1 (d - 1), X ^ (2 * j)) := by
  rfl

/-- Bridge identifying `altComparisonPoly d A E` with `twoClassFamilyPoly d A (E + 1)`. -/
theorem altComparisonPoly_eq_twoClassFamilyPoly (d : ℕ) (A E : ℤ) :
    altComparisonPoly d A E = twoClassFamilyPoly d A (E + 1) := by
  rw [altComparisonPoly_def, twoClassFamilyPoly_def]; ring

/-- **Sparse telescoping identity `(eq1000)`** (`Piyush-Thanga-corrected.tex`, line 1761): for
every $d \ge 1$ and $A, E \in \mathbb{Z}$,
$$(X^2 - 1) Q_{d, A, E}(X) = X^{2 d} G_{A, E}(X) - G_{A, E}^*(X).$$ -/
theorem mul_X_sq_sub_one_altComparisonPoly {d : ℕ} (hd : 1 ≤ d) (A E : ℤ) :
    (X ^ 2 - 1) * altComparisonPoly d A E = X ^ (2 * d) * quadG A E - quadGRev A E := by
  rw [altComparisonPoly_eq_twoClassFamilyPoly, mul_X_sq_sub_one_twoClassFamilyPoly hd,
    quadG_def, quadGRev_def, add_sub_cancel_right]; ring

private lemma mahlerMeasure_quadG_le_sqrt (A E : ℤ) :
    ((quadG A E).map (Int.castRingHom ℂ)).mahlerMeasure ≤
      Real.sqrt (1 + (A : ℝ) ^ 2 + (E : ℝ) ^ 2) := by
  let p : ℂ[X] := (quadG A E).map (Int.castRingHom ℂ)
  have hp_eq : p = X ^ 2 + C (A : ℂ) * X + C (E : ℂ) := by dsimp [p]; rw [quadG_def]; simp
  have hdeg_le : p.natDegree ≤ 2 := by
    rw [hp_eq]; refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_add_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ X).trans (by simp)))
  have hsub : p.support ⊆ Finset.range 3 := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp i hi).trans hdeg_le))
  have hsum_le : ∑ i ∈ p.support, ‖p.coeff i‖ ^ 2 ≤ 1 + (A : ℝ) ^ 2 + (E : ℝ) ^ 2 := by
    calc ∑ i ∈ p.support, ‖p.coeff i‖ ^ 2
        ≤ ∑ i ∈ Finset.range 3, ‖p.coeff i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      _ = ‖p.coeff 0‖ ^ 2 + ‖p.coeff 1‖ ^ 2 + ‖p.coeff 2‖ ^ 2 := by simp [Finset.sum_range_succ]
      _ = 1 + (A : ℝ) ^ 2 + (E : ℝ) ^ 2 := by
          rw [hp_eq]; simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
          norm_num [Complex.norm_intCast]; ring
  exact (Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff p).trans (Real.sqrt_le_sqrt hsum_le)

private def shiftCoord (m : ℕ) (u : ℤ) : ℤ :=
  if 0 < u then u - (m : ℤ) else u + (m : ℤ)

/-- Explicit finite set $\mathcal{S} = \mathrm{candidatePairs}(m, a, b)$ of at most two integer
pairs $(A, E)$ constructed in Lemma 8.1 (lines 1779–1806). -/
def candidatePairs (m : ℕ) (a b : ℤ) : Finset (ℤ × ℤ) :=
  let A₀ : ℤ := minModRep m (a + 1)
  let E₀ : ℤ := minModRep m b
  if A₀ = 0 ∧ E₀ = 0 then
    {(0, 0)}
  else if |E₀| ≤ |A₀| then
    {(A₀, E₀), (shiftCoord m A₀, E₀)}
  else
    {(A₀, E₀), (A₀, shiftCoord m E₀)}

/-- `candidatePairs m a b` has cardinality at most $2$. -/
theorem card_candidatePairs_le_two (m : ℕ) (a b : ℤ) :
    (candidatePairs m a b).card ≤ 2 := by
  dsimp [candidatePairs]
  split_ifs
  · simp
  · exact Finset.card_le_two
  · exact Finset.card_le_two

private lemma shiftCoord_spec {m : ℕ} (hm : 3 ≤ m) {u v : ℤ}
    (hu_le : 2 * |u| ≤ (m : ℤ)) (hv_u : |v| ≤ |u|) (hu_ne : u ≠ 0) :
    shiftCoord m u ≠ u ∧ shiftCoord m u ≡ u [ZMOD (m : ℤ)] ∧
      1 + (shiftCoord m u) ^ 2 + v ^ 2 < (m : ℤ) ^ 2 := by
  have hm_int : (3 : ℤ) ≤ (m : ℤ) := by omega
  have hu1 : 1 ≤ |u| := Int.one_le_abs hu_ne
  have hv0 : 0 ≤ |v| := abs_nonneg v
  dsimp [shiftCoord]
  split_ifs with hu_pos
  · have habs_u : |u| = u := abs_of_pos hu_pos
    have hsq : (u - (m : ℤ)) ^ 2 = ((m : ℤ) - |u|) ^ 2 := by rw [habs_u]; ring
    refine ⟨by omega, Int.modEq_iff_dvd.mpr ⟨1, by ring⟩, ?_⟩
    rw [hsq, ← sq_abs v]; nlinarith
  · have hu_neg : u < 0 := lt_of_le_of_ne (not_lt.mp hu_pos) hu_ne
    have habs_u : |u| = -u := abs_of_neg hu_neg
    have hsq : (u + (m : ℤ)) ^ 2 = ((m : ℤ) - |u|) ^ 2 := by rw [habs_u]; ring
    refine ⟨by omega, Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩, ?_⟩
    rw [hsq, ← sq_abs v]; nlinarith

/-- Every pair $(A, E) \in \mathrm{candidatePairs}(m, a, b)$ ($m \ge 3$) satisfies
$A \equiv a \pmod m$, $E \equiv b - 1 \pmod m$, and $M(X^2 + A X + E) < m$. -/
theorem mem_candidatePairs_spec {m : ℕ} (hm : 3 ≤ m) {a b A E : ℤ}
    (hmem : (A, E) ∈ candidatePairs m a b) :
    A ≡ a [ZMOD (m : ℤ)] ∧ E ≡ b - 1 [ZMOD (m : ℤ)] ∧
      ((quadG A E).map (Int.castRingHom ℂ)).mahlerMeasure < (m : ℝ) := by
  set A₀ : ℤ := minModRep m (a + 1)
  set E₀ : ℤ := minModRep m b
  have hA₀_mod : A₀ ≡ a [ZMOD (m : ℤ)] := by simpa [A₀] using minModRep_modEq m (a + 1)
  have hE₀_mod : E₀ ≡ b - 1 [ZMOD (m : ℤ)] := minModRep_modEq m b
  have hA₀_abs : 2 * |A₀| ≤ (m : ℤ) := by
    have h := two_mul_minModDist_le (m := m) (by omega) (a + 1)
    rw [minModDist_def] at h
    have hc : ((minModRep m (a + 1)).natAbs : ℤ) = |A₀| := Int.natCast_natAbs A₀
    omega
  have hE₀_abs : 2 * |E₀| ≤ (m : ℤ) := by
    have h := two_mul_minModDist_le (m := m) (by omega) b
    rw [minModDist_def] at h
    have hc : ((minModRep m b).natAbs : ℤ) = |E₀| := Int.natCast_natAbs E₀
    omega
  have hlt_of_sq {X Y : ℤ} (hsq : 1 + X ^ 2 + Y ^ 2 < (m : ℤ) ^ 2) :
      ((quadG X Y).map (Int.castRingHom ℂ)).mahlerMeasure < (m : ℝ) := by
    have hsq_real : 1 + (X : ℝ) ^ 2 + (Y : ℝ) ^ 2 < (m : ℝ) ^ 2 := by exact_mod_cast hsq
    exact (mahlerMeasure_quadG_le_sqrt X Y).trans_lt
      ((Real.sqrt_lt_sqrt (by positivity) hsq_real).trans_eq (Real.sqrt_sq (by positivity)))
  have h0_sq : 1 + A₀ ^ 2 + E₀ ^ 2 < (m : ℤ) ^ 2 := by
    have hm3 : (3 : ℤ) ≤ (m : ℤ) := by omega
    nlinarith [sq_abs A₀, sq_abs E₀, abs_nonneg A₀, abs_nonneg E₀]
  change (A, E) ∈ (if A₀ = 0 ∧ E₀ = 0 then {(0, 0)}
    else if |E₀| ≤ |A₀| then {(A₀, E₀), (shiftCoord m A₀, E₀)}
    else {(A₀, E₀), (A₀, shiftCoord m E₀)}) at hmem
  split_ifs at hmem with hzero hEA
  · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨hzero.1 ▸ hA₀_mod, hzero.2 ▸ hE₀_mod,
      hlt_of_sq (by rw [hzero.1, hzero.2] at h0_sq; exact h0_sq)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hA₀_mod, hE₀_mod, hlt_of_sq h0_sq⟩
    · have hA₀_ne : A₀ ≠ 0 :=
        fun h0 ↦ hzero ⟨h0, abs_nonpos_iff.mp (by rwa [h0, abs_zero] at hEA)⟩
      obtain ⟨_, hmod1, hsq1⟩ := shiftCoord_spec hm hA₀_abs hEA hA₀_ne
      exact ⟨hmod1.trans hA₀_mod, hE₀_mod, hlt_of_sq hsq1⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hA₀_mod, hE₀_mod, hlt_of_sq h0_sq⟩
    · have hltEA : |A₀| < |E₀| := not_le.mp hEA
      have hE₀_ne : E₀ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hltEA; linarith [abs_nonneg A₀]
      obtain ⟨_, hmod1, hsq1⟩ := shiftCoord_spec hm hE₀_abs hltEA.le hE₀_ne
      exact ⟨hA₀_mod, hmod1.trans hE₀_mod, hlt_of_sq (by linarith)⟩

private lemma exists_rem_altComparisonPoly {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) {a b A E : ℤ}
    {P : ℤ[X]} (hPd : P ∈ twoResidueClassDeg m a b d)
    (hA : A ≡ a [ZMOD (m : ℤ)]) (hE : E ≡ b - 1 [ZMOD (m : ℤ)]) :
    ∃ H : ℤ[X], P = altComparisonPoly d A E + C (m : ℤ) * H ∧
      (H ≠ 0 → H.natDegree < 2 * d) ∧ (H = 0 ↔ P = altComparisonPoly d A E) := by
  obtain ⟨hP_class, hdeg, hodd, heven⟩ := mem_twoResidueClassDeg_iff.mp hPd
  obtain ⟨hmon, _, hrec, _, _⟩ := mem_classP_iff.mp hP_class
  have hc0 : P.coeff 0 = 1 := hrec.coeff_zero_eq_one hmon
  have hP_top : P.coeff (2 * d) = 1 := hdeg ▸ hmon.coeff_natDegree
  have hE1 : E + 1 ≡ b [ZMOD (m : ℤ)] := by simpa using hE.add_right 1
  have hdvd : ∀ k : ℕ, (m : ℤ) ∣ (P - altComparisonPoly d A E).coeff k := fun k ↦ by
    rw [coeff_sub, altComparisonPoly_eq_twoClassFamilyPoly]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [hc0, coeff_twoClassFamilyPoly_zero hd A (E + 1), sub_self]; exact dvd_zero _
    rcases lt_trichotomy k (2 * d) with hlt | rfl | hgt
    · rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [show j + j = 2 * j by omega,
          coeff_twoClassFamilyPoly_even (by omega) (by omega) A (E + 1)]
        exact ((heven j (by omega) (by omega)).trans hE1.symm).symm.dvd
      · rw [coeff_twoClassFamilyPoly_odd (by omega) A (E + 1)]
        exact ((hodd j (by omega)).trans hA.symm).symm.dvd
    · rw [hP_top, coeff_twoClassFamilyPoly_top hd A (E + 1), sub_self]; exact dvd_zero _
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt),
        coeff_twoClassFamilyPoly_of_gt hgt A (E + 1), sub_self]; exact dvd_zero _
  obtain ⟨H, hH⟩ := exists_C_mul_of_forall_dvd_coeff hdvd
  have hP_eq : P = altComparisonPoly d A E + C (m : ℤ) * H := by linear_combination hH
  have hm_ne : C (m : ℤ) ≠ 0 := C_ne_zero.mpr (by omega)
  refine ⟨H, hP_eq, fun hH_ne ↦ ?_, ?_⟩
  · have hdeg_mH : (C (m : ℤ) * H).natDegree = H.natDegree := by
      rw [natDegree_mul hm_ne hH_ne, natDegree_C, zero_add]
    rw [← hdeg_mH, ← hH]
    refine (natDegree_lt_iff_degree_lt (by rw [hH]; exact mul_ne_zero hm_ne hH_ne)).mpr ?_
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_sub, altComparisonPoly_eq_twoClassFamilyPoly]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · rw [hP_top, coeff_twoClassFamilyPoly_top hd A (E + 1), sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt),
        coeff_twoClassFamilyPoly_of_gt hgt A (E + 1), sub_self]
  · refine ⟨fun h0 ↦ by rw [hP_eq, h0, mul_zero, add_zero], fun heq ↦ ?_⟩
    have hmH0 : C (m : ℤ) * H = 0 := by linear_combination hP_eq.symm + heq
    exact (mul_eq_zero.mp hmH0).resolve_left hm_ne

/-- Uniform finite-candidate-set refinement of Lemma 8.1: for every
$m \ge 3$, $d \ge 2$, and $P \in \mathscr{P}_{m, a, b}(d)$, there exists a pair
$(A, E) \in \mathrm{candidatePairs}(m, a, b)$ whose remainder polynomial $H \ne 0$ satisfies
$\deg H < 2 d$ and $P = Q_{d, A, E} + m H$. -/
theorem exists_mem_candidatePairs_nonzero_rem {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d)
    {a b : ℤ} {P : ℤ[X]} (hPd : P ∈ twoResidueClassDeg m a b d) :
    ∃ p ∈ candidatePairs m a b, ∃ H : ℤ[X],
      H ≠ 0 ∧ H.natDegree < 2 * d ∧ P = altComparisonPoly d p.1 p.2 + C (m : ℤ) * H := by
  set A₀ : ℤ := minModRep m (a + 1)
  set E₀ : ℤ := minModRep m b
  have hd1 : 1 ≤ d := by omega
  have hm1 : 1 ≤ m := by omega
  by_cases hzero : A₀ = 0 ∧ E₀ = 0
  · have hmem0 : ((0 : ℤ), (0 : ℤ)) ∈ candidatePairs m a b := by
      simp [candidatePairs, A₀, E₀, hzero.1, hzero.2]
    obtain ⟨h0A, h0E, _⟩ := mem_candidatePairs_spec hm hmem0
    obtain ⟨H, hP_eq, hdegH, hH0_iff⟩ := exists_rem_altComparisonPoly hm1 hd1 hPd h0A h0E
    have hH_ne : H ≠ 0 := by
      intro hH0
      have hP00 : P = altComparisonPoly d 0 0 := hH0_iff.mp hH0
      obtain ⟨hP_class, hdegP, _, _⟩ := mem_twoResidueClassDeg_iff.mp hPd
      have hmon : P.Monic := (mem_classP_iff.mp hP_class).1
      have hnc := hasNoCyclotomicFactors_of_mem_classP hP_class
      have hid := mul_X_sq_sub_one_altComparisonPoly hd1 0 0
      rw [quadG_def, quadGRev_def] at hid
      have hid' : (X ^ (2 * d + 2) - 1 : ℤ[X]) = (X ^ 2 - 1) * P + C 0 * 0 := by
        rw [hP00, hid]; simp only [map_zero, zero_mul, add_zero]; ring
      have hdvd0 := Polynomial.pow_dvd_resultant_of_sub_eq_mul hmon 0 hid'
      rw [zero_pow (by omega : P.natDegree ≠ 0), zero_dvd_iff] at hdvd0
      exact Polynomial.resultant_X_pow_sub_one_ne_zero hmon
        (hasNoCyclotomicFactors_iff.mp hnc) (by omega : 0 < 2 * d + 2) hdvd0
    exact ⟨(0, 0), hmem0, H, hH_ne, hdegH hH_ne, hP_eq⟩
  · have htwo : ∃ p₁ p₂ : ℤ × ℤ, p₁ ≠ p₂ ∧
        p₁ ∈ candidatePairs m a b ∧ p₂ ∈ candidatePairs m a b := by
      by_cases hEA : |E₀| ≤ |A₀|
      · have hA₀_ne : A₀ ≠ 0 :=
          fun h0 ↦ hzero ⟨h0, abs_nonpos_iff.mp (by rwa [h0, abs_zero] at hEA)⟩
        have hne : shiftCoord m A₀ ≠ A₀ := by dsimp [shiftCoord]; split_ifs <;> omega
        refine ⟨(A₀, E₀), (shiftCoord m A₀, E₀), fun h ↦ hne (Prod.mk.inj h).1.symm, ?_, ?_⟩ <;>
          simp [candidatePairs, A₀, E₀, hzero, hEA]
      · have hltEA : |A₀| < |E₀| := not_le.mp hEA
        have hne : shiftCoord m E₀ ≠ E₀ := by dsimp [shiftCoord]; split_ifs <;> omega
        refine ⟨(A₀, E₀), (A₀, shiftCoord m E₀), fun h ↦ hne (Prod.mk.inj h).2.symm, ?_, ?_⟩ <;>
          simp [candidatePairs, A₀, E₀, hzero, hEA]
    obtain ⟨p₁, p₂, hp_ne, hp₁_mem, hp₂_mem⟩ := htwo
    obtain ⟨hA₁, hE₁, _⟩ := mem_candidatePairs_spec hm hp₁_mem
    obtain ⟨hA₂, hE₂, _⟩ := mem_candidatePairs_spec hm hp₂_mem
    obtain ⟨H₁, hP₁, hdeg₁, hiff₁⟩ := exists_rem_altComparisonPoly hm1 hd1 hPd hA₁ hE₁
    obtain ⟨H₂, hP₂, hdeg₂, hiff₂⟩ := exists_rem_altComparisonPoly hm1 hd1 hPd hA₂ hE₂
    rcases ne_or_eq H₁ 0 with hH₁ | rfl
    · exact ⟨p₁, hp₁_mem, H₁, hH₁, hdeg₁ hH₁, hP₁⟩
    · have hH₂ : H₂ ≠ 0 := by
        intro hH₂0
        have heq : altComparisonPoly d p₁.1 p₁.2 = altComparisonPoly d p₂.1 p₂.2 :=
          (hiff₁.mp rfl).symm.trans (hiff₂.mp hH₂0)
        rw [altComparisonPoly_eq_twoClassFamilyPoly,
          altComparisonPoly_eq_twoClassFamilyPoly] at heq
        have hc1 := congrArg (fun q : ℤ[X] ↦ q.coeff 1) heq
        rw [show (1 : ℕ) = 2 * 0 + 1 from rfl,
          coeff_twoClassFamilyPoly_odd (by omega) p₁.1 (p₁.2 + 1),
          coeff_twoClassFamilyPoly_odd (by omega) p₂.1 (p₂.2 + 1)] at hc1
        have hc2 := congrArg (fun q : ℤ[X] ↦ q.coeff 2) heq
        rw [show (2 : ℕ) = 2 * 1 from rfl,
          coeff_twoClassFamilyPoly_even le_rfl (by omega) p₁.1 (p₁.2 + 1),
          coeff_twoClassFamilyPoly_even le_rfl (by omega) p₂.1 (p₂.2 + 1)] at hc2
        exact hp_ne (Prod.ext hc1 (by omega))
      exact ⟨p₂, hp₂_mem, H₂, hH₂, hdeg₂ hH₂, hP₂⟩

/-- **Lemma 8.1** (lines 1765–1843): for every $m \ge 3$, $d \ge 2$, and
$P \in \mathscr{P}_{m, a, b}(d)$, there exists an integer pair $(A, E) \in \mathbb{Z}^2$ with
$A \equiv a \pmod m$, $E \equiv b - 1 \pmod m$, $M(X^2 + A X + E) < m$, and a nonzero polynomial
$H \in \mathbb{Z}[X]$ of degree $< 2 d$ satisfying $P = Q_{d, A, E} + m H$. -/
theorem exists_quadratic_mahler_lt_and_nonzero_rem {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d)
    {a b : ℤ} {P : ℤ[X]} (hPd : P ∈ twoResidueClassDeg m a b d) :
    ∃ A E : ℤ, A ≡ a [ZMOD (m : ℤ)] ∧ E ≡ b - 1 [ZMOD (m : ℤ)] ∧
      ((quadG A E).map (Int.castRingHom ℂ)).mahlerMeasure < (m : ℝ) ∧
      ∃ H : ℤ[X], H ≠ 0 ∧ H.natDegree < 2 * d ∧ P = altComparisonPoly d A E + C (m : ℤ) * H := by
  obtain ⟨⟨A, E⟩, hmem, H, hH_ne, hH_deg, hP_eq⟩ :=
    exists_mem_candidatePairs_nonzero_rem hm hd hPd
  obtain ⟨hA, hE, hM⟩ := mem_candidatePairs_spec hm hmem
  exact ⟨A, E, hA, hE, hM, H, hH_ne, hH_deg, hP_eq⟩

/-! ### Part 3: Section 8b — Two-variable slice identity & Theorem 1.3 -/

/-- Two-variable auxiliary polynomial $F(z, w) = w G_{A, E}(z) - G_{A, E}^*(z) \in
\mathbb{C}[X_0, X_1]$ (`Piyush-Thanga-corrected.tex`, line 1883). -/
noncomputable def twoVarAuxPoly (A E : ℤ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 1 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.C (A : ℂ) * MvPolynomial.X 0 +
      MvPolynomial.C (E : ℂ)) -
    (1 + MvPolynomial.C (A : ℂ) * MvPolynomial.X 0 +
      MvPolynomial.C (E : ℂ) * MvPolynomial.X 0 ^ 2)

/-- Pointwise evaluation formula for `twoVarAuxPoly A E` on `z : Fin 2 → ℂ`. -/
theorem eval_twoVarAuxPoly (A E : ℤ) (z : Fin 2 → ℂ) :
    MvPolynomial.eval z (twoVarAuxPoly A E) =
      z 1 * (((quadG A E).map (Int.castRingHom ℂ)).eval (z 0)) -
        ((quadGRev A E).map (Int.castRingHom ℂ)).eval (z 0) := by
  rw [twoVarAuxPoly, quadG_def, quadGRev_def]; simp

/-- `twoVarAuxPoly A E` is nonzero for every $(A, E) \in \mathbb{Z}^2$ (constant term $-1$). -/
theorem twoVarAuxPoly_ne_zero (A E : ℤ) : twoVarAuxPoly A E ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ℂ)) h0
  rw [eval_twoVarAuxPoly, map_zero, quadG_def, quadGRev_def] at hev; simp at hev

/-- **Two-variable Mahler-measure slice identity `(99991)`** (`Piyush-Thanga-corrected.tex`,
lines 1971–1985): for every $(A, E) \in \mathbb{Z}^2$,
$$m(w G_{A, E}(z) - G_{A, E}^*(z)) = \log M(G_{A, E}).$$ -/
theorem logMahlerMeasure_twoVarAuxPoly (A E : ℤ) :
    (twoVarAuxPoly A E).logMahlerMeasure =
      Real.log (((quadG A E).map (Int.castRingHom ℂ)).mahlerMeasure) := by
  let gC : ℂ[X] := (quadG A E).map (Int.castRingHom ℂ)
  let gRevC : ℂ[X] := (quadGRev A E).map (Int.castRingHom ℂ)
  have hgC_mon : gC.Monic := by
    dsimp [gC]; rw [quadG_def]
    have hmon : (X ^ 2 + C A * X + C E : ℤ[X]).Monic := by monicity!
    exact hmon.map (Int.castRingHom ℂ)
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let P' : MvPolynomial (Fin 2) ℂ := MvPolynomial.rename e (twoVarAuxPoly A E)
  have hP'_ne : P' ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.rename_injective _ e.injective)).mpr
      (twoVarAuxPoly_ne_zero A E)
  rw [← MvPolynomial.logMahlerMeasure_renameEquiv e (twoVarAuxPoly A E),
    MvPolynomial.logMahlerMeasure_eq_integral_finSuccEquiv hP'_ne]
  let Q₀ : MvPolynomial (Fin 1) ℂ := Polynomial.aeval (MvPolynomial.X 0) gC
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦
    hgC_mon.ne_zero (Polynomial.toMvPolynomial_injective (0 : Fin 1) (h0.trans (map_zero _).symm))
  have hQ₀_eval : ∀ θ' : UnitAddTorus (Fin 1),
      MvPolynomial.toUnitAddTorus (Fin 1) Q₀ θ' = gC.eval (fourier 1 (θ' 0)) := fun θ' ↦ by
    rw [MvPolynomial.toUnitAddTorus_apply]; dsimp [Q₀, gC]; rw [quadG_def]; simp
  have hslice_eq : ∀ θ' : UnitAddTorus (Fin 1),
      Polynomial.map (MvPolynomial.eval fun j ↦ fourier 1 (θ' j))
        (MvPolynomial.finSuccEquiv ℂ 1 P') =
      C (gC.eval (fourier 1 (θ' 0))) * X + C (-gRevC.eval (fourier 1 (θ' 0))) := fun θ' ↦ by
    have hP'_exp : P' = MvPolynomial.X 0 *
          (MvPolynomial.X (Fin.succ 0) ^ 2 +
            MvPolynomial.C (A : ℂ) * MvPolynomial.X (Fin.succ 0) + MvPolynomial.C (E : ℂ)) -
        (1 + MvPolynomial.C (A : ℂ) * MvPolynomial.X (Fin.succ 0) +
          MvPolynomial.C (E : ℂ) * MvPolynomial.X (Fin.succ 0) ^ 2) := by
      dsimp [P', twoVarAuxPoly, e]
      simp only [map_sub, map_mul, map_add, map_pow, map_one, MvPolynomial.rename_X,
        MvPolynomial.rename_C, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hfse : MvPolynomial.finSuccEquiv ℂ 1 P' =
        C (MvPolynomial.X 0 ^ 2 + MvPolynomial.C (A : ℂ) * MvPolynomial.X 0 +
            MvPolynomial.C (E : ℂ)) * X -
          C (1 + MvPolynomial.C (A : ℂ) * MvPolynomial.X 0 +
            MvPolynomial.C (E : ℂ) * MvPolynomial.X 0 ^ 2) := by
      rw [hP'_exp, MvPolynomial.finSuccEquiv_apply]
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_one,
        MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply,
        Fin.cases_zero, Fin.cases_succ, map_add, map_mul, map_pow, map_one]
      ring
    rw [hfse, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_X]
    have h1 : MvPolynomial.eval (fun j ↦ fourier 1 (θ' j))
          (MvPolynomial.X 0 ^ 2 + MvPolynomial.C (A : ℂ) * MvPolynomial.X 0 +
            MvPolynomial.C (E : ℂ)) =
        gC.eval (fourier 1 (θ' 0)) := by
      dsimp [gC]; rw [quadG_def]; simp
    have h2 : MvPolynomial.eval (fun j ↦ fourier 1 (θ' j))
          (1 + MvPolynomial.C (A : ℂ) * MvPolynomial.X 0 +
            MvPolynomial.C (E : ℂ) * MvPolynomial.X 0 ^ 2) =
        gRevC.eval (fourier 1 (θ' 0)) := by
      dsimp [gRevC]; rw [quadGRev_def]; simp
    rw [h1, h2, map_neg]
    ring
  have hnorm_symm : ∀ z : ℂ, ‖z‖ = 1 → ‖gRevC.eval z‖ = ‖gC.eval z‖ := fun z hz ↦ by
    have hzz : z * star z = 1 := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', hz, Complex.ofReal_one, one_pow]
    have hid : gRevC.eval z = z ^ 2 * star (gC.eval z) := by
      have hg_eval : gC.eval z = z ^ 2 + (A : ℂ) * z + (E : ℂ) := by
        dsimp [gC]; rw [quadG_def]; simp
      have hgRev_eval : gRevC.eval z = 1 + (A : ℂ) * z + (E : ℂ) * z ^ 2 := by
        dsimp [gRevC]; rw [quadGRev_def]; simp
      have hstar_g : star (gC.eval z) = star z ^ 2 + (A : ℂ) * star z + (E : ℂ) := by
        rw [hg_eval, star_add, star_add, star_pow, star_mul', star_intCast, star_intCast]
      rw [hgRev_eval, hstar_g]
      have h2 : z ^ 2 * (star z ^ 2 + (A : ℂ) * star z + (E : ℂ)) =
          (z * star z) ^ 2 + (A : ℂ) * z * (z * star z) + (E : ℂ) * z ^ 2 := by ring
      rw [h2, hzz]; ring
    rw [hid, norm_mul, norm_pow, hz, one_pow, one_mul, norm_star]
  have hae : ∀ᵐ θ' : UnitAddTorus (Fin 1) ∂volume,
      (Polynomial.map (MvPolynomial.eval fun j ↦ fourier 1 (θ' j))
        (MvPolynomial.finSuccEquiv ℂ 1 P')).logMahlerMeasure =
      Real.log ‖MvPolynomial.toUnitAddTorus (Fin 1) Q₀ θ'‖ := by
    filter_upwards [compl_mem_ae_iff.mpr
      (MvPolynomial.volume_setOfPred_toUnitAddTorus_eq_zero hQ₀_ne)] with θ' hθ'
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hθ'
    rw [hQ₀_eval] at hθ' ⊢
    rw [hslice_eq θ', Polynomial.logMahlerMeasure_C_mul_X_add_C hθ']
    have hz1 : ‖(fourier 1 (θ' 0) : ℂ)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
    have hunit : ‖(gC.eval (fourier 1 (θ' 0)))⁻¹ * (-gRevC.eval (fourier 1 (θ' 0)))‖ = 1 := by
      rw [norm_mul, norm_inv, norm_neg, hnorm_symm _ hz1,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hθ')]
    rw [hunit, Real.posLog_one, add_zero]
  rw [integral_congr_ae hae, ← MvPolynomial.logMahlerMeasure_def,
    MvPolynomial.logMahlerMeasure_aeval_X (0 : Fin 1) gC,
    Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]

/-- Globally continuous truncated observable $\Psi_T(z, w)$ on $\mathbb{C}^2$ matching
$\max\{-T, \log|F(z, w)| - \log L - 2 \log^+|z| - \log^+|w|\}$ (`Piyush-Thanga-corrected.tex`,
lines 1907 and 1926). -/
noncomputable def truncPsi (A E : ℤ) (T : ℝ) (z : Fin 2 → ℂ) : ℝ :=
  let L : ℝ := 2 * (1 + |(A : ℝ)| + |(E : ℝ)|)
  let Mz : ℝ := L * max 1 ‖z 0‖ ^ 2 * max 1 ‖z 1‖
  Real.log (max (Real.exp (-T) * Mz) ‖MvPolynomial.eval z (twoVarAuxPoly A E)‖) - Real.log Mz

private lemma norm_eval_twoVarAuxPoly_le (A E : ℤ) (z : Fin 2 → ℂ) :
    ‖MvPolynomial.eval z (twoVarAuxPoly A E)‖ ≤
      2 * (1 + |(A : ℝ)| + |(E : ℝ)|) * max 1 ‖z 0‖ ^ 2 * max 1 ‖z 1‖ := by
  set m₀ : ℝ := max 1 ‖z 0‖
  set m₁ : ℝ := max 1 ‖z 1‖
  have hm₀_ge1 : 1 ≤ m₀ := le_max_left 1 _
  have hm₀_norm : ‖z 0‖ ≤ m₀ := le_max_right 1 _
  have hm₁_ge1 : 1 ≤ m₁ := le_max_left 1 _
  have hm₁_norm : ‖z 1‖ ≤ m₁ := le_max_right 1 _
  have hm₀_sq : ‖z 0‖ ^ 2 ≤ m₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm₀_norm 2
  have hm₀_lin : ‖z 0‖ ≤ m₀ ^ 2 := hm₀_norm.trans (by nlinarith)
  have hm₀_one : (1 : ℝ) ≤ m₀ ^ 2 := by nlinarith
  have hg1 : ‖((quadG A E).map (Int.castRingHom ℂ)).eval (z 0)‖ ≤
      (1 + |(A : ℝ)| + |(E : ℝ)|) * m₀ ^ 2 := by
    rw [quadG_def]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Int.coe_castRingHom, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    calc ‖z 0 ^ 2 + (A : ℂ) * z 0 + (E : ℂ)‖
        ≤ ‖z 0 ^ 2 + (A : ℂ) * z 0‖ + ‖(E : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖z 0 ^ 2‖ + ‖(A : ℂ) * z 0‖ + ‖(E : ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ = ‖z 0‖ ^ 2 + |(A : ℝ)| * ‖z 0‖ + |(E : ℝ)| := by simp [norm_pow, Complex.norm_intCast]
      _ ≤ (1 + |(A : ℝ)| + |(E : ℝ)|) * m₀ ^ 2 := by
          nlinarith [abs_nonneg (A : ℝ), abs_nonneg (E : ℝ)]
  have hg2 : ‖((quadGRev A E).map (Int.castRingHom ℂ)).eval (z 0)‖ ≤
      (1 + |(A : ℝ)| + |(E : ℝ)|) * m₀ ^ 2 := by
    rw [quadGRev_def]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
      Polynomial.map_C, Polynomial.map_X, Int.coe_castRingHom, eval_add, eval_mul, eval_pow,
      eval_one, eval_C, eval_X]
    calc ‖1 + (A : ℂ) * z 0 + (E : ℂ) * z 0 ^ 2‖
        ≤ ‖1 + (A : ℂ) * z 0‖ + ‖(E : ℂ) * z 0 ^ 2‖ := norm_add_le _ _
      _ ≤ ‖(1 : ℂ)‖ + ‖(A : ℂ) * z 0‖ + ‖(E : ℂ) * z 0 ^ 2‖ := by gcongr; exact norm_add_le _ _
      _ = 1 + |(A : ℝ)| * ‖z 0‖ + |(E : ℝ)| * ‖z 0‖ ^ 2 := by
          simp [norm_pow, Complex.norm_intCast]
      _ ≤ (1 + |(A : ℝ)| + |(E : ℝ)|) * m₀ ^ 2 := by
          nlinarith [abs_nonneg (A : ℝ), abs_nonneg (E : ℝ)]
  rw [eval_twoVarAuxPoly]
  have htri : ‖z 1 * ((quadG A E).map (Int.castRingHom ℂ)).eval (z 0) -
        ((quadGRev A E).map (Int.castRingHom ℂ)).eval (z 0)‖ ≤
      ‖z 1‖ * ‖((quadG A E).map (Int.castRingHom ℂ)).eval (z 0)‖ +
        ‖((quadGRev A E).map (Int.castRingHom ℂ)).eval (z 0)‖ := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
  have hprod : ‖z 1‖ * ‖((quadG A E).map (Int.castRingHom ℂ)).eval (z 0)‖ ≤
      m₁ * ((1 + |(A : ℝ)| + |(E : ℝ)|) * m₀ ^ 2) :=
    mul_le_mul hm₁_norm hg1 (norm_nonneg _) (zero_le_one.trans hm₁_ge1)
  have hc_nn : 0 ≤ (1 + |(A : ℝ)| + |(E : ℝ)|) * m₀ ^ 2 := by positivity
  nlinarith

private lemma continuous_truncPsi (A E : ℤ) (T : ℝ) : Continuous (truncPsi A E T) := by
  let L : ℝ := 2 * (1 + |(A : ℝ)| + |(E : ℝ)|)
  have hL_pos : 0 < L := by dsimp [L]; positivity
  let Mf : (Fin 2 → ℂ) → ℝ := fun z ↦ L * max 1 ‖z 0‖ ^ 2 * max 1 ‖z 1‖
  have hMf_cont : Continuous Mf :=
    ((continuous_const.mul ((continuous_const.max (continuous_apply 0).norm).pow 2)).mul
      (continuous_const.max (continuous_apply 1).norm))
  have hMf_pos : ∀ z, 0 < Mf z := fun z ↦ by
    have h0 : 0 < max 1 ‖z 0‖ := zero_lt_one.trans_le (le_max_left 1 _)
    have h1 : 0 < max 1 ‖z 1‖ := zero_lt_one.trans_le (le_max_left 1 _)
    dsimp [Mf]; positivity
  have hev_cont : Continuous fun z : Fin 2 → ℂ ↦ ‖MvPolynomial.eval z (twoVarAuxPoly A E)‖ := by
    simp_rw [eval_twoVarAuxPoly]
    exact (((continuous_apply 1).mul
      (((quadG A E).map (Int.castRingHom ℂ)).continuous.comp (continuous_apply 0))).sub
      (((quadGRev A E).map (Int.castRingHom ℂ)).continuous.comp (continuous_apply 0))).norm
  have hmax_cont : Continuous fun z ↦
      max (Real.exp (-T) * Mf z) ‖MvPolynomial.eval z (twoVarAuxPoly A E)‖ :=
    (continuous_const.mul hMf_cont).max hev_cont
  have hmax_pos : ∀ z, 0 < max (Real.exp (-T) * Mf z) ‖MvPolynomial.eval z (twoVarAuxPoly A E)‖ :=
    fun z ↦ (mul_pos (Real.exp_pos _) (hMf_pos z)).trans_le (le_max_left _ _)
  exact (hmax_cont.log fun z ↦ (hmax_pos z).ne').sub (hMf_cont.log fun z ↦ (hMf_pos z).ne')

private lemma truncPsi_bounds (A E : ℤ) {T : ℝ} (hT : 0 ≤ T) (z : Fin 2 → ℂ) :
    -T ≤ truncPsi A E T z ∧ truncPsi A E T z ≤ 0 ∧ |truncPsi A E T z| ≤ T := by
  let L : ℝ := 2 * (1 + |(A : ℝ)| + |(E : ℝ)|)
  have hL_pos : 0 < L := by dsimp [L]; positivity
  set Mz : ℝ := L * max 1 ‖z 0‖ ^ 2 * max 1 ‖z 1‖
  have hMz_pos : 0 < Mz := by
    have h0 : 0 < max 1 ‖z 0‖ := zero_lt_one.trans_le (le_max_left 1 _)
    have h1 : 0 < max 1 ‖z 1‖ := zero_lt_one.trans_le (le_max_left 1 _)
    dsimp [Mz]; positivity
  have hlo : Real.exp (-T) * Mz ≤
      max (Real.exp (-T) * Mz) ‖MvPolynomial.eval z (twoVarAuxPoly A E)‖ := le_max_left _ _
  have hhi : max (Real.exp (-T) * Mz) ‖MvPolynomial.eval z (twoVarAuxPoly A E)‖ ≤ Mz :=
    max_le (mul_le_of_le_one_left hMz_pos.le (Real.exp_le_one_iff.mpr (by linarith)))
      (norm_eval_twoVarAuxPoly_le A E z)
  have hlog_lo : -T ≤ truncPsi A E T z := by
    have h := Real.log_le_log (mul_pos (Real.exp_pos _) hMz_pos) hlo
    rw [Real.log_mul (Real.exp_pos _).ne' hMz_pos.ne', Real.log_exp] at h
    dsimp [truncPsi]; linarith
  have hlog_hi : truncPsi A E T z ≤ 0 := by
    have h := Real.log_le_log ((mul_pos (Real.exp_pos _) hMz_pos).trans_le hlo) hhi
    dsimp [truncPsi]; linarith
  exact ⟨hlog_lo, hlog_hi, abs_le.mpr ⟨hlog_lo, by linarith⟩⟩

private lemma tendsto_torusAverage_truncPsi (A E : ℤ) :
    let L : ℝ := 2 * (1 + |(A : ℝ)| + |(E : ℝ)|)
    Tendsto (fun n : ℕ ↦ TorusEquidistribution.torusAverage (truncPsi A E (n : ℝ)))
      atTop (nhds ((twoVarAuxPoly A E).logMahlerMeasure - Real.log L)) := by
  intro L
  have hL_pos : 0 < L := by dsimp [L]; positivity
  let f : ℕ → UnitAddTorus (Fin 2) → ℝ :=
    fun n θ ↦ -truncPsi A E (n : ℝ) (TorusEquidistribution.torusEmbed (Fin 2) θ)
  let F : UnitAddTorus (Fin 2) → ℝ :=
    fun θ ↦ Real.log L - Real.log ‖MvPolynomial.toUnitAddTorus (Fin 2) (twoVarAuxPoly A E) θ‖
  have hf_eq : ∀ n θ, f n θ = Real.log L -
      Real.log (max (Real.exp (-(n : ℝ)) * L)
        ‖MvPolynomial.toUnitAddTorus (Fin 2) (twoVarAuxPoly A E) θ‖) := fun n θ ↦ by
    dsimp [f, truncPsi]
    have hn0 : ‖TorusEquidistribution.torusEmbed (Fin 2) θ 0‖ = 1 :=
      TorusEquidistribution.norm_torusEmbed_apply θ 0
    have hn1 : ‖TorusEquidistribution.torusEmbed (Fin 2) θ 1‖ = 1 :=
      TorusEquidistribution.norm_torusEmbed_apply θ 1
    have htorus : MvPolynomial.eval (TorusEquidistribution.torusEmbed (Fin 2) θ)
        (twoVarAuxPoly A E) = MvPolynomial.toUnitAddTorus (Fin 2) (twoVarAuxPoly A E) θ := by
      rw [MvPolynomial.toUnitAddTorus_apply]
      have hfun : TorusEquidistribution.torusEmbed (Fin 2) θ = fun i ↦ fourier 1 (θ i) :=
        funext fun i ↦ TorusEquidistribution.torusEmbed_apply θ i
      rw [hfun]
    rw [hn0, hn1, max_self, one_pow, mul_one, mul_one, htorus]; ring
  have hf_int : ∀ n, Integrable (f n) volume := fun n ↦
    ((continuous_truncPsi A E (n : ℝ)).comp
      (TorusEquidistribution.continuous_torusEmbed (Fin 2))).neg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF_int : Integrable F volume :=
    (integrable_const (Real.log L)).sub
      (MvPolynomial.integrable_log_norm_toUnitAddTorus (twoVarAuxPoly_ne_zero A E))
  have h_mono : ∀ᵐ θ ∂(volume : Measure (UnitAddTorus (Fin 2))), Monotone fun n ↦ f n θ := by
    refine Eventually.of_forall fun θ i j hij ↦ ?_
    dsimp only
    rw [hf_eq, hf_eq]
    have hij_real : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    have hexp_le : Real.exp (-(j : ℝ)) * L ≤ Real.exp (-(i : ℝ)) * L :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hL_pos.le
    have hmax_le := max_le_max_right ‖MvPolynomial.toUnitAddTorus (Fin 2) (twoVarAuxPoly A E) θ‖
      hexp_le
    have hpos_j : 0 < max (Real.exp (-(j : ℝ)) * L)
        ‖MvPolynomial.toUnitAddTorus (Fin 2) (twoVarAuxPoly A E) θ‖ :=
      (mul_pos (Real.exp_pos _) hL_pos).trans_le (le_max_left _ _)
    linarith [Real.log_le_log hpos_j hmax_le]
  have h_tendsto : ∀ᵐ θ ∂(volume : Measure (UnitAddTorus (Fin 2))),
      Tendsto (fun n ↦ f n θ) atTop (nhds (F θ)) := by
    filter_upwards [compl_mem_ae_iff.mpr
      (MvPolynomial.volume_setOfPred_toUnitAddTorus_eq_zero (twoVarAuxPoly_ne_zero A E))]
      with θ hθ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hθ
    have hpos : 0 < ‖MvPolynomial.toUnitAddTorus (Fin 2) (twoVarAuxPoly A E) θ‖ :=
      norm_pos_iff.mpr hθ
    have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ)) * L) atTop (nhds 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      simpa using h0.mul_const L
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hexp_zero.eventually (gt_mem_nhds hpos)] with n hn
    rw [hf_eq, max_eq_right hn.le]
  have hint_lim := MeasureTheory.integral_tendsto_of_tendsto_of_monotone hf_int hF_int
    h_mono h_tendsto
  have hF_val : ∫ θ : UnitAddTorus (Fin 2), F θ =
      Real.log L - (twoVarAuxPoly A E).logMahlerMeasure := by
    rw [integral_sub (integrable_const _)
      (MvPolynomial.integrable_log_norm_toUnitAddTorus (twoVarAuxPoly_ne_zero A E)),
      integral_const, probReal_univ, one_smul, MvPolynomial.logMahlerMeasure_def]
  have hneg_lim := hint_lim.neg
  rw [hF_val, neg_sub] at hneg_lim
  refine hneg_lim.congr fun n ↦ ?_
  rw [TorusEquidistribution.torusAverage_def, ← integral_neg]
  simp only [f, neg_neg]

private lemma conjugate_average_truncPsi_ge {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d)
    {A E : ℤ} {P H : ℤ[X]} (hP : P ∈ classP) (hdeg : P.natDegree = 2 * d)
    (hH_ne : H ≠ 0) (hH_deg : H.natDegree < 2 * d)
    (hP_eq : P = altComparisonPoly d A E + C (m : ℤ) * H) (T : ℝ) :
    let L : ℝ := 2 * (1 + |(A : ℝ)| + |(E : ℝ)|)
    Real.log (m : ℝ) - Real.log L -
        (1 + 2 / (P.natDegree : ℝ)) * Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) ≤
      (P.natDegree : ℝ)⁻¹ *
        ∑ β ∈ (P.aroots ℂ).toFinset, truncPsi A E T ![β, β ^ P.natDegree] := by
  intro L
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨hmon, hirr, _, _, _⟩ := mem_classP_iff.mp hP
  have hnc := hasNoCyclotomicFactors_of_mem_classP hP
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPc_mon : Pc.Monic := hmon.map (Int.castRingHom ℂ)
  have hPc_deg : Pc.natDegree = P.natDegree := hmon.natDegree_map (Int.castRingHom ℂ)
  have hnodup : Pc.roots.Nodup := by
    have hirr_rat : Irreducible (P.map (Int.castRingHom ℚ)) :=
      (monic_irreducible_int_iff_irreducible_rat hmon).mp hirr
    have hmap_eq : Pc = (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]; congr 1
    rw [hmap_eq]; exact nodup_roots hirr_rat.separable.map
  have htoFinset_sum : ∀ g : ℂ → ℝ,
      ∑ β ∈ (P.aroots ℂ).toFinset, g β = (Pc.roots.map g).sum := fun g ↦ by
    have hset : (P.aroots ℂ).toFinset = Pc.roots.toFinset := by simp [aroots_def, Pc]
    rw [hset]; change (Pc.roots.toFinset.val.map g).sum = (Pc.roots.map g).sum
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  let G_Z : ℤ[X] := (X ^ 2 - 1) * H
  have hX2_ne : (X ^ 2 - 1 : ℤ[X]) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : ℤ[X] ↦ q.coeff 0) h0; simp at hc
  have hres_X2 : P.resultant (X ^ 2 - 1) ≠ 0 :=
    Polynomial.resultant_X_pow_sub_one_ne_zero hmon (hasNoCyclotomicFactors_iff.mp hnc)
      (by omega : 0 < 2)
  have hres_H : P.resultant H ≠ 0 := fun hres0 ↦ by
    have hle := natDegree_le_of_dvd
      (dvd_of_monic_irreducible_resultant_eq_zero hmon hirr hres0) hH_ne
    omega
  have hres_GZ_ne : P.resultant G_Z ≠ 0 := by
    dsimp [G_Z]; rw [resultant_mul_right_int P hX2_ne hH_ne]; exact mul_ne_zero hres_X2 hres_H
  have hres_GZ_ge1 : (1 : ℝ) ≤ |(P.resultant G_Z : ℝ)| := by
    exact_mod_cast int_le_abs_of_dvd_ne_zero (one_dvd _) hres_GZ_ne
  let Gc : ℂ[X] := G_Z.map (Int.castRingHom ℂ)
  have hprod_Gc : (Pc.roots.map fun β ↦ ‖Gc.eval β‖).prod = |(P.resultant G_Z : ℝ)| := by
    have hr : Pc.resultant Gc = (Pc.roots.map Gc.eval).prod := by
      simpa [hPc_mon.leadingCoeff] using
        resultant_eq_prod_eval Pc Gc Gc.natDegree le_rfl (IsAlgClosed.splits Pc)
    rw [← Multiset.norm_prod_map, ← hr]; exact norm_resultant_map_int_eq_abs P G_Z
  have hGc_eval_ne : ∀ β ∈ Pc.roots, ‖Gc.eval β‖ ≠ 0 := fun β hβ h0 ↦ by
    have hprod0 : (Pc.roots.map fun z ↦ ‖Gc.eval z‖).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨β, hβ, h0⟩)
    linarith [hprod_Gc]
  have hF_root_eq : ∀ β ∈ Pc.roots,
      ‖MvPolynomial.eval ![β, β ^ P.natDegree] (twoVarAuxPoly A E)‖ = (m : ℝ) * ‖Gc.eval β‖ := by
    intro β hβ
    have haevalP : aeval β P = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]; exact (mem_roots hPc_mon.ne_zero).mp hβ
    have haevalQ : aeval β (altComparisonPoly d A E) = -(m : ℂ) * aeval β H := by
      have h := congrArg (aeval β) hP_eq
      rw [haevalP, map_add, map_mul, aeval_C, map_natCast] at h
      linear_combination -h
    have hid := congrArg (aeval β) (mul_X_sq_sub_one_altComparisonPoly (by omega : 1 ≤ d) A E)
    simp only [map_mul, map_sub, map_pow, map_one, aeval_X] at hid
    rw [eval_twoVarAuxPoly]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : β ^ P.natDegree * ((quadG A E).map (Int.castRingHom ℂ)).eval β -
          ((quadGRev A E).map (Int.castRingHom ℂ)).eval β =
        (β ^ 2 - 1) * aeval β (altComparisonPoly d A E) := by
      rw [hdeg, ← eval₂_eq_eval_map, ← eval₂_eq_eval_map, ← algebraMap_int_eq, ← aeval_def,
        ← aeval_def, hid]
    have h2 : Gc.eval β = (β ^ 2 - 1) * aeval β H := by
      dsimp [Gc, G_Z]; simp [aeval_def, eval_map]
    rw [h1, haevalQ, show (β ^ 2 - 1) * (-(m : ℂ) * aeval β H) = -(m : ℂ) * Gc.eval β by
      rw [h2]; ring, norm_mul, norm_neg, Complex.norm_natCast]
  have hcard_roots : Multiset.card Pc.roots = P.natDegree := by
    rw [(IsAlgClosed.splits Pc).natDegree_eq_card_roots.symm, hPc_deg]
  have hsum_log_F : (P.natDegree : ℝ) * Real.log (m : ℝ) ≤
      (Pc.roots.map fun β ↦
        Real.log ‖MvPolynomial.eval ![β, β ^ P.natDegree] (twoVarAuxPoly A E)‖).sum := by
    have hmap_eq : Pc.roots.map (fun β ↦
          Real.log ‖MvPolynomial.eval ![β, β ^ P.natDegree] (twoVarAuxPoly A E)‖) =
        Pc.roots.map (fun β ↦ Real.log (m : ℝ) + Real.log ‖Gc.eval β‖) :=
      Multiset.map_congr rfl fun β hβ ↦ by
        rw [hF_root_eq β hβ, Real.log_mul hm_pos.ne' (hGc_eval_ne β hβ)]
    have hsum_Gc : 0 ≤ (Pc.roots.map fun β ↦ Real.log ‖Gc.eval β‖).sum := by
      have hlog_prod := Real.log_multiset_prod (s := Pc.roots.map fun β ↦ ‖Gc.eval β‖)
        fun x hx ↦ by
          rcases Multiset.mem_map.mp hx with ⟨β, hβ, rfl⟩
          exact hGc_eval_ne β hβ
      rw [Multiset.map_map] at hlog_prod
      change 0 ≤ (Pc.roots.map (Real.log ∘ fun β ↦ ‖Gc.eval β‖)).sum
      rw [← hlog_prod, hprod_Gc]; exact Real.log_nonneg hres_GZ_ge1
    rw [hmap_eq, Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate,
      hcard_roots, nsmul_eq_mul]; linarith
  have hsum_max1 :
      (Pc.roots.map fun β ↦ Real.log (max 1 ‖β‖)).sum = Real.log Pc.mahlerMeasure := by
    have hm_eq : Pc.mahlerMeasure = (Pc.roots.map fun β ↦ max 1 ‖β‖).prod := by
      simp [Pc.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hPc_mon.leadingCoeff]
    rw [hm_eq, Real.log_multiset_prod fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨β, _, rfl⟩
      exact (zero_lt_one.trans_le (le_max_left 1 ‖β‖)).ne', Multiset.map_map]
    rfl
  have hmax_pow : ∀ β : ℂ, Real.log (max 1 ‖β ^ P.natDegree‖) =
      (P.natDegree : ℝ) * Real.log (max 1 ‖β‖) := fun β ↦ by
    have hmp : max 1 ‖β ^ P.natDegree‖ = max 1 ‖β‖ ^ P.natDegree := by
      rw [norm_pow]
      rcases le_or_gt ‖β‖ 1 with hle | hgt
      · rw [max_eq_left hle, one_pow, max_eq_left (pow_le_one₀ (norm_nonneg _) hle)]
      · rw [max_eq_right hgt.le, max_eq_right (one_le_pow₀ hgt.le)]
    rw [hmp, Real.log_pow]
  have hpt_ge : ∀ β ∈ (P.aroots ℂ).toFinset,
      Real.log ‖MvPolynomial.eval ![β, β ^ P.natDegree] (twoVarAuxPoly A E)‖ - Real.log L -
          (2 + (P.natDegree : ℝ)) * Real.log (max 1 ‖β‖) ≤
        truncPsi A E T ![β, β ^ P.natDegree] := by
    intro β hβ
    have hβ_roots : β ∈ Pc.roots := by
      have hset : (P.aroots ℂ).toFinset = Pc.roots.toFinset := by simp [aroots_def, Pc]
      exact Multiset.mem_toFinset.mp (hset ▸ hβ)
    have hF_pos : 0 < ‖MvPolynomial.eval ![β, β ^ P.natDegree] (twoVarAuxPoly A E)‖ := by
      rw [hF_root_eq β hβ_roots]
      exact mul_pos hm_pos (lt_of_le_of_ne (norm_nonneg _) (hGc_eval_ne β hβ_roots).symm)
    rw [truncPsi]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hm1_pos : 0 < max 1 ‖β ^ P.natDegree‖ := zero_lt_one.trans_le (le_max_left 1 _)
    have hlog_Mz : Real.log (L * max 1 ‖β‖ ^ 2 * max 1 ‖β ^ P.natDegree‖) =
        Real.log L + (2 + (P.natDegree : ℝ)) * Real.log (max 1 ‖β‖) := by
      rw [Real.log_mul (by positivity) hm1_pos.ne', Real.log_mul hL_pos.ne' (by positivity),
        Real.log_pow, hmax_pow]; ring
    have hlog_max := Real.log_le_log hF_pos
      (le_max_right (Real.exp (-T) * (L * max 1 ‖β‖ ^ 2 * max 1 ‖β ^ P.natDegree‖)) _)
    linarith
  have hdP_pos : (0 : ℝ) < (P.natDegree : ℝ) := by rw [hdeg]; positivity
  have hsum_ge := Finset.sum_le_sum hpt_ge
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    htoFinset_sum, ← Finset.mul_sum, htoFinset_sum, hsum_max1] at hsum_ge
  have hcard_fin : ((P.aroots ℂ).toFinset.card : ℝ) = (P.natDegree : ℝ) := by
    have hset : (P.aroots ℂ).toFinset = Pc.roots.toFinset := by simp [aroots_def, Pc]
    rw [hset, Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  rw [nsmul_eq_mul, hcard_fin] at hsum_ge
  have hdiv := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hdP_pos.le)
  have hlhs_alg : (P.natDegree : ℝ)⁻¹ * ((P.natDegree : ℝ) * Real.log (m : ℝ) -
        (P.natDegree : ℝ) * Real.log L -
        (2 + (P.natDegree : ℝ)) * Real.log Pc.mahlerMeasure) =
      Real.log (m : ℝ) - Real.log L -
        (1 + 2 / (P.natDegree : ℝ)) * Real.log Pc.mahlerMeasure := by
    field_simp [hdP_pos.ne']; ring
  have hstep := (mul_le_mul_of_nonneg_left
    (by linarith : (P.natDegree : ℝ) * Real.log (m : ℝ) - (P.natDegree : ℝ) * Real.log L -
        (2 + (P.natDegree : ℝ)) * Real.log Pc.mahlerMeasure ≤
      (Pc.roots.map fun β ↦
        Real.log ‖MvPolynomial.eval ![β, β ^ P.natDegree] (twoVarAuxPoly A E)‖).sum -
        (P.natDegree : ℝ) * Real.log L - (2 + (P.natDegree : ℝ)) * Real.log Pc.mahlerMeasure)
    (inv_nonneg.mpr hdP_pos.le)).trans hdiv
  rwa [hlhs_alg] at hstep

/-- **Theorem 1.3** (lines 206–215 and 1847–1994): for every integer
$m \ge 3$ and residues $a, b \in \mathbb{Z}$, $\inf_{P \in \mathscr{P}_{m, a, b}} M(P) > 1$
(equivalently, there exists a constant $c_{m, a, b} > 1$ such that $M(P) \ge c_{m, a, b}$ for all
$P \in \mathscr{P}_{m, a, b}$), and in particular
$c_{5, 4, 2} \ge (976 / 975)^{1 / 3}$. -/
theorem two_residue_classes_mahler_inf_gt_one {m : ℕ} (hm : 3 ≤ m) (a b : ℤ) :
    1 < sInf ((fun P : ℤ[X] ↦ (P.map (Int.castRingHom ℂ)).mahlerMeasure) ''
        twoResidueClass m a b) ∧
      (∃ c : ℝ, 1 < c ∧
        ∀ P ∈ twoResidueClass m a b, c ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure) ∧
      ((976 : ℝ) / 975) ^ (1 / 3 : ℝ) ≤
        sInf ((fun P : ℤ[X] ↦ (P.map (Int.castRingHom ℂ)).mahlerMeasure) ''
          twoResidueClass 5 4 2) ∧
      (∀ P ∈ twoResidueClass 5 4 2,
        ((976 : ℝ) / 975) ^ (1 / 3 : ℝ) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  let mVal : ℤ[X] → ℝ := fun P ↦ (P.map (Int.castRingHom ℂ)).mahlerMeasure
  have hsub_classP : twoResidueClass m a b ⊆ classP := fun P hP ↦ by
    obtain ⟨_, _, hPd⟩ := mem_twoResidueClass_iff.mp hP
    exact (mem_twoResidueClassDeg_iff.mp hPd).1
  have hbdd : BddBelow (mVal '' twoResidueClass m a b) := by
    refine ⟨1, ?_⟩; rintro _ ⟨P, hP, rfl⟩
    exact one_le_mahlerMeasure_of_ne_zero (mem_classP_iff.mp (hsub_classP hP)).1.ne_zero
  have hne_img : (mVal '' twoResidueClass m a b).Nonempty :=
    (twoResidueClass_nonempty hm (a := a) (b := b)).image mVal
  have h1_le_sInf : 1 ≤ sInf (mVal '' twoResidueClass m a b) := by
    refine le_csInf hne_img ?_; rintro _ ⟨P, hP, rfl⟩
    exact one_le_mahlerMeasure_of_ne_zero (mem_classP_iff.mp (hsub_classP hP)).1.ne_zero
  have h1_lt_sInf : 1 < sInf (mVal '' twoResidueClass m a b) := by
    refine lt_of_le_of_ne h1_le_sInf fun hsInf_eq ↦ ?_
    obtain ⟨P₀, _, hP₀_mem, hM₀, hdeg₀, _, _⟩ :=
      exists_small_mahler_seq_with_tendsto hsub_classP (twoResidueClass_infinite hm) hsInf_eq.symm
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hdeg₀.eventually_ge_atTop 4)
    let P₁ : ℕ → ℤ[X] := fun k ↦ P₀ (k + N₀)
    have hP₁_mem : ∀ k, P₁ k ∈ twoResidueClass m a b := fun k ↦ hP₀_mem (k + N₀)
    have hP₁_deg4 : ∀ k, 4 ≤ (P₁ k).natDegree := fun k ↦ hN₀ (k + N₀) (by omega)
    have hM₁ : Tendsto (fun k ↦ mVal (P₁ k)) atTop (nhds 1) :=
      hM₀.comp (tendsto_add_atTop_nat N₀)
    have hex_cand : ∀ k : ℕ, ∃ p : candidatePairs m a b, ∃ H : ℤ[X],
        H ≠ 0 ∧ H.natDegree < (P₁ k).natDegree ∧
          P₁ k = altComparisonPoly ((P₁ k).natDegree / 2) p.1.1 p.1.2 + C (m : ℤ) * H := by
      intro k
      obtain ⟨d, _, hPd⟩ := mem_twoResidueClass_iff.mp (hP₁_mem k)
      have hdeg_2d : (P₁ k).natDegree = 2 * d := (mem_twoResidueClassDeg_iff.mp hPd).2.1
      have hd_div : d = (P₁ k).natDegree / 2 := by omega
      have hd2 : 2 ≤ d := by linarith [hP₁_deg4 k]
      obtain ⟨p, hp_mem, H, hH_ne, hH_deg, hP_eq⟩ :=
        exists_mem_candidatePairs_nonzero_rem hm hd2 hPd
      exact ⟨⟨p, hp_mem⟩, H, hH_ne, hdeg_2d ▸ hH_deg, hd_div ▸ hP_eq⟩
    let pick : ℕ → candidatePairs m a b := fun k ↦ (hex_cand k).choose
    obtain ⟨p₀, hp₀_inf_coe⟩ := Finite.exists_infinite_fiber pick
    have hp₀_inf : (pick ⁻¹' {p₀}).Infinite := Set.infinite_coe_iff.mp hp₀_inf_coe
    let σ : ℕ → ℕ := fun ν ↦
      Nat.rec hp₀_inf.nonempty.choose (fun _ prev ↦ (hp₀_inf.exists_gt prev).choose) ν
    have hσ_mono : StrictMono σ :=
      strictMono_nat_of_lt_succ fun ν ↦ (hp₀_inf.exists_gt (σ ν)).choose_spec.2
    have hσ_pick : ∀ ν, pick (σ ν) = p₀ := fun ν ↦ by
      induction ν with
      | zero => exact Set.mem_preimage.mp hp₀_inf.nonempty.choose_spec
      | succ ν _ => exact Set.mem_preimage.mp (hp₀_inf.exists_gt (σ ν)).choose_spec.1
    let P₂ : ℕ → ℤ[X] := fun ν ↦ P₁ (σ ν)
    have hP₂_class : ∀ ν, P₂ ν ∈ classP := fun ν ↦ hsub_classP (hP₁_mem (σ ν))
    have hM₂ : Tendsto (fun ν ↦ mVal (P₂ ν)) atTop (nhds 1) := hM₁.comp hσ_mono.tendsto_atTop
    let A : ℤ := p₀.1.1
    let E : ℤ := p₀.1.2
    let L : ℝ := 2 * (1 + |(A : ℝ)| + |(E : ℝ)|)
    have hM_quad_lt : ((quadG A E).map (Int.castRingHom ℂ)).mahlerMeasure < (m : ℝ) :=
      (mem_candidatePairs_spec hm p₀.2).2.2
    have htorus_ge : ∀ n : ℕ,
        Real.log (m : ℝ) - Real.log L ≤
          TorusEquidistribution.torusAverage (truncPsi A E (n : ℝ)) := by
      intro n
      have hequid := tendsto_pair_pow_of_bounded_continuous hP₂_class hM₂
        (continuous_truncPsi A E (n : ℝ)) fun z ↦ (truncPsi_bounds A E (Nat.cast_nonneg n) z).2.2
      have hlogM₂ : Tendsto (fun ν ↦ Real.log (mVal (P₂ ν))) atTop (nhds 0) := by
        have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp hM₂
        rwa [Real.log_one] at h1
      have hrem_zero : Tendsto
          (fun ν ↦ (1 + 2 / ((P₂ ν).natDegree : ℝ)) * Real.log (mVal (P₂ ν)))
          atTop (nhds 0) := by
        refine squeeze_zero_norm' (Eventually.of_forall fun ν ↦ ?_)
          (by simpa using hlogM₂.const_mul 3)
        have hdeg4 : (4 : ℝ) ≤ ((P₂ ν).natDegree : ℝ) := by exact_mod_cast hP₁_deg4 (σ ν)
        have h1_le : 1 ≤ mVal (P₂ ν) :=
          one_le_mahlerMeasure_of_ne_zero (mem_classP_iff.mp (hP₂_class ν)).1.ne_zero
        have hlog_nn : 0 ≤ Real.log (mVal (P₂ ν)) := Real.log_nonneg h1_le
        have hfactor_le : 1 + 2 / ((P₂ ν).natDegree : ℝ) ≤ 3 := by
          have : 2 / ((P₂ ν).natDegree : ℝ) ≤ 2 := div_le_self (by norm_num) (by linarith)
          linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hlog_nn)]
        exact mul_le_mul_of_nonneg_right hfactor_le hlog_nn
      have hlhs_lim : Tendsto
          (fun ν ↦ Real.log (m : ℝ) - Real.log L -
            (1 + 2 / ((P₂ ν).natDegree : ℝ)) * Real.log (mVal (P₂ ν)))
          atTop (nhds (Real.log (m : ℝ) - Real.log L)) := by
        simpa using tendsto_const_nhds.sub hrem_zero
      refine le_of_tendsto_of_tendsto hlhs_lim hequid (Eventually.of_forall fun ν ↦ ?_)
      have hspec : ∃ H : ℤ[X], H ≠ 0 ∧ H.natDegree < (P₂ ν).natDegree ∧
          P₂ ν = altComparisonPoly ((P₂ ν).natDegree / 2) (pick (σ ν)).1.1 (pick (σ ν)).1.2 +
            C (m : ℤ) * H := (hex_cand (σ ν)).choose_spec
      rw [hσ_pick ν] at hspec
      obtain ⟨H, hH_ne, hH_deg, hP_eq⟩ := hspec
      have heven_deg := even_natDegree_of_mem_classP (hP₂_class ν)
      have hdeg_div : (P₂ ν).natDegree = 2 * ((P₂ ν).natDegree / 2) := by
        obtain ⟨t, ht⟩ := heven_deg; omega
      have hd2 : 2 ≤ (P₂ ν).natDegree / 2 := by
        have h4 : 4 ≤ (P₂ ν).natDegree := hP₁_deg4 (σ ν)
        omega
      exact conjugate_average_truncPsi_ge hm hd2 (hP₂_class ν) hdeg_div hH_ne
        (hdeg_div ▸ hH_deg) hP_eq (n : ℝ)
    have hlog_le : Real.log (m : ℝ) - Real.log L ≤
        (twoVarAuxPoly A E).logMahlerMeasure - Real.log L :=
      ge_of_tendsto (tendsto_torusAverage_truncPsi A E) (Eventually.of_forall htorus_ge)
    rw [logMahlerMeasure_twoVarAuxPoly A E] at hlog_le
    have hquad_mon : ((quadG A E).map (Int.castRingHom ℂ)).Monic := by
      rw [quadG_def]; exact (show (X ^ 2 + C A * X + C E : ℤ[X]).Monic by monicity!).map _
    have hM_quad_pos : 0 < ((quadG A E).map (Int.castRingHom ℂ)).mahlerMeasure :=
      Polynomial.mahlerMeasure_pos_of_ne_zero hquad_mon.ne_zero
    linarith [Real.log_lt_log hM_quad_pos hM_quad_lt]
  have h542_sInf : ((976 : ℝ) / 975) ^ (1 / 3 : ℝ) ≤ sInf (mVal '' twoResidueClass 5 4 2) := by
    have hne5 : (mVal '' twoResidueClass 5 4 2).Nonempty :=
      (twoResidueClass_nonempty (by decide : 3 ≤ 5) (a := 4) (b := 2)).image mVal
    refine le_csInf hne5 fun _ ⟨P, hP, hEq⟩ ↦
      hEq ▸ twoResidueClass_five_four_two_mahlerMeasure_ge hP
  exact ⟨h1_lt_sInf,
    ⟨sInf (mVal '' twoResidueClass m a b), h1_lt_sInf, fun P hP ↦ csInf_le hbdd ⟨P, hP, rfl⟩⟩,
    h542_sInf, fun P hP ↦ twoResidueClass_five_four_two_mahlerMeasure_ge hP⟩

end Papers.arxiv_2610_33631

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

public import Papers.arxiv_2610_33631.ResidueTwoAndThree

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Mahler-Measure Bounds for $r \equiv -1 \pmod{m}$ and Theorem 1.2

This module formalizes Section 6 and assembles Theorem 1.2 of Piyush Kumar Jha and
R. Thangadurai, "On Lehmer's Problem" (`arXiv:2610.33631v1`), establishing unconditional
Mahler-measure lower bounds for monic, irreducible, reciprocal, cyclotomic-free integer polynomials
whose interior coefficients lie in the special residue classes $r \equiv 2, 3, -1 \pmod{m}$,
proved entirely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_33631.auxPolyNegOne5C`, `Papers.arxiv_2610_33631.auxPolyNegOne5D`,
  `Papers.arxiv_2610_33631.circleSupNorm_auxPolyNegOne5C_mul_D_le`:
  auxiliary polynomials $C_d(z) = 1 - 2 z + 2 z^d - z^{d+1}$ and
  $D_d(z) = 2 + z - z^d - 2 z^{d+1}$ for $m = 5$, and $\|C_d D_d\|_{\mathbb{T}} \le 25/2$
  (Lemma 6.1).
* `Papers.arxiv_2610_33631.mahlerMeasure_ge_of_mod_five_neg_one`:
  for $a_j \equiv -1 \pmod{5}$, $M(P) \ge 2^{3/7}$, and for $d \ge 6$,
  $M(P) \ge 2^{d / (2 d + 2)} \ge 2^{3/7}$ (Theorem 6.1).
* `Papers.arxiv_2610_33631.auxPolyNegOne3E`, `Papers.arxiv_2610_33631.auxPolyNegOne3F`,
  `Papers.arxiv_2610_33631.auxPolyNegOne3G`,
  `Papers.arxiv_2610_33631.circleSupNorm_auxPolyNegOne3EFG_le`:
  auxiliary polynomials $E_d, F_d, G_d$ for $m = 3$ and
  $\|E_d F_d G_d\|_{\mathbb{T}} \le 12 \sqrt{3}$ (Lemma 6.2).
* `Papers.arxiv_2610_33631.mahlerMeasure_ge_of_mod_three_neg_one`:
  for $a_j \equiv -1 \pmod{3}$,
  $M(P) \ge (3\sqrt{3}/4)^{d / (3 d + 3)} \ge (3\sqrt{3}/4)^{2/9} > 1$ (Theorem 6.2).
* `Papers.arxiv_2610_33631.circleSupNorm_auxPolyNegOne5C_le`,
  `Papers.arxiv_2610_33631.mahlerMeasure_ge_of_mod_ge_seven_neg_one`:
  $\|C_d\|_{\mathbb{T}} \le 6$ and, for $m \ge 7$ and $a_j \equiv -1 \pmod{m}$,
  $M(P) \ge \min\{\rho, (m/6)^{d / (d + 1)}\} \ge \min\{\rho, (m/6)^{2/3}\}$ (Theorem 6.3).
* `Papers.arxiv_2610_33631.special_residues_mahler_bounds`:
  Theorem 1.2, combining all nine estimates across $r \equiv 2$,
  $r \equiv 3$, and $r \equiv m - 1 \pmod{m}$.

## Source correspondence

* `Piyush-Thanga-corrected.tex`, Theorem 1.2 (lines 183–200) and Section 6
  (Lemma 6.1, Theorem 6.1, Lemma 6.2, Theorem 6.2, Theorem 6.3; lines 1317–1547).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_33631

open Polynomial

/-! ### Internal resultant, divisibility, and root-comparison helpers -/

private lemma norm_le_mahlerMeasure_of_aeval_eq_zero {P : ℤ[X]} (hmon : P.Monic) {z : ℂ}
    (hz : aeval z P = 0) :
    ‖z‖ ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  have hPc : (P.map φ).Monic := hmon.map φ
  have hmem : z ∈ (P.map φ).roots := by
    rw [mem_roots hPc.ne_zero, IsRoot.def, eval_map]
    simpa [φ, ← algebraMap_int_eq, aeval_def] using hz
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmem
  have hone : 1 ≤ (s.map fun a ↦ max 1 ‖a‖).prod :=
    Multiset.one_le_prod fun x hx ↦ by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
      exact le_max_left 1 ‖a‖
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hPc.leadingCoeff, norm_one, one_mul, hs,
    Multiset.map_cons, Multiset.prod_cons]
  calc
    ‖z‖ ≤ max 1 ‖z‖ := le_max_right 1 ‖z‖
    _ = max 1 ‖z‖ * 1 := (mul_one _).symm
    _ ≤ max 1 ‖z‖ * (s.map fun a ↦ max 1 ‖a‖).prod :=
      mul_le_mul_of_nonneg_left hone (by positivity)

private lemma real_abs_le_mahlerMeasure_of_aeval_eq_zero {P : ℤ[X]} (hmon : P.Monic) {x : ℝ}
    (hx : aeval x P = 0) :
    |x| ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hcx : aeval (x : ℂ) P = 0 := by
    have hmap := congrArg (algebraMap ℝ ℂ) hx
    rw [map_zero] at hmap
    simpa [aeval_def, eval₂_map] using hmap
  simpa [Complex.norm_real, Real.norm_eq_abs] using
    norm_le_mahlerMeasure_of_aeval_eq_zero hmon hcx

private lemma continuous_aeval_real (P : ℤ[X]) : Continuous fun x : ℝ ↦ aeval x P := by
  simpa [aeval_def, eval₂_eq_eval_map] using (P.map (algebraMap ℤ ℝ)).continuous

private lemma coeff_singleClassFamilyPoly {d : ℕ} (hd : 2 ≤ d) (A : ℤ) (k : ℕ) :
    (singleClassFamilyPoly d A).coeff k =
      if k = 0 ∨ k = d then 1 else if 1 ≤ k ∧ k ≤ d - 1 then A else 0 := by
  rw [singleClassFamilyPoly_def]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, finsetSum_coeff, coeff_one]
  by_cases hk_end : k = 0 ∨ k = d
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_end h]
    have hsum0 : ∑ j ∈ Finset.Icc 1 (d - 1), (if k = j then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rcases hk_end with rfl | hkd
      · exact ite_eq_right_iff.mpr fun _ ↦ by omega
      · subst hkd; exact ite_eq_right_iff.mpr fun _ ↦ by omega
    rw [hsum0, mul_zero, add_zero]
    rcases hk_end with rfl | hkd
    · simp [show (0 : ℕ) ≠ d by omega]
    · subst hkd; simp [show k ≠ 0 by omega]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_end]
    have hk0 : k ≠ 0 := fun h ↦ hk_end (Or.inl h)
    have hkd : k ≠ d := fun h ↦ hk_end (Or.inr h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkd,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk0, zero_add, add_zero]
    by_cases hk_mid : 1 ≤ k ∧ k ≤ d - 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_mid h]
      have hmem : k ∈ Finset.Icc 1 (d - 1) := Finset.mem_Icc.mpr hk_mid
      rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ ite_eq_right_iff.mpr fun hkj ↦ absurd hkj.symm hjk)
        (fun hk ↦ absurd hmem hk)]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_mid]
      have hsum0 : ∑ j ∈ Finset.Icc 1 (d - 1), (if k = j then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        exact ite_eq_right_iff.mpr fun hkj ↦ absurd ⟨by omega, by omega⟩ hk_mid
      rw [hsum0, mul_zero]

private lemma natDegree_singleClassFamilyPoly {d : ℕ} (hd : 2 ≤ d) (A : ℤ) :
    (singleClassFamilyPoly d A).natDegree = d := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · rw [coeff_singleClassFamilyPoly hd]
    simp [show k ≠ 0 by omega, show k ≠ d by omega, show ¬ k ≤ d - 1 by omega]
  · rw [coeff_singleClassFamilyPoly hd]; simp

private lemma monic_singleClassFamilyPoly {d : ℕ} (hd : 2 ≤ d) (A : ℤ) :
    (singleClassFamilyPoly d A).Monic := by
  rw [Monic, leadingCoeff, natDegree_singleClassFamilyPoly hd, coeff_singleClassFamilyPoly hd]
  simp

private lemma quarticRho_le_mahlerMeasure_singleClassFamilyPoly {d : ℕ} (hd : 2 ≤ d)
    (heven : Even d) (hnocyc : HasNoCyclotomicFactors (singleClassFamilyPoly d (-1))) :
    quarticRho ≤ ((singleClassFamilyPoly d (-1)).map (Int.castRingHom ℂ)).mahlerMeasure := by
  rcases eq_or_ne d 2 with rfl | hd2
  · exfalso
    have hEq : singleClassFamilyPoly 2 (-1) = X ^ 2 + C (-1 : ℤ) * X + 1 := by
      simp [singleClassFamilyPoly_def]
    rw [hEq] at hnocyc
    have h3 := three_le_abs_of_quadratic_hasNoCyclotomicFactors hnocyc
    norm_num at h3
  · obtain ⟨k, rfl⟩ := heven
    have hd4 : 4 ≤ k + k := by omega
    set R : ℤ[X] := singleClassFamilyPoly (k + k) (-1)
    have hmonR : R.Monic := monic_singleClassFamilyPoly hd (-1)
    have hmul_id : ∀ x : ℝ, (x - 1) * aeval x R = x ^ (k + k) * (x - 2) + 2 * x - 1 := fun x ↦ by
      have h := congrArg (aeval x)
        (mul_X_sub_one_singleClassFamilyPoly (by omega : 1 ≤ k + k) (-1))
      simp only [map_mul, map_sub, map_add, map_pow, aeval_X, map_one, aeval_C] at h
      push_cast at h
      linarith [show x ^ (k + k + 1) + (-1 - 1) * x ^ (k + k) - (-1 - 1) * x - 1 =
        x ^ (k + k) * (x - 2) + 2 * x - 1 by ring]
    obtain ⟨hrho_gt, hrho_lt⟩ := quarticRho_bounds
    have hrho_eq : quarticRho ^ 4 * (quarticRho - 2) + 2 * quarticRho - 1 = 0 := by
      have h0 : quarticRho ^ 4 - quarticRho ^ 3 - quarticRho ^ 2 - quarticRho + 1 = 0 := by
        simpa [quarticRhoPoly_def] using aeval_quarticRho
      linear_combination (quarticRho - 1) * h0
    have hpow_ge : quarticRho ^ 4 ≤ quarticRho ^ (k + k) :=
      pow_le_pow_right₀ (by linarith) hd4
    have hR_rho : aeval quarticRho R ≤ 0 := by
      have hprod : (quarticRho - 1) * aeval quarticRho R ≤ 0 := by rw [hmul_id]; nlinarith
      nlinarith
    have hR_two : 0 ≤ aeval (2 : ℝ) R := by linarith [hmul_id 2]
    obtain ⟨x₀, hx₀_mem, hx₀_root⟩ := intermediate_value_Icc hrho_lt.le
      (continuous_aeval_real R).continuousOn ⟨hR_rho, hR_two⟩
    exact (hx₀_mem.1.trans (le_abs_self x₀)).trans
      (real_abs_le_mahlerMeasure_of_aeval_eq_zero hmonR hx₀_root)

private lemma sqrt_two_lt_quarticRho : Real.sqrt 2 < quarticRho := by
  have h1 : Real.sqrt 2 < 17 / 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact h1.trans quarticRho_bounds.1

private lemma dvd_of_resultant_eq_zero {P G : ℤ[X]} (hmon : P.Monic) (hirr : Irreducible P)
    (hres : P.resultant G = 0) : P ∣ G := by
  rcases eq_or_ne G 0 with rfl | hG0
  · exact dvd_zero P
  let ψ : ℤ →+* ℚ := Int.castRingHom ℚ
  have hres_rat : (P.map ψ).resultant (G.map ψ) = 0 := by
    rw [resultant_map_of_natDegree_eq ψ (hmon.natDegree_map ψ)
      (natDegree_map_eq_of_injective (RingHom.injective_int ψ) G), hres, map_zero]
  have hnot_cop : ¬ IsCoprime (P.map ψ) (G.map ψ) :=
    (Polynomial.resultant_eq_zero_iff.mp hres_rat).2
  have hirr_rat : Irreducible (P.map ψ) :=
    (monic_irreducible_int_iff_irreducible_rat hmon).mp hirr
  have hdvd_rat : P.map ψ ∣ G.map ψ :=
    not_not.mp fun hndvd ↦ hnot_cop (hirr_rat.coprime_iff_not_dvd.mpr hndvd)
  exact (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P G hmon.isPrimitive).mpr hdvd_rat

private lemma eq_linear_mul_of_resultant_eq_zero {d : ℕ} {P G : ℤ[X]} (hmon : P.Monic)
    (hdegP : P.natDegree = d) (hrec : IsReciprocal P) (hirr : Irreducible P)
    (hdegG : G.natDegree = d + 1) (hres : P.resultant G = 0) :
    G = (C (G.coeff (d + 1)) * X + C (G.coeff 0)) * P := by
  obtain ⟨Q, hG⟩ := dvd_of_resultant_eq_zero hmon hirr hres
  have hG_ne : G ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdegG; omega
  have hQ_ne : Q ≠ 0 := by rintro rfl; exact hG_ne (by rw [hG, mul_zero])
  have hdegQ : Q.natDegree = 1 := by
    have hmul_deg : G.natDegree = P.natDegree + Q.natDegree := by
      rw [hG, mul_comm, natDegree_mul hQ_ne hmon.ne_zero, add_comm]
    omega
  have hG' : G = (C (Q.coeff 1) * X + C (Q.coeff 0)) * P := by
    rw [hG, mul_comm]
    exact congrArg (· * P) (eq_X_add_C_of_natDegree_le_one hdegQ.le)
  have hc0 : G.coeff 0 = Q.coeff 0 := by
    have h0 := congrArg (fun f : ℤ[X] ↦ f.coeff 0) hG'
    simp only [mul_coeff_zero, coeff_add, coeff_X_zero, mul_zero, coeff_C_zero, zero_add,
      hrec.coeff_zero_eq_one hmon, mul_one] at h0
    exact h0
  have hcd1 : G.coeff (d + 1) = Q.coeff 1 := by
    have hlc := congrArg leadingCoeff hG
    rw [leadingCoeff_mul, hmon.leadingCoeff, one_mul, leadingCoeff, leadingCoeff, hdegG,
      hdegQ] at hlc
    exact hlc
  rw [hc0, hcd1]
  exact hG'

private lemma exists_eq_singleClassFamilyPoly_add_C_mul {d : ℕ} (hd : 2 ≤ d) {m : ℤ} {P : ℤ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = d) (hrec : IsReciprocal P)
    (hcong : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff j ≡ -1 [ZMOD m]) :
    ∃ S : ℤ[X], P = singleClassFamilyPoly d (-1) + C m * S := by
  set R : ℤ[X] := singleClassFamilyPoly d (-1)
  have hdvd : ∀ k : ℕ, m ∣ (P - R).coeff k := fun k ↦ by
    rw [coeff_sub, coeff_singleClassFamilyPoly hd]
    by_cases hk_end : k = 0 ∨ k = d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_end h]
      rcases hk_end with rfl | rfl
      · rw [hrec.coeff_zero_eq_one hmon, sub_self]; exact dvd_zero m
      · rw [← hdeg, hmon.coeff_natDegree, sub_self]; exact dvd_zero m
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_end]
      by_cases hk_mid : 1 ≤ k ∧ k ≤ d - 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_mid h, sub_neg_eq_add]
        exact (hcong k hk_mid.1 hk_mid.2).symm.dvd
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_mid]
        rw [coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
        exact dvd_zero m
  refine ⟨∑ k ∈ (P - R).support, monomial k ((P - R).coeff k / m), ?_⟩
  have hsub_eq : P - R = C m * ∑ k ∈ (P - R).support, monomial k ((P - R).coeff k / m) := by
    ext k
    rw [coeff_C_mul, finsetSum_coeff]
    simp_rw [coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
    by_cases hk : k ∈ (P - R).support
    · simp only [hk, ↓reduceIte]; exact (Int.mul_ediv_cancel' (hdvd k)).symm
    · simp only [hk, ↓reduceIte, mul_zero]; exact notMem_support_iff.mp hk
  linear_combination hsub_eq

private lemma le_norm_resultant_of_pow_dvd {d : ℕ} {P G : ℤ[X]} (hmon : P.Monic)
    (hdeg : P.natDegree = d) {m : ℕ} (hdvd : (m : ℤ) ^ P.natDegree ∣ P.resultant G)
    (hne : P.resultant G ≠ 0) {H : ℂ[X]} (hmap : G.map (Int.castRingHom ℂ) = H) :
    (m : ℝ) ^ d ≤ ‖(P.map (Int.castRingHom ℂ)).resultant H‖ := by
  subst hdeg
  subst hmap
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  have hres_map : (P.map φ).resultant (G.map φ) = φ (P.resultant G) :=
    resultant_map_of_natDegree_eq φ (hmon.natDegree_map φ)
      (natDegree_map_eq_of_injective (RingHom.injective_int φ) G)
  rw [hres_map]
  have hle_abs : (m : ℤ) ^ P.natDegree ≤ |P.resultant G| := by
    rcases lt_trichotomy (P.resultant G) 0 with hneg | h0 | hpos
    · rw [abs_of_neg hneg]; exact Int.le_of_dvd (neg_pos.mpr hneg) (dvd_neg.mpr hdvd)
    · exact absurd h0 hne
    · rw [abs_of_pos hpos]; exact Int.le_of_dvd hpos hdvd
  have hreal : (m : ℝ) ^ P.natDegree ≤ |(P.resultant G : ℝ)| := by exact_mod_cast hle_abs
  simpa [φ, Complex.norm_intCast] using hreal

private lemma norm_resultant_le_mahler_of_deg {d k : ℕ} {P : ℤ[X]} (hmon : P.Monic)
    (hdegP : P.natDegree = d) {H : ℂ[X]} (hdegH : H.natDegree = k) :
    ‖(P.map (Int.castRingHom ℂ)).resultant H‖ ≤
      H.circleSupNorm ^ d * (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ k := by
  subst hdegP
  subst hdegH
  exact norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow hmon H

private lemma norm_resultant_mul_right {f : ℂ[X]} (hf : f.Monic) (g₁ g₂ : ℂ[X]) :
    ‖f.resultant (g₁ * g₂)‖ = ‖f.resultant g₁‖ * ‖f.resultant g₂‖ := by
  have hres : ∀ g : ℂ[X], ‖f.resultant g‖ = (f.roots.map fun z ↦ ‖g.eval z‖).prod := fun g ↦ by
    have hr : f.resultant g = (f.roots.map g.eval).prod := by
      simpa [hf.leadingCoeff] using
        resultant_eq_prod_eval f g g.natDegree le_rfl (IsAlgClosed.splits f)
    rw [hr, Multiset.norm_prod_map]
  rw [hres, hres, hres]
  have hmap : (f.roots.map fun z ↦ ‖(g₁ * g₂).eval z‖) =
      f.roots.map fun z ↦ ‖g₁.eval z‖ * ‖g₂.eval z‖ :=
    Multiset.map_congr rfl fun z _ ↦ by simp [eval_mul]
  rw [hmap, Multiset.prod_map_mul]

private lemma rpow_div_le_of_pow_le_pow_mul_pow {b C M : ℝ} {d k : ℕ} (hb : 0 ≤ b) (hC : 0 < C)
    (hM : 0 ≤ M) (hk : 0 < k) (hineq : b ^ d ≤ C ^ d * M ^ k) :
    (b / C) ^ ((d : ℝ) / (k : ℝ)) ≤ M := by
  have hdiv : (b / C) ^ d ≤ M ^ k := by
    rw [div_pow, div_le_iff₀ (pow_pos hC d)]
    linarith
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hrpow := Real.rpow_le_rpow
    (pow_nonneg (div_nonneg hb hC.le) d) hdiv (inv_nonneg.mpr hkR.le)
  have hlhs : ((b / C) ^ d) ^ (k : ℝ)⁻¹ = (b / C) ^ ((d : ℝ) / (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hb hC.le), ← div_eq_mul_inv]
  have hrhs : (M ^ k) ^ (k : ℝ)⁻¹ = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM, mul_inv_cancel₀ hkR.ne', Real.rpow_one]
  rwa [hlhs, hrhs] at hrpow

private noncomputable def fourTermPoly (d : ℕ) (a₀ a₁ a₂ a₃ : ℤ) : ℤ[X] :=
  C a₀ + C a₁ * X + C a₂ * X ^ d + C a₃ * X ^ (d + 1)

private lemma coeff_fourTermPoly_zero {d : ℕ} (hd : 2 ≤ d) (a₀ a₁ a₂ a₃ : ℤ) :
    (fourTermPoly d a₀ a₁ a₂ a₃).coeff 0 = a₀ := by
  simp only [fourTermPoly, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
  split_ifs <;> first | contradiction | omega

private lemma coeff_fourTermPoly_one {d : ℕ} (hd : 2 ≤ d) (a₀ a₁ a₂ a₃ : ℤ) :
    (fourTermPoly d a₀ a₁ a₂ a₃).coeff 1 = a₁ := by
  simp only [fourTermPoly, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
  split_ifs <;> first | contradiction | omega

private lemma coeff_fourTermPoly_succ {d : ℕ} (hd : 2 ≤ d) (a₀ a₁ a₂ a₃ : ℤ) :
    (fourTermPoly d a₀ a₁ a₂ a₃).coeff (d + 1) = a₃ := by
  simp only [fourTermPoly, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
  split_ifs <;> first | contradiction | omega

private lemma natDegree_fourTermPoly {d : ℕ} (hd : 2 ≤ d) (a₀ a₁ a₂ a₃ : ℤ) (ha₃ : a₃ ≠ 0) :
    (fourTermPoly d a₀ a₁ a₂ a₃).natDegree = d + 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · simp only [fourTermPoly, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
    split_ifs <;> omega
  · rwa [coeff_fourTermPoly_succ hd]

private lemma one_sub_X_mul_singleClassFamilyPoly_neg_one {d : ℕ} (hd : 1 ≤ d) :
    (1 - X : ℤ[X]) * singleClassFamilyPoly d (-1) = 1 - 2 * X + 2 * X ^ d - X ^ (d + 1) := by
  have h := mul_X_sub_one_singleClassFamilyPoly hd (-1)
  have hC : (C (-1 - 1 : ℤ) : ℤ[X]) = -2 := by norm_num
  rw [hC] at h
  linear_combination -h

private lemma eq_singleClassFamilyPoly_of_resultant_C_eq_zero {d : ℕ} (hd : 2 ≤ d) {P : ℤ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = d) (hrec : IsReciprocal P) (hirr : Irreducible P)
    (hres : P.resultant (1 - 2 * X + 2 * X ^ d - X ^ (d + 1)) = 0) :
    P = singleClassFamilyPoly d (-1) := by
  set G : ℤ[X] := fourTermPoly d 1 (-2) 2 (-1)
  have hG_eq : (1 - 2 * X + 2 * X ^ d - X ^ (d + 1) : ℤ[X]) = G := by
    dsimp [G, fourTermPoly]; simp; ring
  rw [hG_eq] at hres
  have hlin := eq_linear_mul_of_resultant_eq_zero hmon hdeg hrec hirr
    (natDegree_fourTermPoly hd 1 (-2) 2 (-1) (by decide)) hres
  rw [coeff_fourTermPoly_zero hd, coeff_fourTermPoly_succ hd] at hlin
  have hsub_ne : (1 - X : ℤ[X]) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun f : ℤ[X] ↦ f.coeff 0) h0
    simp at hc
  have hmul_eq : (1 - X : ℤ[X]) * P = (1 - X) * singleClassFamilyPoly d (-1) := by
    calc
      (1 - X : ℤ[X]) * P = (C (-1) * X + C 1) * P := by simp only [map_neg, map_one]; ring
      _ = G := hlin.symm
      _ = 1 - 2 * X + 2 * X ^ d - X ^ (d + 1) := hG_eq.symm
      _ = (1 - X) * singleClassFamilyPoly d (-1) :=
        (one_sub_X_mul_singleClassFamilyPoly_neg_one (by omega : 1 ≤ d)).symm
  have hdiff0 : (1 - X : ℤ[X]) * (P - singleClassFamilyPoly d (-1)) = 0 := by
    linear_combination hmul_eq
  rcases mul_eq_zero.mp hdiff0 with h1 | h2
  · exact absurd h1 hsub_ne
  · exact sub_eq_zero.mp h2

private lemma resultant_fourTermPoly_ne_zero_of_odd {d : ℕ} (hd : 2 ≤ d) {P : ℤ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = d) (hrec : IsReciprocal P) (hirr : Irreducible P)
    {a₁ a₂ : ℤ} (ha₁ : Odd a₁) :
    P.resultant (fourTermPoly d 2 a₁ a₂ (-2)) ≠ 0 := by
  intro h0
  set G : ℤ[X] := fourTermPoly d 2 a₁ a₂ (-2)
  have hlin := eq_linear_mul_of_resultant_eq_zero hmon hdeg hrec hirr
    (natDegree_fourTermPoly hd 2 a₁ a₂ (-2) (by decide)) h0
  rw [coeff_fourTermPoly_zero hd, coeff_fourTermPoly_succ hd] at hlin
  have hlin' : G = C (-2) * (X * P) + C 2 * P := by linear_combination hlin
  have hc1 := congrArg (fun f : ℤ[X] ↦ f.coeff 1) hlin'
  rw [coeff_fourTermPoly_one hd, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul,
    hrec.coeff_zero_eq_one hmon] at hc1
  obtain ⟨t, rfl⟩ := ha₁
  omega

/-! ### Subsection 6.1: The case $m = 5$ (Lemma 6.1 and Theorem 6.1) -/

/-- Auxiliary polynomial $C_d(z) = 1 - 2 z + 2 z^d - z^{d+1} \in \mathbb{C}[X]$ for the
$r \equiv -1 \pmod{m}$ resultant bounds (Lemma 6.1 and Theorem 6.3). -/
noncomputable def auxPolyNegOne5C (d : ℕ) : ℂ[X] :=
  1 - 2 * X + 2 * X ^ d - X ^ (d + 1)

/-- Unfolding equation for `auxPolyNegOne5C`. -/
theorem auxPolyNegOne5C_def (d : ℕ) :
    auxPolyNegOne5C d = 1 - 2 * X + 2 * X ^ d - X ^ (d + 1) := by
  rfl

/-- Auxiliary polynomial $D_d(z) = 2 + z - z^d - 2 z^{d+1} \in \mathbb{C}[X]$ for the
$r \equiv -1 \pmod{5}$ resultant bound (Lemma 6.1). -/
noncomputable def auxPolyNegOne5D (d : ℕ) : ℂ[X] :=
  2 + X - X ^ d - 2 * X ^ (d + 1)

/-- Unfolding equation for `auxPolyNegOne5D`. -/
theorem auxPolyNegOne5D_def (d : ℕ) :
    auxPolyNegOne5D d = 2 + X - X ^ d - 2 * X ^ (d + 1) := by
  rfl

private lemma auxPolyNegOne5CD_unit_ident {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (u : ℂ) :
    -((c : ℂ) - (s : ℂ) * Complex.I) *
        ((1 - 2 * ((c : ℂ) + (s : ℂ) * Complex.I) + 2 * u -
            u * ((c : ℂ) + (s : ℂ) * Complex.I)) *
          (2 + ((c : ℂ) + (s : ℂ) * Complex.I) - u -
            2 * (u * ((c : ℂ) + (s : ℂ) * Complex.I)))) =
      (3 + 4 * (s : ℂ) * Complex.I) - 6 * (c : ℂ) * u +
        (3 - 4 * (s : ℂ) * Complex.I) * u ^ 2 := by
  set z : ℂ := (c : ℂ) + (s : ℂ) * Complex.I
  set zBar : ℂ := (c : ℂ) - (s : ℂ) * Complex.I
  have h1 : -zBar * (2 - 3 * z - 2 * z ^ 2) = 3 + 4 * (s : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [zBar, z, sq]; linear_combination (3 + 2 * c) * hcs
    · simp [zBar, z, sq]; linear_combination 2 * s * hcs
  have h2 : -zBar * (3 * (1 + z ^ 2)) = -6 * (c : ℂ) := by
    apply Complex.ext
    · simp [zBar, z, sq]; linear_combination -3 * c * hcs
    · simp [zBar, z, sq]; linear_combination -3 * s * hcs
  have h3 : zBar * (2 + 3 * z - 2 * z ^ 2) = 3 - 4 * (s : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [zBar, z, sq]; linear_combination (3 - 2 * c) * hcs
    · simp [zBar, z, sq]; linear_combination -2 * s * hcs
  calc
    -zBar * ((1 - 2 * z + 2 * u - u * z) * (2 + z - u - 2 * (u * z))) =
        (-zBar * (2 - 3 * z - 2 * z ^ 2)) + (-zBar * (3 * (1 + z ^ 2))) * u +
          (zBar * (2 + 3 * z - 2 * z ^ 2)) * u ^ 2 := by ring
    _ = (3 + 4 * (s : ℂ) * Complex.I) - 6 * (c : ℂ) * u +
          (3 - 4 * (s : ℂ) * Complex.I) * u ^ 2 := by rw [h1, h2, h3]; ring

/-- **Lemma 6.1**: for every even integer $d \ge 2$,
$\|C_d D_d\|_{\mathbb{T}} \le 25 / 2$. -/
theorem circleSupNorm_auxPolyNegOne5C_mul_D_le {d : ℕ} (hd : 2 ≤ d) (heven : Even d) :
    (auxPolyNegOne5C d * auxPolyNegOne5D d).circleSupNorm ≤ 25 / 2 := by
  obtain ⟨k, rfl⟩ := heven
  have hk_sub : k + k - 2 + 2 = k + k := Nat.sub_add_cancel hd
  refine circleSupNorm_le_iff.mpr fun z hz ↦ ?_
  let c : ℝ := z.re
  let s : ℝ := z.im
  let u : ℂ := z ^ (k + k)
  have hz_eq : z = (c : ℂ) + (s : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz, one_pow, Complex.normSq_apply] at h
    linear_combination h
  have hu_norm : ‖u‖ = 1 := by dsimp [u]; rw [← hk_sub, norm_pow, hz, one_pow]
  have hconj_norm : ‖(c : ℂ) - (s : ℂ) * Complex.I‖ = 1 := by
    have hconj : (c : ℂ) - (s : ℂ) * Complex.I = starRingEnd ℂ z := by
      conv_rhs => rw [hz_eq]
      simp; ring
    rw [hconj, RCLike.norm_conj, hz]
  have heval_eq : (auxPolyNegOne5C (k + k) * auxPolyNegOne5D (k + k)).eval z =
      (1 - 2 * z + 2 * u - u * z) * (2 + z - u - 2 * (u * z)) := by
    simp only [auxPolyNegOne5C_def, auxPolyNegOne5D_def, eval_mul, eval_sub, eval_add, eval_one,
      eval_ofNat, eval_X, eval_pow]
    rw [pow_succ]
  have hident : -((c : ℂ) - (s : ℂ) * Complex.I) *
      ((auxPolyNegOne5C (k + k) * auxPolyNegOne5D (k + k)).eval z) =
      (3 + 4 * (s : ℂ) * Complex.I) - 6 * (c : ℂ) * u +
        (3 - 4 * (s : ℂ) * Complex.I) * u ^ 2 := by
    rw [heval_eq]; conv_lhs => rw [hz_eq]
    exact auxPolyNegOne5CD_unit_ident hcs u
  have hnorm_eq : ‖(auxPolyNegOne5C (k + k) * auxPolyNegOne5D (k + k)).eval z‖ =
      ‖(3 + 4 * (s : ℂ) * Complex.I) - 6 * (c : ℂ) * u +
        (3 - 4 * (s : ℂ) * Complex.I) * u ^ 2‖ := by
    have h1 := congrArg norm hident
    rwa [norm_mul, norm_neg, hconj_norm, one_mul] at h1
  have h25_nonneg : 0 ≤ 25 - 16 * c ^ 2 := by nlinarith
  have hnorm_plus : ‖(3 : ℂ) + 4 * (s : ℂ) * Complex.I‖ = Real.sqrt (25 - 16 * c ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp; congr 1; nlinarith
  have hnorm_minus : ‖(3 : ℂ) - 4 * (s : ℂ) * Complex.I‖ = Real.sqrt (25 - 16 * c ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp; congr 1; nlinarith
  have hnorm_mid : ‖(6 : ℂ) * (c : ℂ) * u‖ = 6 * |c| := by
    rw [norm_mul, norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have htri : ‖(3 + 4 * (s : ℂ) * Complex.I) - 6 * (c : ℂ) * u +
      (3 - 4 * (s : ℂ) * Complex.I) * u ^ 2‖ ≤
      2 * Real.sqrt (25 - 16 * c ^ 2) + 6 * |c| := by
    calc
      ‖(3 + 4 * (s : ℂ) * Complex.I) - 6 * (c : ℂ) * u +
          (3 - 4 * (s : ℂ) * Complex.I) * u ^ 2‖
          ≤ ‖(3 + 4 * (s : ℂ) * Complex.I) - 6 * (c : ℂ) * u‖ +
            ‖(3 - 4 * (s : ℂ) * Complex.I) * u ^ 2‖ := norm_add_le _ _
      _ ≤ ‖(3 : ℂ) + 4 * (s : ℂ) * Complex.I‖ + ‖(6 : ℂ) * (c : ℂ) * u‖ +
            ‖(3 - 4 * (s : ℂ) * Complex.I) * u ^ 2‖ := by gcongr; exact norm_sub_le _ _
      _ = 2 * Real.sqrt (25 - 16 * c ^ 2) + 6 * |c| := by
            rw [hnorm_plus, hnorm_mid, norm_mul, hnorm_minus, norm_pow, hu_norm, one_pow, mul_one]
            ring
  set A : ℝ := Real.sqrt (25 - 16 * c ^ 2)
  have hA_sq : A ^ 2 = 25 - 16 * c ^ 2 := Real.sq_sqrt h25_nonneg
  have hsq_le : (2 * A + 6 * |c|) ^ 2 ≤ (25 / 2 : ℝ) ^ 2 := by
    have hsos : (25 / 2 : ℝ) ^ 2 - (2 * A + 6 * |c|) ^ 2 =
        (3 / 2 * A - 8 * |c|) ^ 2 - (25 / 4) * (A ^ 2 + 16 * |c| ^ 2 - 25) := by ring
    have hsum : A ^ 2 + 16 * |c| ^ 2 - 25 = 0 := by rw [sq_abs, hA_sq]; ring
    nlinarith [sq_nonneg (3 / 2 * A - 8 * |c|)]
  rw [hnorm_eq]
  exact htri.trans ((sq_le_sq₀ (by positivity) (by norm_num)).mp hsq_le)

private lemma rpow_two_deg_le_mahlerMeasure_of_mod_five_neg_one {d : ℕ} (hd : 2 ≤ d)
    (heven : Even d) {P : ℤ[X]} (hmon : P.Monic) (hdeg : P.natDegree = d) (hrec : IsReciprocal P)
    (hirr : Irreducible P) (hnocyc : HasNoCyclotomicFactors P)
    (hcong : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff j ≡ -1 [ZMOD 5]) :
    (2 : ℝ) ^ ((d : ℝ) / (2 * (d : ℝ) + 2)) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  let C_int : ℤ[X] := 1 - 2 * X + 2 * X ^ d - X ^ (d + 1)
  let D_int : ℤ[X] := 2 + X - X ^ d - 2 * X ^ (d + 1)
  have hC_four : C_int = fourTermPoly d 1 (-2) 2 (-1) := by
    dsimp [C_int, fourTermPoly]; simp; ring
  have hD_four : D_int = fourTermPoly d 2 1 (-1) (-2) := by
    dsimp [D_int, fourTermPoly]; simp; ring
  have hC_deg : C_int.natDegree = d + 1 :=
    hC_four ▸ natDegree_fourTermPoly hd 1 (-2) 2 (-1) (by decide)
  have hD_deg : D_int.natDegree = d + 1 :=
    hD_four ▸ natDegree_fourTermPoly hd 2 1 (-1) (-2) (by decide)
  by_cases hresC : P.resultant C_int = 0
  · have hP_eq := eq_singleClassFamilyPoly_of_resultant_C_eq_zero hd hmon hdeg hrec hirr hresC
    subst hP_eq
    have hrho_le := quarticRho_le_mahlerMeasure_singleClassFamilyPoly hd heven hnocyc
    have hexp_lt : (d : ℝ) / (2 * (d : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hrpow_le : (2 : ℝ) ^ ((d : ℝ) / (2 * (d : ℝ) + 2)) ≤ Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_lt
    exact hrpow_le.trans (sqrt_two_lt_quarticRho.le.trans hrho_le)
  · have hresD : P.resultant D_int ≠ 0 :=
      hD_four ▸ resultant_fourTermPoly_ne_zero_of_odd hd hmon hdeg hrec hirr ⟨0, rfl⟩
    obtain ⟨S, hPS⟩ := exists_eq_singleClassFamilyPoly_add_C_mul hd hmon hdeg hrec hcong
    have hmulR := one_sub_X_mul_singleClassFamilyPoly_neg_one (by omega : 1 ≤ d)
    have hC_sub : C_int = (1 - X) * P + C (5 : ℤ) * (-(1 - X) * S) := by
      have hR : singleClassFamilyPoly d (-1) = P - C (5 : ℤ) * S := by linear_combination -hPS
      dsimp [C_int]; rw [← hmulR, hR]; ring
    have hD_sub : D_int = 2 * (1 - X) * P + C (5 : ℤ) * (X - X ^ d - 2 * (1 - X) * S) := by
      have hDC : D_int = 2 * C_int + C (5 : ℤ) * (X - X ^ d) := by
        dsimp [D_int, C_int]; simp; ring
      rw [hDC, hC_sub]; ring
    let φ : ℤ →+* ℂ := Int.castRingHom ℂ
    have hmapC : C_int.map φ = auxPolyNegOne5C d := by simp [C_int, auxPolyNegOne5C_def]
    have hmapD : D_int.map φ = auxPolyNegOne5D d := by simp [D_int, auxPolyNegOne5D_def]
    have hleC : (5 : ℝ) ^ d ≤ ‖(P.map φ).resultant (auxPolyNegOne5C d)‖ :=
      le_norm_resultant_of_pow_dvd hmon hdeg
        (pow_dvd_resultant_of_sub_eq_mul hmon 5 hC_sub) hresC hmapC
    have hleD : (5 : ℝ) ^ d ≤ ‖(P.map φ).resultant (auxPolyNegOne5D d)‖ :=
      le_norm_resultant_of_pow_dvd hmon hdeg
        (pow_dvd_resultant_of_sub_eq_mul hmon 5 hD_sub) hresD hmapD
    have hdegC_C : (auxPolyNegOne5C d).natDegree = d + 1 := by
      rw [← hmapC, natDegree_map_eq_of_injective (RingHom.injective_int φ), hC_deg]
    have hdegD_C : (auxPolyNegOne5D d).natDegree = d + 1 := by
      rw [← hmapD, natDegree_map_eq_of_injective (RingHom.injective_int φ), hD_deg]
    have hCD_deg : (auxPolyNegOne5C d * auxPolyNegOne5D d).natDegree = 2 * d + 2 := by
      rw [natDegree_mul (fun h0 ↦ by simp [h0] at hdegC_C) (fun h0 ↦ by simp [h0] at hdegD_C),
        hdegC_C, hdegD_C]
      omega
    have h25_pow : (25 : ℝ) ^ d ≤
        (25 / 2 : ℝ) ^ d * (P.map φ).mahlerMeasure ^ (2 * d + 2) := by
      calc
        (25 : ℝ) ^ d = (5 : ℝ) ^ d * (5 : ℝ) ^ d := by rw [← mul_pow]; norm_num
        _ ≤ ‖(P.map φ).resultant (auxPolyNegOne5C d)‖ *
              ‖(P.map φ).resultant (auxPolyNegOne5D d)‖ :=
            mul_le_mul hleC hleD (by positivity) (by positivity)
        _ = ‖(P.map φ).resultant (auxPolyNegOne5C d * auxPolyNegOne5D d)‖ :=
            (norm_resultant_mul_right (hmon.map φ) _ _).symm
        _ ≤ (auxPolyNegOne5C d * auxPolyNegOne5D d).circleSupNorm ^ d *
              (P.map φ).mahlerMeasure ^ (2 * d + 2) :=
            norm_resultant_le_mahler_of_deg hmon hdeg hCD_deg
        _ ≤ (25 / 2 : ℝ) ^ d * (P.map φ).mahlerMeasure ^ (2 * d + 2) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (circleSupNorm_nonneg _)
                (circleSupNorm_auxPolyNegOne5C_mul_D_le hd heven) d)
              (pow_nonneg (mahlerMeasure_nonneg _) _)
    have hrpow := rpow_div_le_of_pow_le_pow_mul_pow (by norm_num) (by norm_num)
      (mahlerMeasure_nonneg _) (by omega : 0 < 2 * d + 2) h25_pow
    rwa [show (25 : ℝ) / (25 / 2 : ℝ) = 2 by norm_num,
      show ((2 * d + 2 : ℕ) : ℝ) = 2 * (d : ℝ) + 2 by push_cast; ring] at hrpow

private lemma quartic_ivp_pos {P : ℤ[X]} (hmon : P.Monic) {x₂ : ℝ} (hle : 3 / 2 ≤ x₂)
    (hx₁ : aeval (3 / 2 : ℝ) P ≤ 0) (hx₂ : 0 ≤ aeval x₂ P) :
    3 / 2 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨r, hr_mem, hr0⟩ :=
    intermediate_value_Icc hle (continuous_aeval_real P).continuousOn ⟨hx₁, hx₂⟩
  exact (hr_mem.1.trans (le_abs_self r)).trans
    (real_abs_le_mahlerMeasure_of_aeval_eq_zero hmon hr0)

private lemma quartic_ivp_neg {P : ℤ[X]} (hmon : P.Monic) {x₁ : ℝ} (hle : x₁ ≤ -3 / 2)
    (hx₁ : 0 ≤ aeval x₁ P) (hx₂ : aeval (-3 / 2 : ℝ) P ≤ 0) :
    3 / 2 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨r, hr_mem, hr0⟩ :=
    intermediate_value_Icc' hle (continuous_aeval_real P).continuousOn ⟨hx₂, hx₁⟩
  have hr_abs : 3 / 2 ≤ |r| := by
    rw [abs_of_nonpos (by linarith [hr_mem.2])]
    linarith [hr_mem.2]
  exact hr_abs.trans (real_abs_le_mahlerMeasure_of_aeval_eq_zero hmon hr0)

private lemma aeval_reciprocal_quartic (a b : ℤ) (x : ℝ) :
    aeval x (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C a * X + 1 : ℤ[X]) =
      x ^ 4 + (a : ℝ) * x ^ 3 + (b : ℝ) * x ^ 2 + (a : ℝ) * x + 1 := by
  simp

private lemma three_div_two_le_mahlerMeasure_quartic_special :
    3 / 2 ≤
      ((X ^ 4 - X ^ 3 + C 4 * X ^ 2 - X + 1 : ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure := by
  set P₀ : ℤ[X] := X ^ 4 - X ^ 3 + C 4 * X ^ 2 - X + 1
  have hmonP₀ : P₀.Monic := by dsimp [P₀]; monicity!
  let β : ℂ := (1 + Complex.I * Real.sqrt 7) / 2
  have hsq7 : ((Real.sqrt 7 : ℂ)) ^ 2 = 7 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hβ_sq : β ^ 2 - β + 2 = 0 := by
    calc
      β ^ 2 - β + 2 = (Complex.I ^ 2 * (Real.sqrt 7 : ℂ) ^ 2 + 7) / 4 := by dsimp [β]; ring
      _ = 0 := by rw [Complex.I_sq, hsq7]; norm_num
  let q : ℂ[X] := X ^ 2 - C β * X + 1
  have hq_mon : q.Monic := by dsimp [q]; monicity!
  have hq_deg : q.degree ≠ 0 := by
    rw [degree_eq_natDegree hq_mon.ne_zero]
    have hnd : q.natDegree = 2 := by dsimp [q]; compute_degree!
    rw [hnd]; decide
  obtain ⟨z₁, hz₁_root⟩ := IsAlgClosed.exists_root q hq_deg
  have hz₁_eq : z₁ ^ 2 - β * z₁ + 1 = 0 := by simpa [q, IsRoot.def] using hz₁_root
  have hz₁_ne : z₁ ≠ 0 := by rintro rfl; norm_num at hz₁_eq
  let w : ℂ := if 1 ≤ ‖z₁‖ then z₁ else z₁⁻¹
  have hw_ge1 : 1 ≤ ‖w‖ := by
    dsimp [w]; split_ifs with h1
    · exact h1
    · push Not at h1; rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.mpr hz₁_ne)).mpr h1.le
  have hw_quad : w ^ 2 - β * w + 1 = 0 := by
    dsimp [w]; split_ifs with h1
    · exact hz₁_eq
    · field_simp [hz₁_ne]; linear_combination hz₁_eq
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hw_P₀ : aeval w P₀ = 0 := by
    have hP₀_eval : aeval w P₀ = w ^ 4 - w ^ 3 + 4 * w ^ 2 - w + 1 := by
      simp only [P₀, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_one]; norm_num
    rw [hP₀_eval]
    linear_combination (w ^ 2 + β * w - w + 1) * hw_quad + w ^ 2 * hβ_sq
  have hw_sum : w + w⁻¹ = β := by field_simp [hw_ne]; linear_combination hw_quad
  have him_eq : Real.sqrt 7 / 2 = w.im * (1 - 1 / ‖w‖ ^ 2) := by
    have him := congrArg Complex.im hw_sum
    have hβ_im : β.im = Real.sqrt 7 / 2 := by simp [β, add_div]
    rw [Complex.add_im, Complex.inv_im, Complex.normSq_eq_norm_sq, hβ_im] at him
    linarith [show w.im + -w.im / ‖w‖ ^ 2 = w.im * (1 - 1 / ‖w‖ ^ 2) by ring]
  have hdiff_ge : Real.sqrt 7 / 2 ≤ ‖w‖ - 1 / ‖w‖ := by
    have hfactor : 0 ≤ 1 - 1 / ‖w‖ ^ 2 := by
      rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
    have him_le : w.im ≤ ‖w‖ := (le_abs_self w.im).trans (Complex.abs_im_le_norm w)
    calc
      Real.sqrt 7 / 2 = w.im * (1 - 1 / ‖w‖ ^ 2) := him_eq
      _ ≤ ‖w‖ * (1 - 1 / ‖w‖ ^ 2) := mul_le_mul_of_nonneg_right him_le hfactor
      _ = ‖w‖ - 1 / ‖w‖ := by field_simp [show ‖w‖ ≠ 0 by linarith]
  have hw_gt : 3 / 2 < ‖w‖ := by
    by_contra hle; push Not at hle
    have hinv_ge : 2 / 3 ≤ 1 / ‖w‖ := by rw [le_div_iff₀ (by linarith)]; linarith
    have hsq := (sq_le_sq₀ (by positivity) (by norm_num)).mpr
      (by linarith : Real.sqrt 7 / 2 ≤ 5 / 6)
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact hw_gt.le.trans (norm_le_mahlerMeasure_of_aeval_eq_zero hmonP₀ hw_P₀)

private lemma two_rpow_three_div_seven_le_three_div_two :
    (2 : ℝ) ^ (3 / 7 : ℝ) ≤ 3 / 2 := by
  have hpow : ((2 : ℝ) ^ (3 / 7 : ℝ)) ^ 7 ≤ (3 / 2 : ℝ) ^ 7 := by
    rw [← Real.rpow_natCast _ 7, ← Real.rpow_mul (by norm_num)]; norm_num
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 7 ≠ 0)).mp hpow

/-- **Theorem 6.1**: for an even integer $d \ge 2$ and a monic, irreducible,
reciprocal polynomial $P \in \mathbb{Z}[X]$ of degree $d$ with no cyclotomic factors whose
interior coefficients satisfy $a_j \equiv -1 \pmod{5}$ ($1 \le j \le d - 1$), we have
$M(P) \ge 2^{3/7}$, and if $d \ge 6$ then $M(P) \ge 2^{d / (2 d + 2)} \ge 2^{3/7}$. -/
theorem mahlerMeasure_ge_of_mod_five_neg_one {d : ℕ} (hd : 2 ≤ d) (heven : Even d)
    {P : ℤ[X]} (hmon : P.Monic) (hdeg : P.natDegree = d) (hrec : IsReciprocal P)
    (hirr : Irreducible P) (hnocyc : HasNoCyclotomicFactors P)
    (hcong : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff j ≡ -1 [ZMOD 5]) :
    (2 : ℝ) ^ (3 / 7 : ℝ) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      (6 ≤ d →
        (2 : ℝ) ^ ((d : ℝ) / (2 * (d : ℝ) + 2)) ≤
          (P.map (Int.castRingHom ℂ)).mahlerMeasure ∧
        (2 : ℝ) ^ (3 / 7 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / (2 * (d : ℝ) + 2))) := by
  have hdeg_bound :=
    rpow_two_deg_le_mahlerMeasure_of_mod_five_neg_one hd heven hmon hdeg hrec hirr hnocyc hcong
  have hmono6 : 6 ≤ d → (2 : ℝ) ^ (3 / 7 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / (2 * (d : ℝ) + 2)) :=
    fun hd6 ↦ by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd6
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  refine ⟨?_, fun hd6 ↦ ⟨hdeg_bound, hmono6 hd6⟩⟩
  rcases le_or_gt 6 d with hd6 | hd_lt6
  · exact (hmono6 hd6).trans hdeg_bound
  · obtain ⟨k, rfl⟩ := heven
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · have hquad := eq_quadratic_of_monic_reciprocal_natDegree_two hmon hrec hdeg
      set a : ℤ := P.coeff 1
      have ha_mod : a % 5 = 4 := by
        have hm := hcong 1 le_rfl le_rfl
        change a % 5 = (-1 : ℤ) % 5 at hm; norm_num at hm; exact hm
      have ha3 : 3 ≤ |a| :=
        three_le_abs_of_quadratic_hasNoCyclotomicFactors (hquad ▸ hnocyc)
      have ha4 : 4 ≤ |a| := by
        rcases le_or_gt 0 a with hap | han
        · rw [abs_of_nonneg hap] at ha3 ⊢; omega
        · rw [abs_of_neg han] at ha3 ⊢; omega
      have hm_quad := two_add_sqrt_three_le_mahlerMeasure_quadratic ha4
      rw [← hquad] at hm_quad
      exact (two_rpow_three_div_seven_le_three_div_two.trans
        (by linarith [Real.sqrt_nonneg 3] : (3 / 2 : ℝ) ≤ 2 + Real.sqrt 3)).trans hm_quad
    · have hdeg4 : P.natDegree = 4 := hdeg
      refine two_rpow_three_div_seven_le_three_div_two.trans ?_
      by_contra hlt; push Not at hlt
      set a : ℤ := P.coeff 1
      set b : ℤ := P.coeff 2
      have hP_eq : P = X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C a * X + 1 := by
        have h0 : P.coeff 0 = 1 := hrec.coeff_zero_eq_one hmon
        have h3 : P.coeff 3 = a := by
          have hs := (hrec.coeff_symm (by omega : 1 ≤ P.natDegree)).symm
          rwa [hdeg4] at hs
        have h4 : P.coeff 4 = 1 := by rw [← hdeg4, hmon.coeff_natDegree]
        ext n
        simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
        rcases n with _ | _ | _ | _ | _ | n
        · simp [h0]
        · simp [a]
        · simp [b]
        · simp [h3]
        · simp [h4]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + 5)]; simp
      let φ : ℤ →+* ℂ := Int.castRingHom ℂ
      have hdeg_map : (P.map φ).natDegree = 4 := by rw [hmon.natDegree_map φ, hdeg4]
      have ha_bound : |(a : ℝ)| < 6 := by
        have h1 := norm_coeff_le_choose_mul_mahlerMeasure 1 (P.map φ)
        rw [hdeg_map, coeff_map] at h1
        have hchoose : (Nat.choose 4 1 : ℝ) = 4 := by
          exact_mod_cast (by decide : Nat.choose 4 1 = 4)
        have ha_norm : ‖φ a‖ = |(a : ℝ)| := by simp [φ, Complex.norm_intCast]
        rw [hchoose, ha_norm] at h1; linarith
      have hb_bound : |(b : ℝ)| < 9 := by
        have h2 := norm_coeff_le_choose_mul_mahlerMeasure 2 (P.map φ)
        rw [hdeg_map, coeff_map] at h2
        have hchoose : (Nat.choose 4 2 : ℝ) = 6 := by
          exact_mod_cast (by decide : Nat.choose 4 2 = 6)
        have hb_norm : ‖φ b‖ = |(b : ℝ)| := by simp [φ, Complex.norm_intCast]
        rw [hchoose, hb_norm] at h2; linarith
      have ha_lt : -6 < a ∧ a < 6 :=
        ⟨by exact_mod_cast (abs_lt.mp ha_bound).1, by exact_mod_cast (abs_lt.mp ha_bound).2⟩
      have hb_lt : -9 < b ∧ b < 9 :=
        ⟨by exact_mod_cast (abs_lt.mp hb_bound).1, by exact_mod_cast (abs_lt.mp hb_bound).2⟩
      have ha_mod : a % 5 = 4 := by
        have hm := hcong 1 (by decide) (by decide)
        change a % 5 = (-1 : ℤ) % 5 at hm; norm_num at hm; exact hm
      have hb_mod : b % 5 = 4 := by
        have hm := hcong 2 (by decide) (by decide)
        change b % 5 = (-1 : ℤ) % 5 at hm; norm_num at hm; exact hm
      have ha_cases : a = -1 ∨ a = 4 := by omega
      have hb_cases : b = -6 ∨ b = -1 ∨ b = 4 := by omega
      have hge32 : 3 / 2 ≤ (P.map φ).mahlerMeasure := by
        rcases ha_cases with ha_eq | ha_eq <;> rcases hb_cases with hb_eq | hb_eq | hb_eq
        · refine quartic_ivp_pos hmon (x₂ := 4) (by norm_num) ?_ ?_ <;>
          · rw [hP_eq, aeval_reciprocal_quartic, ha_eq, hb_eq]; norm_num
        · refine quartic_ivp_pos hmon (x₂ := 3) (by norm_num) ?_ ?_ <;>
          · rw [hP_eq, aeval_reciprocal_quartic, ha_eq, hb_eq]; norm_num
        · have hP₀ : P = X ^ 4 - X ^ 3 + C 4 * X ^ 2 - X + 1 := by
            rw [hP_eq, ha_eq, hb_eq]; simp; ring
          exact hP₀ ▸ three_div_two_le_mahlerMeasure_quartic_special
        · refine quartic_ivp_neg hmon (x₁ := -6) (by norm_num) ?_ ?_ <;>
          · rw [hP_eq, aeval_reciprocal_quartic, ha_eq, hb_eq]; norm_num
        · refine quartic_ivp_neg hmon (x₁ := -5) (by norm_num) ?_ ?_ <;>
          · rw [hP_eq, aeval_reciprocal_quartic, ha_eq, hb_eq]; norm_num
        · refine quartic_ivp_neg hmon (x₁ := -4) (by norm_num) ?_ ?_ <;>
          · rw [hP_eq, aeval_reciprocal_quartic, ha_eq, hb_eq]; norm_num
      linarith

/-! ### Subsection 6.2: The case $m = 3$ (Lemma 6.2 and Theorem 6.2) -/

/-- Auxiliary polynomial $E_d(z) = 1 + z - z^d - z^{d+1} \in \mathbb{C}[X]$ for the
$r \equiv -1 \pmod{3}$ resultant bound (Lemma 6.2). -/
noncomputable def auxPolyNegOne3E (d : ℕ) : ℂ[X] :=
  1 + X - X ^ d - X ^ (d + 1)

/-- Unfolding equation for `auxPolyNegOne3E`. -/
theorem auxPolyNegOne3E_def (d : ℕ) :
    auxPolyNegOne3E d = 1 + X - X ^ d - X ^ (d + 1) := by
  rfl

/-- Auxiliary polynomial $F_d(z) = 2 - z + z^d - 2 z^{d+1} \in \mathbb{C}[X]$ for the
$r \equiv -1 \pmod{3}$ resultant bound (Lemma 6.2). -/
noncomputable def auxPolyNegOne3F (d : ℕ) : ℂ[X] :=
  2 - X + X ^ d - 2 * X ^ (d + 1)

/-- Unfolding equation for `auxPolyNegOne3F`. -/
theorem auxPolyNegOne3F_def (d : ℕ) :
    auxPolyNegOne3F d = 2 - X + X ^ d - 2 * X ^ (d + 1) := by
  rfl

/-- Auxiliary polynomial $G_d(z) = -1 + 2 z - 2 z^d + z^{d+1} \in \mathbb{C}[X]$ for the
$r \equiv -1 \pmod{3}$ resultant bound (Lemma 6.2). -/
noncomputable def auxPolyNegOne3G (d : ℕ) : ℂ[X] :=
  -1 + 2 * X - 2 * X ^ d + X ^ (d + 1)

/-- Unfolding equation for `auxPolyNegOne3G`. -/
theorem auxPolyNegOne3G_def (d : ℕ) :
    auxPolyNegOne3G d = -1 + 2 * X - 2 * X ^ d + X ^ (d + 1) := by
  rfl

private lemma auxPolyNegOne3FG_unit_ident {c s x y : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hxy : x ^ 2 + y ^ 2 = 1) :
    -((x : ℂ) - (y : ℂ) * Complex.I) * ((c : ℂ) - (s : ℂ) * Complex.I) *
        ((2 - ((c : ℂ) + (s : ℂ) * Complex.I) + ((x : ℂ) + (y : ℂ) * Complex.I) -
            2 * (((x : ℂ) + (y : ℂ) * Complex.I) * ((c : ℂ) + (s : ℂ) * Complex.I))) *
          (-1 + 2 * ((c : ℂ) + (s : ℂ) * Complex.I) - 2 * ((x : ℂ) + (y : ℂ) * Complex.I) +
            ((x : ℂ) + (y : ℂ) * Complex.I) * ((c : ℂ) + (s : ℂ) * Complex.I))) =
      ((2 * (5 * c - 4) - 2 * (5 - 4 * c) * x : ℝ) : ℂ) := by
  set z : ℂ := (c : ℂ) + (s : ℂ) * Complex.I
  set u : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  set zBar : ℂ := (c : ℂ) - (s : ℂ) * Complex.I
  set uBar : ℂ := (x : ℂ) - (y : ℂ) * Complex.I
  set aC : ℂ := 2 - z
  set bC : ℂ := 2 * z - 1
  have hu_mul : uBar * u = 1 := by
    apply Complex.ext
    · simp [uBar, u]; linear_combination hxy
    · simp [uBar, u]; ring
  have hsum_u : uBar + u = 2 * (x : ℂ) := by dsimp [uBar, u]; ring
  have hstep1 : -uBar * ((aC - u * bC) * (bC - u * aC)) =
      (aC ^ 2 + bC ^ 2) - 2 * (x : ℂ) * aC * bC := by
    linear_combination ((aC ^ 2 + bC ^ 2) - u * aC * bC) * hu_mul + aC * bC * hsum_u
  have hstep2 : zBar * (aC * bC) = 5 - 4 * (c : ℂ) := by
    apply Complex.ext
    · simp [zBar, aC, bC, z]; linear_combination (-2 * c + 5) * hcs
    · simp [zBar, aC, bC, z]; linear_combination -2 * s * hcs
  have hstep3 : zBar * (aC ^ 2 + bC ^ 2) = 2 * (5 * (c : ℂ) - 4) := by
    apply Complex.ext
    · simp [zBar, aC, bC, z, sq]; linear_combination (5 * c - 8) * hcs
    · simp [zBar, aC, bC, z, sq]; linear_combination 5 * s * hcs
  have hlhs : -uBar * zBar * ((2 - z + u - 2 * (u * z)) * (-1 + 2 * z - 2 * u + u * z)) =
      zBar * (-uBar * ((aC - u * bC) * (bC - u * aC))) := by dsimp [aC, bC]; ring
  rw [hlhs, hstep1]; push_cast
  linear_combination hstep3 - 2 * (x : ℂ) * hstep2

private lemma efg_real_sq_le (c x : ℝ) (hc : -1 ≤ c ∧ c ≤ 1) (hx : -1 ≤ x ∧ x ≤ 1) :
    128 * (1 + c) * (5 - 4 * c) ^ 2 *
        (((1 - x) / 2) * (((1 - x) / 2) - 9 * (1 - c) / (2 * (5 - 4 * c))) ^ 2) ≤ 432 := by
  set t : ℝ := (1 - x) / 2
  set h : ℝ := 9 * (1 - c) / (2 * (5 - 4 * c))
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have h54c : 0 < 5 - 4 * c := by linarith
  have hden : 2 * (5 - 4 * c) ≠ 0 := by linarith
  have hh0 : 0 ≤ h := div_nonneg (by linarith) (by positivity)
  have hprod_h : (5 - 4 * c) * h = 9 * (1 - c) / 2 := by
    dsimp [h]; rw [← div_div, mul_div_cancel₀ _ h54c.ne']
  have h1_sub_h : 1 - h = (1 + c) / (2 * (5 - 4 * c)) := by
    dsimp [h]; rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hden]; ring
  rcases le_or_gt h t with hht | hth
  · have hth_le : (t - h) ^ 2 ≤ (1 - h) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hprod_t : t * (t - h) ^ 2 ≤ (1 - h) ^ 2 :=
      (mul_le_mul_of_nonneg_right ht1 (sq_nonneg _)).trans (by linarith)
    have hbranch1 : 128 * (1 + c) * (5 - 4 * c) ^ 2 * (1 - h) ^ 2 = 32 * (1 + c) ^ 3 := by
      calc
        128 * (1 + c) * (5 - 4 * c) ^ 2 * (1 - h) ^ 2 =
            128 * (1 + c) * ((5 - 4 * c) - (5 - 4 * c) * h) ^ 2 := by ring
        _ = 128 * (1 + c) * ((5 - 4 * c) - 9 * (1 - c) / 2) ^ 2 := by rw [hprod_h]
        _ = 32 * (1 + c) ^ 3 := by ring
    calc
      128 * (1 + c) * (5 - 4 * c) ^ 2 * (t * (t - h) ^ 2)
          ≤ 128 * (1 + c) * (5 - 4 * c) ^ 2 * (1 - h) ^ 2 :=
            mul_le_mul_of_nonneg_left hprod_t (by nlinarith)
      _ = 32 * (1 + c) ^ 3 := hbranch1
      _ ≤ 32 * 2 ^ 3 := by gcongr <;> linarith
      _ ≤ 432 := by norm_num
  · have ht_le : t * (t - h) ^ 2 ≤ 4 * h ^ 3 / 27 := by
      have hsos : 4 * h ^ 3 - 27 * (t * (t - h) ^ 2) = (3 * t - h) ^ 2 * (4 * h - 3 * t) := by
        ring
      have h43 : 0 ≤ 4 * h - 3 * t := by linarith
      nlinarith [sq_nonneg (3 * t - h)]
    have hquartic : 4 * ((1 - c) ^ 3 * (1 + c)) ≤ 5 - 4 * c := by
      have hsos : (5 - 4 * c) - 4 * ((1 - c) ^ 3 * (1 + c)) = (2 * c ^ 2 - 2 * c - 1) ^ 2 := by
        ring
      nlinarith [sq_nonneg (2 * c ^ 2 - 2 * c - 1)]
    have hbranch2 : 128 * (1 + c) * (5 - 4 * c) ^ 2 * (4 * h ^ 3 / 27) =
        1728 * ((1 - c) ^ 3 * (1 + c)) / (5 - 4 * c) := by
      rw [eq_div_iff h54c.ne']
      calc
        128 * (1 + c) * (5 - 4 * c) ^ 2 * (4 * h ^ 3 / 27) * (5 - 4 * c) =
            (512 / 27) * (1 + c) * ((5 - 4 * c) * h) ^ 3 := by ring
        _ = (512 / 27) * (1 + c) * (9 * (1 - c) / 2) ^ 3 := by rw [hprod_h]
        _ = 1728 * ((1 - c) ^ 3 * (1 + c)) := by ring
    calc
      128 * (1 + c) * (5 - 4 * c) ^ 2 * (t * (t - h) ^ 2)
          ≤ 128 * (1 + c) * (5 - 4 * c) ^ 2 * (4 * h ^ 3 / 27) :=
            mul_le_mul_of_nonneg_left ht_le (by nlinarith)
      _ = 1728 * ((1 - c) ^ 3 * (1 + c)) / (5 - 4 * c) := hbranch2
      _ ≤ 432 := by rw [div_le_iff₀ h54c]; linarith

/-- **Lemma 6.2**: for every even integer $d \ge 2$,
$\|E_d F_d G_d\|_{\mathbb{T}} \le 12 \sqrt{3}$. -/
theorem circleSupNorm_auxPolyNegOne3EFG_le {d : ℕ} (hd : 2 ≤ d) (heven : Even d) :
    (auxPolyNegOne3E d * auxPolyNegOne3F d * auxPolyNegOne3G d).circleSupNorm ≤
      12 * Real.sqrt 3 := by
  obtain ⟨k, rfl⟩ := heven
  have hk_sub : k + k - 2 + 2 = k + k := Nat.sub_add_cancel hd
  refine circleSupNorm_le_iff.mpr fun z hz ↦ ?_
  let c : ℝ := z.re
  let s : ℝ := z.im
  let u : ℂ := z ^ (k + k)
  let x : ℝ := u.re
  let y : ℝ := u.im
  have hz_eq : z = (c : ℂ) + (s : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hu_re_im : u = (x : ℂ) + (y : ℂ) * Complex.I := (Complex.re_add_im u).symm
  have hu_norm : ‖u‖ = 1 := by dsimp [u]; rw [← hk_sub, norm_pow, hz, one_pow]
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz, one_pow, Complex.normSq_apply] at h; linear_combination h
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq u
    rw [hu_norm, one_pow, Complex.normSq_apply] at h; linear_combination h
  have hc_le : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hx_le : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  let t : ℝ := (1 - x) / 2
  let h : ℝ := 9 * (1 - c) / (2 * (5 - 4 * c))
  have h54c : 0 < 5 - 4 * c := by linarith
  have hE_sq : ‖(auxPolyNegOne3E (k + k)).eval z‖ ^ 2 = 8 * (1 + c) * t := by
    have hE_fac : (auxPolyNegOne3E (k + k)).eval z = (1 + z) * (1 - u) := by
      simp only [auxPolyNegOne3E_def, eval_sub, eval_add, eval_one, eval_X, eval_pow]
      rw [pow_succ]; change 1 + z - u - u * z = (1 + z) * (1 - u); ring
    have h1z : ‖(1 : ℂ) + z‖ ^ 2 = 2 * (1 + c) := by
      rw [← Complex.normSq_eq_norm_sq, hz_eq, Complex.normSq_apply]; simp; nlinarith
    have h1u : ‖(1 : ℂ) - u‖ ^ 2 = 4 * t := by
      rw [← Complex.normSq_eq_norm_sq, hu_re_im, Complex.normSq_apply]; simp; dsimp [t]; nlinarith
    rw [hE_fac, norm_mul, mul_pow, h1z, h1u]; ring
  have hconj_z : ‖(c : ℂ) - (s : ℂ) * Complex.I‖ = 1 := by
    have hcEq : (c : ℂ) - (s : ℂ) * Complex.I = starRingEnd ℂ z := by
      conv_rhs => rw [hz_eq]
      simp; ring
    rw [hcEq, RCLike.norm_conj, hz]
  have hconj_u : ‖(x : ℂ) - (y : ℂ) * Complex.I‖ = 1 := by
    have huEq : (x : ℂ) - (y : ℂ) * Complex.I = starRingEnd ℂ u := by
      conv_rhs => rw [hu_re_im]
      simp; ring
    rw [huEq, RCLike.norm_conj, hu_norm]
  have hevalFG : (auxPolyNegOne3F (k + k)).eval z * (auxPolyNegOne3G (k + k)).eval z =
      (2 - z + u - 2 * (u * z)) * (-1 + 2 * z - 2 * u + u * z) := by
    simp only [auxPolyNegOne3F_def, auxPolyNegOne3G_def, eval_sub, eval_add, eval_mul, eval_neg,
      eval_one, eval_ofNat, eval_X, eval_pow]
    rw [pow_succ]
  have hFG_ident : -((x : ℂ) - (y : ℂ) * Complex.I) * ((c : ℂ) - (s : ℂ) * Complex.I) *
      ((auxPolyNegOne3F (k + k)).eval z * (auxPolyNegOne3G (k + k)).eval z) =
      ((2 * (5 * c - 4) - 2 * (5 - 4 * c) * x : ℝ) : ℂ) := by
    rw [hevalFG]; conv_lhs => rw [hz_eq, hu_re_im]
    exact auxPolyNegOne3FG_unit_ident hcs hxy
  have hFG_sq : ‖(auxPolyNegOne3F (k + k)).eval z * (auxPolyNegOne3G (k + k)).eval z‖ ^ 2 =
      16 * (5 - 4 * c) ^ 2 * (t - h) ^ 2 := by
    have hnorm := congrArg norm hFG_ident
    rw [norm_mul, norm_mul, norm_neg, hconj_u, one_mul, hconj_z, one_mul, Complex.norm_real,
      Real.norm_eq_abs] at hnorm
    have hprod_h : (5 - 4 * c) * h = 9 * (1 - c) / 2 := by
      dsimp [h]; rw [← div_div, mul_div_cancel₀ _ h54c.ne']
    have hlin : 2 * (5 * c - 4) - 2 * (5 - 4 * c) * x = 4 * (5 - 4 * c) * (t - h) := by
      calc
        2 * (5 * c - 4) - 2 * (5 - 4 * c) * x =
            4 * ((5 - 4 * c) * t - 9 * (1 - c) / 2) := by dsimp [t]; ring
        _ = 4 * ((5 - 4 * c) * t - (5 - 4 * c) * h) := by rw [hprod_h]
        _ = 4 * (5 - 4 * c) * (t - h) := by ring
    rw [hnorm, hlin, sq_abs]; ring
  have hprod_sq :
      ‖(auxPolyNegOne3E (k + k) * auxPolyNegOne3F (k + k) *
          auxPolyNegOne3G (k + k)).eval z‖ ^ 2 =
        128 * (1 + c) * (5 - 4 * c) ^ 2 * (t * (t - h) ^ 2) := by
    rw [eval_mul, eval_mul, mul_assoc, norm_mul, mul_pow, hE_sq, hFG_sq]; ring
  have hsq_bound :
      ‖(auxPolyNegOne3E (k + k) * auxPolyNegOne3F (k + k) *
          auxPolyNegOne3G (k + k)).eval z‖ ^ 2 ≤
        (12 * Real.sqrt 3) ^ 2 := by
    have hrhs432 : (12 * Real.sqrt 3) ^ 2 = 432 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hprod_sq, hrhs432]
    exact efg_real_sq_le c x hc_le hx_le
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_bound

/-- **Theorem 6.2**: for an even integer $d \ge 2$ and a monic, irreducible,
reciprocal polynomial $P \in \mathbb{Z}[X]$ of degree $d$ with no cyclotomic factors whose
interior coefficients satisfy $a_j \equiv -1 \pmod{3}$ ($1 \le j \le d - 1$), we have
$M(P) \ge (3 \sqrt{3} / 4)^{d / (3 d + 3)} \ge (3 \sqrt{3} / 4)^{2 / 9} > 1$. -/
theorem mahlerMeasure_ge_of_mod_three_neg_one {d : ℕ} (hd : 2 ≤ d) (heven : Even d)
    {P : ℤ[X]} (hmon : P.Monic) (hdeg : P.natDegree = d) (hrec : IsReciprocal P)
    (hirr : Irreducible P) (hnocyc : HasNoCyclotomicFactors P)
    (hcong : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff j ≡ -1 [ZMOD 3]) :
    (3 * Real.sqrt 3 / 4) ^ ((d : ℝ) / (3 * (d : ℝ) + 3)) ≤
        (P.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      (3 * Real.sqrt 3 / 4) ^ (2 / 9 : ℝ) ≤
        (3 * Real.sqrt 3 / 4) ^ ((d : ℝ) / (3 * (d : ℝ) + 3)) ∧
      1 < (3 * Real.sqrt 3 / 4) ^ (2 / 9 : ℝ) := by
  have hbase_gt1 : 1 < 3 * Real.sqrt 3 / 4 := by
    have h16 : (4 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith [(sq_lt_sq₀ (by norm_num) (by positivity)).mp h16]
  have hgt1 : 1 < (3 * Real.sqrt 3 / 4) ^ (2 / 9 : ℝ) :=
    Real.one_lt_rpow hbase_gt1 (by norm_num)
  have hmono : (3 * Real.sqrt 3 / 4) ^ (2 / 9 : ℝ) ≤
      (3 * Real.sqrt 3 / 4) ^ ((d : ℝ) / (3 * (d : ℝ) + 3)) := by
    refine Real.rpow_le_rpow_of_exponent_le hbase_gt1.le ?_
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  refine ⟨?_, hmono, hgt1⟩
  let E_int : ℤ[X] := 1 + X - X ^ d - X ^ (d + 1)
  let F_int : ℤ[X] := 2 - X + X ^ d - 2 * X ^ (d + 1)
  let G_int : ℤ[X] := -1 + 2 * X - 2 * X ^ d + X ^ (d + 1)
  have hE_deg : E_int.natDegree = d + 1 := by
    have hEq : E_int = fourTermPoly d 1 1 (-1) (-1) := by dsimp [E_int, fourTermPoly]; simp; ring
    exact hEq ▸ natDegree_fourTermPoly hd 1 1 (-1) (-1) (by decide)
  have hF_four : F_int = fourTermPoly d 2 (-1) 1 (-2) := by
    dsimp [F_int, fourTermPoly]; simp; ring
  have hF_deg : F_int.natDegree = d + 1 :=
    hF_four ▸ natDegree_fourTermPoly hd 2 (-1) 1 (-2) (by decide)
  have hG_deg : G_int.natDegree = d + 1 := by
    have hEq : G_int = fourTermPoly d (-1) 2 (-2) 1 := by dsimp [G_int, fourTermPoly]; simp; ring
    exact hEq ▸ natDegree_fourTermPoly hd (-1) 2 (-2) 1 (by decide)
  by_cases hresG : P.resultant G_int = 0
  · have hresC0 : P.resultant (1 - 2 * X + 2 * X ^ d - X ^ (d + 1)) = 0 := by
      have hnegG : (1 - 2 * X + 2 * X ^ d - X ^ (d + 1) : ℤ[X]) = C (-1 : ℤ) * G_int := by
        dsimp [G_int]; simp; ring
      have hdeg_le : (C (-1 : ℤ) * G_int).natDegree ≤ G_int.natDegree := natDegree_C_mul_le _ _
      have h1 := (hmon.resultant_of_le (f := P)
        (g := 1 - 2 * X + 2 * X ^ d - X ^ (d + 1)) (n := G_int.natDegree)
        (by rwa [hnegG])).symm
      rw [h1, hnegG, resultant_C_mul_right, hresG, mul_zero]
    have hP_eq := eq_singleClassFamilyPoly_of_resultant_C_eq_zero hd hmon hdeg hrec hirr hresC0
    subst hP_eq
    have hrho_le := quarticRho_le_mahlerMeasure_singleClassFamilyPoly hd heven hnocyc
    have hbase_le_sqrt2 : 3 * Real.sqrt 3 / 4 ≤ Real.sqrt 2 := by
      have hsq : (3 * Real.sqrt 3 / 4) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    have hexp_le1 : (d : ℝ) / (3 * (d : ℝ) + 3) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc
      (3 * Real.sqrt 3 / 4) ^ ((d : ℝ) / (3 * (d : ℝ) + 3))
          ≤ (3 * Real.sqrt 3 / 4) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase_gt1.le hexp_le1
      _ = 3 * Real.sqrt 3 / 4 := Real.rpow_one _
      _ ≤ ((singleClassFamilyPoly d (-1)).map (Int.castRingHom ℂ)).mahlerMeasure :=
            hbase_le_sqrt2.trans (sqrt_two_lt_quarticRho.le.trans hrho_le)
  · have hresE : P.resultant E_int ≠ 0 := by
      have hE_fac : E_int = C (-1 : ℤ) * ((X ^ 1 + 1) * (X ^ d - 1)) := by
        dsimp [E_int]; simp; ring
      have hdeg_prod : ((X ^ 1 + 1 : ℤ[X]) * (X ^ d - 1)).natDegree =
          (X ^ 1 + 1 : ℤ[X]).natDegree + (X ^ d - 1 : ℤ[X]).natDegree := by
        refine natDegree_mul ?_ ?_
        · intro h0; have hc := congrArg (fun f : ℤ[X] ↦ f.coeff 0) h0; simp at hc
        · intro h0
          have hc := congrArg (fun f : ℤ[X] ↦ f.coeff 0) h0
          simp only [coeff_sub, coeff_X_pow, coeff_one, coeff_zero] at hc
          rw [ite_eq_right_iff.mpr fun _ ↦ by omega] at hc
          norm_num at hc
      have hne_add := resultant_X_pow_add_one_ne_zero hmon (hasNoCyclotomicFactors_iff.mp hnocyc)
        (by decide : 0 < 1)
      have hne_sub := resultant_X_pow_sub_one_ne_zero hmon (hasNoCyclotomicFactors_iff.mp hnocyc)
        (by omega : 0 < d)
      intro h0
      have hle_deg : E_int.natDegree ≤ ((X ^ 1 + 1 : ℤ[X]) * (X ^ d - 1)).natDegree := by
        rw [hE_fac]; exact natDegree_C_mul_le _ _
      have hres_eq : P.resultant E_int =
          (-1 : ℤ) ^ P.natDegree * (P.resultant (X ^ 1 + 1) * P.resultant (X ^ d - 1)) := by
        rw [← hmon.resultant_of_le hle_deg, hE_fac, resultant_C_mul_right, hdeg_prod,
          resultant_mul_right P (X ^ 1 + 1) (X ^ d - 1) P.natDegree le_rfl]
      rw [hres_eq] at h0
      rcases mul_eq_zero.mp h0 with hpow0 | hmul0
      · exact (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0)) hpow0
      · rcases mul_eq_zero.mp hmul0 with ha0 | hs0
        · exact hne_add ha0
        · exact hne_sub hs0
    have hresF : P.resultant F_int ≠ 0 :=
      hF_four ▸ resultant_fourTermPoly_ne_zero_of_odd hd hmon hdeg hrec hirr ⟨-1, by ring⟩
    obtain ⟨S, hPS⟩ := exists_eq_singleClassFamilyPoly_add_C_mul hd hmon hdeg hrec hcong
    have hmulR := one_sub_X_mul_singleClassFamilyPoly_neg_one (by omega : 1 ≤ d)
    have hC_mod3 : (1 - 2 * X + 2 * X ^ d - X ^ (d + 1) : ℤ[X]) =
        (1 - X) * P + C (3 : ℤ) * (-(1 - X) * S) := by
      have hR : singleClassFamilyPoly d (-1) = P - C (3 : ℤ) * S := by linear_combination -hPS
      rw [← hmulR, hR]; ring
    have hE_sub : E_int = (1 - X) * P + C (3 : ℤ) * (X - X ^ d - (1 - X) * S) := by
      have hEC : E_int = (1 - 2 * X + 2 * X ^ d - X ^ (d + 1)) + C (3 : ℤ) * (X - X ^ d) := by
        dsimp [E_int]; simp; ring
      rw [hEC, hC_mod3]; ring
    have hF_sub : F_int = 2 * (1 - X) * P + C (3 : ℤ) * (X - X ^ d - 2 * (1 - X) * S) := by
      have hFC : F_int = 2 * (1 - 2 * X + 2 * X ^ d - X ^ (d + 1)) + C (3 : ℤ) * (X - X ^ d) := by
        dsimp [F_int]; simp; ring
      rw [hFC, hC_mod3]; ring
    have hG_sub : G_int = -(1 - X) * P + C (3 : ℤ) * ((1 - X) * S) := by
      have hGC : G_int = -(1 - 2 * X + 2 * X ^ d - X ^ (d + 1)) := by dsimp [G_int]; ring
      rw [hGC, hC_mod3]; ring
    let φ : ℤ →+* ℂ := Int.castRingHom ℂ
    have hmapE : E_int.map φ = auxPolyNegOne3E d := by simp [E_int, auxPolyNegOne3E_def]
    have hmapF : F_int.map φ = auxPolyNegOne3F d := by simp [F_int, auxPolyNegOne3F_def]
    have hmapG : G_int.map φ = auxPolyNegOne3G d := by simp [G_int, auxPolyNegOne3G_def]
    have hleE : (3 : ℝ) ^ d ≤ ‖(P.map φ).resultant (auxPolyNegOne3E d)‖ :=
      le_norm_resultant_of_pow_dvd hmon hdeg
        (pow_dvd_resultant_of_sub_eq_mul hmon 3 hE_sub) hresE hmapE
    have hleF : (3 : ℝ) ^ d ≤ ‖(P.map φ).resultant (auxPolyNegOne3F d)‖ :=
      le_norm_resultant_of_pow_dvd hmon hdeg
        (pow_dvd_resultant_of_sub_eq_mul hmon 3 hF_sub) hresF hmapF
    have hleG : (3 : ℝ) ^ d ≤ ‖(P.map φ).resultant (auxPolyNegOne3G d)‖ :=
      le_norm_resultant_of_pow_dvd hmon hdeg
        (pow_dvd_resultant_of_sub_eq_mul hmon 3 hG_sub) hresG hmapG
    have hdegE_C : (auxPolyNegOne3E d).natDegree = d + 1 := by
      rw [← hmapE, natDegree_map_eq_of_injective (RingHom.injective_int φ), hE_deg]
    have hdegF_C : (auxPolyNegOne3F d).natDegree = d + 1 := by
      rw [← hmapF, natDegree_map_eq_of_injective (RingHom.injective_int φ), hF_deg]
    have hdegG_C : (auxPolyNegOne3G d).natDegree = d + 1 := by
      rw [← hmapG, natDegree_map_eq_of_injective (RingHom.injective_int φ), hG_deg]
    have hE_ne : auxPolyNegOne3E d ≠ 0 := fun h0 ↦ by simp [h0] at hdegE_C
    have hF_ne : auxPolyNegOne3F d ≠ 0 := fun h0 ↦ by simp [h0] at hdegF_C
    have hG_ne : auxPolyNegOne3G d ≠ 0 := fun h0 ↦ by simp [h0] at hdegG_C
    have hEF_deg : (auxPolyNegOne3E d * auxPolyNegOne3F d).natDegree = 2 * d + 2 := by
      rw [natDegree_mul hE_ne hF_ne, hdegE_C, hdegF_C]; omega
    have hEFG_deg :
        (auxPolyNegOne3E d * auxPolyNegOne3F d * auxPolyNegOne3G d).natDegree = 3 * d + 3 := by
      rw [natDegree_mul (mul_ne_zero hE_ne hF_ne) hG_ne, hEF_deg, hdegG_C]; omega
    have h27_pow : (27 : ℝ) ^ d ≤
        (12 * Real.sqrt 3) ^ d * (P.map φ).mahlerMeasure ^ (3 * d + 3) := by
      calc
        (27 : ℝ) ^ d = (3 : ℝ) ^ d * (3 : ℝ) ^ d * (3 : ℝ) ^ d := by
          rw [← mul_pow, ← mul_pow]; norm_num
        _ ≤ ‖(P.map φ).resultant (auxPolyNegOne3E d)‖ *
              ‖(P.map φ).resultant (auxPolyNegOne3F d)‖ *
              ‖(P.map φ).resultant (auxPolyNegOne3G d)‖ :=
            mul_le_mul (mul_le_mul hleE hleF (by positivity) (by positivity)) hleG
              (by positivity) (by positivity)
        _ = ‖(P.map φ).resultant
              (auxPolyNegOne3E d * auxPolyNegOne3F d * auxPolyNegOne3G d)‖ := by
            rw [← norm_resultant_mul_right (hmon.map φ),
              ← norm_resultant_mul_right (hmon.map φ)]
        _ ≤ (auxPolyNegOne3E d * auxPolyNegOne3F d * auxPolyNegOne3G d).circleSupNorm ^ d *
              (P.map φ).mahlerMeasure ^ (3 * d + 3) :=
            norm_resultant_le_mahler_of_deg hmon hdeg hEFG_deg
        _ ≤ (12 * Real.sqrt 3) ^ d * (P.map φ).mahlerMeasure ^ (3 * d + 3) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (circleSupNorm_nonneg _)
                (circleSupNorm_auxPolyNegOne3EFG_le hd heven) d)
              (pow_nonneg (mahlerMeasure_nonneg _) _)
    have hratio : (27 : ℝ) / (12 * Real.sqrt 3) = 3 * Real.sqrt 3 / 4 := by
      have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [hs3_ne]; linarith
    have hrpow := rpow_div_le_of_pow_le_pow_mul_pow (by norm_num) (by positivity)
      (mahlerMeasure_nonneg _) (by omega : 0 < 3 * d + 3) h27_pow
    rwa [hratio, show ((3 * d + 3 : ℕ) : ℝ) = 3 * (d : ℝ) + 3 by push_cast; ring] at hrpow

/-! ### Subsection 6.3: The case $m \ge 7$ (Theorem 6.3) -/

/-- Unit-circle supremum bound $\|C_d\|_{\mathbb{T}} \le 6$ for
$C_d(z) = 1 - 2 z + 2 z^d - z^{d+1}$ (`Piyush-Thanga-corrected.tex`, lines 1536–1541). -/
theorem circleSupNorm_auxPolyNegOne5C_le (d : ℕ) :
    (auxPolyNegOne5C d).circleSupNorm ≤ 6 := by
  refine circleSupNorm_le_iff.mpr fun z hz ↦ ?_
  rw [auxPolyNegOne5C_def]
  simp only [eval_sub, eval_add, eval_one, eval_mul, eval_ofNat, eval_X, eval_pow]
  calc
    ‖(1 : ℂ) - 2 * z + 2 * z ^ d - z ^ (d + 1)‖
        ≤ ‖(1 : ℂ) - 2 * z + 2 * z ^ d‖ + ‖z ^ (d + 1)‖ := norm_sub_le _ _
    _ ≤ ‖(1 : ℂ) - 2 * z‖ + ‖2 * z ^ d‖ + ‖z ^ (d + 1)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖(1 : ℂ)‖ + ‖2 * z‖ + ‖2 * z ^ d‖ + ‖z ^ (d + 1)‖ := by gcongr; exact norm_sub_le _ _
    _ = 6 := by simp [norm_pow, hz]; norm_num

/-- **Theorem 6.3**: for an integer $m \ge 7$, an even integer $d \ge 2$, and a
monic, irreducible, reciprocal polynomial $P \in \mathbb{Z}[X]$ of degree $d$ with no cyclotomic
factors whose interior coefficients satisfy $a_j \equiv -1 \pmod{m}$ ($1 \le j \le d - 1$),
$$M(P) \ge \min\left\{\rho, \left(\frac{m}{6}\right)^{d / (d + 1)}\right\} \ge
  \min\left\{\rho, \left(\frac{m}{6}\right)^{2 / 3}\right\},$$
where $\rho$ is `quarticRho`. -/
theorem mahlerMeasure_ge_of_mod_ge_seven_neg_one {m d : ℕ} (hm : 7 ≤ m) (hd : 2 ≤ d)
    (heven : Even d) {P : ℤ[X]} (hmon : P.Monic) (hdeg : P.natDegree = d)
    (hrec : IsReciprocal P) (hirr : Irreducible P) (hnocyc : HasNoCyclotomicFactors P)
    (hcong : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff j ≡ -1 [ZMOD (m : ℤ)]) :
    min quarticRho (((m : ℝ) / 6) ^ ((d : ℝ) / ((d : ℝ) + 1))) ≤
        (P.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      min quarticRho (((m : ℝ) / 6) ^ (2 / 3 : ℝ)) ≤
        min quarticRho (((m : ℝ) / 6) ^ ((d : ℝ) / ((d : ℝ) + 1))) := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) / 6 := by
    have hmR : (7 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hmono_rpow :
      ((m : ℝ) / 6) ^ (2 / 3 : ℝ) ≤ ((m : ℝ) / 6) ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
    refine Real.rpow_le_rpow_of_exponent_le hm_ge1 ?_
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  refine ⟨?_, min_le_min_left quarticRho hmono_rpow⟩
  let C_int : ℤ[X] := 1 - 2 * X + 2 * X ^ d - X ^ (d + 1)
  have hC_deg : C_int.natDegree = d + 1 := by
    have hEq : C_int = fourTermPoly d 1 (-2) 2 (-1) := by dsimp [C_int, fourTermPoly]; simp; ring
    exact hEq ▸ natDegree_fourTermPoly hd 1 (-2) 2 (-1) (by decide)
  by_cases hresC : P.resultant C_int = 0
  · have hP_eq := eq_singleClassFamilyPoly_of_resultant_C_eq_zero hd hmon hdeg hrec hirr hresC
    subst hP_eq
    exact (min_le_left _ _).trans
      (quarticRho_le_mahlerMeasure_singleClassFamilyPoly hd heven hnocyc)
  · obtain ⟨S, hPS⟩ := exists_eq_singleClassFamilyPoly_add_C_mul hd hmon hdeg hrec hcong
    have hmulR := one_sub_X_mul_singleClassFamilyPoly_neg_one (by omega : 1 ≤ d)
    have hC_sub : C_int = (1 - X) * P + C (m : ℤ) * (-(1 - X) * S) := by
      have hR : singleClassFamilyPoly d (-1) = P - C (m : ℤ) * S := by linear_combination -hPS
      dsimp [C_int]; rw [← hmulR, hR]; ring
    let φ : ℤ →+* ℂ := Int.castRingHom ℂ
    have hmapC : C_int.map φ = auxPolyNegOne5C d := by simp [C_int, auxPolyNegOne5C_def]
    have hleC : (m : ℝ) ^ d ≤ ‖(P.map φ).resultant (auxPolyNegOne5C d)‖ :=
      le_norm_resultant_of_pow_dvd hmon hdeg
        (pow_dvd_resultant_of_sub_eq_mul hmon (m : ℤ) hC_sub) hresC hmapC
    have hdegC_C : (auxPolyNegOne5C d).natDegree = d + 1 := by
      rw [← hmapC, natDegree_map_eq_of_injective (RingHom.injective_int φ), hC_deg]
    have hm_pow : (m : ℝ) ^ d ≤ 6 ^ d * (P.map φ).mahlerMeasure ^ (d + 1) := by
      calc
        (m : ℝ) ^ d ≤ ‖(P.map φ).resultant (auxPolyNegOne5C d)‖ := hleC
        _ ≤ (auxPolyNegOne5C d).circleSupNorm ^ d * (P.map φ).mahlerMeasure ^ (d + 1) :=
          norm_resultant_le_mahler_of_deg hmon hdeg hdegC_C
        _ ≤ 6 ^ d * (P.map φ).mahlerMeasure ^ (d + 1) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (circleSupNorm_nonneg _) (circleSupNorm_auxPolyNegOne5C_le d) d)
            (pow_nonneg (mahlerMeasure_nonneg _) _)
    have hrpow := rpow_div_le_of_pow_le_pow_mul_pow (by positivity) (by norm_num)
      (mahlerMeasure_nonneg _) (by omega : 0 < d + 1) hm_pow
    rw [show ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 by push_cast; ring] at hrpow
    exact (min_le_right _ _).trans hrpow

/-! ### Theorem 1.2: Combined Bounds for $r \equiv 2, 3, m - 1 \pmod{m}$ -/

/-- **Theorem 1.2** (`Piyush-Thanga-corrected.tex`, lines 183–200):
let $m, d \ge 2$, and let $P \in \mathbb{Z}[X]$ be a monic, reciprocal, irreducible polynomial of
degree $d$ with no cyclotomic factors satisfying $a_j \equiv r \pmod{m}$ for $1 \le j \le d - 1$.
Then all nine conditional estimates of Theorem 1.2 hold simultaneously across $r \equiv 2$,
$r \equiv 3$, and $r \equiv m - 1 \pmod{m}$. -/
theorem special_residues_mahler_bounds {m d : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d) {r : ℤ}
    {P : ℤ[X]} (hmon : P.Monic) (hdeg : P.natDegree = d) (hrec : IsReciprocal P)
    (hirr : Irreducible P) (hnocyc : HasNoCyclotomicFactors P)
    (hcong : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff j ≡ r [ZMOD (m : ℤ)]) :
    (r ≡ 2 [ZMOD (m : ℤ)] → 3 ≤ m →
        Real.exp ((3 / 19 : ℝ) * (Real.log 2 / 2 - (Real.log (19 / 2) + 1) / 17)) ≤
            (P.map (Int.castRingHom ℂ)).mahlerMeasure ∧
          (10248275855 : ℝ) / 10000000000 <
            Real.exp ((3 / 19 : ℝ) * (Real.log 2 / 2 - (Real.log (19 / 2) + 1) / 17))) ∧
      (r ≡ 2 [ZMOD (m : ℤ)] → m = 3 →
        (3 * Real.sqrt 3 / 4) ^ ((d : ℝ) / (3 * (d : ℝ) + 3)) ≤
            (P.map (Int.castRingHom ℂ)).mahlerMeasure ∧
          (3 * Real.sqrt 3 / 4) ^ (2 / 9 : ℝ) ≤
            (3 * Real.sqrt 3 / 4) ^ ((d : ℝ) / (3 * (d : ℝ) + 3))) ∧
      (r ≡ 2 [ZMOD (m : ℤ)] → 5 ≤ m →
        ((m : ℝ) / 4) ^ ((d : ℝ) / ((d : ℝ) + 1)) ≤
            (P.map (Int.castRingHom ℂ)).mahlerMeasure ∧
          ((m : ℝ) / 4) ^ (2 / 3 : ℝ) ≤ ((m : ℝ) / 4) ^ ((d : ℝ) / ((d : ℝ) + 1))) ∧
      (r ≡ 3 [ZMOD (m : ℤ)] → m = 5 →
        (2 : ℝ) ^ (3 / 7 : ℝ) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure) ∧
      (6 ≤ d → r ≡ 3 [ZMOD (m : ℤ)] → m = 5 →
        (2 : ℝ) ^ ((d : ℝ) / (2 * (d : ℝ) + 2)) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure) ∧
      (r ≡ 3 [ZMOD (m : ℤ)] → 7 ≤ m →
        min 2 (((m : ℝ) / 6) ^ ((d : ℝ) / ((d : ℝ) + 1))) ≤
            (P.map (Int.castRingHom ℂ)).mahlerMeasure ∧
          min (2 : ℝ) (((m : ℝ) / 6) ^ (2 / 3 : ℝ)) ≤
            min 2 (((m : ℝ) / 6) ^ ((d : ℝ) / ((d : ℝ) + 1)))) ∧
      (r ≡ 4 [ZMOD (m : ℤ)] → m = 5 →
        (2 : ℝ) ^ (3 / 7 : ℝ) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure) ∧
      (6 ≤ d → r ≡ 4 [ZMOD (m : ℤ)] → m = 5 →
        (2 : ℝ) ^ ((d : ℝ) / (2 * (d : ℝ) + 2)) ≤
            (P.map (Int.castRingHom ℂ)).mahlerMeasure ∧
          (2 : ℝ) ^ (3 / 7 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / (2 * (d : ℝ) + 2))) ∧
      (r ≡ (m : ℤ) - 1 [ZMOD (m : ℤ)] → 7 ≤ m →
        min quarticRho (((m : ℝ) / 6) ^ (2 / 3 : ℝ)) ≤
          (P.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  have heven : Even d :=
    hdeg ▸ even_natDegree_of_monic_reciprocal_hasNoCyclotomicFactors hmon hrec hnocyc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hr _
    exact ⟨mahlerMeasure_ge_exp_of_mod_eq_two hm hd hmon hrec hdeg
      (fun j hj1 hj2 ↦ (hcong j hj1 hj2).trans hr) hnocyc, exp_bound_mod_eq_two_gt⟩
  · intro hr hm3
    subst hm3
    have hc : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff j ≡ -1 [ZMOD 3] :=
      fun j hj1 hj2 ↦ (hcong j hj1 hj2).trans (hr.trans (by decide : (2 : ℤ) ≡ -1 [ZMOD 3]))
    obtain ⟨h1, h2, -⟩ :=
      mahlerMeasure_ge_of_mod_three_neg_one hd heven hmon hdeg hrec hirr hnocyc hc
    exact ⟨h1, h2⟩
  · intro hr hm5
    have hc : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff j ≡ 2 [ZMOD (m : ℤ)] :=
      fun j hj1 hj2 ↦ (hcong j hj1 hj2).trans hr
    have hm4 : (1 : ℝ) ≤ (m : ℝ) / 4 := by
      have hmR : (5 : ℝ) ≤ m := by exact_mod_cast hm5
      linarith
    have hexp : (2 / 3 : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1) := by
      have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    exact ⟨mahlerMeasure_ge_div_four_rpow_of_mod_eq_two hd hmon hrec hdeg hc hnocyc,
      Real.rpow_le_rpow_of_exponent_le hm4 hexp⟩
  · intro hr hm5
    subst hm5
    exact mahlerMeasure_ge_of_mod_five_eq_three hd hmon hirr hrec hdeg hnocyc
      (fun j hj1 hj2 ↦ (hcong j hj1 hj2).trans hr)
  · intro hd6 hr hm5
    subst hm5
    exact mahlerMeasure_ge_of_mod_five_eq_three_deg_ge_six hd6 hmon hirr hrec hdeg hnocyc
      (fun j hj1 hj2 ↦ (hcong j hj1 hj2).trans hr)
  · intro hr hm7
    obtain ⟨hmono, hbound⟩ := mahlerMeasure_ge_of_mod_ge_seven_eq_three hm7 hd hmon hirr hrec
      hdeg hnocyc (fun j hj1 hj2 ↦ (hcong j hj1 hj2).trans hr)
    exact ⟨hbound, hmono⟩
  · intro hr hm5
    subst hm5
    have hc : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff j ≡ -1 [ZMOD 5] :=
      fun j hj1 hj2 ↦ (hcong j hj1 hj2).trans (hr.trans (by decide : (4 : ℤ) ≡ -1 [ZMOD 5]))
    exact (mahlerMeasure_ge_of_mod_five_neg_one hd heven hmon hdeg hrec hirr hnocyc hc).1
  · intro hd6 hr hm5
    subst hm5
    have hc : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff j ≡ -1 [ZMOD 5] :=
      fun j hj1 hj2 ↦ (hcong j hj1 hj2).trans (hr.trans (by decide : (4 : ℤ) ≡ -1 [ZMOD 5]))
    exact (mahlerMeasure_ge_of_mod_five_neg_one hd heven hmon hdeg hrec hirr hnocyc hc).2 hd6
  · intro hr hm7
    have hm1_neg1 : (m : ℤ) - 1 ≡ -1 [ZMOD (m : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
    have hc : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff j ≡ -1 [ZMOD (m : ℤ)] :=
      fun j hj1 hj2 ↦ (hcong j hj1 hj2).trans (hr.trans hm1_neg1)
    obtain ⟨h1, h2⟩ :=
      mahlerMeasure_ge_of_mod_ge_seven_neg_one hm7 hd heven hmon hdeg hrec hirr hnocyc hc
    exact h2.trans h1

end Papers.arxiv_2610_33631

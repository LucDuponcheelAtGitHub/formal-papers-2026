module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Kogler, "The Odlyzko-Poonen
   Conjecture on Irreducibility of Random Polynomials", arXiv:2609.26771,
   https://arxiv.org/abs/2609.26771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26771.Defs
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserPsiBound
import PaperLib.NumberTheory.Height.Voutier
import PaperLib.NumberTheory.Transcendental.MahlerCompBound
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Separation of Root Powers and Mahler Measure Lower Bounds

This module formalizes the Breuillard–Varjú prime-power separation argument and uniform Mahler
measure bounds used to control noncyclotomic reciprocal factors of random zero-one polynomials
in Constantin Kogler's *"The Odlyzko--Poonen conjecture on irreducibility of random polynomials"*
(`arXiv:2609.26771v2`).

## Main declarations

* `Papers.arxiv_2609_26771.not_cyclotomic_dvd_iff_ne_of_monic_irreducible`: equivalence between
  non-divisibility and non-equality to cyclotomic polynomials for monic irreducible `J : ℤ[X]`.
* `Papers.arxiv_2609_26771.exists_mahler_lower_bound`: uniform effective Mahler measure lower
  bound $\log M(J) \ge c_M / (\log n)^3$ for monic irreducible noncyclotomic $J \in \mathbb{Z}[X]$
  of degree at most $n$ ($n \ge 16$).
* `Papers.arxiv_2609_26771.exists_prime_injOn_pow_roots`: existence of a prime $q \in (T, 2T]$
  separating the $q$-th powers of the complex roots of a monic irreducible $J \ne X$.
* `Papers.arxiv_2609_26771.mahlerMeasure_X_pow_sub_C`,
  `Papers.arxiv_2609_26771.mahlerMeasure_comp_X_pow`,
  `Papers.arxiv_2609_26771.mahlerMeasure_pow_le_of_dvd_comp_X_pow`: Mahler measure invariance
  under $X \mapsto X^q$ and the inequality $M(J)^q \le M(D)$ when $J \mid X^a V(X^q)$.
* `Papers.arxiv_2609_26771.lem_BV_separation`,
  `Papers.arxiv_2609_26771.lem_BV_separation_of_not_cyclotomic_dvd`: the main separation
  theorem (Lemma 3.3, with $T = (\log n)^4$) excluding divisibility of sparse
  $\{-1, 0, 1\}$-polynomials supported in one residue class modulo $q$ by noncyclotomic monic
  irreducible polynomials $J \ne X$.

## Source correspondence

* `sections/reciprocal-factors-and-sharp-rate.tex:70-80` (Lemma 3.3):
  `lem_BV_separation`, `lem_BV_separation_of_not_cyclotomic_dvd`.
-/

public section

namespace Papers.arxiv_2609_26771

open Polynomial
open scoped BigOperators

section ElementaryHelpers

private lemma natDegree_pos_of_monic_irreducible {J : ℤ[X]}
    (hmon : J.Monic) (hirr : Irreducible J) : 1 ≤ J.natDegree := by
  by_contra! h0
  have hdeg0 : J.natDegree = 0 := by omega
  have h1 : J = 1 := eq_one_of_monic_natDegree_zero hmon hdeg0
  exact hirr.not_isUnit (h1 ▸ isUnit_one)

private lemma coeff_zero_ne_zero_of_monic_irreducible_ne_X {J : ℤ[X]}
    (hmon : J.Monic) (hirr : Irreducible J) (hJX : J ≠ X) : J.coeff 0 ≠ 0 := by
  intro hc0
  obtain ⟨Q, hQ⟩ := X_dvd_iff.mpr hc0
  rcases hirr.isUnit_or_isUnit hQ with hX_unit | hQ_unit
  · have hdeg := natDegree_eq_zero_of_isUnit hX_unit
    rw [natDegree_X] at hdeg
    omega
  · have hQ_deg : Q.natDegree = 0 := natDegree_eq_zero_of_isUnit hQ_unit
    have hlc : Q.leadingCoeff = 1 := by
      have h := congrArg leadingCoeff hQ
      rw [hmon.leadingCoeff, leadingCoeff_mul, monic_X.leadingCoeff, one_mul] at h
      exact h.symm
    have hQ1 : Q = 1 := eq_one_of_monic_natDegree_zero hlc hQ_deg
    exact hJX (by rw [hQ, hQ1, mul_one])

private lemma not_X_dvd_of_irreducible_two_le_natDegree {P : ℤ[X]}
    (hirr : Irreducible P) (hdeg : 2 ≤ P.natDegree) : ¬ X ∣ P := by
  rintro ⟨Q, hQ⟩
  rcases hirr.isUnit_or_isUnit hQ with hX_unit | hQ_unit
  · have h1 := natDegree_eq_zero_of_isUnit hX_unit
    rw [natDegree_X] at h1
    omega
  · have hQ_deg : Q.natDegree = 0 := natDegree_eq_zero_of_isUnit hQ_unit
    have hP_deg : P.natDegree ≤ 1 := by
      rw [hQ]
      exact (natDegree_mul_le).trans (by rw [natDegree_X, hQ_deg])
    omega

private lemma irreducible_map_rat_of_monic_irreducible {J : ℤ[X]}
    (hmon : J.Monic) (hirr : Irreducible J) :
    Irreducible (J.map (Int.castRingHom ℚ)) := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  have hirr_iff := hmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)
  simp only [algebraMap_int_eq] at hirr_iff
  exact hirr_iff.mp hirr

/-- For a monic irreducible integer polynomial `J`, being divisible by no cyclotomic polynomial
$\Phi_k$ ($k \ge 1$) is equivalent to differing from every $\Phi_k$ ($k \ge 1$). -/
theorem not_cyclotomic_dvd_iff_ne_of_monic_irreducible {J : ℤ[X]}
    (hmon : J.Monic) (hirr : Irreducible J) :
    (∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ J) ↔
      (∀ k : ℕ, 1 ≤ k → J ≠ Polynomial.cyclotomic k ℤ) := by
  constructor
  · intro hndvd k hk heq
    exact hndvd k hk ⟨1, by rw [heq, mul_one]⟩
  · intro hne k hk hdvd
    have hk_pos : 0 < k := by omega
    have hcyc_irr : Irreducible (Polynomial.cyclotomic k ℤ) :=
      Polynomial.cyclotomic.irreducible hk_pos
    have hassoc : Associated (Polynomial.cyclotomic k ℤ) J :=
      hcyc_irr.associated_of_dvd hirr hdvd
    have heq : Polynomial.cyclotomic k ℤ = J :=
      eq_of_monic_of_associated (Polynomial.cyclotomic.monic k ℤ) hmon hassoc
    exact hne k hk heq.symm

end ElementaryHelpers

section UniformMahlerLowerBound

private lemma one_lt_log_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) :
    1 < Real.log (n : ℝ) := by
  have h3_lt_16 : Real.exp 1 < (n : ℝ) := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h2 : (3 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 3 < n)
    exact h1.trans h2
  have h := Real.log_lt_log (Real.exp_pos 1) h3_lt_16
  rwa [Real.log_exp] at h

private lemma inv_four_log_cube_le_voutierBound {d n : ℕ} (hd : 16 ≤ d) (hdn : d ≤ n) :
    1 / (4 * (Real.log (n : ℝ)) ^ 3) ≤ NumberField.voutierBound d := by
  have hd_cast : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdn_cast : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  have hexp_lt_log16 : Real.exp 1 < 4 * Real.log 2 := by
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  have hlog16_eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    ring
  have hexp_lt_logd : Real.exp 1 < Real.log (d : ℝ) := by
    calc Real.exp 1 < 4 * Real.log 2 := hexp_lt_log16
      _ = Real.log (16 : ℝ) := hlog16_eq.symm
      _ ≤ Real.log (d : ℝ) := Real.log_le_log (by norm_num) hd_cast
  have h1_lt_loglogd : 1 < Real.log (Real.log (d : ℝ)) := by
    have h := Real.log_lt_log (Real.exp_pos 1) hexp_lt_logd
    rwa [Real.log_exp] at h
  have hlogd_pos : 0 < Real.log (d : ℝ) := (Real.exp_pos 1).trans hexp_lt_logd
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    hlogd_pos.trans_le (Real.log_le_log (by linarith only [hd_cast]) hdn_cast)
  have hlogd_le_logn : Real.log (d : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by linarith only [hd_cast]) hdn_cast
  have hquot : 1 / Real.log (n : ℝ) ≤ Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) := by
    calc 1 / Real.log (n : ℝ) ≤ 1 / Real.log (d : ℝ) :=
          one_div_le_one_div_of_le hlogd_pos hlogd_le_logn
      _ ≤ Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) :=
          div_le_div_of_nonneg_right h1_lt_loglogd.le hlogd_pos.le
  have hpow : (1 / Real.log (n : ℝ)) ^ 3 ≤
      (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hquot 3
  rw [NumberField.voutierBound_def]
  calc 1 / (4 * (Real.log (n : ℝ)) ^ 3)
      = (1 / 4 : ℝ) * (1 / Real.log (n : ℝ)) ^ 3 := by ring
    _ ≤ (1 / 4 : ℝ) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)

private lemma mahlerMeasure_ge_two_of_natDegree_eq_one {J : ℤ[X]}
    (hmon : J.Monic) (hJX : J ≠ X) (hdeg1 : J.natDegree = 1)
    (hncyc : ∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ J) :
    (2 : ℝ) ≤ (J.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hlin : J = X + C (J.coeff 0) := by
    have hle := eq_X_add_C_of_degree_le_one (degree_le_of_natDegree_le hdeg1.le)
    have hc1 : J.coeff 1 = 1 := by rw [← hdeg1]; exact hmon.leadingCoeff
    simpa [hc1] using hle
  set c : ℤ := J.coeff 0
  have hc0 : c ≠ 0 := by
    intro h
    apply hJX
    rw [hlin, h, map_zero, add_zero]
  have hc_neg1 : c ≠ -1 := by
    intro h
    apply hncyc 1 le_rfl
    have hcyc1 : Polynomial.cyclotomic 1 ℤ = X - 1 := Polynomial.cyclotomic_one ℤ
    rw [hcyc1, show J = X - 1 by rw [hlin, h, map_neg, map_one, ← sub_eq_add_neg]]
  have hc_pos1 : c ≠ 1 := by
    intro h
    apply hncyc 2 (by omega)
    have hcyc2 : Polynomial.cyclotomic 2 ℤ = X + 1 := Polynomial.cyclotomic_two ℤ
    rw [hcyc2, show J = X + 1 by rw [hlin, h, map_one]]
  have hc_abs : (2 : ℤ) ≤ |c| := by
    rcases le_total 0 c with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have hc_norm : (2 : ℝ) ≤ ‖(c : ℂ)‖ := by
    have hr : (2 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast hc_abs
    simpa [Complex.norm_intCast] using hr
  have hmap : J.map (Int.castRingHom ℂ) = X + C (c : ℂ) := by
    conv_lhs => rw [hlin]
    simp
  rw [hmap, Polynomial.mahlerMeasure_X_add_C]
  exact hc_norm.trans (le_max_right 1 ‖(c : ℂ)‖)

/-- Uniform Dobrowolski–Voutier lower bound on the logarithmic Mahler measure of monic irreducible
noncyclotomic integer polynomials `J ≠ X` of degree at most `n` (for `n ≥ 16`). -/
theorem exists_mahler_lower_bound :
    ∃ c_M : ℝ, 0 < c_M ∧
      ∀ n : ℕ, 16 ≤ n → ∀ J : ℤ[X],
        J.Monic → Irreducible J → J ≠ X → J.natDegree ≤ n →
        (∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ J) →
        c_M / (Real.log (n : ℝ)) ^ 3 ≤
          Real.log ((J.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  classical
  let S_box : Set ℤ[X] :=
    {P : ℤ[X] | P.natDegree ≤ 15 ∧ (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (2 : NNReal)}
  have hS_fin : S_box.Finite := Polynomial.finite_mahlerMeasure_le 15 2
  let F₀ : Finset ℤ[X] := hS_fin.toFinset.filter fun P ↦
    2 ≤ P.natDegree ∧ P.Monic ∧ Irreducible P ∧
      ∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ P
  have hF₀_pos : ∀ P ∈ F₀, 0 < Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) := by
    intro P hP
    rw [Finset.mem_filter] at hP
    rcases hP with ⟨_, hP_deg2, hP_mon, hP_irr, hP_ncyc⟩
    have hP_ne : P ≠ 0 := hP_mon.ne_zero
    have hM_ge : 1 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
      Polynomial.one_le_mahlerMeasure_of_ne_zero hP_ne
    have hM_ne : (P.map (Int.castRingHom ℂ)).mahlerMeasure ≠ 1 := by
      intro hM1
      have hX_ndvd : ¬ X ∣ P := not_X_dvd_of_irreducible_two_le_natDegree hP_irr hP_deg2
      have hdeg_ne : P.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hP_ne]
        exact_mod_cast (by omega : P.natDegree ≠ 0)
      obtain ⟨k, hk_pos, hk_dvd⟩ :=
        Polynomial.cyclotomic_dvd_of_mahlerMeasure_eq_one hM1 hX_ndvd hdeg_ne
      exact hP_ncyc k hk_pos hk_dvd
    exact Real.log_pos (lt_of_le_of_ne hM_ge hM_ne.symm)
  let δ₀ : ℝ := min (Real.log 2)
    (if h : F₀.Nonempty then
      F₀.inf' h (fun P ↦ Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure))
    else 1)
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min (Real.log_pos one_lt_two) ?_
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      exact hF₀_pos
    · exact zero_lt_one
  refine ⟨min δ₀ (1 / 4), lt_min hδ₀_pos (by norm_num), ?_⟩
  intro n hn J hmon hirr hJX hdeg_le hncyc
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_sixteen_le hn
  have hlogn_cube_ge1 : 1 ≤ (Real.log (n : ℝ)) ^ 3 := one_le_pow₀ hlogn_gt1.le
  have hlogn_cube_pos : 0 < (Real.log (n : ℝ)) ^ 3 := by positivity
  have hdeg_pos : 1 ≤ J.natDegree := natDegree_pos_of_monic_irreducible hmon hirr
  rcases eq_or_lt_of_le hdeg_pos with hdeg1 | hdeg2
  · have hM2 : (2 : ℝ) ≤ (J.map (Int.castRingHom ℂ)).mahlerMeasure :=
      mahlerMeasure_ge_two_of_natDegree_eq_one hmon hJX hdeg1.symm hncyc
    have hlog2 : Real.log 2 ≤ Real.log ((J.map (Int.castRingHom ℂ)).mahlerMeasure) :=
      Real.log_le_log (by norm_num) hM2
    have hc_le : min δ₀ (1 / 4) / (Real.log (n : ℝ)) ^ 3 ≤ Real.log 2 :=
      (div_le_self (lt_min hδ₀_pos (by norm_num)).le hlogn_cube_ge1).trans
        ((min_le_left _ _).trans (min_le_left _ _))
    exact hc_le.trans hlog2
  · by_cases hdeg15 : J.natDegree ≤ 15
    · have hδ_le : δ₀ ≤ Real.log ((J.map (Int.castRingHom ℂ)).mahlerMeasure) := by
        by_cases hM2 : (J.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (2 : ℝ)
        · have hmem : J ∈ F₀ := by
            rw [Finset.mem_filter, Set.Finite.mem_toFinset]
            exact ⟨⟨hdeg15, by simpa using hM2⟩, hdeg2, hmon, hirr, hncyc⟩
          have hne : F₀.Nonempty := ⟨J, hmem⟩
          refine (min_le_right _ _).trans ?_
          split_ifs
          exact Finset.inf'_le _ hmem
        · have hM2_lt : (2 : ℝ) < (J.map (Int.castRingHom ℂ)).mahlerMeasure := not_le.mp hM2
          exact (min_le_left _ _).trans (Real.log_lt_log (by norm_num) hM2_lt).le
      have hc_le : min δ₀ (1 / 4) / (Real.log (n : ℝ)) ^ 3 ≤ δ₀ :=
        (div_le_self (lt_min hδ₀_pos (by norm_num)).le hlogn_cube_ge1).trans (min_le_left _ _)
      exact hc_le.trans hδ_le
    · have hdeg16 : 16 ≤ J.natDegree := by omega
      have hirr_rat : Irreducible (J.map (Int.castRingHom ℚ)) :=
        irreducible_map_rat_of_monic_irreducible hmon hirr
      have hv := NumberField.voutier_int_poly_log_mahlerMeasure_gt_of_irreducible_map_rat
        hmon hirr_rat hdeg2 (fun k hk ↦ hncyc k hk)
      have hvb := inv_four_log_cube_le_voutierBound hdeg16 hdeg_le
      have hc_le : min δ₀ (1 / 4) / (Real.log (n : ℝ)) ^ 3 ≤
          1 / (4 * (Real.log (n : ℝ)) ^ 3) := by
        rw [show 1 / (4 * (Real.log (n : ℝ)) ^ 3) = (1 / 4) / (Real.log (n : ℝ)) ^ 3 by ring]
        exact div_le_div_of_nonneg_right (min_le_right _ _) hlogn_cube_pos.le
      exact hc_le.trans (hvb.trans hv.le)

private lemma inv_log_cube_le_voutierBound {d n : ℕ} (hd : 2048 ≤ d) (hdn : d ≤ n) :
    1 / (Real.log (n : ℝ)) ^ 3 ≤ NumberField.voutierBound d := by
  have hd_cast : (2048 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdn_cast : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  have hexp2_lt_log2048 : Real.exp 2 < 11 * Real.log 2 := by
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, Real.log_two_gt_d9]
  have hlog2048_eq : Real.log (2048 : ℝ) = 11 * Real.log 2 := by
    rw [show (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) by norm_num, Real.log_pow]
    ring
  have hexp2_lt_logd : Real.exp 2 < Real.log (d : ℝ) := by
    calc Real.exp 2 < 11 * Real.log 2 := hexp2_lt_log2048
      _ = Real.log (2048 : ℝ) := hlog2048_eq.symm
      _ ≤ Real.log (d : ℝ) := Real.log_le_log (by norm_num) hd_cast
  have h2_lt_loglogd : (2 : ℝ) < Real.log (Real.log (d : ℝ)) := by
    have h := Real.log_lt_log (Real.exp_pos 2) hexp2_lt_logd
    rwa [Real.log_exp] at h
  have hlogd_pos : 0 < Real.log (d : ℝ) := (Real.exp_pos 2).trans hexp2_lt_logd
  have hlogd_le_logn : Real.log (d : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by linarith only [hd_cast]) hdn_cast
  have hlogn_pos : 0 < Real.log (n : ℝ) := hlogd_pos.trans_le hlogd_le_logn
  have hquot : 2 / Real.log (n : ℝ) ≤ Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) := by
    calc 2 / Real.log (n : ℝ) ≤ 2 / Real.log (d : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hlogd_pos hlogd_le_logn
      _ ≤ Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) :=
          div_le_div_of_nonneg_right h2_lt_loglogd.le hlogd_pos.le
  have hpow : (2 / Real.log (n : ℝ)) ^ 3 ≤
      (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hquot 3
  rw [NumberField.voutierBound_def]
  calc 1 / (Real.log (n : ℝ)) ^ 3
      ≤ 2 / (Real.log (n : ℝ)) ^ 3 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ = (1 / 4 : ℝ) * (2 / Real.log (n : ℝ)) ^ 3 := by ring
    _ ≤ (1 / 4 : ℝ) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)

private lemma exists_mahler_lower_bound_one :
    ∃ N_M : ℕ, 16 ≤ N_M ∧
      ∀ n : ℕ, N_M ≤ n → ∀ J : ℤ[X],
        J.Monic → Irreducible J → J ≠ X → J.natDegree ≤ n →
        (∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ J) →
        1 / (Real.log (n : ℝ)) ^ 3 ≤
          Real.log ((J.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  classical
  let S_box : Set ℤ[X] :=
    {P : ℤ[X] | P.natDegree ≤ 2047 ∧ (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (2 : NNReal)}
  have hS_fin : S_box.Finite := Polynomial.finite_mahlerMeasure_le 2047 2
  let F₀ : Finset ℤ[X] := hS_fin.toFinset.filter fun P ↦
    2 ≤ P.natDegree ∧ P.Monic ∧ Irreducible P ∧
      ∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ P
  have hF₀_pos : ∀ P ∈ F₀, 0 < Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) := by
    intro P hP
    rw [Finset.mem_filter] at hP
    rcases hP with ⟨_, hP_deg2, hP_mon, hP_irr, hP_ncyc⟩
    have hP_ne : P ≠ 0 := hP_mon.ne_zero
    have hM_ge : 1 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
      Polynomial.one_le_mahlerMeasure_of_ne_zero hP_ne
    have hM_ne : (P.map (Int.castRingHom ℂ)).mahlerMeasure ≠ 1 := by
      intro hM1
      have hX_ndvd : ¬ X ∣ P := not_X_dvd_of_irreducible_two_le_natDegree hP_irr hP_deg2
      have hdeg_ne : P.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hP_ne]
        exact_mod_cast (by omega : P.natDegree ≠ 0)
      obtain ⟨k, hk_pos, hk_dvd⟩ :=
        Polynomial.cyclotomic_dvd_of_mahlerMeasure_eq_one hM1 hX_ndvd hdeg_ne
      exact hP_ncyc k hk_pos hk_dvd
    exact Real.log_pos (lt_of_le_of_ne hM_ge hM_ne.symm)
  let δ₀ : ℝ := min (Real.log 2)
    (if h : F₀.Nonempty then
      F₀.inf' h (fun P ↦ Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure))
    else 1)
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min (Real.log_pos one_lt_two) ?_
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      exact hF₀_pos
    · exact zero_lt_one
  let B_M : ℝ := max 1 (1 / δ₀)
  refine ⟨Nat.ceil (Real.exp B_M) + 16, by omega, ?_⟩
  intro n hn J hmon hirr hJX hdeg_le hncyc
  have hlogn_ge_BM : B_M ≤ Real.log (n : ℝ) := by
    have hce : Real.exp B_M ≤ (Nat.ceil (Real.exp B_M) : ℝ) := Nat.le_ceil _
    have hnc : (Nat.ceil (Real.exp B_M) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos B_M) (hce.trans hnc)
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlogn_ge_BM
  have hlogn_cube_pos : 0 < (Real.log (n : ℝ)) ^ 3 := by positivity
  have hinv_le_δ₀ : 1 / (Real.log (n : ℝ)) ^ 3 ≤ δ₀ := by
    rw [div_le_iff₀ hlogn_cube_pos]
    have h1 : 1 / δ₀ ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hlogn_ge_BM
    have hpow : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := le_self_pow₀ hlogn_ge1 (by decide)
    calc (1 : ℝ) = δ₀ * (1 / δ₀) := by field_simp [hδ₀_pos.ne']
      _ ≤ δ₀ * (Real.log (n : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left (h1.trans hpow) hδ₀_pos.le
  have hdeg_pos : 1 ≤ J.natDegree := natDegree_pos_of_monic_irreducible hmon hirr
  rcases eq_or_lt_of_le hdeg_pos with hdeg1 | hdeg2
  · have hM2 : (2 : ℝ) ≤ (J.map (Int.castRingHom ℂ)).mahlerMeasure :=
      mahlerMeasure_ge_two_of_natDegree_eq_one hmon hJX hdeg1.symm hncyc
    have hlog2 : Real.log 2 ≤ Real.log ((J.map (Int.castRingHom ℂ)).mahlerMeasure) :=
      Real.log_le_log (by norm_num) hM2
    exact hinv_le_δ₀.trans ((min_le_left _ _).trans hlog2)
  · by_cases hdeg2047 : J.natDegree ≤ 2047
    · have hδ_le : δ₀ ≤ Real.log ((J.map (Int.castRingHom ℂ)).mahlerMeasure) := by
        by_cases hM2 : (J.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (2 : ℝ)
        · have hmem : J ∈ F₀ := by
            rw [Finset.mem_filter, Set.Finite.mem_toFinset]
            exact ⟨⟨hdeg2047, by simpa using hM2⟩, hdeg2, hmon, hirr, hncyc⟩
          have hne : F₀.Nonempty := ⟨J, hmem⟩
          refine (min_le_right _ _).trans ?_
          split_ifs
          exact Finset.inf'_le _ hmem
        · have hM2_lt : (2 : ℝ) < (J.map (Int.castRingHom ℂ)).mahlerMeasure := not_le.mp hM2
          exact (min_le_left _ _).trans (Real.log_lt_log (by norm_num) hM2_lt).le
      exact hinv_le_δ₀.trans hδ_le
    · have hdeg2048 : 2048 ≤ J.natDegree := by omega
      have hirr_rat : Irreducible (J.map (Int.castRingHom ℚ)) :=
        irreducible_map_rat_of_monic_irreducible hmon hirr
      have hv := NumberField.voutier_int_poly_log_mahlerMeasure_gt_of_irreducible_map_rat
        hmon hirr_rat hdeg2 (fun k hk ↦ hncyc k hk)
      have hvb := inv_log_cube_le_voutierBound hdeg2048 hdeg_le
      exact hvb.trans hv.le

end UniformMahlerLowerBound

section DistinctPowerPrime

private lemma multiset_prod_pow {M : Type*} [CommMonoid M] (s : Multiset M) (k : ℕ) :
    s.prod ^ k = (s.map (· ^ k)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [mul_pow, ih]

private lemma multiset_map_const_of_forall {α β : Type*} (s : Multiset α) (f : α → β) (c : β)
    (h : ∀ x ∈ s, f x = c) : s.map f = Multiset.replicate s.card c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp [h a (Multiset.mem_cons_self a s), Multiset.replicate_succ,
      ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)]

private lemma aeval_rat_of_isRoot_complex {J : ℤ[X]} {z : ℂ}
    (hz : (J.map (Int.castRingHom ℂ)).IsRoot z) :
    aeval z (J.map (Int.castRingHom ℚ)) = 0 := by
  rw [aeval_def, eval₂_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) =
    Int.castRingHom ℂ from RingHom.ext_int _ _]
  simpa [IsRoot.def, eval_map] using hz

private lemma isPrimitiveRoot_of_prime_pow_eq_one_ne_one {F : Type*} [Field F]
    {u : F} {q : ℕ} (hq : q.Prime) (huq : u ^ q = 1) (hu1 : u ≠ 1) :
    IsPrimitiveRoot u q := by
  have hdvd : orderOf u ∣ q := orderOf_dvd_of_pow_eq_one huq
  have hord_ne1 : orderOf u ≠ 1 := by
    intro h1
    exact hu1 (orderOf_eq_one_iff.mp h1)
  have hord : orderOf u = q := (hq.eq_one_or_self_of_dvd _ hdvd).resolve_left hord_ne1
  rw [← hord]
  exact IsPrimitiveRoot.orderOf u

private lemma bezout_mem_intermediateField {F E : Type*} [Field F] [Field E] [Algebra F E]
    (K : IntermediateField F E) {α : E} (hα0 : α ≠ 0) {m q : ℕ}
    (hm : α ^ m ∈ K) (hq : α ^ q ∈ K) (hcop : Nat.Coprime m q) : α ∈ K := by
  have hgcd : ((Nat.gcd m q : ℕ) : ℤ) = (m : ℤ) * Nat.gcdA m q + (q : ℤ) * Nat.gcdB m q :=
    Nat.gcd_eq_gcd_ab m q
  rw [hcop.gcd_eq_one, Nat.cast_one] at hgcd
  have hpow_m : α ^ (m : ℤ) ∈ K := by rw [zpow_natCast]; exact hm
  have hpow_q : α ^ (q : ℤ) ∈ K := by rw [zpow_natCast]; exact hq
  have h1 : (α ^ (m : ℤ)) ^ (Nat.gcdA m q) ∈ K := zpow_mem hpow_m _
  have h2 : (α ^ (q : ℤ)) ^ (Nat.gcdB m q) ∈ K := zpow_mem hpow_q _
  have hmul : (α ^ (m : ℤ)) ^ (Nat.gcdA m q) * (α ^ (q : ℤ)) ^ (Nat.gcdB m q) = α := by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add₀ hα0, ← hgcd, zpow_one]
  exact hmul ▸ K.mul_mem h1 h2

private lemma exists_isPrimitiveRoot_of_bad_prime {J : ℤ[X]}
    (hmon : J.Monic) (hirr : Irreducible J) (hJX : J ≠ X)
    {α₀ : ℂ} (hα₀ : aeval α₀ (J.map (Int.castRingHom ℚ)) = 0)
    {q : ℕ} (hq : q.Prime) (hndvd : ¬ q ∣ J.natDegree)
    {α β : ℂ} (hα : aeval α (J.map (Int.castRingHom ℚ)) = 0)
    (hβ : aeval β (J.map (Int.castRingHom ℚ)) = 0)
    (hpow : α ^ q = β ^ q) (hne : α ≠ β) :
    ∃ ζ : IntermediateField.adjoin ℚ ({α₀} : Set ℂ), IsPrimitiveRoot ζ q := by
  set JQ : ℚ[X] := J.map (Int.castRingHom ℚ)
  have hirr_Q : Irreducible JQ := irreducible_map_rat_of_monic_irreducible hmon hirr
  have hmon_Q : JQ.Monic := hmon.map (Int.castRingHom ℚ)
  have hmp_α₀ : minpoly ℚ α₀ = JQ := (minpoly.eq_of_irreducible_of_monic hirr_Q hα₀ hmon_Q).symm
  have hmp_α : minpoly ℚ α = JQ := (minpoly.eq_of_irreducible_of_monic hirr_Q hα hmon_Q).symm
  have hα₀_int : IsIntegral ℚ α₀ := (isAlgebraic_iff_isIntegral.mp ⟨JQ, hirr_Q.ne_zero, hα₀⟩)
  have hα_int : IsIntegral ℚ α := (isAlgebraic_iff_isIntegral.mp ⟨JQ, hirr_Q.ne_zero, hα⟩)
  have hα0 : α ≠ 0 := by
    intro h0
    have hc0 : J.coeff 0 = 0 := by
      have := hα
      rw [h0, aeval_def, eval₂_at_zero] at this
      have : ((J.coeff 0 : ℤ) : ℂ) = 0 := by simpa [JQ] using this
      exact_mod_cast this
    exact coeff_zero_ne_zero_of_monic_irreducible_ne_X hmon hirr hJX hc0
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α ^ q} : Set ℂ)
  have hα_not_mem_K : α ∉ K := by
    intro hmem
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ α).mp hmem
    have hs0 : aeval (α ^ q) s ≠ 0 := by
      intro hsz
      rw [hsz, div_zero] at hrs
      exact hα0 hrs
    have hmul : α * aeval (α ^ q) s = aeval (α ^ q) r := by
      conv_lhs => arg 1; rw [hrs]
      exact div_mul_cancel₀ _ hs0
    have hpoly : aeval α (X * s.comp (X ^ q) - r.comp (X ^ q)) = 0 := by
      simp only [map_sub, map_mul, aeval_X, aeval_comp, aeval_X_pow]
      exact sub_eq_zero.mpr hmul
    have hdvd : JQ ∣ X * s.comp (X ^ q) - r.comp (X ^ q) := by
      rw [← hmp_α]
      exact minpoly.dvd ℚ α hpoly
    have hβ_poly : aeval β (X * s.comp (X ^ q) - r.comp (X ^ q)) = 0 :=
      aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hβ
    simp only [map_sub, map_mul, aeval_X, aeval_comp, aeval_X_pow, sub_eq_zero] at hβ_poly
    rw [← hpow, ← hmul] at hβ_poly
    exact hne (mul_right_cancel₀ hs0 hβ_poly).symm
  let Lα : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  have hKLα : K ≤ Lα := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact Lα.pow_mem (IntermediateField.mem_adjoin_simple_self ℚ α) q
  let Kα : IntermediateField K ℂ := IntermediateField.adjoin K ({α} : Set ℂ)
  have hKα_eq : Kα.restrictScalars ℚ = Lα := by
    apply le_antisymm
    · intro x hx
      obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K x).mp hx
      have haeval_mem : ∀ p : K[X], aeval α p ∈ Lα := by
        intro p
        rw [aeval_def, eval₂_eq_sum_range]
        refine Lα.sum_mem fun i _ ↦ Lα.mul_mem (hKLα (p.coeff i).2)
          (Lα.pow_mem (IntermediateField.mem_adjoin_simple_self ℚ α) i)
      exact Lα.div_mem (haeval_mem r) (haeval_mem s)
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.mem_adjoin_simple_self K α
  have hα_int_K : IsIntegral K α := hα_int.tower_top
  set P : K[X] := minpoly K α
  set m : ℕ := P.natDegree
  have hm_dvd_deg : m ∣ J.natDegree := by
    have : FiniteDimensional ℚ K :=
      IntermediateField.adjoin.finiteDimensional (hα_int.pow q)
    have : FiniteDimensional K Kα := IntermediateField.adjoin.finiteDimensional hα_int_K
    have hmul := Module.finrank_mul_finrank ℚ K Kα
    rw [IntermediateField.adjoin.finrank hα_int_K] at hmul
    have hfin_Lα : Module.finrank ℚ (Kα.restrictScalars ℚ) = J.natDegree := by
      rw [hKα_eq, IntermediateField.adjoin.finrank hα_int, hmp_α,
        natDegree_map_eq_of_injective (RingHom.injective_int _)]
    change Module.finrank ℚ K * m = Module.finrank ℚ (Kα.restrictScalars ℚ) at hmul
    rw [hfin_Lα] at hmul
    exact ⟨Module.finrank ℚ K, by linarith⟩
  have hm_pos : 0 < m := minpoly.natDegree_pos hα_int_K
  have hm_ne_1 : m ≠ 1 := by
    intro hm1
    have hfin1 : Module.finrank K Kα = 1 := by
      rw [IntermediateField.adjoin.finrank hα_int_K]
      exact hm1
    have hbot : α ∈ (⊥ : IntermediateField K ℂ) :=
      IntermediateField.finrank_adjoin_simple_eq_one_iff.mp hfin1
    obtain ⟨y, hy⟩ := hbot
    exact hα_not_mem_K (hy ▸ y.2)
  have hndvd_m : ¬ q ∣ m := fun hqm ↦ hndvd (hqm.trans hm_dvd_deg)
  have hm_cop_q : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hndvd_m).symm
  let aq : K := ⟨α ^ q, IntermediateField.mem_adjoin_simple_self ℚ (α ^ q)⟩
  have haq_coe : algebraMap K ℂ aq = α ^ q := rfl
  have haq_root : aeval α (X ^ q - C aq : K[X]) = 0 := by
    simp [haq_coe]
  have hP_dvd : P ∣ (X ^ q - C aq) := minpoly.dvd K α haq_root
  let PC : ℂ[X] := P.map (algebraMap K ℂ)
  have hPC_mon : PC.Monic := (minpoly.monic hα_int_K).map (algebraMap K ℂ)
  have hPC_deg : PC.natDegree = m :=
    natDegree_map_eq_of_injective (algebraMap K ℂ).injective P
  have hPC_dvd : PC ∣ (X ^ q - C (α ^ q)) := by
    obtain ⟨T, hT⟩ := hP_dvd
    refine ⟨T.map (algebraMap K ℂ), ?_⟩
    have := congrArg (Polynomial.map (algebraMap K ℂ)) hT
    simpa [PC, haq_coe] using this
  have hPC_split : Splits PC := IsAlgClosed.splits PC
  have hPC_roots_card : PC.roots.card = m := by
    rw [← hPC_deg, hPC_split.natDegree_eq_card_roots]
  have hPC_eq_prod : PC = (PC.roots.map fun γ ↦ X - C γ).prod := by
    have h := hPC_split.eq_prod_roots
    rwa [hPC_mon.leadingCoeff, map_one, one_mul] at h
  have hPC_eval0 : PC.eval 0 = (-1 : ℂ) ^ m * PC.roots.prod := by
    conv_lhs => rw [hPC_eq_prod]
    rw [eval_multiset_prod, Multiset.map_map]
    have hmap : PC.roots.map ((eval 0) ∘ fun γ ↦ X - C γ) =
        PC.roots.map fun γ ↦ (-1 : ℂ) * γ := by
      refine Multiset.map_congr rfl fun γ _ ↦ ?_
      simp
    rw [hmap, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      hPC_roots_card]
    simp
  have hc0_eq : (-1 : ℂ) ^ m * algebraMap K ℂ (P.coeff 0) = PC.roots.prod := by
    have hev : PC.eval 0 = algebraMap K ℂ (P.coeff 0) := by
      dsimp [PC]
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
      rfl
    rw [hev] at hPC_eval0
    calc (-1 : ℂ) ^ m * algebraMap K ℂ (P.coeff 0)
        = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m * PC.roots.prod) := by rw [hPC_eval0]
      _ = ((-1 : ℂ) * (-1 : ℂ)) ^ m * PC.roots.prod := by rw [← mul_assoc, ← mul_pow]
      _ = PC.roots.prod := by simp
  have hroots_pow : ∀ γ ∈ PC.roots, γ ^ q = α ^ q := by
    intro γ hγ
    have hPC_ne : PC ≠ 0 := hPC_mon.ne_zero
    have hroot : (X ^ q - C (α ^ q)).IsRoot γ :=
      ((mem_roots hPC_ne).mp hγ).dvd hPC_dvd
    simpa [IsRoot.def, sub_eq_zero] using hroot
  have hprod_pow : (PC.roots.prod) ^ q = (α ^ m) ^ q := by
    rw [multiset_prod_pow]
    have hmap : PC.roots.map (· ^ q) = Multiset.replicate m (α ^ q) := by
      rw [← hPC_roots_card]
      exact multiset_map_const_of_forall _ _ _ fun x hx ↦ hroots_pow x hx
    rw [hmap, Multiset.prod_replicate, ← pow_mul, mul_comm q m, pow_mul]
  let cK : K := (-1 : K) ^ m * P.coeff 0
  let u : ℂ := algebraMap K ℂ cK / α ^ m
  have hu_pow : u ^ q = 1 := by
    have hck_eq : algebraMap K ℂ cK = (-1 : ℂ) ^ m * algebraMap K ℂ (P.coeff 0) := by
      simp [cK]
    rw [div_pow, hck_eq, hc0_eq, hprod_pow, div_self (pow_ne_zero q (pow_ne_zero m hα0))]
  have hu_ne1 : u ≠ 1 := by
    intro hu1
    have hαm_eq : α ^ m = algebraMap K ℂ cK := by
      have hne0 : α ^ m ≠ 0 := pow_ne_zero m hα0
      have := (div_eq_one_iff_eq hne0).mp hu1
      exact this.symm
    have hαm_mem : α ^ m ∈ K := by
      rw [hαm_eq]
      exact cK.2
    have hαq_mem : α ^ q ∈ K := IntermediateField.mem_adjoin_simple_self ℚ (α ^ q)
    exact hα_not_mem_K (bezout_mem_intermediateField K hα0 hαm_mem hαq_mem hm_cop_q)
  have hu_mem_Lα : u ∈ Lα := by
    have hc_mem : algebraMap K ℂ cK ∈ Lα := hKLα cK.2
    have hαm_mem : α ^ m ∈ Lα := Lα.pow_mem (IntermediateField.mem_adjoin_simple_self ℚ α) m
    exact Lα.div_mem hc_mem hαm_mem
  let uLα : Lα := ⟨u, hu_mem_Lα⟩
  have huLα_prim : IsPrimitiveRoot uLα q := by
    refine isPrimitiveRoot_of_prime_pow_eq_one_ne_one hq ?_ ?_
    · exact Subtype.ext hu_pow
    · exact fun h ↦ hu_ne1 (congrArg Subtype.val h)
  have he_eq : minpoly ℚ α = minpoly ℚ α₀ := hmp_α.trans hmp_α₀.symm
  let e1 : AdjoinRoot (minpoly ℚ α) ≃ₐ[ℚ] Lα :=
    IntermediateField.adjoinRootEquivAdjoin ℚ hα_int
  let e2 : AdjoinRoot (minpoly ℚ α₀) ≃ₐ[ℚ] IntermediateField.adjoin ℚ ({α₀} : Set ℂ) :=
    IntermediateField.adjoinRootEquivAdjoin ℚ hα₀_int
  have he : Nonempty (Lα ≃ₐ[ℚ] IntermediateField.adjoin ℚ ({α₀} : Set ℂ)) := by
    refine ⟨e1.symm.trans ?_⟩
    rw [he_eq]
    exact e2
  obtain ⟨e⟩ := he
  exact ⟨e uLα, huLα_prim.map_of_injective e.injective⟩

private lemma exists_isPrimitiveRoot_prod_of_primes {L : Type*} [Field L]
    (S : Finset ℕ) (hS_prime : ∀ q ∈ S, q.Prime)
    (hS_root : ∀ q ∈ S, ∃ ζ : L, IsPrimitiveRoot ζ q) :
    ∃ ζ : L, IsPrimitiveRoot ζ (∏ q ∈ S, q) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert q s hqs ih =>
    have hq_prime : q.Prime := hS_prime q (Finset.mem_insert_self q s)
    obtain ⟨ζq, hζq⟩ := hS_root q (Finset.mem_insert_self q s)
    obtain ⟨ζs, hζs⟩ := ih (fun r hr ↦ hS_prime r (Finset.mem_insert_of_mem hr))
      (fun r hr ↦ hS_root r (Finset.mem_insert_of_mem hr))
    have hcop : Nat.Coprime q (∏ r ∈ s, r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      have hr_prime : r.Prime := hS_prime r (Finset.mem_insert_of_mem hr)
      have hne : q ≠ r := fun h ↦ hqs (h ▸ hr)
      exact (Nat.coprime_primes hq_prime hr_prime).mpr hne
    have hprod_ne : ∏ r ∈ s, r ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr ↦ (hS_prime r (Finset.mem_insert_of_mem hr)).ne_zero
    have hlcm : Nat.lcm q (∏ r ∈ s, r) = ∏ r ∈ insert q s, r := by
      rw [hcop.lcm_eq_mul, Finset.prod_insert hqs]
    exact ⟨_, hlcm ▸ hζq.pow_mul_pow_lcm hζs hq_prime.ne_zero hprod_ne⟩

private lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q).totient = ∏ q ∈ S, (q - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q s hqs ih =>
    have hq : q.Prime := hS q (Finset.mem_insert_self q s)
    have hcop : Nat.Coprime q (∏ r ∈ s, r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      have hr_p : r.Prime := hS r (Finset.mem_insert_of_mem hr)
      exact (Nat.coprime_primes hq hr_p).mpr (fun h ↦ hqs (h ▸ hr))
    rw [Finset.prod_insert hqs, Finset.prod_insert hqs, Nat.totient_mul hcop,
      Nat.totient_prime hq, ih (fun r hr ↦ hS r (Finset.mem_insert_of_mem hr))]

private lemma theta_two_mul_sub_theta_ge {T : ℝ} (hT : 200000 ≤ T) :
    0.45 * T ≤ Chebyshev.theta (2 * T) - Chebyshev.theta T := by
  have h2T : 200000 ≤ 2 * T := by linarith only [hT]
  have h_ge := Nat.ExplicitPrimeAbundancy.theta_ge_of_ge_200000 h2T
  have h_le := Chebyshev.theta_le_log4_mul_x (by linarith only [hT] : 0 ≤ T)
  have hlog_ge : (122 : ℝ) / 10 ≤ Real.log (2 * T) :=
    Nat.ExplicitPrimeAbundancy.log_200000_ge.trans (Real.log_le_log (by norm_num) h2T)
  have hdiv_le : (19 : ℝ) / 20 / Real.log (2 * T) ≤ 19 / 20 / (122 / 10) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog_ge
  have h_ge' : 2 * T * (1 - 19 / 20 / (122 / 10)) ≤ Chebyshev.theta (2 * T) := by
    have : 2 * T * (1 - 19 / 20 / (122 / 10)) ≤ 2 * T * (1 - 19 / 20 / Real.log (2 * T)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv_le 1) (by linarith only [hT])
    exact this.trans h_ge
  have hlog4_lt : Real.log 4 < 1.3863 := by
    rw [Real.log_four_eq]
    linarith only [Real.log_two_lt_d9]
  have h_le' : Chebyshev.theta T ≤ 1.3863 * T :=
    h_le.trans (mul_le_mul_of_nonneg_right hlog4_lt.le (by linarith only [hT]))
  linarith only [h_ge', h_le', hT]

/-- Existence of a prime $q \in (T, 2T]$ such that the $q$-th power map is injective on the
complex roots of a monic irreducible polynomial $J \in \mathbb{Z}[X]$ ($J \ne X$,
$\deg J \le n$) whenever $n \ge 16$ and $T \ge \max(200000, 10 \log n)$. -/
theorem exists_prime_injOn_pow_roots {n : ℕ} (hn : 16 ≤ n) {T : ℝ}
    (hT_200k : 200000 ≤ T) (hT_log : 10 * Real.log (n : ℝ) ≤ T)
    {J : ℤ[X]} (hmon : J.Monic) (hirr : Irreducible J) (hJX : J ≠ X)
    (hdeg_le : J.natDegree ≤ n) :
    ∃ q : ℕ, q.Prime ∧ T < (q : ℝ) ∧ (q : ℝ) ≤ 2 * T ∧
      Set.InjOn (· ^ q) ((J.map (Int.castRingHom ℂ)).roots.toFinset : Set ℂ) := by
  classical
  let A2 : Finset ℕ := (Finset.Icc 0 ⌊2 * T⌋₊).filter Nat.Prime
  let A1 : Finset ℕ := (Finset.Icc 0 ⌊T⌋₊).filter Nat.Prime
  let PT : Finset ℕ := A2 \ A1
  have hA12 : A1 ⊆ A2 := by
    intro q hq
    simp only [A1, A2, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    refine ⟨⟨hq.1.1, hq.1.2.trans ?_⟩, hq.2⟩
    exact Nat.floor_mono (by linarith only [hT_200k])
  have hPT_mem : ∀ q : ℕ, q ∈ PT ↔ q.Prime ∧ T < (q : ℝ) ∧ (q : ℝ) ≤ 2 * T := by
    intro q
    simp only [PT, Finset.mem_sdiff, A2, A1, Finset.mem_filter, Finset.mem_Icc,
      Nat.zero_le, true_and]
    rw [Nat.le_floor_iff (by linarith only [hT_200k]),
      Nat.le_floor_iff (by linarith only [hT_200k])]
    constructor
    · rintro ⟨⟨hq2, hqp⟩, hnot⟩
      refine ⟨hqp, ?_, hq2⟩
      by_contra! hle
      exact hnot ⟨hle, hqp⟩
    · rintro ⟨hqp, hq1, hq2⟩
      exact ⟨⟨hq2, hqp⟩, fun ⟨hle, _⟩ ↦ (not_lt.mpr hle) hq1⟩
  have hsum_PT : ∑ q ∈ PT, Real.log (q : ℝ) = Chebyshev.theta (2 * T) - Chebyshev.theta T := by
    rw [Chebyshev.theta_eq_sum_Icc (2 * T), Chebyshev.theta_eq_sum_Icc T]
    exact eq_sub_of_add_eq (Finset.sum_sdiff hA12)
  have hsum_ge : 0.45 * T ≤ ∑ q ∈ PT, Real.log (q : ℝ) := by
    rw [hsum_PT]
    exact theta_two_mul_sub_theta_ge hT_200k
  have hlogn_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_of_sixteen_le hn)
  have hsum_gt : 3 * Real.log (n : ℝ) < ∑ q ∈ PT, Real.log (q : ℝ) := by
    have h1 : 3 * Real.log (n : ℝ) < 0.45 * (10 * Real.log (n : ℝ)) := by
      linarith only [hlogn_pos]
    have h2 : 0.45 * (10 * Real.log (n : ℝ)) ≤ 0.45 * T :=
      mul_le_mul_of_nonneg_left hT_log (by norm_num)
    exact (h1.trans_le h2).trans_le hsum_ge
  by_contra! hbad
  let h : ℕ := J.natDegree
  have h_pos : 1 ≤ h := natDegree_pos_of_monic_irreducible hmon hirr
  let JC : ℂ[X] := J.map (Int.castRingHom ℂ)
  let JQ : ℚ[X] := J.map (Int.castRingHom ℚ)
  have hJC_deg : JC.degree ≠ 0 := by
    rw [degree_eq_natDegree (hmon.map _).ne_zero,
      natDegree_map_eq_of_injective (RingHom.injective_int _)]
    exact_mod_cast (by omega : h ≠ 0)
  obtain ⟨α₀, hα₀_root⟩ := IsAlgClosed.exists_root JC hJC_deg
  have hα₀_Q : aeval α₀ JQ = 0 := aeval_rat_of_isRoot_complex hα₀_root
  let L₀ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α₀} : Set ℂ)
  have hirr_Q : Irreducible JQ := irreducible_map_rat_of_monic_irreducible hmon hirr
  have hmon_Q : JQ.Monic := hmon.map (Int.castRingHom ℚ)
  have hα₀_int : IsIntegral ℚ α₀ := (isAlgebraic_iff_isIntegral.mp ⟨JQ, hirr_Q.ne_zero, hα₀_Q⟩)
  have hfin_L₀ : Module.finrank ℚ L₀ = h := by
    rw [IntermediateField.adjoin.finrank hα₀_int,
      ← minpoly.eq_of_irreducible_of_monic hirr_Q hα₀_Q hmon_Q,
      natDegree_map_eq_of_injective (RingHom.injective_int _)]
  have : FiniteDimensional ℚ L₀ := IntermediateField.adjoin.finiteDimensional hα₀_int
  let S₁ : Finset ℕ := PT.filter (· ∣ h)
  let S₂ : Finset ℕ := PT.filter (fun q ↦ ¬ q ∣ h)
  have hS₁_sum : ∑ q ∈ S₁, Real.log (q : ℝ) ≤ Real.log (n : ℝ) := by
    have hdvd : ∏ q ∈ S₁, q ∣ h := by
      have hsub : S₁ ⊆ h.primeFactors := by
        intro q hq
        rw [Finset.mem_filter, hPT_mem] at hq
        exact Nat.mem_primeFactors.mpr ⟨hq.1.1, hq.2, by omega⟩
      exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans
        (Nat.prod_primeFactors_dvd h)
    have hprod_le : ∏ q ∈ S₁, q ≤ n := (Nat.le_of_dvd (by omega) hdvd).trans hdeg_le
    have hprod_pos : (0 : ℝ) < (∏ q ∈ S₁, q : ℕ) := by
      exact_mod_cast (Finset.prod_pos fun q hq ↦ by
        rw [Finset.mem_filter, hPT_mem] at hq
        exact hq.1.1.pos)
    have hlog_eq : ∑ q ∈ S₁, Real.log (q : ℝ) = Real.log ((∏ q ∈ S₁, q : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro q hq
      rw [Finset.mem_filter, hPT_mem] at hq
      exact_mod_cast hq.1.1.ne_zero
    rw [hlog_eq]
    exact Real.log_le_log hprod_pos (by exact_mod_cast hprod_le)
  have hS₂_prime : ∀ q ∈ S₂, q.Prime := fun q hq ↦ by
    rw [Finset.mem_filter, hPT_mem] at hq
    exact hq.1.1
  have hS₂_root : ∀ q ∈ S₂, ∃ ζ : L₀, IsPrimitiveRoot ζ q := by
    intro q hq
    rw [Finset.mem_filter, hPT_mem] at hq
    rcases hq with ⟨⟨hqp, hq_gt, hq_le⟩, hndvd⟩
    have hnot_inj : ¬ Set.InjOn (· ^ q) (JC.roots.toFinset : Set ℂ) := hbad q hqp hq_gt hq_le
    rw [Set.InjOn] at hnot_inj
    push Not at hnot_inj
    obtain ⟨α, hα_mem, β, hβ_mem, hpow, hne⟩ := hnot_inj
    have hα_root : JC.IsRoot α :=
      (mem_roots (hmon.map _).ne_zero).mp (Multiset.mem_toFinset.mp hα_mem)
    have hβ_root : JC.IsRoot β :=
      (mem_roots (hmon.map _).ne_zero).mp (Multiset.mem_toFinset.mp hβ_mem)
    have hα_Q : aeval α JQ = 0 := aeval_rat_of_isRoot_complex hα_root
    have hβ_Q : aeval β JQ = 0 := aeval_rat_of_isRoot_complex hβ_root
    exact exists_isPrimitiveRoot_of_bad_prime hmon hirr hJX hα₀_Q hqp hndvd hα_Q hβ_Q hpow hne
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_prod_of_primes S₂ hS₂_prime hS₂_root
  set M : ℕ := ∏ q ∈ S₂, q
  have hM_pos : 0 < M := Finset.prod_pos fun q hq ↦ (hS₂_prime q hq).pos
  have : NeZero (M : ℚ) := ⟨by exact_mod_cast hM_pos.ne'⟩
  have hζ_int : IsIntegral ℚ ζ := (hζ.isIntegral hM_pos).tower_top
  have hζ_mp : minpoly ℚ ζ = Polynomial.cyclotomic M ℚ :=
    (hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hM_pos)).symm
  have htot_le : M.totient ≤ h := by
    calc M.totient
        = (Polynomial.cyclotomic M ℚ).natDegree := (Polynomial.natDegree_cyclotomic M ℚ).symm
      _ = (minpoly ℚ ζ).natDegree := by rw [hζ_mp]
      _ = Module.finrank ℚ (IntermediateField.adjoin ℚ ({ζ} : Set L₀)) :=
          (IntermediateField.adjoin.finrank hζ_int).symm
      _ ≤ Module.finrank ℚ L₀ :=
          Submodule.finrank_le
            (IntermediateField.adjoin ℚ ({ζ} : Set L₀)).toSubalgebra.toSubmodule
      _ = h := hfin_L₀
  have htot_eq : M.totient = ∏ q ∈ S₂, (q - 1) := totient_prod_primes hS₂_prime
  have hS₂_prod_le : ∏ q ∈ S₂, (q : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : ∀ q ∈ S₂, (q : ℝ) ≤ ((q - 1 : ℕ) : ℝ) ^ 2 := by
      intro q hq
      rw [Finset.mem_filter, hPT_mem] at hq
      have hq3 : 3 ≤ q := by
        have : (3 : ℝ) < (q : ℝ) := by linarith only [hT_200k, hq.1.2.1]
        exact_mod_cast this.le
      have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      rw [hq1]
      have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      nlinarith
    have h2 : ∏ q ∈ S₂, (q : ℝ) ≤ ∏ q ∈ S₂, ((q - 1 : ℕ) : ℝ) ^ 2 := by
      gcongr with q hq
      exact h1 q hq
    have h3 : (∏ q ∈ S₂, ((q - 1 : ℕ) : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have hnat : ∏ q ∈ S₂, (q - 1) ≤ n := by
        rw [← htot_eq]
        exact htot_le.trans hdeg_le
      have hreal : ∏ q ∈ S₂, ((q - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by simpa [Nat.cast_prod] using hnat)
      exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ by positivity) hreal 2
    rw [Finset.prod_pow] at h2
    exact h2.trans h3
  have hS₂_sum : ∑ q ∈ S₂, Real.log (q : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hprod_pos : 0 < ∏ q ∈ S₂, (q : ℝ) :=
      Finset.prod_pos fun q hq ↦ by
        exact_mod_cast (hS₂_prime q hq).pos
    rw [← Real.log_prod (fun q hq ↦ by exact_mod_cast (hS₂_prime q hq).ne_zero)]
    calc Real.log (∏ q ∈ S₂, (q : ℝ))
        ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hprod_pos hS₂_prod_le
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
  have hsum_eq : ∑ q ∈ PT, Real.log (q : ℝ) =
      (∑ q ∈ S₁, Real.log (q : ℝ)) + ∑ q ∈ S₂, Real.log (q : ℝ) := by
    dsimp [S₁, S₂]
    exact (Finset.sum_filter_add_sum_filter_not PT (· ∣ h) (fun q ↦ Real.log (q : ℝ))).symm
  linarith only [hsum_gt, hsum_eq, hS₁_sum, hS₂_sum]

end DistinctPowerPrime

section MahlerPowerBound

/-- For any `z : ℂ` and `1 ≤ q`, `(X ^ q - C z).mahlerMeasure = max 1 ‖z‖`. -/
theorem mahlerMeasure_X_pow_sub_C {q : ℕ} (hq : 1 ≤ q) (z : ℂ) :
    (X ^ q - C z : ℂ[X]).mahlerMeasure = max 1 ‖z‖ := by
  have hmon : (X ^ q - C z : ℂ[X]).Monic := Polynomial.monic_X_pow_sub_C z (by omega)
  have hdeg : (X ^ q - C z : ℂ[X]).natDegree = q := Polynomial.natDegree_X_pow_sub_C z
  have hcard : (X ^ q - C z : ℂ[X]).roots.card = q := by
    conv_rhs => rw [← hdeg]
    exact (IsAlgClosed.splits (X ^ q - C z : ℂ[X])).natDegree_eq_card_roots.symm
  have hpow : (X ^ q - C z : ℂ[X]).mahlerMeasure ^ q = (max 1 ‖z‖) ^ q := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hmon.leadingCoeff, norm_one,
      one_mul, multiset_prod_pow, Multiset.map_map]
    have hmap :
        (X ^ q - C z : ℂ[X]).roots.map ((fun x : ℝ ↦ x ^ q) ∘ fun a : ℂ ↦ max 1 ‖a‖) =
          Multiset.replicate q (max 1 ‖z‖) := by
      conv_rhs => rw [← hcard]
      refine multiset_map_const_of_forall _ _ _ fun r hr ↦ ?_
      have hr_root : r ^ q = z := by
        have h1 := (mem_roots hmon.ne_zero).mp hr
        simpa [IsRoot.def, sub_eq_zero] using h1
      dsimp only [Function.comp_apply]
      rw [← hr_root, norm_pow]
      rcases le_total 1 ‖r‖ with h | h
      · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
      · rw [max_eq_left h, max_eq_left (pow_le_one₀ (norm_nonneg r) h), one_pow]
    rw [hmap, Multiset.prod_replicate]
  exact (pow_left_inj₀ (Polynomial.mahlerMeasure_nonneg _)
    (zero_le_one.trans (le_max_left 1 ‖z‖)) (by omega)).mp hpow

/-- Invariance of complex Mahler measure under `X ↦ X ^ q` for `1 ≤ q`. -/
theorem mahlerMeasure_comp_X_pow {q : ℕ} (hq : 1 ≤ q) (p : ℂ[X]) :
    (p.comp (X ^ q)).mahlerMeasure = p.mahlerMeasure := by
  by_cases hp : p = 0
  · simp [hp]
  have hsplit := (IsAlgClosed.splits p).eq_prod_roots
  have hcomp : ((p.roots.map fun z ↦ X - C z).prod).comp (X ^ q) =
      (p.roots.map fun z ↦ X ^ q - C z).prod := by
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, mul_comp, sub_comp, X_comp, C_comp, ih]
  nth_rw 1 2 [hsplit]
  rw [mul_comp, C_comp, hcomp, mahlerMeasure_mul, mahlerMeasure_mul, mahlerMeasure_const,
    prod_mahlerMeasure_eq_mahlerMeasure_prod,
    prod_mahlerMeasure_eq_mahlerMeasure_prod, Multiset.map_map, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun z _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [mahlerMeasure_X_pow_sub_C hq z, mahlerMeasure_X_sub_C]

private lemma exists_comp_X_pow_of_coeff_mod_eq {D : ℤ[X]} {q a : ℕ} (hq : 1 ≤ q)
    (hmod : ∀ i : ℕ, D.coeff i ≠ 0 → i % q = a) :
    ∃ V : ℤ[X], D = X ^ a * V.comp (X ^ q) := by
  let V : ℤ[X] :=
    ∑ j ∈ Finset.range (D.natDegree + 1), C (D.coeff (q * j + a)) * (X : ℤ[X]) ^ j
  refine ⟨V, ?_⟩
  ext i
  have hcomp : X ^ a * V.comp (X ^ q) =
      ∑ j ∈ Finset.range (D.natDegree + 1),
        C (D.coeff (q * j + a)) * (X : ℤ[X]) ^ (q * j + a) := by
    simp only [V, sum_comp, mul_comp, C_comp, X_pow_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, mul_left_comm, ← pow_add, add_comm a (q * j)]
  rw [hcomp, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hi : D.coeff i = 0
  · rw [hi]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hij
    · rw [← hij, hi]
    · rfl
  · have himod : i % q = a := hmod i hi
    have hi_le : i ≤ D.natDegree := le_natDegree_of_ne_zero hi
    let j₀ : ℕ := i / q
    have hj₀_eq : q * j₀ + a = i := by
      have := Nat.div_add_mod i q
      dsimp [j₀]
      omega
    have hj₀_mem : j₀ ∈ Finset.range (D.natDegree + 1) := by
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le ((Nat.div_le_self i q).trans hi_le)
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀_eq]
    · intro j _ hj_ne
      split_ifs with hji
      · exfalso
        apply hj_ne
        have : q * j = q * j₀ := by omega
        exact Nat.eq_of_mul_eq_mul_left hq this
      · rfl
    · intro hnot
      exact absurd hj₀_mem hnot

/-- If `J : ℤ[X]` is monic irreducible (`J ≠ X`) and `q ≥ 1` separates the `q`-th powers of the
complex roots of `J`, then `M(J) ^ q ≤ M(D)` for any nonzero `D = X ^ a * V(X ^ q)` divisible
by `J`. -/
theorem mahlerMeasure_pow_le_of_dvd_comp_X_pow {J D V : ℤ[X]}
    (hmon : J.Monic) (hirr : Irreducible J) (hJX : J ≠ X) {q a : ℕ} (hq : 1 ≤ q)
    (hinj : Set.InjOn (· ^ q) ((J.map (Int.castRingHom ℂ)).roots.toFinset : Set ℂ))
    (hD_ne : D ≠ 0) (hDV : D = X ^ a * V.comp (X ^ q)) (hdvd : J ∣ D) :
    (J.map (Int.castRingHom ℂ)).mahlerMeasure ^ q ≤
      (D.map (Int.castRingHom ℂ)).mahlerMeasure := by
  let JC : ℂ[X] := J.map (Int.castRingHom ℂ)
  let DC : ℂ[X] := D.map (Int.castRingHom ℂ)
  let VC : ℂ[X] := V.map (Int.castRingHom ℂ)
  have hV_ne : V ≠ 0 := by
    intro h0
    rw [h0, zero_comp, mul_zero] at hDV
    exact hD_ne hDV
  have hJC_mon : JC.Monic := hmon.map (Int.castRingHom ℂ)
  have hJQ_irr : Irreducible (J.map (Int.castRingHom ℚ)) :=
    irreducible_map_rat_of_monic_irreducible hmon hirr
  have hJC_sep : JC.Separable := by
    have hcomp : (J.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = JC := by
      rw [Polynomial.map_map,
        show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from
          RingHom.ext_int _ _]
    rw [← hcomp]
    exact hJQ_irr.separable.map
  have hJC_nodup : JC.roots.Nodup := Polynomial.nodup_roots hJC_sep
  have hJC_eq_prod : JC = ∏ α ∈ JC.roots.toFinset, (X - C α) := by
    have hsplit := (IsAlgClosed.splits JC).eq_prod_roots
    rw [hJC_mon.leadingCoeff, map_one, one_mul] at hsplit
    nth_rw 1 [hsplit]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hJC_nodup]
  let RC : ℂ[X] := ∏ α ∈ JC.roots.toFinset, (X - C (α ^ q))
  have hRC_M : RC.mahlerMeasure = JC.mahlerMeasure ^ q := by
    rw [hJC_eq_prod]
    exact Polynomial.mahlerMeasure_prod_X_sub_C_pow JC.roots.toFinset id q
  have hDC_eq : DC = X ^ a * VC.comp (X ^ q) := by
    dsimp [DC, VC]
    rw [hDV, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
  have hJC_dvd_DC : JC ∣ DC := by
    obtain ⟨T, hT⟩ := hdvd
    refine ⟨T.map (Int.castRingHom ℂ), ?_⟩
    dsimp [DC, JC]
    rw [hT, Polynomial.map_mul]
  have hRC_dvd_VC : RC ∣ VC := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro α hα β hβ hne
      have hpow_ne : α ^ q ≠ β ^ q := fun h ↦ hne (hinj hα hβ h)
      exact EuclideanDomain.isCoprime_of_dvd (fun ⟨h, _⟩ ↦ X_sub_C_ne_zero _ h)
        fun d hdu _ hdα hdβ ↦ by
        have hd_deg : d.degree ≠ 0 := fun h ↦ hdu (isUnit_iff_degree_eq_zero.mpr h)
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_root d hd_deg
        have hzα : (X - C (α ^ q)).IsRoot z := hz.dvd hdα
        have hzβ : (X - C (β ^ q)).IsRoot z := hz.dvd hdβ
        simp only [IsRoot.def, eval_sub, eval_X, eval_C, sub_eq_zero] at hzα hzβ
        exact hpow_ne (hzα.symm.trans hzβ)
    · intro α hα
      rw [dvd_iff_isRoot]
      have hα_root : JC.IsRoot α := (mem_roots hJC_mon.ne_zero).mp (Multiset.mem_toFinset.mp hα)
      have hα0 : α ≠ 0 := by
        intro h0
        rw [h0] at hα_root
        have hc0 : J.coeff 0 = 0 := by
          dsimp [JC] at hα_root
          rw [IsRoot.def, eval_map, eval₂_at_zero, eq_intCast] at hα_root
          exact_mod_cast hα_root
        exact coeff_zero_ne_zero_of_monic_irreducible_ne_X hmon hirr hJX hc0
      have hDC_root : DC.IsRoot α := hα_root.dvd hJC_dvd_DC
      rw [hDC_eq, IsRoot.def, eval_mul, eval_pow, eval_X, eval_comp, eval_pow, eval_X] at hDC_root
      exact (mul_eq_zero.mp hDC_root).resolve_left (pow_ne_zero a hα0)
  obtain ⟨WC, hWC⟩ := hRC_dvd_VC
  have hRC_mon : RC.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hWC_lc : 1 ≤ ‖WC.leadingCoeff‖ := by
    have hlc_eq : VC.leadingCoeff = WC.leadingCoeff := by
      have h := congrArg leadingCoeff hWC
      rwa [leadingCoeff_mul, hRC_mon.leadingCoeff, one_mul] at h
    rw [← hlc_eq]
    dsimp [VC]
    rw [leadingCoeff_map_of_injective (RingHom.injective_int _), eq_intCast]
    have hVlc : (1 : ℤ) ≤ |V.leadingCoeff| :=
      Int.one_le_abs (leadingCoeff_ne_zero.mpr hV_ne)
    simpa [Complex.norm_intCast] using (by exact_mod_cast hVlc : (1 : ℝ) ≤ |(V.leadingCoeff : ℝ)|)
  have hWC_M : 1 ≤ WC.mahlerMeasure :=
    Polynomial.one_le_mahlerMeasure_of_one_le_norm_leadingCoeff hWC_lc
  have hRC_le_VC : RC.mahlerMeasure ≤ VC.mahlerMeasure := by
    rw [hWC]
    exact Polynomial.le_mahlerMeasure_mul_left hWC_M
  have hDC_M : DC.mahlerMeasure = VC.mahlerMeasure := by
    dsimp [DC, VC]
    rw [hDV, Polynomial.mahlerMeasure_map_intCast_X_pow_mul, Polynomial.map_comp,
      Polynomial.map_pow, Polynomial.map_X]
    exact mahlerMeasure_comp_X_pow hq _
  rw [← hRC_M, hDC_M]
  exact hRC_le_VC

end MahlerPowerBound

section MainSeparationLemma

private lemma mahlerMeasure_le_sqrt_add_one_of_coeffs_in_neg1_0_1 {D : ℤ[X]} {n : ℕ}
    (hdeg : D.natDegree ≤ n) (hcoeff : ∀ i : ℕ, D.coeff i = -1 ∨ D.coeff i = 0 ∨ D.coeff i = 1) :
    (D.map (Int.castRingHom ℂ)).mahlerMeasure ≤ √((n : ℝ) + 1) := by
  let DC : ℂ[X] := D.map (Int.castRingHom ℂ)
  refine (Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff DC).trans ?_
  apply Real.sqrt_le_sqrt
  have hsub : DC.support ⊆ Finset.range (n + 1) := by
    intro i hi
    rw [Finset.mem_range]
    have hci : D.coeff i ≠ 0 := by
      have := mem_support_iff.mp hi
      simpa [DC, coeff_map] using this
    exact Nat.lt_succ_of_le ((le_natDegree_of_ne_zero hci).trans hdeg)
  have hterm : ∀ i ∈ DC.support, ‖DC.coeff i‖ ^ 2 ≤ (1 : ℝ) := by
    intro i _
    have hc : D.coeff i = -1 ∨ D.coeff i = 0 ∨ D.coeff i = 1 := hcoeff i
    have hnorm : ‖DC.coeff i‖ = |(D.coeff i : ℝ)| := by
      simp [DC, coeff_map, Complex.norm_intCast]
    rw [hnorm]
    rcases hc with h | h | h <;> simp [h]
  calc ∑ i ∈ DC.support, ‖DC.coeff i‖ ^ 2
      ≤ ∑ _ ∈ DC.support, (1 : ℝ) := Finset.sum_le_sum hterm
    _ = (DC.support.card : ℝ) := by simp
    _ ≤ ((Finset.range (n + 1)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = (n : ℝ) + 1 := by simp [Nat.cast_add]

/-- **Breuillard–Varjú separation lemma** (Lemma 3.3): for all sufficiently large `n`, setting
`T = (Real.log n) ^ 4`, every monic irreducible noncyclotomic polynomial `J : ℤ[X]` with `J ≠ X`
and `J.natDegree ≤ n` admits a prime `q ∈ (T, 2T]` such that no nonzero polynomial `D : ℤ[X]` of
degree `≤ n` with coefficients in `{-1, 0, 1}` supported in a single residue class modulo `q` is
divisible by `J`. -/
theorem lem_BV_separation :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ J : ℤ[X], J.Monic → Irreducible J → J ≠ X → J.natDegree ≤ n →
        (∀ k : ℕ, 1 ≤ k → J ≠ Polynomial.cyclotomic k ℤ) →
        ∃ q : ℕ, q.Prime ∧ (Real.log (n : ℝ)) ^ 4 < (q : ℝ) ∧
          (q : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ 4 ∧
          ∀ a : ℕ, a < q → ∀ D : ℤ[X], D ≠ 0 → D.natDegree ≤ n →
            (∀ i : ℕ, D.coeff i = -1 ∨ D.coeff i = 0 ∨ D.coeff i = 1) →
            (∀ i : ℕ, D.coeff i ≠ 0 → i % q = a) →
            ¬ J ∣ D := by
  obtain ⟨N_M, _, hmahler_lb⟩ := exists_mahler_lower_bound_one
  let B : ℝ := 200001
  refine ⟨max N_M (Nat.ceil (Real.exp B) + 16), ?_⟩
  intro n hn J hmon hirr hJX hdeg_le hJ_ncyc
  have hNM : N_M ≤ n := le_trans (le_max_left _ _) hn
  have hNceil : Nat.ceil (Real.exp B) + 16 ≤ n := le_trans (le_max_right _ _) hn
  have hn16 : 16 ≤ n := by omega
  have hlogn_ge_B : B ≤ Real.log (n : ℝ) := by
    have hce : Real.exp B ≤ (Nat.ceil (Real.exp B) : ℝ) := Nat.le_ceil _
    have hnc : (Nat.ceil (Real.exp B) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos B) (hce.trans hnc)
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by dsimp [B] at hlogn_ge_B; linarith
  let T : ℝ := (Real.log (n : ℝ)) ^ 4
  have hT_200k : 200000 ≤ T := by
    have h1 : (200000 : ℝ) ≤ Real.log (n : ℝ) := by dsimp [B] at hlogn_ge_B; linarith
    have hpow : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 4 := le_self_pow₀ hlogn_ge1 (by decide)
    exact h1.trans hpow
  have hT_log : 10 * Real.log (n : ℝ) ≤ T := by
    have h1 : (10 : ℝ) ≤ Real.log (n : ℝ) := by dsimp [B] at hlogn_ge_B; linarith
    have hpow : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := le_self_pow₀ hlogn_ge1 (by decide)
    calc 10 * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right (h1.trans hpow) (by linarith only [hlogn_ge1])
      _ = T := by dsimp [T]; ring
  obtain ⟨q, hqp, hq_gt, hq_le, hinj⟩ :=
    exists_prime_injOn_pow_roots hn16 hT_200k hT_log hmon hirr hJX hdeg_le
  refine ⟨q, hqp, hq_gt, hq_le, fun a _ D hD_ne hD_deg hD_coeff hD_mod hdvd ↦ ?_⟩
  have hq1 : 1 ≤ q := hqp.one_lt.le
  obtain ⟨V, hDV⟩ := exists_comp_X_pow_of_coeff_mod_eq hq1 hD_mod
  have hM_pow := mahlerMeasure_pow_le_of_dvd_comp_X_pow hmon hirr hJX hq1 hinj hD_ne hDV hdvd
  have hD_landau := mahlerMeasure_le_sqrt_add_one_of_coeffs_in_neg1_0_1 hD_deg hD_coeff
  have hMJ_pos : 0 < (J.map (Int.castRingHom ℂ)).mahlerMeasure :=
    zero_lt_one.trans_le (Polynomial.one_le_mahlerMeasure_of_ne_zero hmon.ne_zero)
  have hlog_ub : (q : ℝ) * Real.log ((J.map (Int.castRingHom ℂ)).mahlerMeasure) ≤
      (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1) := by
    have hlog := Real.log_le_log (pow_pos hMJ_pos q) (hM_pow.trans hD_landau)
    rw [Real.log_pow, Real.log_sqrt (by positivity)] at hlog
    linarith only [hlog]
  have hJ_ndvd := (not_cyclotomic_dvd_iff_ne_of_monic_irreducible hmon hirr).mpr hJ_ncyc
  have hMJ_lb := hmahler_lb n hNM J hmon hirr hJX hdeg_le hJ_ndvd
  have hlog_lb : Real.log (n : ℝ) <
      (q : ℝ) * Real.log ((J.map (Int.castRingHom ℂ)).mahlerMeasure) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_ge1]
    have hc_pos : 0 < 1 / (Real.log (n : ℝ)) ^ 3 := by positivity
    calc Real.log (n : ℝ)
        = T * (1 / (Real.log (n : ℝ)) ^ 3) := by dsimp [T]; field_simp [hlogn_pos.ne']
      _ < (q : ℝ) * (1 / (Real.log (n : ℝ)) ^ 3) := mul_lt_mul_of_pos_right hq_gt hc_pos
      _ ≤ (q : ℝ) * Real.log ((J.map (Int.castRingHom ℂ)).mahlerMeasure) :=
          mul_le_mul_of_nonneg_left hMJ_lb hq_pos.le
  have hlog_n1 : (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1) < Real.log (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith only [this]
    have hlog_two_lt : Real.log 2 < Real.log (n : ℝ) :=
      Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : 2 < n))
    have h1 := Real.log_le_log (by positivity) hn1_le
    rw [Real.log_mul (by norm_num) hn_pos.ne'] at h1
    linarith only [h1, hlog_two_lt]
  linarith only [hlog_ub, hlog_lb, hlog_n1]

/-- Equivalent formulation of the separation lemma where the noncyclotomic assumption is stated as
non-divisibility by every cyclotomic polynomial $\Phi_k$ ($k \ge 1$). -/
theorem lem_BV_separation_of_not_cyclotomic_dvd :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ J : ℤ[X], J.Monic → Irreducible J → J ≠ X → J.natDegree ≤ n →
        (∀ k : ℕ, 1 ≤ k → ¬ Polynomial.cyclotomic k ℤ ∣ J) →
        ∃ q : ℕ, q.Prime ∧ (Real.log (n : ℝ)) ^ 4 < (q : ℝ) ∧
          (q : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ 4 ∧
          ∀ a : ℕ, a < q → ∀ D : ℤ[X], D ≠ 0 → D.natDegree ≤ n →
            (∀ i : ℕ, D.coeff i = -1 ∨ D.coeff i = 0 ∨ D.coeff i = 1) →
            (∀ i : ℕ, D.coeff i ≠ 0 → i % q = a) →
            ¬ J ∣ D := by
  obtain ⟨N₀, hsep⟩ := lem_BV_separation
  refine ⟨N₀, fun n hn J hmon hirr hJX hdeg hndvd ↦ ?_⟩
  exact hsep n hn J hmon hirr hJX hdeg
    ((not_cyclotomic_dvd_iff_ne_of_monic_irreducible hmon hirr).mp hndvd)

end MainSeparationLemma

end Papers.arxiv_2609_26771

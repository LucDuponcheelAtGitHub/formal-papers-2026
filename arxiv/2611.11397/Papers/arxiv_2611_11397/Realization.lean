module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyong Feng, "Inverse problem in difference
   Galois theory", arXiv:2611.11397 (v1), https://arxiv.org/abs/2611.11397. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11397.Defs
public import PaperLib.RepresentationTheory.AlgebraicGroup.SemisimpleTorusCover
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Group
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.CommonKernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Algebra.AlgebraicGroup.Connected.Comultiplication
import TauCeti.Algebra.AlgebraicGroup.Connected.Generated
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.Dimension
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Faithful
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.Basic
import TauCeti.Algebra.HopfAlgebra.SymmetricAlgebra.Basic

/-!
# Realization of Linear Algebraic Groups as Difference Galois Groups

This module formalizes Section 3 and the proof of the main inverse-problem theorem (Theorem 1.1)
from Ruyong Feng's *Inverse problem in difference Galois theory*:
- unipotent elements lie in $G^\circ$ and come from $\mathbb{G}_a \hookrightarrow G$ via finite
  polynomial $\exp(tN)$ and $\log(u)$ (Lemma 3.1);
- finite one-parameter generation of connected linear algebraic groups (Lemma 3.2);
- Lagrange-interpolated curves $B(z) \in G^\circ(C(z))$ with $B(\infty) = I + O(z^{-2})$ and
  algebraic singularity bound $\mathcal{P}_0$;
- arithmetic dilation of finite singularity sets (Lemma 3.3);
- semisimple lifts of cyclic component-group generators (Lemma 3.4);
- realization of any closed algebraic subgroup $G \subseteq \mathrm{GL}_n(C)$ with cyclic
  component group $G/G^\circ$ by a matrix $A(x)$ satisfying the rigidity hypothesis and $T_A = G$.
-/

namespace Papers.arxiv_2611_11397

public section

universe u

open CategoryTheory WithConv
open scoped TensorProduct

/-! ### Section 3.1: Unipotent Elements and One-Parameter Subgroups -/

section ExpLog

/-- The truncated exponential polynomial $\sum_{k=0}^{K-1} \frac{1}{k!} X^k \in \mathbb{Q}[X]$. -/
noncomputable def expPoly (K : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range K, Polynomial.C ((k.factorial : ℚ)⁻¹) * Polynomial.X ^ k

/-- The truncated logarithm polynomial
$\sum_{k=1}^{K-1} \frac{(-1)^{k-1}}{k} X^k \in \mathbb{Q}[X]$
approximating $\log(1 + X)$. -/
noncomputable def logOneAddPoly (K : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range K,
    Polynomial.C (if k = 0 then 0 else (-1 : ℚ) ^ (k - 1) / (k : ℚ)) * Polynomial.X ^ k

private lemma coeff_expPoly (K m : ℕ) :
    (expPoly K).coeff m = if m < K then (m.factorial : ℚ)⁻¹ else 0 := by
  rw [expPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  trans ∑ x ∈ Finset.range K, if x = m then (x.factorial : ℚ)⁻¹ else 0
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [eq_comm]
  · rw [Finset.sum_ite_eq']
    simp

private lemma coeff_logOneAddPoly (K m : ℕ) :
    (logOneAddPoly K).coeff m =
      if m < K then (if m = 0 then 0 else (-1 : ℚ) ^ (m - 1) / (m : ℚ)) else 0 := by
  rw [logOneAddPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  trans ∑ x ∈ Finset.range K,
      if x = m then (if x = 0 then 0 else (-1 : ℚ) ^ (x - 1) / (x : ℚ)) else 0
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [eq_comm]
  · rw [Finset.sum_ite_eq']
    simp

private lemma logOneAddPoly_eval_zero (K : ℕ) : (logOneAddPoly K).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_logOneAddPoly]
  split_ifs <;> simp

private lemma expPoly_eval_zero {K : ℕ} (hK : 0 < K) : (expPoly K).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_expPoly]
  simp [hK]

private lemma X_dvd_logOneAddPoly (K : ℕ) : Polynomial.X ∣ logOneAddPoly K := by
  rw [Polynomial.X_dvd_iff, coeff_logOneAddPoly]
  split_ifs <;> simp

private lemma X_dvd_expPoly_sub_one {K : ℕ} (hK : 0 < K) :
    Polynomial.X ∣ expPoly K - 1 := by
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, coeff_expPoly, Polynomial.coeff_one]
  simp [hK]

private lemma expPoly_sub_derivative {K : ℕ} (hK : 0 < K) :
    expPoly K - Polynomial.derivative (expPoly K) =
      Polynomial.C (((K - 1).factorial : ℚ)⁻¹) * Polynomial.X ^ (K - 1) := by
  ext m
  rw [Polynomial.coeff_sub, Polynomial.coeff_derivative, coeff_expPoly, coeff_expPoly,
    Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < K - 1
  · have hmK : m < K := lt_of_lt_of_le hm (Nat.sub_le K 1)
    have hm1K : m + 1 < K := by omega
    have hne : m ≠ K - 1 := hm.ne
    simp only [hmK, hm1K, hne, ↓reduceIte, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · by_cases hmeq : m = K - 1
    · subst hmeq
      have hK1 : K - 1 < K := Nat.sub_lt hK Nat.one_pos
      have hnot : ¬ (K - 1 + 1 < K) := by omega
      simp [hK1, hnot]
    · have h1 : ¬ m < K := by omega
      have h2 : ¬ m + 1 < K := by omega
      simp [h1, h2, hmeq]

private lemma X_pow_dvd_expPoly_sub_derivative {K : ℕ} (hK : 0 < K) :
    Polynomial.X ^ (K - 1) ∣ expPoly K - Polynomial.derivative (expPoly K) := by
  rw [expPoly_sub_derivative hK]
  exact dvd_mul_left _ _

private lemma one_add_X_mul_derivative_logOneAddPoly {K : ℕ} (hK : 0 < K) :
    (1 + Polynomial.X) * Polynomial.derivative (logOneAddPoly K) =
      1 - Polynomial.C ((-1 : ℚ) ^ (K - 1)) * Polynomial.X ^ (K - 1) := by
  ext m
  rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow]
  rcases m with _ | m
  · rw [Polynomial.coeff_X_mul_zero, add_zero, Polynomial.coeff_derivative, coeff_logOneAddPoly]
    by_cases hK1 : K = 1
    · subst hK1
      simp
    · have h1K : 1 < K := by omega
      have h0K : (0 : ℕ) ≠ K - 1 := by omega
      simp [h1K, h0K]
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_derivative,
      coeff_logOneAddPoly, coeff_logOneAddPoly]
    have hne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hne1 : m + 2 ≠ 0 := Nat.succ_ne_zero (m + 1)
    by_cases hm1 : m + 1 < K - 1
    · have hm1K : m + 1 < K := by omega
      have hm2K : m + 2 < K := by omega
      have hmeq : m + 1 ≠ K - 1 := hm1.ne
      simp only [hm1K, hm2K, hne0, hne1, ↓reduceIte, Nat.add_sub_cancel, hmeq]
      have h1 : (m : ℚ) + 1 ≠ 0 := by positivity
      have h2 : (m : ℚ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp
      rw [pow_succ]
      ring
    · by_cases hmeq : m + 1 = K - 1
      · have hm1K : m + 1 < K := by omega
        have hm2K : ¬ (m + 2 < K) := by omega
        have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [← hmeq]
        simp only [hm1K, hm2K, hne0, ↓reduceIte, hsub]
        have h1 : ((m : ℚ) + 1) ≠ 0 := by positivity
        push_cast
        rw [pow_succ]
        field_simp
        ring
      · have hm1K : ¬ (m + 1 < K) := by omega
        have hm2K : ¬ (m + 1 + 1 < K) := by omega
        simp [hm1K, hm2K, hmeq]

private lemma X_pow_dvd_one_sub_one_add_X_mul_deriv {K : ℕ} (hK : 0 < K) :
    Polynomial.X ^ (K - 1) ∣
      1 - (1 + Polynomial.X) * Polynomial.derivative (logOneAddPoly K) := by
  rw [one_add_X_mul_derivative_logOneAddPoly hK, sub_sub_cancel]
  exact dvd_mul_left _ _

private lemma expPoly_comp_logOneAddPoly_mod {K : ℕ} (hK : 2 ≤ K) :
    Polynomial.X ^ K ∣ (expPoly K).comp (logOneAddPoly K) - (1 + Polynomial.X) := by
  set E := expPoly K
  set L := logOneAddPoly K
  set P := E.comp L
  have hKpos : 0 < K := by omega
  have hdvd1 : Polynomial.X ^ (K - 1) ∣ (1 + Polynomial.X) * P.derivative - P := by
    have hPderiv : P.derivative = L.derivative * E.derivative.comp L :=
      Polynomial.derivative_comp E L
    have h1 : Polynomial.X ^ (K - 1) ∣ E.comp L - E.derivative.comp L := by
      rw [← Polynomial.sub_comp]
      have hd := X_pow_dvd_expPoly_sub_derivative hKpos
      obtain ⟨q, hq⟩ := hd
      rw [hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
      exact dvd_trans (pow_dvd_pow_of_dvd (X_dvd_logOneAddPoly K) (K - 1))
        (dvd_mul_right _ _)
    have h2 : Polynomial.X ^ (K - 1) ∣
        ((1 + Polynomial.X) * L.derivative - 1) * E.derivative.comp L := by
      have hd := X_pow_dvd_one_sub_one_add_X_mul_deriv hKpos
      rw [← dvd_neg, neg_sub] at hd
      exact dvd_mul_of_dvd_left hd _
    have hid : (1 + Polynomial.X) * P.derivative - P =
        ((1 + Polynomial.X) * L.derivative - 1) * E.derivative.comp L -
          (E.comp L - E.derivative.comp L) := by
      rw [hPderiv]
      ring
    rw [hid]
    exact dvd_sub h2 h1
  have hP0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp [P, E, L]
    rw [Polynomial.eval_comp, logOneAddPoly_eval_zero, expPoly_eval_zero hKpos]
  have hcoeff : ∀ m < K, P.coeff m = (1 + Polynomial.X : Polynomial ℚ).coeff m := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | m
      · simp [hP0]
      · have hm1 : m < K - 1 := by omega
        have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd1) m hm1
        rw [Polynomial.coeff_sub, add_mul, one_mul, Polynomial.coeff_add,
          Polynomial.coeff_derivative, sub_eq_zero] at h0
        rcases m with _ | m
        · rw [Polynomial.coeff_X_mul_zero, add_zero, Nat.cast_zero, zero_add] at h0
          rw [hP0] at h0
          have hP1 : P.coeff 1 = 1 := by linarith
          rw [zero_add, hP1, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_one]
          simp
        · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at h0
          have hm_lt : m + 1 < K := by omega
          have hPrev := ih (m + 1) (Nat.lt_succ_self _) hm_lt
          simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X] at hPrev
          have hP_m1 : P.coeff (m + 1) = if m + 1 = 1 then 1 else 0 := by
            simpa [Nat.succ_ne_zero] using hPrev
          have heq_m2 : P.coeff (m + 2) = 0 := by
            rcases eq_or_ne (m + 1) 1 with h1 | h1
            · have hm0 : m = 0 := by omega
              subst hm0
              simp only [↓reduceIte] at hP_m1
              rw [hP_m1] at h0
              norm_num at h0
              linarith
            · have hm0 : m ≠ 0 := by omega
              have hpm1 : P.coeff (m + 1) = 0 := by simp [hP_m1, hm0]
              rw [hpm1] at h0
              have hm2_pos : (m : ℚ) + 1 + 1 ≠ 0 := by positivity
              push_cast at h0
              nlinarith
          rw [show m + 1 + 1 = m + 2 from rfl, heq_m2, Polynomial.coeff_add,
            Polynomial.coeff_one, Polynomial.coeff_X_of_ne_one (by omega)]
          simp
  rw [Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [Polynomial.coeff_sub, hcoeff m hm, sub_self]

private lemma logOneAddPoly_comp_expPoly_sub_one_mod {K : ℕ} (hK : 1 ≤ K) :
    Polynomial.X ^ K ∣ (logOneAddPoly K).comp (expPoly K - 1) - Polynomial.X := by
  set E := expPoly K
  set L := logOneAddPoly K
  set Q := L.comp (E - 1)
  have hQderiv : Polynomial.X ^ (K - 1) ∣ Q.derivative - 1 := by
    have hQd : Q.derivative = E.derivative * (L.derivative.comp (E - 1)) := by
      dsimp [Q]
      rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one,
        sub_zero]
    have h1 : Polynomial.X ^ (K - 1) ∣ (1 + (E - 1)) * (L.derivative.comp (E - 1)) - 1 := by
      have hd := X_pow_dvd_one_sub_one_add_X_mul_deriv hK
      rw [← dvd_neg, neg_sub] at hd
      obtain ⟨q, hq⟩ := hd
      have hcomp := congrArg (fun p : Polynomial ℚ ↦ p.comp (E - 1)) hq
      rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp,
        Polynomial.X_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hcomp
      rw [hcomp]
      exact dvd_trans (pow_dvd_pow_of_dvd (X_dvd_expPoly_sub_one hK) (K - 1))
        (dvd_mul_right _ _)
    have h2 : Polynomial.X ^ (K - 1) ∣ (E - E.derivative) * (L.derivative.comp (E - 1)) :=
      dvd_mul_of_dvd_left (X_pow_dvd_expPoly_sub_derivative hK) _
    have hid : Q.derivative - 1 =
        ((1 + (E - 1)) * (L.derivative.comp (E - 1)) - 1) -
          (E - E.derivative) * (L.derivative.comp (E - 1)) := by
      rw [hQd]
      ring
    rw [hid]
    exact dvd_sub h1 h2
  have hQ0 : Q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp [Q, E, L]
    rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, expPoly_eval_zero hK,
      sub_self, logOneAddPoly_eval_zero]
  rw [Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [Polynomial.coeff_sub]
  rcases m with _ | m
  · simp [hQ0]
  · have hm1 : m < K - 1 := by omega
    have h0 := (Polynomial.X_pow_dvd_iff.mp hQderiv) m hm1
    rw [Polynomial.coeff_sub, Polynomial.coeff_derivative, sub_eq_zero] at h0
    rcases m with _ | m
    · simp only [Nat.cast_zero, zero_add, mul_one, Polynomial.coeff_one, ↓reduceIte] at h0
      simp [h0]
    · have hm_pos : (m : ℚ) + 1 + 1 ≠ 0 := by positivity
      simp only [Polynomial.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte] at h0
      push_cast at h0
      have hqm : Q.coeff (m + 2) = 0 := by nlinarith
      rw [show m + 1 + 1 = m + 2 from rfl, hqm, Polynomial.coeff_X_of_ne_one (by omega), sub_self]

private def ratToAlgHom (C A : Type*) [Field C] [CharZero C] [CommRing A] [Algebra C A] :
    ℚ →+* A :=
  (algebraMap C A).comp (Rat.castHom C)

/-- Truncated matrix exponential $\sum_{k=0}^{K-1} \frac{a^k}{k!} N^k$ over a $C$-algebra $A$. -/
noncomputable def matExp {C A : Type*} [Field C] [CommRing A] [Algebra C A]
    {n : ℕ} (N : Matrix (Fin n) (Fin n) C) (K : ℕ) (a : A) :
    Matrix (Fin n) (Fin n) A :=
  ∑ k ∈ Finset.range K, (((k.factorial : C)⁻¹ • a ^ k) • (N.map (algebraMap C A)) ^ k)

private lemma matExp_zero {C A : Type*} [Field C] [CommRing A] [Algebra C A]
    {n : ℕ} (N : Matrix (Fin n) (Fin n) C) {K : ℕ} (hK : 0 < K) :
    matExp N K (0 : A) = 1 := by
  rw [matExp, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb0
    simp [zero_pow hb0]
  · intro h0
    exact (h0 (Finset.mem_range.mpr hK)).elim

private lemma matExp_add {C A : Type*} [Field C] [CharZero C] [CommRing A] [Algebra C A]
    {n : ℕ} {N : Matrix (Fin n) (Fin n) C} {K : ℕ} (hN : N ^ K = 0) (a b : A) :
    matExp N K (a + b) = matExp N K a * matExp N K b := by
  have hNA : (N.map (algebraMap C A)) ^ K = 0 := by
    rw [← (algebraMap C A).mapMatrix_apply, ← map_pow, hN, map_zero]
  have hpow_zero : ∀ k, K ≤ k → (N.map (algebraMap C A)) ^ k = 0 := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hNA, zero_mul]
  rw [matExp, matExp, matExp, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add]
  have hsum_drop :
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        ((((i.factorial : C)⁻¹ • a ^ i) * ((j.factorial : C)⁻¹ • b ^ j)) •
          (N.map (algebraMap C A)) ^ (i + j)) =
      ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ p.1 + p.2 < K),
        ((((p.1.factorial : C)⁻¹ • a ^ p.1) * ((p.2.factorial : C)⁻¹ • b ^ p.2)) •
          (N.map (algebraMap C A)) ^ (p.1 + p.2)) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hpnot
    simp only [Finset.mem_filter, not_and, not_lt] at hpnot
    rw [hpow_zero _ (hpnot hp), smul_zero]
  rw [hsum_drop]
  have hfib :
      ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ p.1 + p.2 < K),
        ((((p.1.factorial : C)⁻¹ • a ^ p.1) * ((p.2.factorial : C)⁻¹ • b ^ p.2)) •
          (N.map (algebraMap C A)) ^ (p.1 + p.2)) =
      ∑ k ∈ Finset.range K, ∑ p ∈ Finset.antidiagonal k,
        ((((p.1.factorial : C)⁻¹ • a ^ p.1) * ((p.2.factorial : C)⁻¹ • b ^ p.2)) •
          (N.map (algebraMap C A)) ^ k) := by
    have hset : (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ p.1 + p.2 < K) =
        (Finset.range K).biUnion Finset.antidiagonal := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_antidiagonal]
      constructor
      · rintro ⟨⟨_, _⟩, hij⟩
        exact ⟨i + j, hij, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨by omega, by omega⟩, hk⟩
    rw [hset, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal.mp hp]
    · intro k _ l _ hkl
      change Disjoint (Finset.antidiagonal k) (Finset.antidiagonal l)
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ hi hj
      simp only [Finset.mem_antidiagonal] at hi hj
      exact hkl (hi.symm.trans hj)
  rw [hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [← Finset.sum_smul]
  congr 1
  rw [add_pow, Finset.smul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfac : ((k.factorial : C)⁻¹ * (k.choose i : C)) =
      (i.factorial : C)⁻¹ * ((k - i).factorial : C)⁻¹ := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hik
    have hC : ((k.choose i * i.factorial * (k - i).factorial : ℕ) : C) =
        ((k.factorial : ℕ) : C) := by exact_mod_cast hnat
    have hi0 : (i.factorial : C) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hki0 : ((k - i).factorial : C) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
    have hk0 : (k.factorial : C) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast at hC
    field_simp
    linear_combination hC
  simp only [Algebra.smul_def]
  calc
    algebraMap C A (k.factorial : C)⁻¹ * (a ^ i * b ^ (k - i) * ↑(k.choose i))
      = (algebraMap C A (k.factorial : C)⁻¹ * algebraMap C A (k.choose i : C)) *
          (a ^ i * b ^ (k - i)) := by
        simp only [map_natCast]
        ring
    _ = (algebraMap C A (i.factorial : C)⁻¹ * algebraMap C A ((k - i).factorial : C)⁻¹) *
          (a ^ i * b ^ (k - i)) := by
        rw [← map_mul, hfac, map_mul]
    _ = (algebraMap C A (i.factorial : C)⁻¹ * a ^ i) *
          (algebraMap C A ((k - i).factorial : C)⁻¹ * b ^ (k - i)) := by ring

/-- The truncated matrix exponential as an element of $\mathrm{GL}_n(A)$ when $N^K = 0$. -/
noncomputable def matExpGL {C A : Type*} [Field C] [CharZero C] [CommRing A] [Algebra C A]
    {n : ℕ} (N : Matrix (Fin n) (Fin n) C) {K : ℕ} (hK : 0 < K) (hN : N ^ K = 0) (a : A) :
    Matrix.GeneralLinearGroup (Fin n) A :=
  ⟨matExp N K a, matExp N K (-a),
    by rw [← matExp_add hN, add_neg_cancel, matExp_zero N hK],
    by rw [← matExp_add hN, neg_add_cancel, matExp_zero N hK]⟩

@[simp]
private lemma matExpGL_coe {C A : Type*} [Field C] [CharZero C] [CommRing A] [Algebra C A]
    {n : ℕ} (N : Matrix (Fin n) (Fin n) C) {K : ℕ} (hK : 0 < K) (hN : N ^ K = 0) (a : A) :
    (matExpGL N hK hN a : Matrix (Fin n) (Fin n) A) = matExp N K a := rfl

private lemma matExpGL_map {C A B : Type*} [Field C] [CharZero C] [CommRing A] [CommRing B]
    [Algebra C A] [Algebra C B] (f : A →ₐ[C] B) {n : ℕ} (N : Matrix (Fin n) (Fin n) C)
    {K : ℕ} (hK : 0 < K) (hN : N ^ K = 0) (a : A) :
    Matrix.GeneralLinearGroup.map (f : A →+* B) (matExpGL N hK hN a) =
      matExpGL N hK hN (f a) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change f ((matExp N K a) i j) = (matExp N K (f a)) i j
  rw [matExp, matExp, Matrix.sum_apply, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _hk ↦ ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
  have hs : f ((k.factorial : C)⁻¹ • a ^ k) = (k.factorial : C)⁻¹ • f a ^ k := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, f.commutes, map_pow]
  have hm : f (((N.map (algebraMap C A)) ^ k) i j) = ((N.map (algebraMap C B)) ^ k) i j := by
    have hpow : f.toRingHom.mapMatrix ((N.map (algebraMap C A)) ^ k) =
        (N.map (algebraMap C B)) ^ k := by
      clear hs _hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, RingHom.mapMatrix_apply, Matrix.map_mul, ← RingHom.mapMatrix_apply, ih,
          pow_succ]
        have hM : (N.map (algebraMap C A)).map f.toRingHom = N.map (algebraMap C B) := by
          rw [Matrix.map_map]
          ext r s
          exact f.commutes (N r s)
        rw [hM]
    exact congrArg (fun M : Matrix (Fin n) (Fin n) B ↦ M i j) hpow
  rw [hs, hm]

private lemma matExp_eq_aeval_expPoly {C A : Type*} [Field C] [CharZero C] [CommRing A]
    [Algebra C A] {n : ℕ} (N : Matrix (Fin n) (Fin n) C) (K : ℕ) (a : A) :
    matExp N K a = Polynomial.aeval (a • N.map (algebraMap C A))
      ((expPoly K).map (ratToAlgHom C A)) := by
  rw [expPoly, Polynomial.map_sum, map_sum, matExp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, smul_pow,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul,
    Algebra.smul_def (k.factorial : C)⁻¹ (a ^ k)]
  congr 1
  simp [ratToAlgHom, mul_comm]

/-- Matrix logarithm $\log(U) = \sum_{k=1}^{K-1} \frac{(-1)^{k-1}}{k} (U - 1)^k$. -/
noncomputable def matLog {C : Type*} [Field C] [CharZero C] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) C) (K : ℕ) : Matrix (Fin n) (Fin n) C :=
  Polynomial.aeval (U - 1) ((logOneAddPoly K).map (Rat.castHom C))

private lemma matLog_pow_eq_zero {C : Type*} [Field C] [CharZero C] {n : ℕ}
    {U : Matrix (Fin n) (Fin n) C} {K : ℕ} (hU : (U - 1) ^ K = 0) :
    (matLog U K) ^ K = 0 := by
  obtain ⟨q, hq⟩ := pow_dvd_pow_of_dvd (X_dvd_logOneAddPoly K) K
  have h1 : (matLog U K) ^ K = Polynomial.aeval (U - 1)
      (((logOneAddPoly K) ^ K).map (Rat.castHom C)) := by
    rw [matLog, Polynomial.map_pow (Rat.castHom C), map_pow]
  rw [h1, hq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow,
    Polynomial.aeval_X, hU, zero_mul]

private lemma matExp_matLog_eq_self {C : Type*} [Field C] [CharZero C] {n : ℕ}
    {U : Matrix (Fin n) (Fin n) C} {K : ℕ} (hK : 2 ≤ K) (hU : (U - 1) ^ K = 0) :
    matExp (matLog U K) K (1 : C) = U := by
  have hrat : ratToAlgHom C C = Rat.castHom C := by
    ext q
    simp [ratToAlgHom]
  have hmapid : (matLog U K).map (algebraMap C C) = matLog U K := by
    ext i j
    simp
  rw [matExp_eq_aeval_expPoly, one_smul, hmapid, hrat, matLog]
  have hcomp : Polynomial.aeval (Polynomial.aeval (U - 1) ((logOneAddPoly K).map (Rat.castHom C)))
      ((expPoly K).map (Rat.castHom C)) =
      Polynomial.aeval (U - 1) (((expPoly K).comp (logOneAddPoly K)).map (Rat.castHom C)) := by
    rw [Polynomial.map_comp, Polynomial.aeval_comp]
  rw [hcomp]
  obtain ⟨q, hq⟩ := expPoly_comp_logOneAddPoly_mod hK
  have hsub := congrArg
    (fun p : Polynomial ℚ ↦ Polynomial.aeval (U - 1) (p.map (Rat.castHom C))) hq
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_sub,
    map_mul, map_pow, Polynomial.aeval_X, hU, zero_mul, sub_eq_zero] at hsub
  rw [hsub, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, map_add, map_one,
    Polynomial.aeval_X]
  abel

private lemma matLog_matExp {C A : Type*} [Field C] [CharZero C] [CommRing A] [Algebra C A]
    {n : ℕ} {N : Matrix (Fin n) (Fin n) C} {K : ℕ} (hK : 1 ≤ K) (hN : N ^ K = 0) (a : A) :
    Polynomial.aeval (matExp N K a - 1) ((logOneAddPoly K).map (ratToAlgHom C A)) =
      a • N.map (algebraMap C A) := by
  have hNA : (a • N.map (algebraMap C A)) ^ K = 0 := by
    rw [smul_pow, ← (algebraMap C A).mapMatrix_apply, ← map_pow, hN, map_zero, smul_zero]
  rw [matExp_eq_aeval_expPoly]
  have h1 : Polynomial.aeval (a • N.map (algebraMap C A)) ((expPoly K).map (ratToAlgHom C A)) - 1 =
      Polynomial.aeval (a • N.map (algebraMap C A)) ((expPoly K - 1).map (ratToAlgHom C A)) := by
    simp
  rw [h1, ← Polynomial.aeval_comp, ← Polynomial.map_comp]
  obtain ⟨q, hq⟩ := logOneAddPoly_comp_expPoly_sub_one_mod hK
  have hsub := congrArg (fun p : Polynomial ℚ ↦
    Polynomial.aeval (a • N.map (algebraMap C A)) (p.map (ratToAlgHom C A))) hq
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_sub,
    map_mul, map_pow, Polynomial.aeval_X, hNA, zero_mul, sub_eq_zero] at hsub
  exact hsub

end ExpLog

section SymmPolyEquiv

/-- Equivalence `SymmetricAlgebra C C ≃ₐ[C] Polynomial C` identifying `ι C C 1` with `X`. -/
noncomputable def symmAlgEquivPoly (C : Type*) [CommRing C] :
    SymmetricAlgebra C C ≃ₐ[C] Polynomial C :=
  AlgEquiv.ofAlgHom
    ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := Polynomial C)).symm
      (Multiplicative.ofAdd Polynomial.X)).ofConv
    (Polynomial.aeval (SymmetricAlgebra.ι C C 1))
    (Polynomial.algHom_ext (by simp))
    (by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro x
      have hx : x = x • (1 : C) := by simp
      change Polynomial.aeval (SymmetricAlgebra.ι C C 1)
          (((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := Polynomial C)).symm
            (Multiplicative.ofAdd Polynomial.X)).ofConv (SymmetricAlgebra.ι C C x)) =
        SymmetricAlgebra.ι C C x
      rw [hx, LinearMap.map_smul, map_smul,
        TauCeti.AdditiveGroup.gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd, map_smul,
        Polynomial.aeval_X])

@[simp]
private lemma symmAlgEquivPoly_ι_one (C : Type*) [CommRing C] :
    symmAlgEquivPoly C (SymmetricAlgebra.ι C C 1) = Polynomial.X := by
  simp [symmAlgEquivPoly]

@[simp]
private lemma symmAlgEquivPoly_symm_X (C : Type*) [CommRing C] :
    (symmAlgEquivPoly C).symm Polynomial.X = SymmetricAlgebra.ι C C 1 := by
  simp [symmAlgEquivPoly]

end SymmPolyEquiv

section Lemma31

private lemma isUnipotentPoint_iff_of_corestrict {C : Type u} [Field C] [CharZero C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (u : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C))
    [inst : TauCeti.Comodule C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal)
      (Fin n → C)]
    (hfaith : TauCeti.Comodule.IsFaithful
      (k := C) (H := TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal)
      (V := Fin n → C))
    (hact : TauCeti.Comodule.basePointsRepresentation
        (H := TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) (Fin n → C)
        (liftSubgroupPoint I u) =
      Matrix.mulVecLin (TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C)) :
    TauCeti.HopfAlgebra.IsUnipotentPoint (liftSubgroupPoint I u) ↔
      IsNilpotent
        ((TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C) - 1) := by
  let H_GL := TauCeti.GeneralLinear.coordinateHopfAlgebra C n
  let M : TauCeti.FGComoduleCat.{u, u, u} C (H_GL ⧸ I.toIdeal) :=
    TauCeti.FGComoduleCat.of (R := C) (C := H_GL ⧸ I.toIdeal) (Fin n → C)
  rw [TauCeti.HopfAlgebra.isUnipotentPoint_iff_isUnipotent_pointsAction_of_isFaithful M hfaith,
    LinearMap.GeneralLinearGroup.isUnipotent_ofLinearEquiv_iff,
    TauCeti.Comodule.pointsAction_toLinearMap]
  have hconj :
      TauCeti.Comodule.endOfPoint (M : Type u) (liftSubgroupPoint I u).ofConv - 1 =
        (TensorProduct.lid C (Fin n → C)).symm.toLinearMap ∘ₗ
          (Matrix.mulVecLin
            ((TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C) - 1)) ∘ₗ
          (TensorProduct.lid C (Fin n → C)).toLinearMap := by
    apply TensorProduct.ext'
    intro c v
    apply (TensorProduct.lid C (Fin n → C)).injective
    have hsm : c ⊗ₜ[C] v = c • ((1 : C) ⊗ₜ[C] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have h1 : TauCeti.Comodule.endOfPoint (M : Type u) (liftSubgroupPoint I u).ofConv
        ((1 : C) ⊗ₜ[C] v) =
        (1 : C) ⊗ₜ[C]
          (Matrix.mulVecLin
            (TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C)) v := by
      apply (TensorProduct.lid C (Fin n → C)).injective
      rw [TensorProduct.lid_tmul, one_smul]
      exact (TauCeti.Comodule.basePointsRepresentation_apply (M := M)
        (liftSubgroupPoint I u) v).symm.trans
        (congrArg (fun f : (Fin n → C) →ₗ[C] (Fin n → C) ↦ f v) hact)
    change TensorProduct.lid C (Fin n → C)
        ((TauCeti.Comodule.endOfPoint (M : Type u) (liftSubgroupPoint I u).ofConv) (c ⊗ₜ[C] v) -
          (c ⊗ₜ[C] v)) =
      TensorProduct.lid C (Fin n → C)
        ((TensorProduct.lid C (Fin n → C)).symm
          ((Matrix.mulVecLin
            ((TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C) - 1))
            (TensorProduct.lid C (Fin n → C) (c ⊗ₜ[C] v))))
    rw [LinearEquiv.apply_symm_apply, map_sub, TensorProduct.lid_tmul, hsm, map_smul, h1,
      map_smul, TensorProduct.lid_tmul, one_smul, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]
  rw [hconj]
  let L := TensorProduct.lid C (Fin n → C)
  let X := Matrix.mulVecLin
    ((TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C) - 1)
  have hpow : ∀ k : ℕ, (L.symm.toLinearMap ∘ₗ X ∘ₗ L.toLinearMap) ^ k =
      L.symm.toLinearMap ∘ₗ (X ^ k) ∘ₗ L.toLinearMap := by
    intro k
    induction k with
    | zero =>
      ext x
      simp [L]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      ext x
      simp [L]
  have hXpow : ∀ k : ℕ, X ^ k = Matrix.mulVecLin
      (((TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C) - 1) ^ k) := by
    intro k
    induction k with
    | zero =>
      apply LinearMap.ext
      intro v
      simp [X]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      apply LinearMap.ext
      intro v
      simp [X]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hpow k] at hk
    ext i j
    have hv := congrArg
      (fun f : TensorProduct C C (Fin n → C) →ₗ[C] TensorProduct C C (Fin n → C) ↦
        L (f (L.symm (Pi.single j 1))) i) hk
    simpa [L, hXpow, Matrix.mulVec_single] using hv
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hpow k, hXpow k, hk]
    simp

private lemma basePointsRepresentation_corestrict_std {C : Type u} [Field C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (u : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C))
    [inst : TauCeti.Comodule C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal)
      (Fin n → C)]
    (hinst : inst = TauCeti.GeneralLinear.corestrictStandardComodule C n
      (CommHopfAlgCat.mkQuotient (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I).hom) :
    TauCeti.Comodule.basePointsRepresentation
        (H := TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) (Fin n → C)
        (liftSubgroupPoint I u) =
      Matrix.mulVecLin
        (TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C) := by
  subst hinst
  let q := (CommHopfAlgCat.mkQuotient (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I).hom
  let _ := TauCeti.GeneralLinear.standardComodule C n
  apply LinearMap.ext
  intro v
  apply funext
  intro i
  have hmap : BialgHom.mapDomain q (liftSubgroupPoint I u) = u.1 := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro x
    rw [BialgHom.mapDomain_apply_apply]
    exact (TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C)
      (liftSubgroupPoint I u) x).symm.trans
      (congrArg (fun p : WithConv (TauCeti.GeneralLinear.coordinateHopfAlgebra C n →ₐ[C] C) ↦
        p.ofConv x) (quotientPointsHom_liftSubgroupPoint I u))
  have hcore := congrArg (fun f : (Fin n → C) →ₗ[C] (Fin n → C) ↦ f v i)
    (TauCeti.Comodule.basePointsRepresentation_corestrict (M := Fin n → C) q
      (liftSubgroupPoint I u))
  have hbase : TauCeti.Comodule.basePointsRepresentation
      (H := TauCeti.GeneralLinear.coordinateHopfAlgebra C n) (Fin n → C) u.1 v i =
      Matrix.mulVecLin
        (TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C) v i := by
    rw [Matrix.mulVecLin_apply, TauCeti.GeneralLinear.pointsMulEquiv_apply]
    exact congrArg (fun f : Fin n → C ↦ f i)
      (TauCeti.GeneralLinear.basePointsRepresentation_eq_mulVec C n u.1 v)
  rw [hmap] at hcore
  convert hcore.trans hbase

/-- A `C`-point of `G = V(I) ⊆ GLₙ` is unipotent iff `U - 1` is nilpotent as a matrix. -/
theorem isUnipotentPoint_liftSubgroupPoint_iff {C : Type u} [Field C] [CharZero C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (u : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C)) :
    TauCeti.HopfAlgebra.IsUnipotentPoint (liftSubgroupPoint I u) ↔
      IsNilpotent
        ((TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C) - 1) := by
  let H_GL := TauCeti.GeneralLinear.coordinateHopfAlgebra C n
  let q := (CommHopfAlgCat.mkQuotient H_GL I).hom
  let instCorest := TauCeti.GeneralLinear.corestrictStandardComodule C n q
  have hfaith : @TauCeti.Comodule.IsFaithful C (H_GL ⧸ I.toIdeal)
      (Fin n → C) _ _ _ _ _ instCorest :=
    TauCeti.GeneralLinear.isFaithful_corestrictStandardComodule C n q
      (CommHopfAlgCat.mkQuotient_surjective H_GL I)
  have hact := basePointsRepresentation_corestrict_std I u (inst := instCorest) rfl
  exact isUnipotentPoint_iff_of_corestrict I u (inst := instCorest) hfaith hact

private noncomputable def matExpBialgHom {C : Type u} [Field C] [CharZero C] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) C) {K : ℕ} (hK : 0 < K) (hN : N ^ K = 0) :
    TauCeti.GeneralLinear.coordinateHopfAlgebra C n →ₐc[C] SymmetricAlgebra C C :=
  let φ : TauCeti.GeneralLinear.coordinateHopfAlgebra C n →ₐ[C] SymmetricAlgebra C C :=
    ((TauCeti.GeneralLinear.pointsMulEquiv n).symm
      (matExpGL N hK hN (SymmetricAlgebra.ι C C 1))).ofConv
  { φ with
    map_smul' := fun r x ↦ map_smul φ r x
    map_comp_comul := by
      have hL : ((Bialgebra.comulAlgHom C (SymmetricAlgebra C C)).comp φ) =
          ((TauCeti.GeneralLinear.pointsMulEquiv n).symm
            (matExpGL N hK hN (Coalgebra.comul (R := C) (SymmetricAlgebra.ι C C 1)))).ofConv := by
        have h1 : AlgHom.mapValue (H := TauCeti.GeneralLinear.coordinateHopfAlgebra C n)
            (Bialgebra.comulAlgHom C (SymmetricAlgebra C C))
            (toConv φ) =
            (TauCeti.GeneralLinear.pointsMulEquiv n).symm
              (matExpGL N hK hN (Coalgebra.comul (R := C) (SymmetricAlgebra.ι C C 1))) := by
          apply (TauCeti.GeneralLinear.pointsMulEquiv n).injective
          rw [TauCeti.GeneralLinear.pointsMulEquiv_mapValue]
          have hφ : toConv φ = (TauCeti.GeneralLinear.pointsMulEquiv n).symm
              (matExpGL N hK hN (SymmetricAlgebra.ι C C 1)) := by
            simp [φ]
          rw [hφ, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
          exact matExpGL_map (Bialgebra.comulAlgHom C (SymmetricAlgebra C C)) N hK hN _
        apply AlgHom.ext
        intro x
        simpa [AlgHom.mapValue_apply] using AlgHom.congr_fun (congrArg WithConv.ofConv h1) x
      have hprim : Coalgebra.comul (R := C) (SymmetricAlgebra.ι C C 1) =
          SymmetricAlgebra.ι C C 1 ⊗ₜ[C] 1 + 1 ⊗ₜ[C] SymmetricAlgebra.ι C C 1 := by
        simp [SymmetricAlgebra.comul_ι]
      let pL : WithConv (TauCeti.GeneralLinear.coordinateHopfAlgebra C n →ₐ[C]
          SymmetricAlgebra C C ⊗[C] SymmetricAlgebra C C) :=
        AlgHom.mapValue (Algebra.TensorProduct.includeLeft :
          SymmetricAlgebra C C →ₐ[C] SymmetricAlgebra C C ⊗[C] SymmetricAlgebra C C) (toConv φ)
      let pR : WithConv (TauCeti.GeneralLinear.coordinateHopfAlgebra C n →ₐ[C]
          SymmetricAlgebra C C ⊗[C] SymmetricAlgebra C C) :=
        AlgHom.mapValue (Algebra.TensorProduct.includeRight :
          SymmetricAlgebra C C →ₐ[C] SymmetricAlgebra C C ⊗[C] SymmetricAlgebra C C) (toConv φ)
      have hR : (Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom C _) =
          (pL * pR).ofConv := by
        ext x
        rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, AlgHom.convMul_apply]
        have hmap : Algebra.TensorProduct.map φ φ =
            Algebra.TensorProduct.lift pL.ofConv pR.ofConv (fun a b ↦ Commute.all _ _) := by
          ext a
          · simp [pL]
          · simp [pR]
        exact AlgHom.congr_fun hmap (Coalgebra.comul x)
      have hprod : pL * pR = (TauCeti.GeneralLinear.pointsMulEquiv n).symm
          (matExpGL N hK hN (SymmetricAlgebra.ι C C 1 ⊗ₜ[C] 1 +
            1 ⊗ₜ[C] SymmetricAlgebra.ι C C 1)) := by
        apply (TauCeti.GeneralLinear.pointsMulEquiv n).injective
        rw [map_mul, MulEquiv.apply_symm_apply]
        have hpL : TauCeti.GeneralLinear.pointsMulEquiv n pL =
            matExpGL N hK hN (SymmetricAlgebra.ι C C 1 ⊗ₜ[C] 1) := by
          dsimp [pL]
          rw [TauCeti.GeneralLinear.pointsMulEquiv_mapValue]
          have hφ : toConv φ = (TauCeti.GeneralLinear.pointsMulEquiv n).symm
              (matExpGL N hK hN (SymmetricAlgebra.ι C C 1)) := by simp [φ]
          rw [hφ, MulEquiv.apply_symm_apply]
          exact matExpGL_map (Algebra.TensorProduct.includeLeft :
            SymmetricAlgebra C C →ₐ[C] SymmetricAlgebra C C ⊗[C] SymmetricAlgebra C C) N hK hN _
        have hpR : TauCeti.GeneralLinear.pointsMulEquiv n pR =
            matExpGL N hK hN (1 ⊗ₜ[C] SymmetricAlgebra.ι C C 1) := by
          dsimp [pR]
          rw [TauCeti.GeneralLinear.pointsMulEquiv_mapValue]
          have hφ : toConv φ = (TauCeti.GeneralLinear.pointsMulEquiv n).symm
              (matExpGL N hK hN (SymmetricAlgebra.ι C C 1)) := by simp [φ]
          rw [hφ, MulEquiv.apply_symm_apply]
          exact matExpGL_map (Algebra.TensorProduct.includeRight :
            SymmetricAlgebra C C →ₐ[C] SymmetricAlgebra C C ⊗[C] SymmetricAlgebra C C) N hK hN _
        rw [hpL, hpR]
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        simp [matExp_add hN]
      have hcomb := hL.trans (by rw [hprim, ← hprod])
      apply LinearMap.ext
      intro x
      exact (AlgHom.congr_fun hR x).trans (AlgHom.congr_fun hcomb.symm x)
    counit_comp := by
      have h1 : AlgHom.mapValue (H := TauCeti.GeneralLinear.coordinateHopfAlgebra C n)
          (Bialgebra.counitAlgHom C (SymmetricAlgebra C C)) (toConv φ) = 1 := by
        apply (TauCeti.GeneralLinear.pointsMulEquiv n).injective
        rw [TauCeti.GeneralLinear.pointsMulEquiv_mapValue, map_one]
        have hφ : toConv φ = (TauCeti.GeneralLinear.pointsMulEquiv n).symm
            (matExpGL N hK hN (SymmetricAlgebra.ι C C 1)) := by simp [φ]
        rw [hφ, MulEquiv.apply_symm_apply,
          matExpGL_map (Bialgebra.counitAlgHom C (SymmetricAlgebra C C)) N hK hN]
        have hc : Bialgebra.counitAlgHom C (SymmetricAlgebra C C)
            (SymmetricAlgebra.ι C C 1) = 0 := by
          rw [Bialgebra.counitAlgHom_apply, SymmetricAlgebra.counit_ι]
        rw [hc]
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        simp [matExp_zero N hK]
      apply LinearMap.ext
      intro x
      have hx := AlgHom.congr_fun (congrArg WithConv.ofConv h1) x
      simp only [AlgHom.mapValue_apply, AlgHom.convOne_apply, Algebra.algebraMap_self,
        RingHom.id_apply] at hx
      exact hx }

private lemma matExpBialgHom_pointsMulEquiv {C : Type u} [Field C] [CharZero C] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) C) {K : ℕ} (hK : 0 < K) (hN : N ^ K = 0) :
    TauCeti.GeneralLinear.pointsMulEquiv n (toConv (matExpBialgHom N hK hN).toAlgHom) =
      matExpGL N hK hN (SymmetricAlgebra.ι C C 1) := by
  apply (TauCeti.GeneralLinear.pointsMulEquiv
    (R := C) (A := SymmetricAlgebra C C) n).symm.injective
  rw [MulEquiv.symm_apply_apply]
  apply WithConv.ofConv_injective
  rfl

private lemma matExpBialgHom_mapDomain_int {C : Type u} [Field C] [CharZero C] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) C) {K : ℕ} (hK : 2 ≤ K) (hU : (U - 1) ^ K = 0)
    (u_pt : WithConv (TauCeti.GeneralLinear.coordinateHopfAlgebra C n →ₐ[C] C))
    (hu_eq : (TauCeti.GeneralLinear.pointsMulEquiv n u_pt : Matrix (Fin n) (Fin n) C) = U)
    (m : ℤ) :
    BialgHom.mapDomain (matExpBialgHom (matLog U K) (by omega : 0 < K) (matLog_pow_eq_zero hU))
      ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
        (Multiplicative.ofAdd (m : C))) = u_pt ^ m := by
  let N := matLog U K
  have hKpos : 0 < K := by omega
  have hN : N ^ K = 0 := matLog_pow_eq_zero hU
  let φ := matExpBialgHom N hKpos hN
  apply (TauCeti.GeneralLinear.pointsMulEquiv n).injective
  have hmv : BialgHom.mapDomain φ ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
      (Multiplicative.ofAdd (m : C))) =
      AlgHom.mapValue (((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
        (Multiplicative.ofAdd (m : C))).ofConv) (toConv φ.toAlgHom) := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro x
    rw [BialgHom.mapDomain_apply_apply, AlgHom.mapValue_apply]
    rfl
  rw [hmv, TauCeti.GeneralLinear.pointsMulEquiv_mapValue, map_zpow]
  have hpt1 := matExpBialgHom_pointsMulEquiv N hKpos hN
  rw [show TauCeti.GeneralLinear.pointsMulEquiv n (toConv φ.toAlgHom) =
      matExpGL N hKpos hN (SymmetricAlgebra.ι C C 1) from hpt1]
  have hm1 := matExpGL_map
    (((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
      (Multiplicative.ofAdd (m : C))).ofConv) N hKpos hN (SymmetricAlgebra.ι C C 1)
  rw [TauCeti.AdditiveGroup.gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd] at hm1
  have hm2 : Matrix.GeneralLinearGroup.map
      (((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
        (Multiplicative.ofAdd (m : C))).ofConv).toRingHom
      (matExpGL N hKpos hN (SymmetricAlgebra.ι C C 1)) = matExpGL N hKpos hN (m : C) := hm1
  have hm3 : Matrix.GeneralLinearGroup.map
      (((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
        (Multiplicative.ofAdd (m : C))).ofConv : SymmetricAlgebra C C →+* C)
      (matExpGL N hKpos hN (SymmetricAlgebra.ι C C 1)) = matExpGL N hKpos hN (m : C) := hm2
  rw [hm3]
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  have hpow : ∀ k : ℕ, ((matExpGL N hKpos hN (1 : C) ^ k : _) : Matrix (Fin n) (Fin n) C) =
      matExp N K (k : C) := by
    intro k
    induction k with
    | zero => simp [matExp_zero N hKpos]
    | succ k ih =>
      rw [pow_succ, Matrix.GeneralLinearGroup.coe_mul, ih, matExpGL_coe, ← matExp_add hN]
      push_cast
      rfl
  have hzpow : ((matExpGL N hKpos hN (1 : C) ^ m : _) : Matrix (Fin n) (Fin n) C) =
      matExp N K (m : C) := by
    cases m with
    | ofNat m => simpa using hpow m
    | negSucc m =>
      have hneg : matExpGL N hKpos hN ((m + 1 : ℕ) : C) *
          matExpGL N hKpos hN (-((m + 1 : ℕ) : C)) = 1 := by
        apply Matrix.GeneralLinearGroup.ext
        intro a b
        simp [← matExp_add hN, matExp_zero N hKpos]
      have hinv : (matExpGL N hKpos hN ((m + 1 : ℕ) : C))⁻¹ =
          matExpGL N hKpos hN (-((m + 1 : ℕ) : C)) :=
        inv_eq_of_mul_eq_one_right hneg
      have h1pow : (matExpGL N hKpos hN (1 : C)) ^ (m + 1) =
          matExpGL N hKpos hN ((m + 1 : ℕ) : C) := by
        apply Matrix.GeneralLinearGroup.ext
        intro a b
        exact congrArg (fun M : Matrix (Fin n) (Fin n) C ↦ M a b) (hpow (m + 1))
      rw [zpow_negSucc, h1pow, hinv, matExpGL_coe, Int.cast_negSucc]
  have hmat1 : matExpGL N hKpos hN (1 : C) = TauCeti.GeneralLinear.pointsMulEquiv n u_pt := by
    apply Matrix.GeneralLinearGroup.ext
    intro a b
    rw [matExpGL_coe, matExp_matLog_eq_self hK hU, ← hu_eq]
  rw [← hmat1, hzpow]
  rfl

private lemma matExpBialgHom_ker {C : Type u} [Field C] [CharZero C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (u : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C))
    {K : ℕ} (hK : 2 ≤ K)
    (hU : ((TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C) - 1) ^ K = 0) :
    I.toIdeal ≤ RingHom.ker
      (matExpBialgHom (matLog (TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix _ _ C) K)
        (by omega : 0 < K) (matLog_pow_eq_zero hU)).toAlgHom.toRingHom := by
  let H_GL := TauCeti.GeneralLinear.coordinateHopfAlgebra C n
  let U := (TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C)
  let φ := matExpBialgHom (matLog U K) (by omega : 0 < K) (matLog_pow_eq_zero hU)
  intro f hf
  rw [RingHom.mem_ker]
  let p : Polynomial C := symmAlgEquivPoly C (φ f)
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := Set.range (fun m : ℕ ↦ (m : C))) ?_
      (Set.infinite_range_of_injective Nat.cast_injective)
    rintro c ⟨m, rfl⟩
    change p.IsRoot (m : C)
    rw [Polynomial.IsRoot.def]
    have hum : u.1 ^ (m : ℤ) ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        H_GL I (CommAlgCat.of C C) :=
      (TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I (CommAlgCat.of C C)).zpow_mem
        u.2 (m : ℤ)
    have h1 := matExpBialgHom_mapDomain_int U hK hU u.1 rfl (m : ℤ)
    rw [← h1, TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hum
    have hf0 := hum f (TauCeti.HopfIdeal.mem_toIdeal.mp hf)
    have heval : p.eval (m : C) =
        (BialgHom.mapDomain φ ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
          (Multiplicative.ofAdd (m : C)))).ofConv f := by
      rw [BialgHom.mapDomain_apply_apply]
      have hep : (symmAlgEquivPoly C).symm p = φ f := (symmAlgEquivPoly C).symm_apply_apply _
      rw [← hep]
      let ev := ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
        (Multiplicative.ofAdd (m : C))).ofConv
      change p.eval (m : C) = ev ((symmAlgEquivPoly C).symm p)
      have hae : (symmAlgEquivPoly C).symm p = Polynomial.aeval (SymmetricAlgebra.ι C C 1) p := rfl
      rw [hae, ← Polynomial.aeval_algHom_apply ev (SymmetricAlgebra.ι C C 1) p,
        TauCeti.AdditiveGroup.gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd]
      simp
    rw [heval]
    convert hf0
    simp
  have hp0' := congrArg (symmAlgEquivPoly C).symm hp0
  change φ f = 0
  simpa [p] using hp0'

/-- **Lemma 3.1 (part 1)**: Every unipotent $C$-point of $G = V(I) \subseteq \mathrm{GL}_n$
belongs to the identity component $G^\circ(C)$. -/
theorem unipotent_mem_identityComponent {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    {n : ℕ} (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (u : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C))
    (hu : TauCeti.HopfAlgebra.IsUnipotentPoint (liftSubgroupPoint I u)) :
    u.1 ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)
      (TauCeti.HopfIdeal.identityComponent
        (H := TauCeti.FiniteTypeCommHopfAlgCat.of C
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)) I)
      (CommAlgCat.of C C) := by
  let H_GL := TauCeti.GeneralLinear.coordinateHopfAlgebra C n
  let FT_GL := TauCeti.FiniteTypeCommHopfAlgCat.of C H_GL
  have hnil : IsNilpotent
      ((TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C) - 1) :=
    (isUnipotentPoint_liftSubgroupPoint_iff I u).mp hu
  obtain ⟨K0, hK0⟩ := hnil
  let K := max K0 2
  have hK2 : 2 ≤ K := le_max_right K0 2
  have hKpos : 0 < K := by omega
  have hU :
      ((TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C) - 1) ^ K = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left K0 2)
    rw [show K = K0 + d from hd, pow_add, hK0, zero_mul]
  let U := (TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C)
  let N := matLog U K
  have hN : N ^ K = 0 := matLog_pow_eq_zero hU
  let φ := matExpBialgHom N hKpos hN
  have hkerI : I.toIdeal ≤ RingHom.ker φ.toAlgHom.toRingHom := matExpBialgHom_ker I u hK2 hU
  let ψ : (_root_.CommHopfAlgCat.quotient H_GL I) ⟶
      _root_.CommHopfAlgCat.of C (SymmetricAlgebra C C) :=
    TauCeti.CommHopfAlgCat.liftQuotient I (_root_.CommHopfAlgCat.ofHom φ) hkerI
  have hid_le :
      (TauCeti.HopfAlgebra.identityComponentHopfIdeal
        (k := C) (H := TauCeti.FiniteTypeCommHopfAlgCat.quotient FT_GL I)).toIdeal ≤
        RingHom.ker ψ.hom.toAlgHom.toRingHom := by
    have _ : ConnectedSpace
        (PrimeSpectrum (_root_.CommHopfAlgCat.of C (SymmetricAlgebra C C))) := by
      change ConnectedSpace (PrimeSpectrum (SymmetricAlgebra C C))
      infer_instance
    exact TauCeti.CommHopfAlgCat.identityComponentHopfIdeal_toIdeal_le_ker_of_connected ψ
  rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro x hx
  rw [TauCeti.HopfIdeal.mem_identityComponent] at hx
  have h1 := matExpBialgHom_mapDomain_int U hK2 hU u.1 rfl 1
  rw [zpow_one] at h1
  have hcomp : BialgHom.mapDomain ψ.hom
      ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
        (Multiplicative.ofAdd (1 : C))) = liftSubgroupPoint I u := by
    apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective H_GL I (CommAlgCat.of C C)
    rw [quotientPointsHom_liftSubgroupPoint, ← h1]
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro y
    have hfac : ψ.hom ((_root_.CommHopfAlgCat.mkQuotient H_GL I).hom y) = φ y :=
      DFunLike.congr_fun (congrArg _root_.CommHopfAlgCat.Hom.hom
        (_root_.CommHopfAlgCat.mkQuotient_comp_liftQuotient I
          (_root_.CommHopfAlgCat.ofHom φ) hkerI)) y
    have hq1 : (TauCeti.CommHopfAlgCat.quotientPointsHom H_GL I (CommAlgCat.of C C)
        (BialgHom.mapDomain ψ.hom
          ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
            (Multiplicative.ofAdd (1 : C))))).ofConv y =
        (BialgHom.mapDomain ψ.hom
          ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
            (Multiplicative.ofAdd (1 : C)))).ofConv
            ((_root_.CommHopfAlgCat.mkQuotient H_GL I).hom y) :=
      TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply H_GL I (CommAlgCat.of C C) _ y
    rw [hq1, BialgHom.mapDomain_apply_apply, hfac, BialgHom.mapDomain_apply_apply]
    convert rfl
    simp
  have hx' := RingHom.mem_ker.mp (hid_le (TauCeti.HopfIdeal.mem_toIdeal.mp hx))
  have hval := BialgHom.mapDomain_apply_apply ψ.hom
    ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
      (Multiplicative.ofAdd (1 : C))) ((_root_.CommHopfAlgCat.mkQuotient H_GL I).hom x)
  rw [hcomp] at hval
  have hlift := quotientPointsHom_liftSubgroupPoint I u
  have hpt := TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply H_GL I (CommAlgCat.of C C)
    (liftSubgroupPoint I u) x
  rw [hlift] at hpt
  rw [hpt]
  have hmk : (Ideal.Quotient.mkₐ C I.toIdeal) x =
      (_root_.CommHopfAlgCat.mkQuotient H_GL I).hom x :=
    (_root_.CommHopfAlgCat.mkQuotient_apply H_GL I x).symm
  rw [hmk, hval]
  have hx'' : ψ.hom ((_root_.CommHopfAlgCat.mkQuotient H_GL I).hom x) = 0 := hx'
  rw [hx'', map_zero]

/-- **Lemma 3.1 (part 2)**: If $u \in G(C)$ is unipotent and $u \ne 1$, there exists a closed
immersion $\mathbb{G}_a \hookrightarrow G$ (a surjective bialgebra morphism
$C[G] \twoheadrightarrow C[t]$) mapping $1 \in \mathbb{G}_a(C)$ to $u$. -/
theorem exists_ga_bialgHom_of_isUnipotentPoint {C : Type u} [Field C] [CharZero C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (u : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C))
    (hu : TauCeti.HopfAlgebra.IsUnipotentPoint (liftSubgroupPoint I u)) (hne : u ≠ 1) :
    ∃ φ : (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) →ₐc[C]
        SymmetricAlgebra C C,
      Function.Surjective φ ∧
        BialgHom.mapDomain φ
          ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
            (Multiplicative.ofAdd (1 : C))) = liftSubgroupPoint I u := by
  let H_GL := TauCeti.GeneralLinear.coordinateHopfAlgebra C n
  have hnil : IsNilpotent
      ((TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C) - 1) :=
    (isUnipotentPoint_liftSubgroupPoint_iff I u).mp hu
  obtain ⟨K0, hK0⟩ := hnil
  let K := max K0 2
  have hK2 : 2 ≤ K := le_max_right K0 2
  have hKpos : 0 < K := by omega
  have hU :
      ((TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C) - 1) ^ K = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left K0 2)
    rw [show K = K0 + d from hd, pow_add, hK0, zero_mul]
  let U := (TauCeti.GeneralLinear.pointsMulEquiv n u.1 : Matrix (Fin n) (Fin n) C)
  let N := matLog U K
  have hN : N ^ K = 0 := matLog_pow_eq_zero hU
  have hN0 : N ≠ 0 := by
    intro h0
    apply hne
    apply Subtype.ext
    apply (TauCeti.GeneralLinear.pointsMulEquiv n).injective
    change TauCeti.GeneralLinear.pointsMulEquiv n u.1 =
      TauCeti.GeneralLinear.pointsMulEquiv n (1 : WithConv (H_GL →ₐ[C] C))
    rw [map_one]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    have he := matExp_matLog_eq_self hK2 hU
    change matExp N K (1 : C) = U at he
    rw [h0, matExp] at he
    have hzero : (∑ k ∈ Finset.range K,
        (((k.factorial : C)⁻¹ • (1 : C) ^ k) • (0 : Matrix (Fin n) (Fin n) C) ^ k)) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        simp [zero_pow hk0]
      · intro h0'
        exact (h0' (Finset.mem_range.mpr hKpos)).elim
    have hU1 : U = 1 := by
      rw [← he]
      simpa using hzero
    exact congrArg (fun M : Matrix (Fin n) (Fin n) C ↦ M i j) hU1
  let φ0 := matExpBialgHom N hKpos hN
  have hkerI : I.toIdeal ≤ RingHom.ker φ0.toAlgHom.toRingHom := matExpBialgHom_ker I u hK2 hU
  let ψ := Bialgebra.Quotient.liftBialgHom I.toIdeal φ0 hkerI
  refine ⟨ψ, ?_, ?_⟩
  · have hsurj0 : Function.Surjective φ0 := by
      have hex : ∃ i j : Fin n, N i j ≠ 0 := by
        by_contra h
        push Not at h
        apply hN0
        ext i j
        exact h i j
      obtain ⟨i₀, j₀, hij0⟩ := hex
      let Xmat : Matrix (Fin n) (Fin n) H_GL := TauCeti.GeneralLinear.genericMatrix C n
      let logMat : Matrix (Fin n) (Fin n) H_GL :=
        Polynomial.aeval (Xmat - 1) ((logOneAddPoly K).map (ratToAlgHom C H_GL))
      let gen : H_GL := (N i₀ j₀)⁻¹ • logMat i₀ j₀
      have hgen : φ0 gen = SymmetricAlgebra.ι C C 1 := by
        have hmap_Xmat : Xmat.map φ0 = matExp N K (SymmetricAlgebra.ι C C 1) := by
          have h1 := TauCeti.GeneralLinear.map_genericMatrix_eq_coe_pointToGeneralLinear
            (R := C) (n := n) (A := SymmetricAlgebra C C) φ0.toAlgHom
          change Xmat.map φ0 = _ at h1
          rw [h1]
          have hpt := matExpBialgHom_pointsMulEquiv N hKpos hN
          have hpt' : TauCeti.GeneralLinear.pointToGeneralLinear n (toConv φ0.toAlgHom) =
              matExpGL N hKpos hN (SymmetricAlgebra.ι C C 1) := by
            simpa [TauCeti.GeneralLinear.pointsMulEquiv_apply, φ0] using hpt
          rw [hpt']
          rfl
        have hmap_log : logMat.map φ0 =
            Polynomial.aeval (matExp N K (SymmetricAlgebra.ι C C 1) - 1)
              ((logOneAddPoly K).map (ratToAlgHom C (SymmetricAlgebra C C))) := by
          let fmat : Matrix (Fin n) (Fin n) H_GL →ₐ[C]
              Matrix (Fin n) (Fin n) (SymmetricAlgebra C C) :=
            AlgHom.mapMatrix φ0.toAlgHom
          have h2 : fmat logMat = Polynomial.aeval (fmat (Xmat - 1))
              ((logOneAddPoly K).map (ratToAlgHom C (SymmetricAlgebra C C))) := by
            simp only [logMat, Polynomial.aeval_def, Polynomial.eval₂_map]
            change fmat.toRingHom (Polynomial.eval₂ _ _ _) = _
            rw [Polynomial.hom_eval₂]
            congr 1
            ext q
            simp [fmat, ratToAlgHom, Algebra.algebraMap_eq_smul_one]
          have hf1 : fmat (Xmat - 1) = matExp N K (SymmetricAlgebra.ι C C 1) - 1 := by
            rw [map_sub, map_one]
            change Xmat.map φ0 - 1 = _
            rw [hmap_Xmat]
          rw [hf1] at h2
          exact h2
        have hle := matLog_matExp (by omega : 1 ≤ K) hN (SymmetricAlgebra.ι C C 1)
        rw [← hmap_log] at hle
        have hij := congrArg (fun M : Matrix (Fin n) (Fin n) (SymmetricAlgebra C C) ↦ M i₀ j₀) hle
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hij
        rw [Algebra.algebraMap_eq_smul_one] at hij
        change φ0 ((N i₀ j₀)⁻¹ • logMat i₀ j₀) = SymmetricAlgebra.ι C C 1
        rw [map_smul, hij, Algebra.smul_def, Algebra.smul_def]
        calc
          algebraMap C (SymmetricAlgebra C C) (N i₀ j₀)⁻¹ *
              (SymmetricAlgebra.ι C C 1 * (algebraMap C (SymmetricAlgebra C C) (N i₀ j₀) * 1))
            = (algebraMap C (SymmetricAlgebra C C) (N i₀ j₀)⁻¹ *
                algebraMap C (SymmetricAlgebra C C) (N i₀ j₀)) * SymmetricAlgebra.ι C C 1 := by
              ring
          _ = SymmetricAlgebra.ι C C 1 := by
              rw [← map_mul, inv_mul_cancel₀ hij0, map_one, one_mul]
      intro y
      have hy : ∃ p : Polynomial C, (symmAlgEquivPoly C).symm p = y :=
        ⟨symmAlgEquivPoly C y, (symmAlgEquivPoly C).symm_apply_apply y⟩
      obtain ⟨p, rfl⟩ := hy
      refine ⟨Polynomial.aeval gen p, ?_⟩
      change φ0.toAlgHom (Polynomial.aeval gen p) = Polynomial.aeval (SymmetricAlgebra.ι C C 1) p
      rw [(Polynomial.aeval_algHom_apply φ0.toAlgHom gen p).symm]
      have hgen' : φ0.toAlgHom gen = SymmetricAlgebra.ι C C 1 := hgen
      rw [hgen']
    intro y
    obtain ⟨x, rfl⟩ := hsurj0 y
    exact ⟨Ideal.Quotient.mk I.toIdeal x, Bialgebra.Quotient.liftBialgHom_mk I.toIdeal φ0 hkerI x⟩
  · apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective H_GL I (CommAlgCat.of C C)
    rw [quotientPointsHom_liftSubgroupPoint]
    have h1 := matExpBialgHom_mapDomain_int U hK2 hU u.1 rfl 1
    rw [zpow_one] at h1
    rw [← h1]
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro x
    have hq := TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply H_GL I (CommAlgCat.of C C)
      (BialgHom.mapDomain ψ ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
        (Multiplicative.ofAdd (1 : C)))) x
    rw [hq, BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply]
    have hmk : ψ ((Ideal.Quotient.mkₐ C I.toIdeal) x) = φ0 x :=
      Bialgebra.Quotient.liftBialgHom_mk I.toIdeal φ0 hkerI x
    have hmk' : ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
        (Multiplicative.ofAdd (1 : C))).ofConv (ψ ((Ideal.Quotient.mkₐ C I.toIdeal) x)) =
        ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
          (Multiplicative.ofAdd (1 : C))).ofConv (φ0 x) := congrArg _ hmk
    simpa [φ0] using hmk'

end Lemma31

end

end Papers.arxiv_2611_11397

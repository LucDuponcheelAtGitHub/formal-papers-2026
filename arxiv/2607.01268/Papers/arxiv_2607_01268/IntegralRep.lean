module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artatrana Suna, Prasanta Kumar Ray,
   "Threshold Phenomena and Bounds in Normalized Remainders of Degenerate Exponential
   Functions", arXiv:2607.01268 (v1), https://arxiv.org/abs/2607.01268v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DegenerateExponential
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.Calculus.HigherDerivPositivity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Integral Representation of Normalized Degenerate Exponential Remainders

Formalization of Sections 2 and 3 of Artatrana Suna and Prasanta Kumar Ray,
*"Threshold Phenomena and Bounds in Normalized Remainders of Degenerate Exponential Functions"*
(`arXiv:2607.01268v1`), under standard Lean axioms:

1. **Preliminaries**: generalized binomial series expansions (`series_expansion`,
   `tsum_series_expansion`, `expDeg_series_expansion`) and uniform compact rectangle domination
   (`uniform_domination`).
2. **Exceptional parameter set and remainders**: the vanishing locus $\Lambda_n$ of
   $(1)_{n+1, \lambda}$ (`exceptionalSet`, `degFallingFactorial_one_succ_eq_zero_iff`,
   `notMem_exceptionalSet_of_lt`), the $n$-th remainder $R_{n,\lambda}[e_\lambda](u)$
   (`degExpRemainder`), the algebraic normalized remainder (`degNormRemainderAlg`), and the
   integral-form normalized remainder $T_{n,\lambda}[e_\lambda](u)$ (`degNormRemainder`).
3. **Integral representation and continuation**: Taylor remainder identities
   (`degExpRemainder_eq_integral`, `degExpRemainder_eq_mul_degNormRemainder`), the main integral
   representation (`integral_rep`), parameter continuity and continuation across $\Lambda_n$
   (`continuousOn_degNormRemainder_param`, `tendsto_degNormRemainderAlg_nhdsWithin`), and strict
   positivity (`degNormRemainder_pos`).
4. **Higher derivatives and Beta integrals**: $C^\infty$ smoothness (`contDiffOn_degNormRemainder`)
   and exact $k$-th derivative formula (`iteratedDeriv_degNormRemainder`) via parametric interval
   Leibniz differentiation, Euler Beta evaluation (`integral_pow_mul_one_sub_pow`), and positivity
   of weighted Beta-power integrals (`integral_pow_mul_one_sub_pow_mul_rpow_pos`).

## Main declarations

* `series_expansion`, `tsum_series_expansion`, `expDeg_series_expansion`, `uniform_domination`.
* `exceptionalSet`, `exceptionalSet_def`, `exceptionalSet_zero`, `mem_exceptionalSet_iff`,
  `degFallingFactorial_one_succ_eq_zero_iff`, `notMem_exceptionalSet_of_lt`.
* `degExpRemainder`, `degExpRemainder_def`, `degExpRemainder_zero`.
* `degNormRemainderAlg`, `degNormRemainderAlg_def`, `degNormRemainderAlg_zero`,
  `degExpRemainder_eq_mul_degNormRemainderAlg`.
* `degNormRemainder`, `degNormRemainder_def`, `degNormRemainder_zero`.
* `degExpRemainder_eq_integral`, `degExpRemainder_eq_mul_degNormRemainder`, `integral_rep`.
* `continuousOn_degNormRemainder_param`, `tendsto_degNormRemainderAlg_nhdsWithin`,
  `degNormRemainder_pos`.
* `contDiffOn_degNormRemainder`, `iteratedDeriv_degNormRemainder`.
* `integral_pow_mul_one_sub_pow`, `integral_pow_mul_one_sub_pow_mul_rpow_pos`.

## Source correspondence

* `normalized_remainder_of_degenerate_exponential.tex`
  (`arXiv:2607.01268v1`, Sections 2–3 and Section 5):
  - Section 2, `\label{lem:series-expansion}`: `series_expansion`, `tsum_series_expansion`,
    `expDeg_series_expansion`.
  - Section 2, `\label{lem:domination}`: `uniform_domination`.
  - Section 3, `\label{def:degenerate-remainder}`: `exceptionalSet`, `degExpRemainder`,
    `degNormRemainderAlg`, `degExpRemainder_eq_mul_degNormRemainderAlg`.
  - Section 3, `\label{rem:primary-defn}`:
    `degNormRemainder`, `continuousOn_degNormRemainder_param`,
    `tendsto_degNormRemainderAlg_nhdsWithin`.
  - Section 3, `\label{thm:integral-rep}`: `degExpRemainder_eq_integral`,
    `degExpRemainder_eq_mul_degNormRemainder`, `integral_rep`.
  - Section 3, `\label{cor:positivity}`: `degNormRemainder_pos`.
  - Section 5, `\eqref{eq:kth-T}`: `contDiffOn_degNormRemainder`,
    `iteratedDeriv_degNormRemainder`, `integral_pow_mul_one_sub_pow`,
    `integral_pow_mul_one_sub_pow_mul_rpow_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_01268

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Nat Topology

/-! ### Section 2: Series Expansion and Uniform Domination Bridges -/

private lemma neg_inv_lt_iff_of_pos {lam z : ℝ} (hlam : 0 < lam) :
    -1 / lam < z ↔ -1 < lam * z := by
  rw [div_lt_iff₀ hlam, mul_comm z lam]

private lemma abs_mul_lt_one_of_mem_Ioo {lam u : ℝ} (hlam : 0 < lam)
    (hu : u ∈ Set.Ioo (-1 / lam) (1 / lam)) : |lam * u| < 1 := by
  rw [abs_lt]
  refine ⟨(neg_inv_lt_iff_of_pos hlam).mp hu.1, ?_⟩
  have h2 : u < 1 / lam := hu.2
  rw [lt_div_iff₀ hlam, mul_comm u lam] at h2
  exact h2

/-- Generalized binomial series expansion $(1 + \lambda u)^{x / \lambda} =
\sum_{j=0}^{\infty} (x)_{j, \lambda} \frac{u^j}{j!}$ for $\lambda > 0$ and
$u \in (-1/\lambda, 1/\lambda)$. -/
theorem series_expansion {lam : ℝ} (hlam : 0 < lam) (x : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo (-1 / lam) (1 / lam)) :
    HasSum (fun j ↦ degFallingFactorial x j lam * u ^ j / (j ! : ℝ))
      ((1 + lam * u) ^ (x / lam)) :=
  Real.hasSum_degFallingFactorial_mul_pow_div_factorial hlam x
    (abs_mul_lt_one_of_mem_Ioo hlam hu)

/-- `tsum` form of the generalized binomial series expansion for $(1 + \lambda u)^{x / \lambda}$
when $\lambda > 0$ and $u \in (-1/\lambda, 1/\lambda)$. -/
theorem tsum_series_expansion {lam : ℝ} (hlam : 0 < lam) (x : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo (-1 / lam) (1 / lam)) :
    ∑' j, degFallingFactorial x j lam * u ^ j / (j ! : ℝ) = (1 + lam * u) ^ (x / lam) :=
  (series_expansion hlam x hu).tsum_eq

/-- Maclaurin series expansion $e_\lambda(u) = \sum_{j=0}^{\infty} (1)_{j, \lambda} \frac{u^j}{j!}$
for $\lambda > 0$ and $|\lambda u| < 1$. -/
theorem expDeg_series_expansion {lam : ℝ} (hlam : 0 < lam) {u : ℝ} (hu : |lam * u| < 1) :
    HasSum (fun j ↦ degFallingFactorial 1 j lam * u ^ j / (j ! : ℝ)) (Real.expDeg lam u) :=
  Real.hasSum_expDeg hlam hu

/-- Uniform domination bound for $(1 + \lambda u v)^\beta$ on compact rectangles
$[a, b] \times [0, 1]$ with $[a, b] \subset (-1/\lambda, \infty)$ and $\lambda > 0$. -/
theorem uniform_domination {lam : ℝ} (hlam : 0 < lam) {a b : ℝ}
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Set.Ioi (-1 / lam)) (β : ℝ) :
    0 < min 1 (1 + lam * a) ∧
      ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        min 1 (1 + lam * a) ≤ 1 + lam * u * v ∧
          1 + lam * u * v ≤ max 1 (1 + lam * b) ∧
          |(1 + lam * u * v) ^ β| ≤
            if 0 ≤ β then max 1 (1 + lam * b) ^ β else min 1 (1 + lam * a) ^ β :=
  Real.exists_abs_one_add_mul_rpow_le hlam (hsub (Set.left_mem_Icc.mpr hab)) β

/-! ### Section 3: Exceptional Parameter Set and Remainder Definitions -/

/-- The exceptional set $\Lambda_n = \{1 / k \mid k \in \mathbb{N},\; 1 \le k \le n\}$ of
degeneracy parameters at which $(1)_{n+1, \lambda}$ vanishes. -/
def exceptionalSet (n : ℕ) : Set ℝ :=
  {lam : ℝ | ∃ k ∈ Finset.Icc 1 n, lam = (k : ℝ)⁻¹}

/-- Definitional characterization of `exceptionalSet`. -/
theorem exceptionalSet_def (n : ℕ) :
    exceptionalSet n = {lam : ℝ | ∃ k ∈ Finset.Icc 1 n, lam = (k : ℝ)⁻¹} :=
  rfl

/-- Membership characterization for `exceptionalSet`. -/
theorem mem_exceptionalSet_iff (n : ℕ) (lam : ℝ) :
    lam ∈ exceptionalSet n ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ lam = (k : ℝ)⁻¹ := by
  rw [exceptionalSet_def, Set.mem_ofPred_eq]
  simp only [Finset.mem_Icc, and_assoc]

/-- At $n = 0$, the exceptional set $\Lambda_0$ is empty. -/
@[simp, grind =]
theorem exceptionalSet_zero : exceptionalSet 0 = ∅ := by
  ext lam
  rw [mem_exceptionalSet_iff]
  simp

/-- Vanishing characterization $(1)_{n+1, \lambda} = 0 \iff \lambda \in \Lambda_n$. -/
theorem degFallingFactorial_one_succ_eq_zero_iff (n : ℕ) (lam : ℝ) :
    degFallingFactorial (1 : ℝ) (n + 1) lam = 0 ↔ lam ∈ exceptionalSet n := by
  rw [degFallingFactorial_def, Finset.prod_eq_zero_iff, mem_exceptionalSet_iff]
  constructor
  · rintro ⟨k, hk, hsub⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · norm_num at hsub
    · refine ⟨k, hk_pos, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), ?_⟩
      rw [sub_eq_zero] at hsub
      exact eq_inv_of_mul_eq_one_right hsub.symm
  · rintro ⟨k, hk1, hkn, rfl⟩
    refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), ?_⟩
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hk_ne]

/-- Every $\lambda \in (0, 1/(n+1))$ avoids the exceptional set $\Lambda_n$. -/
theorem notMem_exceptionalSet_of_lt {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hlt : lam < 1 / (n + 1 : ℝ)) : lam ∉ exceptionalSet n := by
  rw [mem_exceptionalSet_iff]
  rintro ⟨k, _, hkn, rfl⟩
  have hk_lt : (k : ℝ) < (n + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hkn
  have hinv_lt : 1 / (n + 1 : ℝ) < (k : ℝ)⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ (inv_pos.mp hlam) hk_lt
  linarith

/-- The $n$-th Taylor remainder $R_{n,\lambda}[e_\lambda](u) =
e_\lambda(u) - \sum_{j=0}^{n} (1)_{j,\lambda} \frac{u^j}{j!}$. -/
noncomputable def degExpRemainder (n : ℕ) (lam u : ℝ) : ℝ :=
  Real.expDeg lam u - ∑ j ∈ Finset.range (n + 1), degFallingFactorial 1 j lam * u ^ j / (j ! : ℝ)

/-- Definitional formula for `degExpRemainder`. -/
theorem degExpRemainder_def (n : ℕ) (lam u : ℝ) :
    degExpRemainder n lam u =
      Real.expDeg lam u -
        ∑ j ∈ Finset.range (n + 1), degFallingFactorial 1 j lam * u ^ j / (j ! : ℝ) :=
  rfl

/-- Origin value $R_{n,\lambda}[e_\lambda](0) = 0$. -/
@[simp, grind =]
theorem degExpRemainder_zero (n : ℕ) (lam : ℝ) :
    degExpRemainder n lam 0 = 0 := by
  rw [degExpRemainder_def, Real.expDeg_zero, Finset.sum_range_succ']
  simp

/-- Algebraic definition of the normalized remainder of $e_\lambda(u)$ for
$\lambda \notin \Lambda_n$, normalized to equal $1$ at $u = 0$. -/
noncomputable def degNormRemainderAlg (n : ℕ) (lam u : ℝ) : ℝ :=
  if u = 0 then 1
  else ((n + 1)! : ℝ) / degFallingFactorial 1 (n + 1) lam *
    (degExpRemainder n lam u / u ^ (n + 1))

/-- Definitional formula for `degNormRemainderAlg`. -/
theorem degNormRemainderAlg_def (n : ℕ) (lam u : ℝ) :
    degNormRemainderAlg n lam u =
      if u = 0 then 1
      else ((n + 1)! : ℝ) / degFallingFactorial 1 (n + 1) lam *
        (degExpRemainder n lam u / u ^ (n + 1)) :=
  rfl

/-- Origin normalization of `degNormRemainderAlg`. -/
@[simp, grind =]
theorem degNormRemainderAlg_zero (n : ℕ) (lam : ℝ) :
    degNormRemainderAlg n lam 0 = 1 := by
  simp [degNormRemainderAlg_def]

/-- Factorization $R_{n,\lambda}[e_\lambda](u) =
\frac{(1)_{n+1,\lambda}}{(n+1)!} u^{n+1} T_{n,\lambda}[e_\lambda](u)$ via the algebraic
normalized remainder for $\lambda \notin \Lambda_n$. -/
theorem degExpRemainder_eq_mul_degNormRemainderAlg (n : ℕ) {lam : ℝ}
    (hlam : lam ∉ exceptionalSet n) (u : ℝ) :
    degExpRemainder n lam u =
      degFallingFactorial 1 (n + 1) lam / ((n + 1)! : ℝ) * u ^ (n + 1) *
        degNormRemainderAlg n lam u := by
  rw [degNormRemainderAlg_def]
  split_ifs with hu
  · subst hu
    simp
  · have hfac : degFallingFactorial (1 : ℝ) (n + 1) lam ≠ 0 :=
      (degFallingFactorial_one_succ_eq_zero_iff n lam).not.mpr hlam
    have hnat : ((n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    have hu' : u ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hu
    field_simp [hfac, hnat, hu']

/-- Integral-form normalized remainder $T_{n,\lambda}[e_\lambda](u) =
(n + 1) \int_0^1 (1 - v)^n (1 + \lambda u v)^{1/\lambda - n - 1}\,\mathrm{d}v$,
continuing the algebraic formula across $\Lambda_n$ for all $\lambda > 0$ and
$u \in (-1/\lambda, \infty)$. -/
noncomputable def degNormRemainder (n : ℕ) (lam u : ℝ) : ℝ :=
  (n + 1 : ℝ) * ∫ v in (0 : ℝ)..1, (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1)

/-- Definitional formula for `degNormRemainder`. -/
theorem degNormRemainder_def (n : ℕ) (lam u : ℝ) :
    degNormRemainder n lam u =
      (n + 1 : ℝ) * ∫ v in (0 : ℝ)..1, (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1) :=
  rfl

/-- Origin normalization $T_{n,\lambda}[e_\lambda](0) = 1$. -/
@[simp, grind =]
theorem degNormRemainder_zero (n : ℕ) (lam : ℝ) :
    degNormRemainder n lam 0 = 1 := by
  rw [degNormRemainder_def]
  simp only [mul_zero, zero_mul, add_zero, Real.one_rpow, mul_one]
  have hint : ∫ v in (0 : ℝ)..1, (1 - v) ^ n = (1 : ℝ) / (n + 1 : ℝ) := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ n) 1 (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at hsub
    rw [hsub, integral_pow]
    simp
  rw [hint]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hn]

/-! ### Section 3: Integral Representation, Continuation, and Positivity -/

private lemma mem_Ioi_neg_inv_of_one_add_mul_pos {lam z : ℝ} (hlam : 0 < lam)
    (hz : 0 < 1 + lam * z) : z ∈ Set.Ioi (-1 / lam) := by
  rw [Set.mem_Ioi, neg_inv_lt_iff_of_pos hlam]
  linarith

private lemma iteratedFDeriv_apply_const_real (g : ℝ → ℝ) (m : ℕ) (z u : ℝ) :
    iteratedFDeriv ℝ m g z (fun _ ↦ u) = u ^ m * iteratedDeriv m g z := by
  have h : (fun _ : Fin m ↦ u) = fun _ : Fin m ↦ u • (1 : ℝ) := by ext; simp
  rw [h, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin,
    smul_eq_mul, iteratedDeriv_eq_iteratedFDeriv]

/-- Taylor integral remainder representation for $R_{n,\lambda}[e_\lambda](u)$ over $[0, 1]$
for all $\lambda > 0$ and $u \in (-1/\lambda, \infty)$. -/
theorem degExpRemainder_eq_integral (n : ℕ) {lam : ℝ} (hlam : 0 < lam) {u : ℝ}
    (hu : -1 / lam < u) :
    degExpRemainder n lam u =
      degFallingFactorial 1 (n + 1) lam / (n ! : ℝ) * u ^ (n + 1) *
        ∫ v in (0 : ℝ)..1, (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1) := by
  have hmem : ∀ v ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) + v • u ∈ Set.Ioi (-1 / lam) := by
    intro v hv
    have hpos : 0 < 1 + lam * ((0 : ℝ) + v • u) := by
      have h1 := Real.one_add_mul_pos_of_mem_Ioi hlam hu hv
      have heq : 1 + lam * ((0 : ℝ) + v • u) = 1 + lam * u * v := by
        simp only [zero_add, smul_eq_mul]
        ring
      exact heq ▸ h1
    exact mem_Ioi_neg_inv_of_one_add_mul_pos hlam hpos
  have hcd : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ (n + 1 : ℕ) (Real.expDeg lam) ((0 : ℝ) + v • u) := by
    intro v hv
    have hvm := hmem v hv
    exact ((Real.contDiffOn_expDeg hlam _ hvm).contDiffAt (isOpen_Ioi.mem_nhds hvm)).of_le
      (by simp)
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv hcd
  rw [zero_add] at htaylor
  have hsum :
      (∑ k ∈ Finset.range (n + 1),
          (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k (Real.expDeg lam) 0 (fun _ ↦ u)) =
        ∑ k ∈ Finset.range (n + 1), degFallingFactorial 1 k lam * u ^ k / (k ! : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedFDeriv_apply_const_real, Real.iteratedDeriv_expDeg_zero hlam k, smul_eq_mul]
    ring
  have hint :
      (∫ v in (0 : ℝ)..1,
          (1 - v) ^ n • iteratedFDeriv ℝ (n + 1) (Real.expDeg lam) ((0 : ℝ) + v • u)
            (fun _ ↦ u)) =
        degFallingFactorial 1 (n + 1) lam * u ^ (n + 1) *
          ∫ v in (0 : ℝ)..1, (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1) := by
    have hcongr :
        (∫ v in (0 : ℝ)..1,
            (1 - v) ^ n • iteratedFDeriv ℝ (n + 1) (Real.expDeg lam) ((0 : ℝ) + v • u)
              (fun _ ↦ u)) =
          ∫ v in (0 : ℝ)..1,
            (degFallingFactorial 1 (n + 1) lam * u ^ (n + 1)) *
              ((1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1)) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hv
      have hvm := hmem v hv
      rw [iteratedFDeriv_apply_const_real, Real.iteratedDeriv_expDeg hlam hvm (n + 1), smul_eq_mul]
      have hbase : 1 + lam * ((0 : ℝ) + v • u) = 1 + lam * u * v := by
        simp only [zero_add, smul_eq_mul]
        ring
      have hexp : 1 / lam - ((n + 1 : ℕ) : ℝ) = 1 / lam - n - 1 := by
        push_cast
        ring
      rw [hbase, hexp]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [degExpRemainder_def, htaylor, hsum, hint, smul_eq_mul, add_sub_cancel_left]
  ring

/-- Factorization $R_{n,\lambda}[e_\lambda](u) =
\frac{(1)_{n+1,\lambda}}{(n+1)!} u^{n+1} T_{n,\lambda}[e_\lambda](u)$ via `degNormRemainder`
for all $\lambda > 0$ and $u \in (-1/\lambda, \infty)$, including at $\lambda \in \Lambda_n$. -/
theorem degExpRemainder_eq_mul_degNormRemainder (n : ℕ) {lam : ℝ} (hlam : 0 < lam) {u : ℝ}
    (hu : -1 / lam < u) :
    degExpRemainder n lam u =
      degFallingFactorial 1 (n + 1) lam / ((n + 1)! : ℝ) * u ^ (n + 1) *
        degNormRemainder n lam u := by
  have hcoeff :
      degFallingFactorial 1 (n + 1) lam / (n ! : ℝ) =
        degFallingFactorial 1 (n + 1) lam / ((n + 1)! : ℝ) * (n + 1 : ℝ) := by
    rw [Nat.factorial_succ]
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hn]
  rw [degExpRemainder_eq_integral n hlam hu, degNormRemainder_def, hcoeff]
  ring

/-- Integral representation of the normalized remainder: for $\lambda > 0$ with
$\lambda \notin \Lambda_n$ and $u \in (-1/\lambda, \infty)$, the algebraic and integral-form
normalized remainders coincide. -/
theorem integral_rep (n : ℕ) {lam : ℝ} (hlam : 0 < lam) (hnot : lam ∉ exceptionalSet n)
    {u : ℝ} (hu : -1 / lam < u) :
    degNormRemainderAlg n lam u = degNormRemainder n lam u := by
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [degNormRemainderAlg_zero, degNormRemainder_zero]
  · have h1 := degExpRemainder_eq_mul_degNormRemainderAlg n hnot u
    have h2 := degExpRemainder_eq_mul_degNormRemainder n hlam hu
    have hfac : degFallingFactorial (1 : ℝ) (n + 1) lam ≠ 0 :=
      (degFallingFactorial_one_succ_eq_zero_iff n lam).not.mpr hnot
    have hnat : ((n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    have hcoeff : degFallingFactorial (1 : ℝ) (n + 1) lam / ((n + 1)! : ℝ) * u ^ (n + 1) ≠ 0 :=
      mul_ne_zero (div_ne_zero hfac hnat) (pow_ne_zero (n + 1) hu0)
    exact mul_left_cancel₀ hcoeff (h1.symm.trans h2)

private lemma exists_Icc_subset_param_domain {lam₀ u : ℝ} (hlam₀ : 0 < lam₀)
    (hu : -1 / lam₀ < u) :
    ∃ a b : ℝ, 0 < a ∧ a < lam₀ ∧ lam₀ < b ∧
      ∀ lam ∈ Set.Icc a b, 0 < lam ∧ -1 / lam < u := by
  refine ⟨lam₀ / 2, if 0 ≤ u then lam₀ + 1 else (lam₀ + -1 / u) / 2,
    by positivity, by linarith, ?_, ?_⟩
  · split_ifs with hu0
    · linarith
    · have hu_neg : u < 0 := lt_of_not_ge hu0
      have hlt : lam₀ < -1 / u := by
        have h1 : -1 < lam₀ * u := (neg_inv_lt_iff_of_pos hlam₀).mp hu
        have h2 : lam₀ < 1 / (-u) := (lt_div_iff₀ (neg_pos.mpr hu_neg)).mpr (by linarith)
        rwa [div_neg, ← neg_div] at h2
      linarith
  · intro lam ⟨hal, hlb⟩
    have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hal
    refine ⟨hlam_pos, ?_⟩
    split_ifs at hlb with hu0
    · have hneg : -1 / lam < 0 := div_neg_of_neg_of_pos (by norm_num) hlam_pos
      linarith
    · have hu_neg : u < 0 := lt_of_not_ge hu0
      have hlt : lam₀ < -1 / u := by
        have h1 : -1 < lam₀ * u := (neg_inv_lt_iff_of_pos hlam₀).mp hu
        have h2 : lam₀ < 1 / (-u) := (lt_div_iff₀ (neg_pos.mpr hu_neg)).mpr (by linarith)
        rwa [div_neg, ← neg_div] at h2
      have hlam_lt : lam < -1 / u := lt_of_le_of_lt hlb (by linarith)
      rw [neg_div, ← div_neg, lt_div_iff₀ (neg_pos.mpr hu_neg)] at hlam_lt
      rw [neg_inv_lt_iff_of_pos hlam_pos]
      linarith

private lemma rpow_le_max_of_mem_Icc {m M s β₁ β₂ β : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hM1 : 1 ≤ M) (hms : m ≤ s) (hsM : s ≤ M) (hβ1 : β₁ ≤ β) (hβ2 : β ≤ β₂) :
    s ^ β ≤ max (M ^ β₂) (m ^ β₁) := by
  rcases le_total 0 β with hβ | hβ
  · exact ((Real.rpow_le_rpow (hm.le.trans hms) hsM hβ).trans
      (Real.rpow_le_rpow_of_exponent_le hM1 hβ2)).trans (le_max_left _ _)
  · exact ((Real.rpow_le_rpow_of_nonpos hm hms hβ).trans
      (Real.rpow_le_rpow_of_exponent_ge hm hm1 hβ1)).trans (le_max_right _ _)

/-- Continuity of $\lambda \mapsto T_{n,\lambda}[e_\lambda](u)$ on the parameter domain
$\{\lambda > 0 \mid -1/\lambda < u\}$, including across $\Lambda_n$. -/
theorem continuousOn_degNormRemainder_param (n : ℕ) (u : ℝ) :
    ContinuousOn (fun lam ↦ degNormRemainder n lam u)
      {lam : ℝ | 0 < lam ∧ -1 / lam < u} := by
  intro lam₀ ⟨hlam₀, hu⟩
  refine ContinuousAt.continuousWithinAt ?_
  simp_rw [degNormRemainder_def]
  refine ContinuousAt.const_mul ?_ (n + 1 : ℝ)
  obtain ⟨a, b, ha, hal, hlb, hsub⟩ := exists_Icc_subset_param_domain hlam₀ hu
  obtain ⟨hb_pos, hbu⟩ := hsub b (Set.right_mem_Icc.mpr (hal.trans hlb).le)
  have h1bu_pos : 0 < 1 + b * u := by
    have h1 := (neg_inv_lt_iff_of_pos hb_pos).mp hbu
    linarith
  set m : ℝ := min 1 (1 + b * u)
  set M : ℝ := max 1 (1 + b * u)
  have hm_pos : 0 < m := lt_min zero_lt_one h1bu_pos
  have hm1 : m ≤ 1 := min_le_left _ _
  have hM1 : 1 ≤ M := le_max_left _ _
  set β₁ : ℝ := 1 / b - n - 1
  set β₂ : ℝ := 1 / a - n - 1
  set C : ℝ := max (M ^ β₂) (m ^ β₁)
  let F : ℝ → ℝ → ℝ := fun lam v ↦ (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1)
  have hIcc_nhds : Set.Icc a b ∈ 𝓝 lam₀ := Icc_mem_nhds hal hlb
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := F) (bound := fun _ ↦ C) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hIcc_nhds] with lam hlam_mem
    obtain ⟨hlam, hu_lam⟩ := hsub lam hlam_mem
    have hcont : ContinuousOn (F lam) (Set.Icc 0 1) := by
      refine ContinuousOn.mul (by fun_prop) ?_
      exact ContinuousOn.rpow_const (by fun_prop) fun v hv ↦
        Or.inl (Real.one_add_mul_pos_of_mem_Ioi hlam hu_lam hv).ne'
    exact (hcont.aestronglyMeasurable (μ := volume) measurableSet_Icc).mono_set
      (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le zero_le_one).subset)
  · filter_upwards [hIcc_nhds] with lam hlam_mem
    obtain ⟨hlam, hu_lam⟩ := hsub lam hlam_mem
    filter_upwards with v hv
    rw [Set.uIoc_of_le zero_le_one] at hv
    have hv_icc : v ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hv
    have huv_pos : 0 < 1 + lam * u * v := Real.one_add_mul_pos_of_mem_Ioi hlam hu_lam hv_icc
    have hms : m ≤ 1 + lam * u * v := by
      rcases le_total 0 u with hu0 | hu0
      · exact hm1.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hlam.le hu0) hv_icc.1))
      · have h1 : b * u ≤ lam * u := mul_le_mul_of_nonpos_right hlam_mem.2 hu0
        have h2 : lam * u ≤ lam * u * v := by
          simpa using
            mul_le_mul_of_nonpos_left hv_icc.2 (mul_nonpos_of_nonneg_of_nonpos hlam.le hu0)
        exact (min_le_right _ _).trans (by linarith)
    have hsM : 1 + lam * u * v ≤ M := by
      rcases le_total 0 u with hu0 | hu0
      · have h1 : lam * u * v ≤ lam * u := by
          simpa using mul_le_mul_of_nonneg_left hv_icc.2 (mul_nonneg hlam.le hu0)
        have h2 : lam * u ≤ b * u := mul_le_mul_of_nonneg_right hlam_mem.2 hu0
        exact (by linarith : 1 + lam * u * v ≤ 1 + b * u).trans (le_max_right _ _)
      · have h1 : lam * u * v ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hlam.le hu0) hv_icc.1
        exact (by linarith : 1 + lam * u * v ≤ 1).trans hM1
    have hβ1 : β₁ ≤ 1 / lam - n - 1 := by
      have hdiv : 1 / b ≤ 1 / lam := one_div_le_one_div_of_le hlam hlam_mem.2
      dsimp [β₁]
      linarith
    have hβ2 : 1 / lam - n - 1 ≤ β₂ := by
      have hdiv : 1 / lam ≤ 1 / a := one_div_le_one_div_of_le ha hlam_mem.1
      dsimp [β₂]
      linarith
    have hrpow_pos : 0 < (1 + lam * u * v) ^ (1 / lam - n - 1) :=
      Real.rpow_pos_of_pos huv_pos _
    have h1v_nonneg : 0 ≤ (1 - v) ^ n := pow_nonneg (sub_nonneg.mpr hv_icc.2) n
    have h1v_le : (1 - v) ^ n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hv_icc.2) (by linarith [hv_icc.1])
    rw [Real.norm_of_nonneg (mul_nonneg h1v_nonneg hrpow_pos.le)]
    calc
      (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1)
          ≤ 1 * C := mul_le_mul h1v_le
            (rpow_le_max_of_mem_Icc hm_pos hm1 hM1 hms hsM hβ1 hβ2) hrpow_pos.le zero_le_one
      _ = C := one_mul C
  · filter_upwards with v hv
    rw [Set.uIoc_of_le zero_le_one] at hv
    have huv_pos : 0 < 1 + lam₀ * u * v :=
      Real.one_add_mul_pos_of_mem_Ioi hlam₀ hu (Ioc_subset_Icc_self hv)
    refine ContinuousAt.mul continuousAt_const ?_
    refine ContinuousAt.rpow (by fun_prop) ?_ (Or.inl huv_pos.ne')
    exact ((continuousAt_const.div continuousAt_id hlam₀.ne').sub continuousAt_const).sub
      continuousAt_const

/-- Analytic continuation across $\Lambda_n$: as $\lambda \to \lambda_0$ within
$\Lambda_n^{\mathrm{c}}$ for any $\lambda_0 > 0$ and $u > -1/\lambda_0$, the algebraic
normalized remainder converges to $T_{n,\lambda_0}[e_{\lambda_0}](u)$. -/
theorem tendsto_degNormRemainderAlg_nhdsWithin (n : ℕ) {lam₀ u : ℝ}
    (hlam₀ : 0 < lam₀) (hu : -1 / lam₀ < u) :
    Filter.Tendsto (fun lam ↦ degNormRemainderAlg n lam u)
      (nhdsWithin lam₀ (exceptionalSet n)ᶜ) (nhds (degNormRemainder n lam₀ u)) := by
  let S : Set ℝ := {lam : ℝ | 0 < lam ∧ -1 / lam < u}
  have hS_mem : S ∈ 𝓝 lam₀ := by
    have h1 : ∀ᶠ lam in 𝓝 lam₀, 0 < lam := Ioi_mem_nhds hlam₀
    have h2 : ∀ᶠ lam in 𝓝 lam₀, -1 / lam < u :=
      (continuousAt_const.div continuousAt_id hlam₀.ne').eventually (gt_mem_nhds hu)
    exact h1.and h2
  have hcont : ContinuousAt (fun lam ↦ degNormRemainder n lam u) lam₀ :=
    (continuousOn_degNormRemainder_param n u lam₀ ⟨hlam₀, hu⟩).continuousAt hS_mem
  have htend : Filter.Tendsto (fun lam ↦ degNormRemainder n lam u)
      (nhdsWithin lam₀ (exceptionalSet n)ᶜ) (nhds (degNormRemainder n lam₀ u)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hS_mem, self_mem_nhdsWithin] with lam ⟨hlam, hu_lam⟩ hnot
  exact (integral_rep n hlam hnot hu_lam).symm

/-- Strict positivity of weighted Beta-power integrals $\int_0^1 v^k (1 - v)^n
(1 + \lambda u v)^p\,\mathrm{d}v > 0$ for $\lambda > 0$, $u \in (-1/\lambda, \infty)$,
$k, n \in \mathbb{N}$, and $p \in \mathbb{R}$. -/
theorem integral_pow_mul_one_sub_pow_mul_rpow_pos {lam u : ℝ} (hlam : 0 < lam)
    (hu : -1 / lam < u) (k n : ℕ) (p : ℝ) :
    0 < ∫ v in (0 : ℝ)..1, v ^ k * (1 - v) ^ n * (1 + lam * u * v) ^ p := by
  refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · refine ContinuousOn.mul (by fun_prop) ?_
    exact ContinuousOn.rpow_const (by fun_prop) fun v hv ↦
      Or.inl (Real.one_add_mul_pos_of_mem_Ioi hlam hu hv).ne'
  · intro v hv
    have hv_icc : v ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hv
    have hpos : 0 < 1 + lam * u * v := Real.one_add_mul_pos_of_mem_Ioi hlam hu hv_icc
    exact mul_nonneg (mul_nonneg (pow_nonneg hv.1.le k) (pow_nonneg (sub_nonneg.mpr hv.2) n))
      (Real.rpow_pos_of_pos hpos p).le
  · have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hpos : 0 < 1 + lam * u * (1 / 2 : ℝ) := Real.one_add_mul_pos_of_mem_Ioi hlam hu hhalf
    exact mul_pos (mul_pos (by positivity) (by positivity)) (Real.rpow_pos_of_pos hpos p)

/-- Strict positivity $T_{n,\lambda}[e_\lambda](u) > 0$ for all $\lambda > 0$, $n \in \mathbb{N}$,
and $u \in (-1/\lambda, \infty)$. -/
theorem degNormRemainder_pos (n : ℕ) {lam u : ℝ} (hlam : 0 < lam) (hu : -1 / lam < u) :
    0 < degNormRemainder n lam u := by
  rw [degNormRemainder_def]
  refine mul_pos (by positivity) ?_
  simpa using integral_pow_mul_one_sub_pow_mul_rpow_pos hlam hu 0 n (1 / lam - n - 1)

/-! ### Higher Derivatives and Euler Beta Evaluation -/

private lemma iteratedDeriv_integrand_eq {lam : ℝ} (hlam : 0 < lam) (n k : ℕ) (p : ℝ)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Set.Ioi (-1 / lam)) :
    iteratedDeriv k (fun t ↦ (1 - v) ^ n * (1 + lam * t * v) ^ p) u =
      (descPochhammer ℝ k).eval p * lam ^ k *
        (v ^ k * (1 - v) ^ n * (1 + lam * u * v) ^ (p - k)) := by
  rw [iteratedDeriv_const_mul_field]
  rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
  · simp only [mul_zero, add_zero, Real.one_rpow]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · simp [iteratedDeriv_const, hk_pos.ne']
  · have hlv_pos : 0 < lam * v := mul_pos hlam hv_pos
    have hu_lv : u ∈ Set.Ioi (-1 / (lam * v)) := by
      have hpos : 0 < 1 + (lam * v) * u := by
        have heq : 1 + (lam * v) * u = 1 + lam * u * v := by ring
        exact heq ▸ Real.one_add_mul_pos_of_mem_Ioi hlam hu hv
      exact mem_Ioi_neg_inv_of_one_add_mul_pos hlv_pos hpos
    have hfn : (fun t ↦ (1 + lam * t * v) ^ p) = fun t ↦ (1 + (lam * v) * t) ^ p := by
      ext t
      ring_nf
    rw [hfn, Real.iteratedDeriv_one_add_mul_rpow hlv_pos hu_lv k p, mul_pow]
    have hbase : 1 + (lam * v) * u = 1 + lam * u * v := by ring
    rw [hbase]
    ring

private lemma continuousOn_integrand_jets {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (p : ℝ) (k : ℕ) :
    ContinuousOn
      (fun q : [[(0 : ℝ), 1]] × ℝ ↦
        iteratedDeriv k (fun t ↦ (1 - (q.1 : ℝ)) ^ n * (1 + lam * t * (q.1 : ℝ)) ^ p) q.2)
      (Set.univ ×ˢ Set.Ioi (-1 / lam)) := by
  let g : [[(0 : ℝ), 1]] × ℝ → ℝ := fun q ↦
    (descPochhammer ℝ k).eval p * lam ^ k *
      ((q.1 : ℝ) ^ k * (1 - (q.1 : ℝ)) ^ n * (1 + lam * q.2 * (q.1 : ℝ)) ^ (p - k))
  have hg : ContinuousOn g (Set.univ ×ˢ Set.Ioi (-1 / lam)) := by
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.mul (by fun_prop) ?_
    refine ContinuousOn.rpow_const (by fun_prop) fun q hq ↦ Or.inl ?_
    have hq1 : (q.1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ q.1.2
    exact (Real.one_add_mul_pos_of_mem_Ioi hlam hq.2 hq1).ne'
  refine hg.congr fun q hq ↦ ?_
  have hq1 : (q.1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ q.1.2
  exact iteratedDeriv_integrand_eq hlam n k p hq1 hq.2

private lemma contDiffOn_integrand {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (p : ℝ)
    {v : ℝ} (hv : v ∈ [[(0 : ℝ), 1]]) :
    ContDiffOn ℝ ∞ (fun t ↦ (1 - v) ^ n * (1 + lam * t * v) ^ p) (Set.Ioi (-1 / lam)) := by
  rw [Set.uIcc_of_le zero_le_one] at hv
  refine contDiffOn_const.mul ?_
  exact ContDiffOn.rpow_const_of_ne (by fun_prop) fun _ ht ↦
    (Real.one_add_mul_pos_of_mem_Ioi hlam ht hv).ne'

/-- Smoothness ($C^\infty$) of $u \mapsto T_{n,\lambda}[e_\lambda](u)$ on $(-1/\lambda, \infty)$
for $\lambda > 0$. -/
theorem contDiffOn_degNormRemainder (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ContDiffOn ℝ ∞ (degNormRemainder n lam) (Set.Ioi (-1 / lam)) := by
  have hcd := contDiffOn_intervalIntegral_of_continuousOn isOpen_Ioi
    (fun v hv ↦ contDiffOn_integrand hlam n (1 / lam - n - 1) hv)
    (continuousOn_integrand_jets hlam n (1 / lam - n - 1))
  have heq : degNormRemainder n lam =
      fun u ↦ (n + 1 : ℝ) * ∫ v in (0 : ℝ)..1,
        (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1) :=
    funext (degNormRemainder_def n lam)
  rw [heq]
  exact contDiffOn_const.mul hcd

/-- Closed-form $k$-th derivative of $T_{n,\lambda}[e_\lambda](u)$ on $(-1/\lambda, \infty)$
for $\lambda > 0$:
$$T_{n,\lambda}^{(k)}[e_\lambda](u) = (n + 1) \left(\frac{1}{\lambda} - n - 1\right)_k \lambda^k
\int_0^1 v^k (1 - v)^n (1 + \lambda u v)^{1/\lambda - n - 1 - k}\,\mathrm{d}v.$$ -/
theorem iteratedDeriv_degNormRemainder (n k : ℕ) {lam u : ℝ} (hlam : 0 < lam)
    (hu : -1 / lam < u) :
    iteratedDeriv k (degNormRemainder n lam) u =
      (n + 1 : ℝ) * (descPochhammer ℝ k).eval (1 / lam - n - 1) * lam ^ k *
        ∫ v in (0 : ℝ)..1, v ^ k * (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1 - k) := by
  have heq : degNormRemainder n lam =
      fun t ↦ (n + 1 : ℝ) * ∫ v in (0 : ℝ)..1,
        (1 - v) ^ n * (1 + lam * t * v) ^ (1 / lam - n - 1) :=
    funext (degNormRemainder_def n lam)
  rw [heq, iteratedDeriv_const_mul_field]
  have hid := iteratedDeriv_intervalIntegral_of_continuousOn isOpen_Ioi
    (fun v hv ↦ contDiffOn_integrand hlam n (1 / lam - n - 1) hv)
    (continuousOn_integrand_jets hlam n (1 / lam - n - 1)) k hu
  rw [hid]
  have hcongr :
      (∫ v in (0 : ℝ)..1,
          iteratedDeriv k (fun t ↦ (1 - v) ^ n * (1 + lam * t * v) ^ (1 / lam - n - 1)) u) =
        ∫ v in (0 : ℝ)..1,
          ((descPochhammer ℝ k).eval (1 / lam - n - 1) * lam ^ k) *
            (v ^ k * (1 - v) ^ n * (1 + lam * u * v) ^ (1 / lam - n - 1 - k)) := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hv
    exact iteratedDeriv_integrand_eq hlam n k (1 / lam - n - 1) hv hu
  rw [hcongr, intervalIntegral.integral_const_mul]
  ring

/-- Euler Beta integral evaluation $\int_0^1 v^k (1 - v)^n\,\mathrm{d}v =
\frac{k!\,n!}{(k + n + 1)!}$ for $k, n \in \mathbb{N}$. -/
theorem integral_pow_mul_one_sub_pow (k n : ℕ) :
    ∫ v in (0 : ℝ)..1, v ^ k * (1 - v) ^ n = (k ! : ℝ) * (n ! : ℝ) / ((k + n + 1)! : ℝ) := by
  have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow hk_pos hn_pos
  have hcongr :
      (∫ v in (0 : ℝ)..1, v ^ (((k + 1 : ℕ) : ℝ) - 1) * (1 - v) ^ (((n + 1 : ℕ) : ℝ) - 1)) =
        ∫ v in (0 : ℝ)..1, v ^ k * (1 - v) ^ n := by
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have hk_exp : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    have hn_exp : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
    rw [hk_exp, hn_exp, Real.rpow_natCast, Real.rpow_natCast]
  rw [← hcongr, hbeta, ProbabilityTheory.beta]
  have hsum : ((k + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) = ((k + n + 1 + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hsum, Nat.cast_succ (k + n + 1), Nat.cast_succ k, Nat.cast_succ n,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]

end Papers.arxiv_2607_01268

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Sobko, "Maximal Transcendentality of
   the Double-Scaled PCM", arXiv:2606.09972 (v2), https://arxiv.org/abs/2606.09972v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2606_09972.EvenGauge

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Shift Operator, $\log 2$-Derivative Identity `\eqref{log2der}`, and Main Theorem

Formalization of the shift operator `shiftOp`, the $\log 2$-derivative identity `\eqref{log2der}`,
the shifted generating power series identity in `ZetaPoly⟦X⟧` and `ℝ⟦X⟧`, and the Main Theorem
on the shifted large-$\bar b$ vacuum energy expansion in $\mathbb{Q}[\zeta(3), \zeta(5), \ldots]$
from Evgeny Sobko, *Maximal Transcendentality of the Double-Scaled PCM* (`arXiv:2606.09972v2`,
`MTDSPCM.tex:302-315`), under standard Lean axioms.

## Formalization Notes
None in `MTDSPCM.tex:302-315`.
-/

public section

namespace Papers.arxiv_2606_09972

open Matrix Polynomial
open scoped PowerSeries Topology

private lemma sum_range_shift_ite {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℕ → M) :
    (∑ n ∈ Finset.range (s + 1), if 1 ≤ s - n then f n else 0) =
      ∑ k ∈ Finset.range (s + 1), if 1 ≤ k then f (k - 1) else 0 := by
  cases s with
  | zero => simp
  | succ s' =>
    rw [Finset.sum_range_succ]; conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.sub_self, show ¬ (1 : ℕ) ≤ 0 by omega, ↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun n hn ↦ by
      have := Finset.mem_range.mp hn
      simp [show 1 ≤ s' + 1 - n by omega, show 1 ≤ n + 1 by omega]

private lemma gammaHalfShiftRatio_add_two (k : ℤ) :
    gammaHalfShiftRatio (k + 2) =
      (3 / 2 + (k : ℚ)) * (1 / 2 + (k : ℚ)) * gammaHalfShiftRatio k := by
  rw [show k + 2 = (k + 1) + 1 by omega, gammaHalfShiftRatio_add_one, gammaHalfShiftRatio_add_one]
  push_cast; ring

/-! ### 1. Shift Operator, $\log 2$-Derivative Identity `\eqref{log2der}`, and Main Theorem -/

/-- Shift operator induced by differentiating $b - c$ and multiplying by $ik = -(-ik)$
(`MTDSPCM.tex:302`). -/
noncomputable def shiftOp {R : Type*} [CommRing R] [Algebra ℚ R]
    (β : ℕ → ℕ → R) (l j : ℕ) : R :=
  (if 1 ≤ l then algebraMap ℚ R (3 - 2 * (l : ℚ)) * β (l - 1) j else 0) +
  (if 1 ≤ j then algebraMap ℚ R ((l : ℚ) - ((j - 1 : ℕ) : ℚ)) * β l (j - 1) else 0)

theorem shiftOp_def {R : Type*} [CommRing R] [Algebra ℚ R] (β : ℕ → ℕ → R) :
    shiftOp β = fun (l j : ℕ) ↦
      (if 1 ≤ l then algebraMap ℚ R (3 - 2 * (l : ℚ)) * β (l - 1) j else 0) +
      (if 1 ≤ j then algebraMap ℚ R ((l : ℚ) - ((j - 1 : ℕ) : ℚ)) * β l (j - 1) else 0) := by rfl

@[simp] theorem shiftOp_apply {R : Type*} [CommRing R] [Algebra ℚ R]
    (β : ℕ → ℕ → R) (l j : ℕ) : shiftOp β l j =
    (if 1 ≤ l then algebraMap ℚ R (3 - 2 * (l : ℚ)) * β (l - 1) j else 0) +
    (if 1 ≤ j then algebraMap ℚ R ((l : ℚ) - ((j - 1 : ℕ) : ℚ)) * β l (j - 1) else 0) := by rfl

private lemma rhoNormCoeff_shiftOp_rel_zero (a : ℕ) :
    (1 - 2 * (a : ℚ)) * rhoNormCoeff (a + 1) 0 = rhoNormCoeff a 0 := by
  rw [rhoNormCoeff_apply, rhoNormCoeff_apply,
    show ((0 : ℕ) : ℤ) + 1 - (a : ℤ) = (1 - ((a + 1 : ℕ) : ℤ)) + 1 by omega,
    gammaHalfShiftRatio_add_one]
  simp only [Nat.cast_zero, zero_add, ascPochhammer_zero, eval_one, Nat.factorial_zero,
    Nat.cast_one, one_mul, mul_one]
  rw [pow_add, pow_one]; push_cast; ring

private lemma rhoNormCoeff_shiftOp_rel_succ (a k : ℕ) :
    (1 - 2 * (a : ℚ)) * rhoNormCoeff (a + 1) (k + 1) +
      ((a : ℚ) + (k : ℚ) - 1 / 2) * rhoNormCoeff a k = rhoNormCoeff a (k + 1) := by
  set g : ℚ := gammaHalfShiftRatio ((k : ℤ) - (a : ℤ))
  set P : ℚ := (ascPochhammer ℚ k).eval ((a : ℚ) + 1 / 2)
  set Q : ℚ := (ascPochhammer ℚ k).eval ((a : ℚ) - 1 / 2)
  have hg1 : gammaHalfShiftRatio (((k + 1 : ℕ) : ℤ) + 1 - ((a + 1 : ℕ) : ℤ)) =
      (1 / 2 + ((k : ℚ) - (a : ℚ))) * g := by
    rw [show (((k + 1 : ℕ) : ℤ) + 1 - ((a + 1 : ℕ) : ℤ)) = ((k : ℤ) - (a : ℤ)) + 1 by omega,
      gammaHalfShiftRatio_add_one]; push_cast; rfl
  have hg2 : gammaHalfShiftRatio ((k : ℤ) + 1 - (a : ℤ)) =
      (1 / 2 + ((k : ℚ) - (a : ℚ))) * g := by
    rw [show (k : ℤ) + 1 - (a : ℤ) = ((k : ℤ) - (a : ℤ)) + 1 by omega,
      gammaHalfShiftRatio_add_one]; push_cast; rfl
  have hg3 : gammaHalfShiftRatio (((k + 1 : ℕ) : ℤ) + 1 - (a : ℤ)) =
      (3 / 2 + ((k : ℚ) - (a : ℚ))) * (1 / 2 + ((k : ℚ) - (a : ℚ))) * g := by
    rw [show (((k + 1 : ℕ) : ℤ) + 1 - (a : ℤ)) = ((k : ℤ) - (a : ℤ)) + 2 by omega,
      gammaHalfShiftRatio_add_two]; push_cast; rfl
  have hP1 : (ascPochhammer ℚ (k + 1)).eval (((a + 1 : ℕ) : ℚ) - 1 / 2) =
      P * ((a : ℚ) + 1 / 2 + (k : ℚ)) := by
    rw [show ((a + 1 : ℕ) : ℚ) - 1 / 2 = (a : ℚ) + 1 / 2 by push_cast; ring,
      ascPochhammer_succ_eval]
  have hP3 : (ascPochhammer ℚ (k + 1)).eval ((a : ℚ) - 1 / 2) = ((a : ℚ) - 1 / 2) * P := by
    have hL := congrArg (eval ((a : ℚ) - 1 / 2)) (ascPochhammer_succ_left ℚ k)
    simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one] at hL
    rwa [show (a : ℚ) - 1 / 2 + 1 = (a : ℚ) + 1 / 2 by ring] at hL
  have hQ : ((a : ℚ) + (k : ℚ) - 1 / 2) * Q = ((a : ℚ) - 1 / 2) * P := by
    have hR := ascPochhammer_succ_eval k ((a : ℚ) - 1 / 2)
    rw [hP3] at hR; dsimp [Q]; linarith
  have hk_ne : (k.factorial : ℚ) ≠ 0 := by positivity
  have hk1_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2_ne : (2 : ℚ) ^ (k + 1 + a) ≠ 0 := by positivity
  have hpow1 : (2 : ℚ) ^ (k + 1 + (a + 1)) = 2 * (2 : ℚ) ^ (k + 1 + a) := by
    rw [show k + 1 + (a + 1) = (k + 1 + a) + 1 by omega, pow_succ]; ring
  have hpow2 : (2 : ℚ) ^ (k + a) = (2 : ℚ) ^ (k + 1 + a) / 2 := by
    rw [show k + 1 + a = (k + a) + 1 by omega, pow_succ]; ring
  have hfac : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [rhoNormCoeff_apply, rhoNormCoeff_apply, rhoNormCoeff_apply, hg1, hg2, hg3, hP1, hP3,
    show (ascPochhammer ℚ k).eval ((a : ℚ) - 1 / 2) = Q from rfl,
    show ((a : ℚ) + (k : ℚ) - 1 / 2) * ((1 / 2 + ((k : ℚ) - (a : ℚ))) * g * Q /
      ((k.factorial : ℚ) * (2 : ℚ) ^ (k + a))) =
      (1 / 2 + ((k : ℚ) - (a : ℚ))) * g * (((a : ℚ) + (k : ℚ) - 1 / 2) * Q) /
        ((k.factorial : ℚ) * (2 : ℚ) ^ (k + a)) by ring, hQ, hpow1, hpow2, hfac]
  field_simp [hk_ne, hk1_ne, h2_ne]; ring

/-- Action of `shiftOp` on `(b, w)`-series (`MTDSPCM.tex:302`). -/
theorem epsSeriesFromBeta_shiftOp {R : Type*} [CommRing R] [Algebra ℚ R]
    (β : ℕ → ℕ → R) (s : ℕ) (m : ℤ) :
    epsSeriesFromBeta (shiftOp β) s m = epsSeriesFromBeta β s (m - 1) +
      (if 1 ≤ s then algebraMap ℚ R (3 / 2 - (s : ℚ)) * epsSeriesFromBeta β (s - 1) m else 0) := by
  rw [epsSeriesFromBeta_apply, epsSeriesFromBeta_apply]
  have hsplit : (∑ n ∈ Finset.range (s + 1), if 0 ≤ m + (n : ℤ) then
        algebraMap ℚ R (rhoNormCoeff (m + (n : ℤ)).toNat n) *
          shiftOp β (m + (n : ℤ)).toNat (s - n) else 0) =
      (∑ n ∈ Finset.range (s + 1), if 1 ≤ m + (n : ℤ) then
        algebraMap ℚ R (rhoNormCoeff (m + (n : ℤ)).toNat n *
          (3 - 2 * ((m + (n : ℤ)).toNat : ℚ))) * β ((m + (n : ℤ)).toNat - 1) (s - n) else 0) +
      (∑ n ∈ Finset.range (s + 1), if 1 ≤ s - n then
        (if 0 ≤ m + (n : ℤ) then algebraMap ℚ R (rhoNormCoeff (m + (n : ℤ)).toNat n *
          (((m + (n : ℤ)).toNat : ℚ) - ((s - n - 1 : ℕ) : ℚ))) *
          β (m + (n : ℤ)).toNat (s - n - 1) else 0) else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases h0 : 0 ≤ m + (n : ℤ)
    · rw [ite_eq_left h0, shiftOp_apply, mul_add]; congr 1
      · by_cases h1 : 1 ≤ m + (n : ℤ)
        · have h1' : 1 ≤ (m + (n : ℤ)).toNat := by omega
          rw [ite_eq_left h1, ite_eq_left h1', map_mul, mul_assoc]
        · have h1' : ¬ 1 ≤ (m + (n : ℤ)).toNat := by omega
          rw [ite_eq_right h1, ite_eq_right h1', mul_zero]
      · by_cases hj : 1 ≤ s - n
        · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left h0, map_mul, mul_assoc]
        · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]
    · rw [ite_eq_right h0, ite_eq_right (by omega : ¬ 1 ≤ m + (n : ℤ)), ite_eq_right h0,
        ite_self, add_zero]
  have hsub2 : (if 1 ≤ s then algebraMap ℚ R (3 / 2 - (s : ℚ)) *
        epsSeriesFromBeta β (s - 1) m else 0) =
      ∑ k ∈ Finset.range (s + 1), if 1 ≤ k then
        (if 0 ≤ (m - 1) + (k : ℤ) then algebraMap ℚ R ((3 / 2 - (s : ℚ)) *
          rhoNormCoeff ((m - 1 + (k : ℤ)).toNat) (k - 1)) *
          β (m - 1 + (k : ℤ)).toNat (s - k) else 0) else 0 := by
    cases s with
    | zero => simp
    | succ s' =>
      rw [ite_eq_left (by omega : 1 ≤ s' + 1), epsSeriesFromBeta_apply, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ']
      rw [ite_eq_right (by omega : ¬ (1 : ℕ) ≤ 0), add_zero]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [ite_eq_left (by omega : 1 ≤ n + 1), Nat.add_sub_cancel,
        show s' + 1 - (n + 1) = s' - n by omega]
      by_cases h0 : 0 ≤ (m - 1) + ((n + 1 : ℕ) : ℤ)
      · have h0' : 0 ≤ m + (n : ℤ) := by omega
        have hnat : (m + (n : ℤ)).toNat = (m - 1 + ((n + 1 : ℕ) : ℤ)).toNat := by omega
        rw [ite_eq_left h0', ite_eq_left h0, hnat, map_mul, mul_assoc]
      · rw [ite_eq_right h0, ite_eq_right (by omega : ¬ 0 ≤ m + (n : ℤ)), mul_zero]
  rw [hsplit, sum_range_shift_ite s, hsub2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hks := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases h0 : 0 ≤ (m - 1) + (k : ℤ)
  · have h1 : 1 ≤ m + (k : ℤ) := by omega
    have hnat : (m + (k : ℤ)).toNat = ((m - 1) + (k : ℤ)).toNat + 1 := by omega
    rw [ite_eq_left h1, ite_eq_left h0, hnat]
    set a := ((m - 1) + (k : ℤ)).toNat
    cases k with
    | zero =>
      have hr : rhoNormCoeff (a + 1) 0 * (3 - 2 * ((a + 1 : ℕ) : ℚ)) = rhoNormCoeff a 0 := by
        rw [← rhoNormCoeff_shiftOp_rel_zero a]; push_cast; ring
      rw [ite_eq_right (by omega : ¬ (1 : ℕ) ≤ 0), ite_eq_right (by omega : ¬ (1 : ℕ) ≤ 0),
        add_zero, add_zero, show a + 1 - 1 = a by omega, hr]
    | succ n =>
      have h0' : 0 ≤ m + (n : ℤ) := by omega
      have ha' : (m + (n : ℤ)).toNat = a := by omega
      simp only [Nat.add_sub_cancel]
      rw [ite_eq_left (by omega : 1 ≤ n + 1), ite_eq_left h0',
        ite_eq_left (by omega : 1 ≤ n + 1), ite_eq_left h0,
        ha', show s - n - 1 = s - (n + 1) by omega,
        ← add_mul, ← map_add, ← add_mul, ← map_add]
      have hr : rhoNormCoeff (a + 1) (n + 1) * (3 - 2 * ((a + 1 : ℕ) : ℚ)) +
          rhoNormCoeff a n * ((a : ℚ) - ((s - (n + 1) : ℕ) : ℚ)) =
          rhoNormCoeff a (n + 1) + (3 / 2 - (s : ℚ)) * rhoNormCoeff a n := by
        rw [← rhoNormCoeff_shiftOp_rel_succ a n]; push_cast [show n + 1 ≤ s by omega]; ring
      rw [hr]
  · rw [ite_eq_right (by omega : ¬ 1 ≤ m + (k : ℤ)), ite_eq_right h0]
    cases k with
    | zero => simp
    | succ n => simp [show ¬ 0 ≤ m + (n : ℤ) by omega]

private lemma dLogTwo_pow_symLogTwo (n : ℕ) :
    dLogTwo (symLogTwo ^ (n + 1)) = ((n + 1 : ℕ) : ZetaPoly) * symLogTwo ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, dLogTwo.leibniz, ih, dLogTwo_symLogTwo, smul_eq_mul, smul_eq_mul, mul_one]
    push_cast; ring

private lemma dLogTwo_rescale_exp_symLogTwo (ε : ℚ) (n : ℕ) :
    dLogTwo ((PowerSeries.rescale (algebraMap ℚ ZetaPoly ε * symLogTwo)
        (PowerSeries.exp ZetaPoly)).coeff n) =
      if n = 0 then 0 else algebraMap ℚ ZetaPoly ε *
        (PowerSeries.rescale (algebraMap ℚ ZetaPoly ε * symLogTwo)
          (PowerSeries.exp ZetaPoly)).coeff (n - 1) := by
  cases n with
  | zero => simp [PowerSeries.coeff_exp, dLogTwo.map_one_eq_zero]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, mul_pow]
    rw [mul_right_comm, ← map_pow, ← map_mul, dLogTwo.leibniz, dLogTwo.map_algebraMap,
      smul_zero, add_zero, smul_eq_mul, dLogTwo_pow_symLogTwo]
    have hq : algebraMap ℚ ZetaPoly (ε ^ (m + 1) * (1 / ((m + 1).factorial : ℚ)) *
          ((m + 1 : ℕ) : ℚ)) =
        algebraMap ℚ ZetaPoly (ε * (ε ^ m * (1 / (m.factorial : ℚ)))) :=
      congrArg (algebraMap ℚ ZetaPoly) (by
        have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp [hm1])
    simp only [map_mul, map_pow, show ((m + 1 : ℕ) : ZetaPoly) =
      algebraMap ℚ ZetaPoly ((m + 1 : ℕ) : ℚ) by norm_cast] at hq ⊢
    linear_combination symLogTwo ^ m * hq

private lemma symExpVLogTwo_dLogTwo_aux (ε : ℚ) {S V : ZetaPoly⟦X⟧}
    (hS : S = PowerSeries.rescale (algebraMap ℚ ZetaPoly ε * symLogTwo) (PowerSeries.exp ZetaPoly))
    (hV : ∀ d, IsLogTwoFree (V.coeff d)) (n : ℕ) :
    dLogTwo ((S * V).coeff n) =
      if n = 0 then 0 else algebraMap ℚ ZetaPoly ε * (S * V).coeff (n - 1) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ S.coeff i * V.coeff j), map_sum]
  have hleib : (∑ i ∈ Finset.range (n + 1), dLogTwo (S.coeff i * V.coeff (n - i))) =
      ∑ i ∈ Finset.range (n + 1), dLogTwo (S.coeff i) * V.coeff (n - i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [dLogTwo.leibniz, dLogTwo_eq_zero_of_isLogTwoFree (hV (n - i)), smul_zero, zero_add,
        smul_eq_mul, mul_comm]
  rw [hleib, hS]
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', dLogTwo_rescale_exp_symLogTwo ε 0,
      ite_eq_left (rfl : (0 : ℕ) = 0), zero_mul, add_zero,
      ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (PowerSeries.rescale (algebraMap ℚ ZetaPoly ε * symLogTwo)
          (PowerSeries.exp ZetaPoly)).coeff i * V.coeff j) m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dLogTwo_rescale_exp_symLogTwo ε (i + 1),
      ite_eq_right (Nat.succ_ne_zero i),
      Nat.add_sub_cancel, show m + 1 - (i + 1) = m - i by omega, mul_assoc]

private lemma symExpLogTwoSeries_eq_rescale :
    symExpLogTwoSeries = PowerSeries.rescale (algebraMap ℚ ZetaPoly 1 * symLogTwo)
      (PowerSeries.exp ZetaPoly) := by
  have hexp : PowerSeries.expGenSeries symLogTwoExpSeq = symLogTwo • PowerSeries.X := by
    apply PowerSeries.ext; intro n; rcases n with _ | _ | n <;>
      simp [PowerSeries.coeff_expGenSeries_zero, PowerSeries.coeff_expGenSeries_succ,
        PowerSeries.coeff_X]
  rw [symExpLogTwoSeries_def, ← PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries,
    hexp, ← PowerSeries.rescale_eq_subst, map_one, one_mul]

private lemma symExpLogTwoInvSeries_eq_rescale :
    symExpLogTwoInvSeries = PowerSeries.rescale (algebraMap ℚ ZetaPoly (-1) * symLogTwo)
      (PowerSeries.exp ZetaPoly) := by
  have hexp : PowerSeries.expGenSeries (-symLogTwoExpSeq) = (-symLogTwo) • PowerSeries.X := by
    apply PowerSeries.ext; intro n; rcases n with _ | _ | n <;>
      simp [PowerSeries.coeff_expGenSeries_zero, PowerSeries.coeff_expGenSeries_succ,
        PowerSeries.coeff_X]
  rw [symExpLogTwoInvSeries_eq_completeBellSeries,
    ← PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries,
    hexp, ← PowerSeries.rescale_eq_subst, map_neg, map_one, neg_one_mul]

theorem dLogTwo_symExpVLogTwoCoeff (n : ℕ) :
    dLogTwo (symExpVLogTwoCoeff n) = if n = 0 then 0 else symExpVLogTwoCoeff (n - 1) := by
  have h := symExpVLogTwo_dLogTwo_aux 1 symExpLogTwoSeries_eq_rescale (fun d ↦ by
    simpa [symVCoeff_apply] using ((isPureOddZeta_def _).mp (isPureOddZeta_symVCoeff d)).2) n
  simpa [symExpVLogTwoCoeff_apply, symExpVLogTwoSeries_def] using h

theorem dLogTwo_symExpVLogTwoInvCoeff (n : ℕ) :
    dLogTwo (symExpVLogTwoInvCoeff n) = if n = 0 then 0 else -symExpVLogTwoInvCoeff (n - 1) := by
  have h := symExpVLogTwo_dLogTwo_aux (-1) symExpLogTwoInvSeries_eq_rescale (fun d ↦ by
    simpa [symVInvCoeff_apply] using ((isPureOddZeta_def _).mp (isPureOddZeta_symVInvCoeff d)).2) n
  simpa [symExpVLogTwoInvCoeff_apply, symExpVLogTwoInvSeries_def] using h

private lemma dLogTwo_epsSeriesFromBeta (β : ℕ → ℕ → ZetaPoly) (s : ℕ) (m : ℤ) :
    dLogTwo (epsSeriesFromBeta β s m) = epsSeriesFromBeta (fun l j ↦ dLogTwo (β l j)) s m := by
  rw [epsSeriesFromBeta_apply, epsSeriesFromBeta_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs with hn
  · rw [dLogTwo.leibniz, dLogTwo.map_algebraMap, smul_zero, add_zero, smul_eq_mul, mul_comm]
  · exact dLogTwo.map_zero

private lemma mulWSeries_neg_right {R : Type*} [CommRing R] (r : ℕ → R) (a : ℕ → ℤ → R)
    (s : ℕ) (m : ℤ) : mulWSeries r (-a) s m = -mulWSeries r a s m := by
  simp only [mulWSeries_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma dLogTwo_mulWSeries (ε : ZetaPoly) {r : ℕ → ZetaPoly}
    (hr : ∀ d, dLogTwo (r d) = if d = 0 then 0 else ε * r (d - 1))
    (a : ℕ → ℤ → ZetaPoly) (s : ℕ) (m : ℤ) :
    dLogTwo (mulWSeries r a s m) = -ε * mulWSeries r a s (m - 1) +
      mulWSeries r (fun s' m' ↦ dLogTwo (a s' m')) s m := by
  rw [mulWSeries_apply, map_sum, mulWSeries_apply, mulWSeries_apply]
  have hleib : (∑ d ∈ Finset.range (m + (s : ℤ) + 1).toNat,
      dLogTwo ((-1 : ZetaPoly) ^ d * r d * a s (m - (d : ℤ)))) =
      (∑ d ∈ Finset.range (m + (s : ℤ) + 1).toNat,
        (-1 : ZetaPoly) ^ d * dLogTwo (r d) * a s (m - (d : ℤ))) +
      (∑ d ∈ Finset.range (m + (s : ℤ) + 1).toNat,
        (-1 : ZetaPoly) ^ d * r d * dLogTwo (a s (m - (d : ℤ)))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hpow_d : dLogTwo ((-1 : ZetaPoly) ^ d) = 0 := by
      rcases neg_one_pow_eq_or ZetaPoly d with h | h <;> rw [h]
      · exact dLogTwo.map_one_eq_zero
      · rw [dLogTwo.map_neg, dLogTwo.map_one_eq_zero, neg_zero]
    rw [mul_assoc, dLogTwo.leibniz, dLogTwo.leibniz, hpow_d, smul_zero, add_zero, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]; ring
  rw [hleib]; congr 1
  cases hK : (m + (s : ℤ) + 1).toNat with
  | zero => simp [show ((m - 1) + (s : ℤ) + 1).toNat = 0 by omega]
  | succ K =>
    rw [show ((m - 1) + (s : ℤ) + 1).toNat = K by omega, Finset.sum_range_succ', Finset.mul_sum]
    simp only [hr 0, ↓reduceIte, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [hr (d + 1), pow_succ, show m - ((d : ℤ) + 1) = (m - 1) - (d : ℤ) by ring]; ring

private lemma mulWSeries_shift_right {R : Type*} [CommRing R] (r : ℕ → R) {b : ℕ → ℤ → R}
    (hb : ∀ (s : ℕ) (m : ℤ), m < -(s : ℤ) → b s m = 0) (s : ℕ) (m : ℤ) :
    mulWSeries r (fun s' m' ↦ b s' (m' - 1)) s m = mulWSeries r b s (m - 1) := by
  rw [mulWSeries_apply, mulWSeries_apply]
  cases hK : (m + (s : ℤ) + 1).toNat with
  | zero => simp [show ((m - 1) + (s : ℤ) + 1).toNat = 0 by omega]
  | succ K =>
    rw [show ((m - 1) + (s : ℤ) + 1).toNat = K by omega, Finset.sum_range_succ,
      hb s (m - (K : ℤ) - 1) (by omega), mul_zero, add_zero]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [show m - (d : ℤ) - 1 = (m - 1) - (d : ℤ) by ring]

private lemma mulWSeries_whProj_shift {R : Type*} [CommRing R] (r : ℕ → R) {b : ℕ → ℤ → R}
    (hb : ∀ (s : ℕ) (m : ℤ), m < -(s : ℤ) → b s m = 0) (s : ℕ) (m : ℤ) :
    mulWSeries r (whProj (fun s' m' ↦ b s' (m' - 1))) s m =
      mulWSeries r (whProj b) s (m - 1) -
        mulWSeries r (fun s' m' ↦ if m' = 1 then b s' 0 else 0) s m := by
  have hpt : whProj (fun s' m' ↦ b s' (m' - 1)) =
      (fun s' m' ↦ whProj b s' (m' - 1)) + -(fun s' m' ↦ if m' = 1 then b s' 0 else 0) := by
    ext s' m'; simp only [whProj_apply, Pi.add_apply, Pi.neg_apply]
    by_cases hm1 : m' = 1
    · subst hm1; simp
    · by_cases hm0 : m' ≤ 0
      · simp [hm0, show m' - 1 ≤ 0 by omega, hm1]
      · simp [hm0, show ¬ m' - 1 ≤ 0 by omega, hm1]
  rw [hpt, mulWSeries_add_right, mulWSeries_neg_right,
    mulWSeries_shift_right r (fun s' m' hm ↦ by simp [whProj_apply, hb s' m' hm]),
    ← sub_eq_add_neg]

private lemma mulWSeries_pred_s {R : Type*} [CommRing R] (r : ℕ → R) (c : ℕ → R)
    {a : ℕ → ℤ → R} (ha : ∀ (s : ℕ) (m : ℤ), m < -(s : ℤ) → a s m = 0) (s : ℕ) (m : ℤ) :
    mulWSeries r (fun s' m' ↦ if 1 ≤ s' then c s' * a (s' - 1) m' else 0) s m =
      if 1 ≤ s then c s * mulWSeries r a (s - 1) m else 0 := by
  cases s with
  | zero => simp [mulWSeries_apply]
  | succ s' =>
    rw [ite_eq_left (by omega : 1 ≤ s' + 1),
      Nat.add_sub_cancel, mulWSeries_apply, mulWSeries_apply, Finset.mul_sum]
    cases hK : (m + (s' : ℤ) + 1).toNat with
    | zero =>
      rcases (by omega : (m + ((s' + 1 : ℕ) : ℤ) + 1).toNat = 0 ∨
          (m + ((s' + 1 : ℕ) : ℤ) + 1).toNat = 1) with h | h
      · rw [h]; simp
      · rw [h]; simp [ha s' m (by omega)]
    | succ K =>
      rw [show (m + ((s' + 1 : ℕ) : ℤ) + 1).toNat = K + 2 by omega, Finset.sum_range_succ]
      simp only [show 1 ≤ s' + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
        ha s' (m - ((K + 1 : ℕ) : ℤ)) (by omega), mul_zero, add_zero]
      exact Finset.sum_congr rfl fun d _ ↦ by ring

private lemma whProj_pred_s {R : Type*} [CommRing R] (c : ℕ → R) (a : ℕ → ℤ → R)
    (s : ℕ) (m : ℤ) :
    whProj (fun s' m' ↦ if 1 ≤ s' then c s' * a (s' - 1) m' else 0) s m =
      if 1 ≤ s then c s * whProj a (s - 1) m else 0 := by
  rw [whProj_apply]; split_ifs <;> simp [whProj_apply, *]

/-- Exact action of $\partial_{\log 2}$ on $\tilde{\beta}_{\frac{1}{2}-l, l-j}$:
$\partial_{\log 2} \tilde{\beta} = -\mathrm{shiftOp}(\tilde{\beta})$ (`MTDSPCM.tex:302-307`). -/
theorem dLogTwo_symBetaTilde (l j : ℕ) :
    dLogTwo (symBetaTilde l j) = -shiftOp symBetaTilde l j := by
  set r := symExpVLogTwoCoeff; set rInv := symExpVLogTwoInvCoeff
  set a := epsSeriesFromBeta symBetaTilde
  set γ₁ : ℕ → ℕ → ZetaPoly := fun l j ↦ dLogTwo (symBetaTilde l j)
  set γ₂ : ℕ → ℕ → ZetaPoly := fun l j ↦ -shiftOp symBetaTilde l j
  set d₁ := epsSeriesFromBeta γ₁; set d₂ := epsSeriesFromBeta γ₂
  have ha0 : ∀ (s : ℕ) (m : ℤ), m < -(s : ℤ) → a s m = 0 :=
    fun _ _ h ↦ epsSeriesFromBeta_eq_zero_of_lt _ h
  have hwh_a := (satisfiesWhEqn_def _ _ _).mp satisfiesWhEqn_symBetaTilde
  have hd1_eqn (s : ℕ) (m : ℤ) :
      d₁ s m = mulWSeries r (whProj (mulWSeries rInv d₁)) s m -
        mulWSeries r (fun s' m' ↦ if m' = 1 then mulWSeries rInv a s' 0 else 0) s m := by
    have hd1_eq : d₁ s m = dLogTwo (a s m) := (dLogTwo_epsSeriesFromBeta symBetaTilde s m).symm
    have hdiff := congrArg dLogTwo (hwh_a s m)
    rw [← hd1_eq, dLogTwo_mulWSeries 1 (fun d ↦ by simpa [r] using dLogTwo_symExpVLogTwoCoeff d)]
      at hdiff
    have hrInv_d : (fun s' m' ↦ dLogTwo (whProj (mulWSeries rInv a) s' m')) =
        ((fun s' m' ↦ whProj (mulWSeries rInv a) s' (m' - 1)) +
          -(fun s' m' ↦ if m' = 1 then mulWSeries rInv a s' 0 else 0)) +
          whProj (mulWSeries rInv d₁) := by
      funext s'; funext m'; simp only [Pi.add_apply, Pi.neg_apply]
      have hwhp : dLogTwo (whProj (mulWSeries rInv a) s' m') =
          whProj (fun s'' m'' ↦ dLogTwo (mulWSeries rInv a s'' m'')) s' m' := by
        rw [whProj_apply, whProj_apply]; split_ifs <;> simp [dLogTwo.map_zero]
      rw [hwhp, whProj_apply]
      by_cases hm : m' ≤ 0
      · rw [ite_eq_left hm, dLogTwo_mulWSeries (-1)
            (fun d ↦ by simpa [rInv] using dLogTwo_symExpVLogTwoInvCoeff d)]
        have hda : ∀ s'' m'', dLogTwo (a s'' m'') = d₁ s'' m'' :=
          fun s'' m'' ↦ dLogTwo_epsSeriesFromBeta symBetaTilde s'' m''
        simp_rw [hda]
        rw [whProj_apply, ite_eq_left (by omega : m' - 1 ≤ 0),
          ite_eq_right (by omega : m' ≠ 1), whProj_apply, ite_eq_left hm]
        ring
      · rw [ite_eq_right hm, whProj_apply, whProj_apply, ite_eq_right hm, add_zero]
        by_cases hm1 : m' = 1
        · subst hm1; simp
        · rw [ite_eq_right (by omega : ¬ m' - 1 ≤ 0), ite_eq_right hm1, neg_zero, add_zero]
    rw [hrInv_d, mulWSeries_add_right, mulWSeries_add_right, mulWSeries_neg_right,
      mulWSeries_shift_right r
        (fun s' m' hm ↦ by rw [whProj_apply, mulWSeries_eq_zero_of_lt _ _ hm, ite_self]),
      ← hwh_a s (m - 1)] at hdiff
    rw [hdiff]; ring
  have hd2_eq (s : ℕ) (m : ℤ) : d₂ s m = -a s (m - 1) -
      (if 1 ≤ s then algebraMap ℚ ZetaPoly (3 / 2 - (s : ℚ)) * a (s - 1) m else 0) := by
    have hneg : d₂ s m = -epsSeriesFromBeta (shiftOp symBetaTilde) s m := by
      simp only [d₂, γ₂, epsSeriesFromBeta_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; split_ifs <;> ring
    rw [hneg, epsSeriesFromBeta_shiftOp]; ring
  have hd2_eqn (s : ℕ) (m : ℤ) :
      d₂ s m = mulWSeries r (whProj (mulWSeries rInv d₂)) s m -
        mulWSeries r (fun s' m' ↦ if m' = 1 then mulWSeries rInv a s' 0 else 0) s m := by
    let c : ℕ → ℤ → ZetaPoly := fun s' m' ↦ -a s' (m' - 1)
    let coeffE : ℕ → ZetaPoly := fun s' ↦ -algebraMap ℚ ZetaPoly (3 / 2 - (s' : ℚ))
    let e : ℕ → ℤ → ZetaPoly := fun (s' : ℕ) (m' : ℤ) ↦
      if 1 ≤ s' then coeffE s' * a (s' - 1) m' else 0
    have hd2_ce : d₂ = c + e := by
      funext s'; funext m'; simp only [Pi.add_apply, hd2_eq, c, e, coeffE]; split_ifs <;> ring
    have he_inv : mulWSeries rInv e = fun (s' : ℕ) (m' : ℤ) ↦
        if 1 ≤ s' then coeffE s' * mulWSeries rInv a (s' - 1) m' else 0 := by
      funext s'; funext m'; exact mulWSeries_pred_s rInv coeffE ha0 s' m'
    have he_wh : mulWSeries r (whProj (mulWSeries rInv e)) = e := by
      funext s'; funext m'
      rw [he_inv, show whProj (fun s'' m'' ↦ if 1 ≤ s'' then coeffE s'' *
          mulWSeries rInv a (s'' - 1) m'' else 0) = fun s'' m'' ↦ if 1 ≤ s'' then
          coeffE s'' * whProj (mulWSeries rInv a) (s'' - 1) m'' else 0 from
        funext fun s'' ↦ funext fun m'' ↦ whProj_pred_s coeffE (mulWSeries rInv a) s'' m'',
        mulWSeries_pred_s r coeffE
          (fun _ _ hm ↦ by rw [whProj_apply, mulWSeries_eq_zero_of_lt _ _ hm, ite_self]) s' m']
      split_ifs with hs
      · dsimp [e]; rw [ite_eq_left hs, ← hwh_a (s' - 1) m']
      · simp only [e, hs, ↓reduceIte]
    have hc_inv : mulWSeries rInv c = -(fun s' m' ↦ mulWSeries rInv a s' (m' - 1)) := by
      funext s'; funext m'
      rw [Pi.neg_apply, show c = -(fun s'' m'' ↦ a s'' (m'' - 1)) from rfl, mulWSeries_neg_right,
        mulWSeries_shift_right rInv ha0]; rfl
    have hc_wh : mulWSeries r (whProj (mulWSeries rInv c)) s m =
        c s m + mulWSeries r (fun s' m' ↦ if m' = 1 then mulWSeries rInv a s' 0 else 0) s m := by
      rw [hc_inv, show whProj (-(fun s' m' ↦ mulWSeries rInv a s' (m' - 1))) =
          -whProj (fun s' m' ↦ mulWSeries rInv a s' (m' - 1)) by
        funext s'; funext m'; simp only [whProj_apply, Pi.neg_apply]; split_ifs <;> simp,
        mulWSeries_neg_right,
        mulWSeries_whProj_shift r (fun _ _ hm ↦ mulWSeries_eq_zero_of_lt _ _ hm) s m,
        ← hwh_a s (m - 1)]
      dsimp [c]; ring
    have hinv_ce : mulWSeries rInv (c + e) = mulWSeries rInv c + mulWSeries rInv e :=
      funext fun s' ↦ funext fun m' ↦ mulWSeries_add_right rInv c e s' m'
    rw [hd2_ce]; change c s m + e s m = _; rw [hinv_ce,
      show whProj (mulWSeries rInv c + mulWSeries rInv e) =
        whProj (mulWSeries rInv c) + whProj (mulWSeries rInv e) by
        funext s'; funext m'; simp only [whProj_apply, Pi.add_apply]; split_ifs <;> simp,
      mulWSeries_add_right, hc_wh, congrFun (congrFun he_wh s) m]
    ring
  set δ : ℕ → ℕ → ZetaPoly := fun a b ↦ γ₁ a b - γ₂ a b
  have hδ_eqn : SatisfiesWhEqn r rInv (epsSeriesFromBeta δ) :=
    (satisfiesWhEqn_def _ _ _).mpr fun s m ↦ by
      have hsub : epsSeriesFromBeta δ = d₁ + -d₂ := by
        funext s'; funext m'; simp only [Pi.add_apply, Pi.neg_apply, δ, d₁, d₂,
          epsSeriesFromBeta_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_; split_ifs <;> ring
      have hinv_d : mulWSeries rInv (d₁ + -d₂) = mulWSeries rInv d₁ + -mulWSeries rInv d₂ :=
        funext fun s' ↦ funext fun m' ↦ by
          rw [Pi.add_apply, Pi.neg_apply, mulWSeries_add_right, mulWSeries_neg_right]; rfl
      have hwh_sub : whProj (mulWSeries rInv d₁ + -mulWSeries rInv d₂) =
          whProj (mulWSeries rInv d₁) + -whProj (mulWSeries rInv d₂) := by
        funext s'; funext m'; simp only [whProj_apply, Pi.add_apply, Pi.neg_apply]
        split_ifs <;> simp
      rw [hsub]; change d₁ s m + -d₂ s m = _
      rw [hd1_eqn s m, hd2_eqn s m, hinv_d, hwh_sub, mulWSeries_add_right, mulWSeries_neg_right]
      ring
  have hrr : PowerSeries.mk r * PowerSeries.mk rInv = 1 := by
    rw [show PowerSeries.mk r = symExpVLogTwoSeries by ext n; simp [r],
      show PowerSeries.mk rInv = symExpVLogTwoInvSeries by ext n; simp [rInv]]
    exact symExpVLogTwoSeries_mul_symExpVLogTwoInvSeries
  have hsys := (whEqn_iff_whSystem hrr δ).mp hδ_eqn
  have hδ0 : ∀ k, δ 0 k = 0 := fun k ↦ by
    dsimp [δ, γ₁, γ₂]; cases k with
    | zero => simp [symBetaTilde_zero_zero, dLogTwo.map_one_eq_zero]
    | succ k' =>
      rw [symBetaTilde_zero_succ, dLogTwo.map_zero, zero_sub, neg_neg, shiftOp_apply]
      cases k' <;> simp [symBetaTilde_zero_zero, symBetaTilde_zero_succ]
  have hmain : ∀ N a b, a + b = N → δ a b = 0 := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro a b hab; cases a with
      | zero => exact hδ0 b
      | succ a' =>
        set M := a' + b
        have hvec : (whMatrix M).map (algebraMap ℚ ZetaPoly) *ᵥ
            (fun k : Fin (M + 1) ↦ δ (M + 1 - k.1) k.1) = 0 := by
          ext s; have hsN : s.1 ≤ M := Nat.lt_succ_iff.mp s.2
          have hrow : ((whMatrix M).map (algebraMap ℚ ZetaPoly) *ᵥ
              fun k : Fin (M + 1) ↦ δ (M + 1 - k.1) k.1) s =
              ∑ k : Fin (s.1 + 1),
                algebraMap ℚ ZetaPoly (whMatrix M s ⟨k.1, by omega⟩) * δ (M + 1 - k.1) k.1 := by
            rw [Matrix.mulVec, _root_.dotProduct, Finset.sum_fin_eq_sum_range,
              show Finset.range (M + 1) = Finset.range ((s.1 + 1) + (M - s.1)) by
                congr 1; omega, Finset.sum_range_add]
            have htail : (∑ k ∈ Finset.range (M - s.1), if h : s.1 + 1 + k < M + 1 then
                (whMatrix M).map (algebraMap ℚ ZetaPoly) s ⟨s.1 + 1 + k, h⟩ *
                  δ (M + 1 - (s.1 + 1 + k)) (s.1 + 1 + k) else 0) = 0 :=
              Finset.sum_eq_zero fun k hk ↦ by
                have hklt : s.1 + 1 + k < M + 1 := by have := Finset.mem_range.mp hk; omega
                split_ifs
                rw [Matrix.map_apply, whMatrix_apply_of_gt (show s.1 < s.1 + 1 + k by omega),
                  map_zero, zero_mul]
            rw [htail, add_zero]
            conv_rhs => rw [Finset.sum_fin_eq_sum_range]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hklt := Finset.mem_range.mp hk
            simp [hklt, show k < M + 1 by omega]
          rw [hrow, hsys M s, whRHSWith_congr r rInv (β₂ := 0)
            (fun u v huv ↦ ih (u + v) (by omega) u v rfl)]
          simp [whRHSWith_apply]
        have hmul := congrArg ((whMatrixInv M).map (algebraMap ℚ ZetaPoly) *ᵥ ·) hvec
        rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, whMatrixInv_mul_whMatrix,
          Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
        have h0 := congrFun hmul ⟨b, by omega⟩; dsimp only at h0
        rwa [show M + 1 - b = a' + 1 by omega] at h0
  exact sub_eq_zero.mp (hmain (l + j) l j rfl)

/-- `\eqref{log2der}` (`MTDSPCM.tex:305`): $\partial_{\log 2} \beta_{-\frac{1}{2}, -j} =
(j - 1)\beta_{-\frac{1}{2}, 1-j}$. -/
theorem dLogTwo_symBeta_one_succ (j : ℕ) :
    dLogTwo (symBeta 1 (j + 1)) = ((j : ℚ) - 1) • symBeta 1 j := by
  rw [symBeta_one_eq_symBetaTilde, symBeta_one_eq_symBetaTilde, dLogTwo_symBetaTilde, shiftOp_apply]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, symBetaTilde_zero_succ, mul_zero, zero_add,
    Nat.add_sub_cancel, Algebra.smul_def]
  push_cast; ring

theorem dLogTwo_symBeta_one_zero : dLogTwo (symBeta 1 0) = -1 := by
  rw [symBeta_one_eq_symBetaTilde, dLogTwo_symBetaTilde, shiftOp_apply]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, symBetaTilde_zero_zero, mul_one,
    MvPolynomial.algebraMap_eq]
  norm_num

private lemma eq_zero_of_dLogTwo_eq_zero_of_killLogTwo_eq_zero {p : ZetaPoly}
    (hd : dLogTwo p = 0) (hk : killLogTwo p = 0) : p = 0 := by
  have hfree : IsLogTwoFree p := by
    rw [isLogTwoFree_def]; by_contra hne
    have hpos : 0 < MvPolynomial.degreeOf .logTwo p := Nat.pos_of_ne_zero hne
    rw [MvPolynomial.degreeOf_eq_sup] at hpos
    obtain ⟨m, hm, hm0⟩ : ∃ m ∈ p.support, 0 < m .logTwo := by
      by_contra hnone; push Not at hnone
      have : p.support.sup (fun m ↦ m .logTwo) ≤ 0 := Finset.sup_le hnone
      omega
    set m' : ZetaVar →₀ ℕ := m - Finsupp.single .logTwo 1
    have hadd : m' + Finsupp.single .logTwo 1 = m := by
      ext v; rcases eq_or_ne v .logTwo with rfl | hv
      · simp [m']; omega
      · simp [m', hv]
    have hcoeff := congrArg (fun q : ZetaPoly ↦ q.coeff m') hd
    rw [dLogTwo_apply, MvPolynomial.coeff_pderiv, hadd, AddMonoidAlgebra.coeff_zero] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp hm)
      (mul_eq_zero.mp hcoeff |>.resolve_right (by positivity))
  rw [← killLogTwo_eq_self_of_isLogTwoFree hfree, hk]

private lemma symVCoeff_one_zero : symVCoeff 1 = 0 := by
  rw [symVCoeff_apply, symVSeries_def, PowerSeries.coeff_completeBellSeries]
  simp [symVLogSeq_apply, Combinatorics.completeBellPoly_succ_eq_sum_choose]

private lemma symVCoeff_two_zero : symVCoeff 2 = 0 := by
  rw [symVCoeff_apply, symVSeries_def, PowerSeries.coeff_completeBellSeries,
    Combinatorics.completeBellPoly_succ_eq_sum_choose, Finset.sum_range_succ, Finset.sum_range_one]
  simp [symVLogSeq_apply, show ¬ Odd 2 by decide]

private lemma symBetaV_one_zero : symBetaV 1 0 = 0 := by
  rw [symBetaV_apply, whBetaWith_succ]; refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hs0 : s = 0 := Fin.ext (by have := s.2; omega)
  subst hs0; rw [whRHSWith_apply, mul_eq_zero]; right
  refine Finset.sum_eq_zero fun h hh ↦ Finset.sum_eq_zero fun p _ ↦ ?_
  have hh0 : h = 0 := by have := Finset.mem_range.mp hh; omega
  rw [hh0, show (0 + (0 + 0) - ((0 : Fin (0 + 0 + 1)) : ℕ) + 1) = 1 by rfl, symVCoeff_one_zero]
  simp

private lemma symBetaV_one_one : symBetaV 1 1 = 0 := by
  rw [symBetaV_apply, whBetaWith_succ]; refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hs1 : s.1 ≤ 1 := Nat.lt_succ_iff.mp s.2
  rw [whRHSWith_apply, mul_eq_zero]; right
  refine Finset.sum_eq_zero fun h hh ↦ Finset.sum_eq_zero fun p hp ↦ ?_
  have hhs := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  obtain ⟨hhp, hps⟩ := Finset.mem_Icc.mp hp
  rcases (by omega : h + (0 + 1) - s.1 + 1 = 1 ∨ h + (0 + 1) - s.1 + 1 = 2) with h1 | h2
  · rw [h1, symVCoeff_one_zero]; simp
  · rw [h2, symVCoeff_two_zero]; simp

theorem symBeta_one_zero : symBeta 1 0 = -symLogTwo := by
  refine eq_of_sub_eq_zero (eq_zero_of_dLogTwo_eq_zero_of_killLogTwo_eq_zero ?_ ?_)
  · rw [dLogTwo.map_sub, dLogTwo_symBeta_one_zero, dLogTwo.map_neg, dLogTwo_symLogTwo, sub_self]
  · rw [map_sub, symBeta_one_eq_symBetaTilde, killLogTwo_symBetaTilde, symBetaV_one_zero,
      map_neg, killLogTwo_symLogTwo, neg_zero, sub_self]

theorem symBeta_one_one : symBeta 1 1 = (1 / 2 : ℚ) • symLogTwo ^ 2 := by
  refine eq_of_sub_eq_zero (eq_zero_of_dLogTwo_eq_zero_of_killLogTwo_eq_zero ?_ ?_)
  · rw [dLogTwo.map_sub, dLogTwo_symBeta_one_succ 0, Nat.cast_zero, zero_sub, symBeta_one_zero,
      dLogTwo.map_smul, dLogTwo_pow_symLogTwo 1, pow_one]
    have h2 : algebraMap ℚ ZetaPoly (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ ZetaPoly) 2, ← map_mul]; norm_num
    simp_rw [Algebra.smul_def]; push_cast; linear_combination -symLogTwo * h2
  · rw [map_sub, symBeta_one_eq_symBetaTilde, killLogTwo_symBetaTilde, symBetaV_one_one,
      Algebra.smul_def, map_mul, map_pow, killLogTwo_symLogTwo, zero_pow two_ne_zero, mul_zero,
      sub_zero]

private lemma succ_mul_choose_eq' (j m : ℕ) :
    (j + 1).choose (m + 1) * (m + 1) = (j + 1) * j.choose m := by
  have h := Nat.add_one_mul_choose_eq j m; omega

theorem symBeta_one_add_two_eq_sum (j : ℕ) :
    symBeta 1 (j + 2) = ∑ m ∈ Finset.range (j + 1),
      algebraMap ℚ ZetaPoly ((j.choose m : ℚ)) * symLogTwo ^ m * symBetaV 1 (j + 2 - m) := by
  induction j with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      map_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
    refine eq_of_sub_eq_zero (eq_zero_of_dLogTwo_eq_zero_of_killLogTwo_eq_zero ?_ ?_)
    · rw [dLogTwo.map_sub, dLogTwo_symBeta_one_succ 1, Nat.cast_one, sub_self, zero_smul,
        dLogTwo_eq_zero_of_isLogTwoFree ((isPureOddZeta_def _).mp (isPureOddZeta_symBetaV 1 2)).2,
        sub_zero]
    · rw [map_sub, symBeta_one_eq_symBetaTilde, killLogTwo_symBetaTilde,
        killLogTwo_eq_self_of_isLogTwoFree
          ((isPureOddZeta_def _).mp (isPureOddZeta_symBetaV 1 2)).2, sub_self]
  | succ j ih =>
    have hderiv : dLogTwo (∑ m ∈ Finset.range (j + 2),
        algebraMap ℚ ZetaPoly ((j + 1).choose m : ℚ) * symLogTwo ^ m *
          symBetaV 1 (j + 3 - m)) =
        ∑ m ∈ Finset.range (j + 1), algebraMap ℚ ZetaPoly ((j + 1).choose (m + 1) : ℚ) *
          ((m + 1 : ℕ) : ZetaPoly) * symLogTwo ^ m * symBetaV 1 (j + 2 - m) := by
      rw [map_sum, Finset.sum_range_succ', pow_zero, mul_one, dLogTwo.leibniz,
        dLogTwo.map_algebraMap, smul_zero, add_zero, smul_eq_mul,
        dLogTwo_eq_zero_of_isLogTwoFree ((isPureOddZeta_def _).mp (isPureOddZeta_symBetaV 1 _)).2,
        mul_zero, add_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [dLogTwo.leibniz, dLogTwo_eq_zero_of_isLogTwoFree ((isPureOddZeta_def _).mp
          (isPureOddZeta_symBetaV 1 _)).2, smul_zero, zero_add, smul_eq_mul, dLogTwo.leibniz,
        dLogTwo.map_algebraMap, smul_zero, add_zero, smul_eq_mul, dLogTwo_pow_symLogTwo,
        show j + 3 - (m + 1) = j + 2 - m by omega]
      ring
    refine eq_of_sub_eq_zero (eq_zero_of_dLogTwo_eq_zero_of_killLogTwo_eq_zero ?_ ?_)
    · rw [dLogTwo.map_sub, dLogTwo_symBeta_one_succ (j + 2), ih,
        show j + 1 + 2 = j + 3 by omega, hderiv, Algebra.smul_def, Finset.mul_sum]
      refine sub_eq_zero.mpr (Finset.sum_congr rfl fun m _ ↦ ?_)
      rw [show (((j + 2 : ℕ) : ℚ) - 1) = ((j + 1 : ℕ) : ℚ) by push_cast; ring,
        show ((m + 1 : ℕ) : ZetaPoly) = algebraMap ℚ ZetaPoly ((m + 1 : ℕ) : ℚ) by norm_cast]
      calc algebraMap ℚ ZetaPoly ((j + 1 : ℕ) : ℚ) *
            (algebraMap ℚ ZetaPoly (j.choose m : ℚ) * symLogTwo ^ m * symBetaV 1 (j + 2 - m))
          = algebraMap ℚ ZetaPoly (((j + 1) * j.choose m : ℕ) : ℚ) *
              symLogTwo ^ m * symBetaV 1 (j + 2 - m) := by push_cast; ring
        _ = algebraMap ℚ ZetaPoly (((j + 1).choose (m + 1) * (m + 1) : ℕ) : ℚ) *
              symLogTwo ^ m * symBetaV 1 (j + 2 - m) := by rw [← succ_mul_choose_eq']
        _ = _ := by push_cast; ring
    · rw [map_sub, symBeta_one_eq_symBetaTilde, killLogTwo_symBetaTilde, map_sum,
        Finset.sum_range_succ', pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, map_one,
        one_mul, Nat.sub_zero,
        killLogTwo_eq_self_of_isLogTwoFree
          ((isPureOddZeta_def _).mp (isPureOddZeta_symBetaV 1 _)).2]
      have htail : (∑ m ∈ Finset.range (j + 1), killLogTwo
          (algebraMap ℚ ZetaPoly ((j + 1).choose (m + 1) : ℚ) * symLogTwo ^ (m + 1) *
            symBetaV 1 (j + 1 + 2 - (m + 1)))) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by simp [pow_succ]
      rw [htail, zero_add, show j + 1 + 2 = j + 3 by omega, sub_self]

theorem whBeta_one_add_two_eq_sum (j : ℕ) :
    whBeta 1 (j + 2) = ∑ m ∈ Finset.range (j + 1),
      (j.choose m : ℝ) * (Real.log 2) ^ m * whBetaV 1 (j + 2 - m) := by
  have h := congrArg zetaEval (symBeta_one_add_two_eq_sum j)
  rw [← whBeta_apply, map_sum] at h
  rw [h]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, map_mul, zetaEval_algebraMap, map_pow, zetaEval_symLogTwo, ← whBetaV_apply]
  push_cast; rfl

/-- Generating power series $1 + 2 \sum_{j=0}^\infty \beta_{1, j} X^{j+1}$ for the vacuum
energy expansion (`MTDSPCM.tex:169, 314`). -/
noncomputable def energyLargeBSeries {R : Type*} [CommRing R] (β : ℕ → ℕ → R) : R⟦X⟧ :=
  1 + 2 • (PowerSeries.X * PowerSeries.mk fun j ↦ β 1 j)

theorem energyLargeBSeries_def {R : Type*} [CommRing R] (β : ℕ → ℕ → R) :
    energyLargeBSeries β = 1 + 2 • (PowerSeries.X * PowerSeries.mk fun j ↦ β 1 j) := by rfl

@[simp] theorem coeff_energyLargeBSeries_zero {R : Type*} [CommRing R] (β : ℕ → ℕ → R) :
    (energyLargeBSeries β).coeff 0 = 1 := by simp [energyLargeBSeries_def]

@[simp] theorem coeff_energyLargeBSeries_succ {R : Type*} [CommRing R] (β : ℕ → ℕ → R)
    (j : ℕ) : (energyLargeBSeries β).coeff (j + 1) = 2 * β 1 j := by
  simp [energyLargeBSeries_def, two_mul]

private lemma invOfUnit_one_sub_pow {R : Type*} [CommRing R] (c : R) (k : ℕ) :
    (PowerSeries.invOfUnit (1 - c • PowerSeries.X : R⟦X⟧) 1) ^ (k + 1) =
      PowerSeries.mk fun m ↦ ((k + m).choose k : R) * c ^ m := by
  have h1 : PowerSeries.rescale c
      ((PowerSeries.mk fun m ↦ ((k + m).choose k : R)) * (1 - PowerSeries.X) ^ (k + 1)) = 1 := by
    rw [PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one, map_one]
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_X,
    show PowerSeries.C c * PowerSeries.X = c • PowerSeries.X from (Algebra.smul_def c _).symm,
    PowerSeries.rescale_mk] at h1
  have hpow : (1 - c • PowerSeries.X : R⟦X⟧) ^ (k + 1) *
      (PowerSeries.invOfUnit (1 - c • PowerSeries.X : R⟦X⟧) 1) ^ (k + 1) = 1 := by
    rw [← mul_pow, PowerSeries.mul_invOfUnit _ 1 (by simp), one_pow]
  calc (PowerSeries.invOfUnit (1 - c • PowerSeries.X : R⟦X⟧) 1) ^ (k + 1)
      = ((PowerSeries.mk fun m ↦ c ^ m * ((k + m).choose k : R)) *
          (1 - c • PowerSeries.X : R⟦X⟧) ^ (k + 1)) *
          (PowerSeries.invOfUnit (1 - c • PowerSeries.X : R⟦X⟧) 1) ^ (k + 1) := by
        rw [h1, one_mul]
    _ = PowerSeries.mk fun m ↦ ((k + m).choose k : R) * c ^ m := by
        rw [mul_assoc, hpow, mul_one]; ext m; simp [mul_comm]

private lemma energyLargeBSeries_subst_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (c : R) (β βV : ℕ → ℕ → R)
    (h0 : β 1 0 = -c) (h1 : β 1 1 = algebraMap ℚ R (1 / 2) * c ^ 2)
    (hV0 : βV 1 0 = 0) (hV1 : βV 1 1 = 0)
    (hsum : ∀ j : ℕ, β 1 (j + 2) = ∑ m ∈ Finset.range (j + 1),
      algebraMap ℚ R (j.choose m : ℚ) * c ^ m * βV 1 (j + 2 - m)) :
    (1 + c • PowerSeries.X) ^ 2 *
      ((energyLargeBSeries β).subst
        (PowerSeries.X * PowerSeries.invOfUnit (1 + c • PowerSeries.X) 1) : R⟦X⟧) =
      energyLargeBSeries βV := by
  set u : R⟦X⟧ := 1 + c • PowerSeries.X
  set uInv : R⟦X⟧ := PowerSeries.invOfUnit u 1
  set y : R⟦X⟧ := PowerSeries.X * uInv
  have hu_mul : u * uInv = 1 := PowerSeries.mul_invOfUnit u 1 (by simp [u])
  have hy0 : y.constantCoeff = 0 := by simp [y]
  have hy : PowerSeries.HasSubst y := PowerSeries.HasSubst.of_constantCoeff_zero' hy0
  have h1cy : 1 - c • y = uInv := by
    have hmul : u * (1 - c • y) = 1 := by
      calc u * (1 - c • y) = u - c • (PowerSeries.X * (u * uInv)) := by
            rw [mul_sub, mul_one, mul_smul_comm]; dsimp [y]
            rw [← mul_assoc, mul_comm u PowerSeries.X, mul_assoc]
        _ = 1 := by rw [hu_mul, mul_one]; dsimp [u]; abel
    calc 1 - c • y = (uInv * u) * (1 - c • y) := by rw [mul_comm uInv u, hu_mul, one_mul]
      _ = uInv * (u * (1 - c • y)) := mul_assoc _ _ _
      _ = uInv := by rw [hmul, mul_one]
  have hinv_subst : ((PowerSeries.invOfUnit (1 - c • PowerSeries.X : R⟦X⟧) 1).subst y : R⟦X⟧) =
      u := by
    have hsub := congrArg (PowerSeries.subst y)
      (PowerSeries.mul_invOfUnit (1 - c • PowerSeries.X : R⟦X⟧) 1 (by simp))
    rw [← PowerSeries.coe_substAlgHom hy, map_mul, map_sub, map_one, map_smul,
      PowerSeries.coe_substAlgHom hy, PowerSeries.subst_X hy, h1cy] at hsub
    have hmul := congrArg (u * ·) hsub
    rwa [← mul_assoc, hu_mul, one_mul, mul_one] at hmul
  let F : R⟦X⟧ := PowerSeries.mk fun j ↦ β 1 (j + 2)
  let G : R⟦X⟧ := PowerSeries.mk fun j ↦ βV 1 (j + 2)
  have hX3_coeff (H : R⟦X⟧) (d : ℕ) :
      (PowerSeries.X ^ 3 * H).coeff d = if 3 ≤ d then H.coeff (d - 3) else 0 := by
    split_ifs with hd <;> simp [PowerSeries.coeff_X_pow_mul', hd]
  have hsq : ((1 - c • PowerSeries.X : R⟦X⟧) ^ 2) =
      1 - PowerSeries.C (2 * c) * PowerSeries.X + PowerSeries.C (c ^ 2) * PowerSeries.X ^ 2 := by
    rw [sub_sq, show c • PowerSeries.X = PowerSeries.C c * PowerSeries.X by
      ext d; simp [Algebra.smul_def], mul_pow, ← map_pow,
      show (2 : R⟦X⟧) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      mul_one, ← mul_assoc (PowerSeries.C 2), ← map_mul]
    ring
  have hdecomp : energyLargeBSeries β =
      (1 - c • PowerSeries.X) ^ 2 + 2 • (PowerSeries.X ^ 3 * F) := by
    have hhalf : (2 : R) * algebraMap ℚ R (2⁻¹) = 1 := by
      rw [show (2 : R) = algebraMap ℚ R 2 from (map_ofNat (algebraMap ℚ R) 2).symm,
        ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
    ext n; rcases n with _ | _ | _ | k
    · simp [hsq]
    · simp [-map_pow, h0, hsq, hX3_coeff]
    · simp only [zero_add, Nat.reduceAdd, coeff_energyLargeBSeries_succ, h1, one_div, hsq,
        map_mul, nsmul_eq_mul, Nat.cast_ofNat, map_add, map_sub, PowerSeries.coeff_one,
        OfNat.ofNat_ne_zero, ↓reduceIte, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C,
        PowerSeries.coeff_succ_C, zero_mul, sub_self, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow, mul_one, PowerSeries.coeff_ofNat_mul, hX3_coeff,
        Nat.reduceLeDiff, mul_zero, add_zero]
      rw [← mul_assoc, hhalf, one_mul]
    · simp [-map_pow, hsq, hX3_coeff, F, two_mul]
  have hdecompV : energyLargeBSeries βV = 1 + 2 • (PowerSeries.X ^ 3 * G) := by
    ext n; rcases n with _ | _ | _ | k
    · simp
    · simp [hV0, hX3_coeff]
    · simp [hV1, hX3_coeff]
    · simp [G, hX3_coeff, two_mul]
  have hF_subst : (F.subst y : R⟦X⟧) = u * G := by
    ext n
    let S : ℕ → R⟦X⟧ := fun k ↦
      PowerSeries.X ^ k * (PowerSeries.invOfUnit (1 - c • PowerSeries.X : R⟦X⟧) 1) ^ (k + 1)
    let Ftrunc : R⟦X⟧ := ∑ k ∈ Finset.range (n + 1), PowerSeries.C (βV 1 (k + 2)) * S k
    have hcoeff_Sk (k j : ℕ) : (S k).coeff j =
        if k ≤ j then (j.choose k : R) * c ^ (j - k) else 0 := by
      dsimp [S]; rw [PowerSeries.coeff_X_pow_mul', invOfUnit_one_sub_pow]
      split_ifs with hkj
      · rw [PowerSeries.coeff_mk, show k + (j - k) = j by omega]
      · rfl
    have hagree : ∀ j ≤ n, F.coeff j = Ftrunc.coeff j := fun j hj ↦ by
      simp only [F, PowerSeries.coeff_mk, Ftrunc, map_sum, PowerSeries.coeff_C_mul, hcoeff_Sk]
      rw [hsum j, ← Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ n + 1))
        (fun k _ hk ↦ by
          simp [show ¬ k ≤ j by intro hle; exact hk (Finset.mem_range.mpr (by omega))])]
      rw [← Finset.sum_range_reflect (fun k ↦ βV 1 (k + 2) *
          if k ≤ j then (j.choose k : R) * c ^ (j - k) else 0) (j + 1)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp only [show j + 1 - 1 - m = j - m by omega, Nat.sub_le, ↓reduceIte,
        show j - (j - m) = m by omega, show j + 2 - m = (j - m) + 2 by omega,
        Nat.choose_symm hmj, map_natCast]; ring
    have hF_trunc : PowerSeries.coeff n (F.subst y : R⟦X⟧) =
        PowerSeries.coeff n (Ftrunc.subst y : R⟦X⟧) := by
      rw [PowerSeries.coeff_subst_eq_sum_range F hy0 n,
        PowerSeries.coeff_subst_eq_sum_range Ftrunc hy0 n]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [hagree k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    have hSk_subst (k : ℕ) : ((S k).subst y : R⟦X⟧) = PowerSeries.X ^ k * u := by
      dsimp [S]; rw [PowerSeries.subst_mul hy, PowerSeries.subst_pow hy, PowerSeries.subst_X hy,
        PowerSeries.subst_pow hy, hinv_subst, show y = PowerSeries.X * uInv from rfl, mul_pow,
        pow_succ, mul_assoc, ← mul_assoc (uInv ^ k), ← mul_pow, mul_comm uInv u, hu_mul, one_pow,
        one_mul]
    rw [hF_trunc]
    have htrunc_subst : (Ftrunc.subst y : R⟦X⟧) =
        u * ∑ k ∈ Finset.range (n + 1), PowerSeries.C (βV 1 (k + 2)) * PowerSeries.X ^ k := by
      dsimp [Ftrunc]; rw [← PowerSeries.coe_substAlgHom hy, map_sum]
      simp_rw [map_mul, PowerSeries.coe_substAlgHom hy, PowerSeries.subst_C, hSk_subst]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by
        change PowerSeries.C (βV 1 (k + 2)) * (PowerSeries.X ^ k * u) = _; ring
    rw [htrunc_subst, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxsum := Finset.mem_antidiagonal.mp hx; congr 1
    simp only [map_sum, PowerSeries.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single x.2 (fun k _ hkx ↦ by simp [hkx.symm])
      (fun hx2 ↦ absurd (Finset.mem_range.mpr (by omega)) hx2),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), PowerSeries.coeff_mk]
  rw [hdecomp, hdecompV, ← PowerSeries.coe_substAlgHom hy, map_add, map_pow, map_sub, map_one,
    map_smul, map_nsmul, map_mul, map_pow, PowerSeries.coe_substAlgHom hy, PowerSeries.subst_X hy,
    h1cy, hF_subst, mul_add, ← mul_pow, hu_mul, one_pow, mul_smul_comm]
  congr 1; congr 1
  calc u ^ 2 * (y ^ 3 * (u * G))
      = (u * uInv) ^ 3 * (PowerSeries.X ^ 3 * G) := by dsimp [y]; ring
    _ = PowerSeries.X ^ 3 * G := by rw [hu_mul, one_pow, one_mul]

/-- Exact formal power series shift identity in `ZetaPoly⟦X⟧` (`MTDSPCM.tex:312-315`). -/
theorem energyLargeBSeries_symBeta_subst :
    (1 + symLogTwo • PowerSeries.X) ^ 2 *
      ((energyLargeBSeries symBeta).subst
        (PowerSeries.X * PowerSeries.invOfUnit (1 + symLogTwo • PowerSeries.X) 1) : ZetaPoly⟦X⟧) =
      energyLargeBSeries symBetaV :=
  energyLargeBSeries_subst_eq symLogTwo symBeta symBetaV symBeta_one_zero
    (by rw [symBeta_one_one, Algebra.smul_def]) symBetaV_one_zero symBetaV_one_one
    symBeta_one_add_two_eq_sum

/-- Exact formal power series shift identity in `ℝ⟦X⟧` (`MTDSPCM.tex:312-315`). -/
theorem energyLargeBSeries_whBeta_subst :
    (1 + Real.log 2 • PowerSeries.X) ^ 2 *
      ((energyLargeBSeries whBeta).subst
        (PowerSeries.X * PowerSeries.invOfUnit (1 + Real.log 2 • PowerSeries.X) 1) : ℝ⟦X⟧) =
      energyLargeBSeries whBetaV := by
  have hw0 : whBeta 1 0 = -Real.log 2 := by
    rw [whBeta_apply, symBeta_one_zero, map_neg, zetaEval_symLogTwo]
  have hw1 : whBeta 1 1 = algebraMap ℚ ℝ (1 / 2) * (Real.log 2) ^ 2 := by
    rw [whBeta_apply, symBeta_one_one, Algebra.smul_def, map_mul, map_pow, zetaEval_algebraMap,
      zetaEval_symLogTwo]; rfl
  have hwV0 : whBetaV 1 0 = 0 := by rw [whBetaV_apply, symBetaV_one_zero, map_zero]
  have hwV1 : whBetaV 1 1 = 0 := by rw [whBetaV_apply, symBetaV_one_one, map_zero]
  exact energyLargeBSeries_subst_eq (Real.log 2) whBeta whBetaV hw0 hw1 hwV0 hwV1
    (fun j ↦ by simpa using whBeta_one_add_two_eq_sum j)

/-- Energy-sector uniform transcendentality for $\beta^V_{-\frac{1}{2}, 1-j}$:
$w(\beta^V_{-\frac{1}{2}, 1-j}) = j + 1$ (`MTDSPCM.tex:314`). -/
theorem isWeightedHomogeneous_symBetaV_energy (j : ℕ) :
    MvPolynomial.IsWeightedHomogeneous zetaWeight (symBetaV 1 j) (j + 1) := by
  simpa [Nat.add_comm] using isWeightedHomogeneous_symBetaV 1 j

theorem isPureOddZeta_symBetaV_energy (j : ℕ) : IsPureOddZeta (symBetaV 1 j) :=
  isPureOddZeta_symBetaV 1 j

theorem whBetaV_energy_mem_oddZetaSubring (j : ℕ) : whBetaV 1 j ∈ oddZetaSubring :=
  whBetaV_mem_oddZetaSubring 1 j

/-- Truncated shifted large-$\bar b$ vacuum energy expansion in $\mathbb{Q}[\zeta(3), \zeta(5),
\ldots]$ (`MTDSPCM.tex:314`). -/
noncomputable def energyVPartialSum (bBar : ℝ) (N : ℕ) : ℝ :=
  bBar ^ 2 / (8 * Real.pi ^ 2) *
    (1 + 2 * ∑ j ∈ Finset.range N, whBetaV 1 j * bBar ^ (-(j : ℤ) - 1))

theorem energyVPartialSum_def : energyVPartialSum = fun (bBar : ℝ) (N : ℕ) ↦
    bBar ^ 2 / (8 * Real.pi ^ 2) *
      (1 + 2 * ∑ j ∈ Finset.range N, whBetaV 1 j * bBar ^ (-(j : ℤ) - 1)) := by rfl

@[simp] theorem energyVPartialSum_apply (bBar : ℝ) (N : ℕ) : energyVPartialSum bBar N =
    bBar ^ 2 / (8 * Real.pi ^ 2) *
      (1 + 2 * ∑ j ∈ Finset.range N, whBetaV 1 j * bBar ^ (-(j : ℤ) - 1)) := by rfl

private lemma exists_poly_factor_energy_diff (N : ℕ) :
    ∃ K : Polynomial ℝ, ∀ bBar : ℝ, 0 < bBar → bBar + Real.log 2 ≠ 0 →
      (1 + Real.log 2 * bBar⁻¹) ^ N *
        ((8 * Real.pi ^ 2 / bBar ^ 2) *
          (energyPartialSum (bBar + Real.log 2) N - energyVPartialSum bBar N)) =
      (bBar⁻¹) ^ (N + 1) * K.eval (bBar⁻¹) := by
  set c : ℝ := Real.log 2
  set F : ℝ⟦X⟧ := energyLargeBSeries whBeta; set G : ℝ⟦X⟧ := energyLargeBSeries whBetaV
  set P : Polynomial ℝ := PowerSeries.trunc (N + 1) F
  set Q : Polynomial ℝ := PowerSeries.trunc (N + 1) G
  set H : Polynomial ℝ :=
    (1 + Polynomial.C c * Polynomial.X) ^ 2 *
      (∑ n ∈ Finset.range (N + 1),
        Polynomial.C (F.coeff n) * Polynomial.X ^ n *
          (1 + Polynomial.C c * Polynomial.X) ^ (N - n)) -
    (1 + Polynomial.C c * Polynomial.X) ^ N * Q
  have hHdvd : Polynomial.X ^ (N + 1) ∣ H := by
    rw [Polynomial.X_pow_dvd_iff]; intro d hd
    rw [← Polynomial.coeff_coe H d]
    set u : ℝ⟦X⟧ := 1 + c • PowerSeries.X
    set uInv : ℝ⟦X⟧ := PowerSeries.invOfUnit u 1
    set y : ℝ⟦X⟧ := PowerSeries.X * uInv
    have hu_mul : u * uInv = 1 := PowerSeries.mul_invOfUnit u 1 (by simp [u])
    have hy0 : y.constantCoeff = 0 := by simp [y]
    have hy : PowerSeries.HasSubst y := PowerSeries.HasSubst.of_constantCoeff_zero' hy0
    have hH_ps : (H : ℝ⟦X⟧) = u ^ N * (u ^ 2 * ((P : ℝ⟦X⟧).subst y : ℝ⟦X⟧) - (Q : ℝ⟦X⟧)) := by
      have hP_ps : (P : ℝ⟦X⟧) = ∑ n ∈ Finset.range (N + 1),
          PowerSeries.C (F.coeff n) * PowerSeries.X ^ n := by
        ext k; simp only [Polynomial.coeff_coe, P, PowerSeries.coeff_trunc, map_sum,
          PowerSeries.coeff_C_mul_X_pow]
        split_ifs with hk
        · rw [Finset.sum_eq_single k (fun n _ hnk ↦ by simp [hnk.symm])
            (fun hk' ↦ absurd (Finset.mem_range.mpr hk) hk'),
            ite_eq_left (rfl : k = k)]
        · symm; refine Finset.sum_eq_zero fun n hn ↦ ?_
          have := Finset.mem_range.mp hn; rw [ite_eq_right (by omega : k ≠ n)]
      have hP_subst : ((P : ℝ⟦X⟧).subst y : ℝ⟦X⟧) =
          ∑ n ∈ Finset.range (N + 1), PowerSeries.C (F.coeff n) * y ^ n := by
        rw [hP_ps, ← PowerSeries.coe_substAlgHom hy, map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [map_mul, map_pow, PowerSeries.coe_substAlgHom hy, PowerSeries.subst_C,
          PowerSeries.subst_X hy]; rfl
      have hsum_eq : u ^ N * ((P : ℝ⟦X⟧).subst y : ℝ⟦X⟧) =
          ∑ n ∈ Finset.range (N + 1),
            PowerSeries.C (F.coeff n) * PowerSeries.X ^ n * u ^ (N - n) := by
        rw [hP_subst, Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        calc u ^ N * (PowerSeries.C (F.coeff n) * (PowerSeries.X * uInv) ^ n)
            = PowerSeries.C (F.coeff n) * PowerSeries.X ^ n * u ^ (N - n) * (u * uInv) ^ n := by
              rw [show u ^ N = u ^ (N - n) * u ^ n by rw [← pow_add, Nat.sub_add_cancel hnN],
                mul_pow, mul_pow]; ring
          _ = PowerSeries.C (F.coeff n) * PowerSeries.X ^ n * u ^ (N - n) := by
              rw [hu_mul, one_pow, mul_one]
      have hcoe_eq : (1 + PowerSeries.C c * PowerSeries.X : ℝ⟦X⟧) = u := by
        simp [u, Algebra.smul_def]
      rw [show H = (1 + Polynomial.C c * Polynomial.X) ^ 2 *
          (∑ n ∈ Finset.range (N + 1), Polynomial.C (F.coeff n) * Polynomial.X ^ n *
            (1 + Polynomial.C c * Polynomial.X) ^ (N - n)) -
          (1 + Polynomial.C c * Polynomial.X) ^ N * Q from rfl,
        ← Polynomial.coeToPowerSeries.ringHom_apply]
      simp only [map_sub, map_mul, map_pow, map_add, map_one, map_sum,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
      rw [hcoe_eq, ← hsum_eq]; ring
    have hFP : PowerSeries.X ^ (N + 1) ∣ F - (P : ℝ⟦X⟧) := by
      rw [PowerSeries.X_pow_dvd_iff]; intro m hm; simp [P, PowerSeries.coeff_trunc, hm]
    have hGQ : PowerSeries.X ^ (N + 1) ∣ G - (Q : ℝ⟦X⟧) := by
      rw [PowerSeries.X_pow_dvd_iff]; intro m hm; simp [Q, PowerSeries.coeff_trunc, hm]
    have hFP_subst : PowerSeries.X ^ (N + 1) ∣
        (F.subst y : ℝ⟦X⟧) - ((P : ℝ⟦X⟧).subst y : ℝ⟦X⟧) := by
      have hdvd := PowerSeries.X_pow_dvd_subst hy0 hFP
      rwa [PowerSeries.subst_sub hy] at hdvd
    have hdiff_dvd : PowerSeries.X ^ (N + 1) ∣
        (u ^ 2 * ((P : ℝ⟦X⟧).subst y : ℝ⟦X⟧) - (Q : ℝ⟦X⟧)) := by
      have hid := energyLargeBSeries_whBeta_subst
      change u ^ 2 * (F.subst y : ℝ⟦X⟧) = G at hid
      rw [show u ^ 2 * ((P : ℝ⟦X⟧).subst y : ℝ⟦X⟧) - (Q : ℝ⟦X⟧) =
          (G - (Q : ℝ⟦X⟧)) - u ^ 2 * ((F.subst y : ℝ⟦X⟧) - ((P : ℝ⟦X⟧).subst y : ℝ⟦X⟧)) by
        rw [← hid]; ring]
      exact dvd_sub hGQ (dvd_mul_of_dvd_right hFP_subst _)
    rw [hH_ps]
    exact (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hdiff_dvd _)) d hd
  obtain ⟨K, hK⟩ := hHdvd
  refine ⟨K, fun bBar hb hbc ↦ ?_⟩
  set x : ℝ := bBar⁻¹
  have h1cx : 1 + c * x ≠ 0 := fun hzero ↦ hbc (by
    calc bBar + c = bBar * (1 + c * bBar⁻¹) := by field_simp [hb.ne']
      _ = 0 := by rw [hzero, mul_zero])
  have hpi : 8 * Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_pos]
  have heval_H : H.eval x = (1 + c * x) ^ N * ((8 * Real.pi ^ 2 / bBar ^ 2) *
      (energyPartialSum (bBar + c) N - energyVPartialSum bBar N)) := by
    have hF_eval : (∑ n ∈ Finset.range (N + 1), F.coeff n * x ^ n * (1 + c * x) ^ (N - n)) =
        (1 + c * x) ^ N * (1 + 2 * ∑ j ∈ Finset.range N,
          whBeta 1 j * (bBar + c) ^ (-(j : ℤ) - 1)) := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, coeff_energyLargeBSeries_zero, one_mul,
        Nat.sub_zero, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum, add_comm]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN1 : j + 1 ≤ N := Finset.mem_range.mp hj
      have hbc_eq : bBar + c = bBar * (1 + c * x) := by dsimp [x]; field_simp [hb.ne']
      have hz : (bBar + c) ^ (-(j : ℤ) - 1) = (x / (1 + c * x)) ^ (j + 1) := by
        rw [show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast,
          hbc_eq, mul_pow, div_pow, show x = bBar⁻¹ from rfl, mul_inv, inv_pow, ← div_eq_mul_inv]
      rw [coeff_energyLargeBSeries_succ, hz, div_pow,
        show (1 + c * x) ^ N = (1 + c * x) ^ (N - (j + 1)) * (1 + c * x) ^ (j + 1) by
          rw [← pow_add, Nat.sub_add_cancel hjN1]]
      field_simp [h1cx]
    have hQ_eval : Q.eval x =
        1 + 2 * ∑ j ∈ Finset.range N, whBetaV 1 j * bBar ^ (-(j : ℤ) - 1) := by
      have hdeg : Q.natDegree ≤ N := (Polynomial.natDegree_le_iff_coeff_eq_zero).mpr fun k hk ↦ by
        simp [Q, PowerSeries.coeff_trunc, show ¬ k < N + 1 by omega]
      have hQ0 : Q.coeff 0 = 1 := by simp [Q, PowerSeries.coeff_trunc, G]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ', pow_zero,
        mul_one, hQ0, add_comm]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j + 1 < N + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hj)
      simp only [Q, G, PowerSeries.coeff_trunc, hj1, ↓reduceIte, coeff_energyLargeBSeries_succ]
      rw [show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast, inv_pow]
      ring
    have hLHS_E : (1 + c * x) ^ 2 * (1 + 2 * ∑ j ∈ Finset.range N,
        whBeta 1 j * (bBar + c) ^ (-(j : ℤ) - 1)) =
        (8 * Real.pi ^ 2 / bBar ^ 2) * energyPartialSum (bBar + c) N := by
      rw [energyPartialSum_apply]
      have hsq : (bBar + c) ^ 2 / bBar ^ 2 = (1 + c * x) ^ 2 := by
        dsimp [x]; field_simp [hb.ne']
      rw [← hsq]; field_simp [hb.ne', hpi]
    have hRHS_E : Q.eval x = (8 * Real.pi ^ 2 / bBar ^ 2) * energyVPartialSum bBar N := by
      rw [hQ_eval, energyVPartialSum_apply]; field_simp [hb.ne', hpi]
    dsimp [H]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_finsetSum]
    rw [hF_eval, mul_sub, ← mul_assoc _ ((1 + c * x) ^ N), mul_comm ((1 + c * x) ^ 2), mul_assoc,
      hLHS_E, hRHS_E, ← mul_sub]
  rw [← heval_H, hK, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]

/-- Main Theorem normalized error (`MTDSPCM.tex:312-315`):
$\frac{8\pi^2}{\bar b^2}(E(\bar b + \log 2) - E_V(\bar b)) = O(\bar b^{-(N+1)})$. -/
theorem energyPartialSum_shift_sub_energyVPartialSum_normalized_isBigO (N : ℕ) :
    (fun bBar : ℝ ↦ (8 * Real.pi ^ 2 / bBar ^ 2) *
        (energyPartialSum (bBar + Real.log 2) N - energyVPartialSum bBar N))
      =O[Filter.atTop] (fun bBar : ℝ ↦ bBar ^ (-((N + 1 : ℕ) : ℤ))) := by
  obtain ⟨K, hK⟩ := exists_poly_factor_energy_diff N
  have htend_inv : Filter.Tendsto (fun bBar : ℝ ↦ bBar⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have htend_pref : Filter.Tendsto
      (fun bBar : ℝ ↦ ((1 + Real.log 2 * bBar⁻¹) ^ N)⁻¹ * K.eval (bBar⁻¹))
      Filter.atTop (𝓝 (K.eval 0)) := by
    have h1 : Filter.Tendsto (fun bBar : ℝ ↦ ((1 + Real.log 2 * bBar⁻¹) ^ N)⁻¹)
        Filter.atTop (𝓝 (((1 + Real.log 2 * 0) ^ N)⁻¹)) :=
      (((tendsto_const_nhds.add (tendsto_const_nhds.mul htend_inv)).pow N).inv₀ (by norm_num))
    simp only [mul_zero, add_zero, one_pow, inv_one] at h1
    simpa using h1.mul ((K.continuous.tendsto 0).comp htend_inv)
  have hbig : (fun bBar : ℝ ↦ ((1 + Real.log 2 * bBar⁻¹) ^ N)⁻¹ * K.eval (bBar⁻¹) *
        bBar ^ (-((N + 1 : ℕ) : ℤ)))
      =O[Filter.atTop] (fun bBar : ℝ ↦ bBar ^ (-((N + 1 : ℕ) : ℤ))) := by
    simpa using (htend_pref.isBigO_one ℝ).mul (Asymptotics.isBigO_refl _ _)
  refine hbig.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [Filter.eventually_gt_atTop (max 0 (-Real.log 2))] with bBar hb
  have hb0 : 0 < bBar := lt_of_le_of_lt (le_max_left _ _) hb
  have hbc : bBar + Real.log 2 ≠ 0 := by linarith [le_max_right 0 (-Real.log 2)]
  have h1cx : 1 + Real.log 2 * bBar⁻¹ ≠ 0 := fun h ↦ hbc (by
    calc bBar + Real.log 2 = bBar * (1 + Real.log 2 * bBar⁻¹) := by field_simp [hb0.ne']
      _ = 0 := by rw [h, mul_zero])
  have hpow := hK bBar hb0 hbc
  have hzpow : (bBar⁻¹) ^ (N + 1) = bBar ^ (-((N + 1 : ℕ) : ℤ)) := by
    rw [_root_.zpow_neg, zpow_natCast, inv_pow]
  calc ((1 + Real.log 2 * bBar⁻¹) ^ N)⁻¹ * K.eval (bBar⁻¹) * bBar ^ (-((N + 1 : ℕ) : ℤ))
      = ((1 + Real.log 2 * bBar⁻¹) ^ N)⁻¹ * ((bBar⁻¹) ^ (N + 1) * K.eval (bBar⁻¹)) := by
        rw [← hzpow]; ring
    _ = ((1 + Real.log 2 * bBar⁻¹) ^ N)⁻¹ * ((1 + Real.log 2 * bBar⁻¹) ^ N *
          ((8 * Real.pi ^ 2 / bBar ^ 2) *
            (energyPartialSum (bBar + Real.log 2) N - energyVPartialSum bBar N))) := by rw [hpow]
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N h1cx), one_mul]

/-- Main Theorem (`MTDSPCM.tex:312-315`): for all $N : \mathbb{N}$,
$E(\bar b + \log 2) - E_V(\bar b) = O(\bar b^{1 - N})$. -/
theorem energyPartialSum_shift_sub_energyVPartialSum_isBigO (N : ℕ) :
    (fun bBar : ℝ ↦ energyPartialSum (bBar + Real.log 2) N - energyVPartialSum bBar N)
      =O[Filter.atTop] (fun bBar : ℝ ↦ bBar ^ (1 - (N : ℤ))) := by
  have hnorm := energyPartialSum_shift_sub_energyVPartialSum_normalized_isBigO N
  have hfac : (fun bBar : ℝ ↦ bBar ^ 2 / (8 * Real.pi ^ 2)) =O[Filter.atTop]
      (fun bBar : ℝ ↦ bBar ^ (2 : ℤ)) := by
    refine Asymptotics.isBigO_of_le' Filter.atTop (c := (8 * Real.pi ^ 2)⁻¹) fun bBar ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < 8 * Real.pi ^ 2), div_eq_inv_mul, zpow_two, ← sq]
  refine (hfac.mul hnorm).congr' ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with bBar hb
    field_simp [hb.ne', Real.pi_ne_zero]
  · filter_upwards [Filter.eventually_gt_atTop 0] with bBar hb
    rw [← zpow_add₀ hb.ne']; congr 1; push_cast; omega

/-- Corollary of the Main Theorem: for $N \ge 2$, the shifted truncation discrepancy tends to
`0` as $\bar b \to \infty$. -/
theorem tendsto_energyPartialSum_shift_sub_energyVPartialSum {N : ℕ} (hN : 2 ≤ N) :
    Filter.Tendsto
      (fun bBar : ℝ ↦ energyPartialSum (bBar + Real.log 2) N - energyVPartialSum bBar N)
      Filter.atTop (𝓝 0) := by
  have hbig := energyPartialSum_shift_sub_energyVPartialSum_isBigO N
  have htend : Filter.Tendsto (fun bBar : ℝ ↦ bBar ^ (1 - (N : ℤ))) Filter.atTop (𝓝 0) := by
    have heq : (fun bBar : ℝ ↦ bBar ^ (1 - (N : ℤ))) = fun bBar : ℝ ↦ (bBar⁻¹) ^ (N - 1) := by
      ext bBar
      rw [show 1 - (N : ℤ) = -((N - 1 : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast, inv_pow]
    rw [heq, show (0 : ℝ) = (0 : ℝ) ^ (N - 1) by rw [zero_pow (by omega)]]
    exact tendsto_inv_atTop_zero.pow (N - 1)
  exact hbig.trans_tendsto htend

end Papers.arxiv_2606_09972

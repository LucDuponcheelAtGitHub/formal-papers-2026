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

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2606_09972.WhRecursion

import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Even-Zeta Gauge Cancellation, Proposition 2, and Hidden Even Gauge Group

Formalization of the $k^2$-operator `mulK2Op` on the $\rho_l(k)$ basis, the even power series
action `evenAct`, Proposition 2 (`piDeg (symBeta l j) ≤ min (2 * (l - 1)) (2 * ((l + j) / 2))`),
and the even gauge groups $\mathcal{G}_{\mathrm{even}}$, $\mathcal{G}_{\mathrm{even}}^{(m)}$,
$\mathcal{G}_{\mathrm{even}}^t$, and $\mathcal{G}_{\mathrm{even}}^{(m),t}$ with density of
$\mathcal{G}_{\mathrm{even}}^t$ in $\mathcal{G}_{\mathrm{even}}(\mathbb{R})$, from Evgeny Sobko,
*Maximal Transcendentality of the Double-Scaled PCM* (`arXiv:2606.09972v2`,
`MTDSPCM.tex:259-301, 327-329`), under standard Lean axioms.

## Formalization Notes
None in `MTDSPCM.tex:259-301, 327-329`.
-/

public section

namespace Papers.arxiv_2606_09972

open Matrix Polynomial
open scoped PowerSeries PowerSeries.WithPiTopology Topology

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

private lemma ringHom_algebraMap_rat {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (q : ℚ) :
    f (algebraMap ℚ R q) = algebraMap ℚ S q :=
  RingHom.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)) q

/-! ### 1. $k^2$-Action on $\rho_l$ and Even Power Series Action -/

/-- Linear operator on `β : ℕ → ℕ → R` induced by multiplying $\epsilon(k)$ by $k^2$
(`MTDSPCM.tex:260-279`, `\eqref{p2Mult}`, `\eqref{gap}`, `\eqref{MultByk^2}`). -/
noncomputable def mulK2Op {R : Type*} [CommRing R] [Algebra ℚ R]
    (β : ℕ → ℕ → R) (l j : ℕ) : R :=
  (if 2 ≤ l ∧ 1 ≤ j then
    algebraMap ℚ R (2 * ((l : ℚ) - 1) * (2 * (l : ℚ) - 3)) * β (l - 1) (j - 1) else 0) -
  (if 2 ≤ l then algebraMap ℚ R (4 * ((l : ℚ) - 2) ^ 2 - 1) * β (l - 2) j else 0)

theorem mulK2Op_def {R : Type*} [CommRing R] [Algebra ℚ R] (β : ℕ → ℕ → R) :
    mulK2Op β = fun (l j : ℕ) ↦
      (if 2 ≤ l ∧ 1 ≤ j then
        algebraMap ℚ R (2 * ((l : ℚ) - 1) * (2 * (l : ℚ) - 3)) * β (l - 1) (j - 1) else 0) -
      (if 2 ≤ l then
        algebraMap ℚ R (4 * ((l : ℚ) - 2) ^ 2 - 1) * β (l - 2) j else 0) := by rfl

@[simp] theorem mulK2Op_apply {R : Type*} [CommRing R] [Algebra ℚ R]
    (β : ℕ → ℕ → R) (l j : ℕ) : mulK2Op β l j =
    (if 2 ≤ l ∧ 1 ≤ j then
      algebraMap ℚ R (2 * ((l : ℚ) - 1) * (2 * (l : ℚ) - 3)) * β (l - 1) (j - 1) else 0) -
    (if 2 ≤ l then
      algebraMap ℚ R (4 * ((l : ℚ) - 2) ^ 2 - 1) * β (l - 2) j else 0) := by rfl

theorem mulK2Op_zero {R : Type*} [CommRing R] [Algebra ℚ R] (β : ℕ → ℕ → R) (j : ℕ) :
    mulK2Op β 0 j = 0 := by simp

theorem mulK2Op_one {R : Type*} [CommRing R] [Algebra ℚ R] (β : ℕ → ℕ → R) (j : ℕ) :
    mulK2Op β 1 j = 0 := by simp

/-- Verification of `\eqref{gap}`: $k^2 \rho_0$ contributes $+\beta_{\frac{1}{2}, -j}$. -/
theorem mulK2Op_two {R : Type*} [CommRing R] [Algebra ℚ R] (β : ℕ → ℕ → R) (j : ℕ) :
    mulK2Op β 2 j = (if 1 ≤ j then algebraMap ℚ R 2 * β 1 (j - 1) else 0) + β 0 j := by
  rw [mulK2Op_apply]
  have h1 : (2 : ℚ) * ((2 : ℕ) - 1) * (2 * (2 : ℕ) - 3) = 2 := by norm_num
  have h2 : (4 : ℚ) * ((2 : ℕ) - 2) ^ 2 - 1 = -1 := by norm_num
  simp only [le_refl, true_and, ↓reduceIte, Nat.reduceSub, h1, h2, map_neg, map_one,
    neg_mul, one_mul, sub_neg_eq_add]

theorem mulK2Op_iterate_eq_zero_of_le {R : Type*} [CommRing R] [Algebra ℚ R]
    (β : ℕ → ℕ → R) : ∀ {m l j : ℕ}, 1 ≤ m → l ≤ m → (mulK2Op^[m] β) l j = 0 := by
  intro m; induction m with
  | zero => intro _ _ hm; omega
  | succ m ih =>
    intro l j _ hlm; rw [Function.iterate_succ_apply']
    by_cases hl2 : 2 ≤ l
    · rw [mulK2Op_apply]; simp only [hl2, true_and, ↓reduceIte]
      rw [ih (by omega) (by omega), ih (by omega) (by omega)]; simp
    · rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> simp

theorem mulK2Op_iterate_eq_zero_of_weight_lt {R : Type*} [CommRing R] [Algebra ℚ R]
    (β : ℕ → ℕ → R) : ∀ {m l j : ℕ}, l + j < 2 * m → (mulK2Op^[m] β) l j = 0 := by
  intro m; induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro l j hlt; rw [Function.iterate_succ_apply']
    by_cases hl2 : 2 ≤ l
    · rw [mulK2Op_apply]; simp only [hl2, true_and, ↓reduceIte]
      rw [ih (l := l - 2) (j := j) (by omega), mul_zero, sub_zero]
      split_ifs with hj
      · simp [ih (l := l - 1) (j := j - 1) (by omega)]
      · simp
    · rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> simp

/-- Half-integer Gamma ratio recursion $\Gamma(\frac{1}{2} + k + 1) =
(\frac{1}{2} + k)\Gamma(\frac{1}{2} + k)$. -/
theorem gammaHalfShiftRatio_add_one (k : ℤ) :
    gammaHalfShiftRatio (k + 1) = (1 / 2 + (k : ℚ)) * gammaHalfShiftRatio k := by
  apply Rat.cast_injective (α := ℝ)
  have hpi : Real.Gamma (1 / 2) ≠ 0 := by
    rw [Real.Gamma_one_half_eq]; exact Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hne : (1 / 2 : ℝ) + (k : ℝ) ≠ 0 := fun h ↦ by
    have : (1 : ℤ) + 2 * k = 0 := by exact_mod_cast (by linarith : (1 : ℝ) + 2 * (k : ℝ) = 0)
    omega
  have h1 := real_gamma_one_half_add_intCast (k + 1)
  have h2 := real_gamma_one_half_add_intCast k
  rw [Int.cast_add, Int.cast_one, ← add_assoc, Real.Gamma_add_one hne, h2] at h1
  push_cast; exact mul_right_cancel₀ hpi (by linarith)

private lemma gammaHalfShiftRatio_add_two (k : ℤ) :
    gammaHalfShiftRatio (k + 2) =
      (3 / 2 + (k : ℚ)) * (1 / 2 + (k : ℚ)) * gammaHalfShiftRatio k := by
  rw [show k + 2 = (k + 1) + 1 by omega, gammaHalfShiftRatio_add_one, gammaHalfShiftRatio_add_one]
  push_cast; ring

private lemma rhoNormCoeff_mulK2Op_rel_zero (a : ℕ) :
    (4 * (a : ℚ) ^ 2 - 1) * rhoNormCoeff (a + 2) 0 = rhoNormCoeff a 0 := by
  rw [rhoNormCoeff_apply, rhoNormCoeff_apply,
    show ((0 : ℕ) : ℤ) + 1 - (a : ℤ) = (1 - ((a + 2 : ℕ) : ℤ)) + 2 by omega,
    gammaHalfShiftRatio_add_two]
  simp only [Nat.cast_zero, zero_add, ascPochhammer_zero, eval_one, Nat.factorial_zero,
    Nat.cast_one, one_mul, mul_one]
  rw [pow_add]; push_cast; ring

private lemma rhoNormCoeff_mulK2Op_rel_succ (a n : ℕ) :
    2 * (a : ℚ) * (2 * (a : ℚ) - 1) * rhoNormCoeff (a + 1) n -
      (4 * (a : ℚ) ^ 2 - 1) * rhoNormCoeff (a + 2) (n + 1) = -rhoNormCoeff a (n + 1) := by
  set g : ℚ := gammaHalfShiftRatio ((n : ℤ) - (a : ℤ))
  set P : ℚ := (ascPochhammer ℚ n).eval ((a : ℚ) + 1 / 2)
  have hg1 : gammaHalfShiftRatio ((n : ℤ) + 1 - ((a + 1 : ℕ) : ℤ)) = g := by
    dsimp [g]; congr 1; omega
  have hg2 : gammaHalfShiftRatio (((n + 1 : ℕ) : ℤ) + 1 - ((a + 2 : ℕ) : ℤ)) = g := by
    dsimp [g]; congr 1; omega
  have hg3 : gammaHalfShiftRatio (((n + 1 : ℕ) : ℤ) + 1 - (a : ℤ)) =
      (3 / 2 + ((n : ℚ) - (a : ℚ))) * (1 / 2 + ((n : ℚ) - (a : ℚ))) * g := by
    rw [show (((n + 1 : ℕ) : ℤ) + 1 - (a : ℤ)) = ((n : ℤ) - (a : ℤ)) + 2 by omega,
      gammaHalfShiftRatio_add_two]; push_cast; rfl
  have hP1 : (ascPochhammer ℚ n).eval (((a + 1 : ℕ) : ℚ) - 1 / 2) = P := by
    rw [show ((a + 1 : ℕ) : ℚ) - 1 / 2 = (a : ℚ) + 1 / 2 by push_cast; ring]
  have hP2 : ((a : ℚ) + 1 / 2) * (ascPochhammer ℚ (n + 1)).eval (((a + 2 : ℕ) : ℚ) - 1 / 2) =
      P * ((a : ℚ) + (n : ℚ) + 1 / 2) * ((a : ℚ) + (n : ℚ) + 3 / 2) := by
    have hL := congrArg (eval ((a : ℚ) + 1 / 2)) (ascPochhammer_succ_left ℚ (n + 1))
    have hR := ascPochhammer_succ_eval (n + 1) ((a : ℚ) + 1 / 2)
    have hR0 := ascPochhammer_succ_eval n ((a : ℚ) + 1 / 2)
    simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one] at hL
    rw [show (a : ℚ) + 1 / 2 + 1 = ((a + 2 : ℕ) : ℚ) - 1 / 2 by push_cast; ring] at hL
    rw [hL, hR0] at hR; dsimp [P] at *; push_cast at hR ⊢; linarith
  have hP3 : (ascPochhammer ℚ (n + 1)).eval ((a : ℚ) - 1 / 2) = ((a : ℚ) - 1 / 2) * P := by
    have hL := congrArg (eval ((a : ℚ) - 1 / 2)) (ascPochhammer_succ_left ℚ n)
    simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one] at hL
    rwa [show (a : ℚ) - 1 / 2 + 1 = (a : ℚ) + 1 / 2 by ring] at hL
  have ha : (a : ℚ) + 1 / 2 ≠ 0 := by positivity
  have hP2' : (ascPochhammer ℚ (n + 1)).eval (((a + 2 : ℕ) : ℚ) - 1 / 2) =
      P * ((a : ℚ) + (n : ℚ) + 1 / 2) * ((a : ℚ) + (n : ℚ) + 3 / 2) / ((a : ℚ) + 1 / 2) :=
    (eq_div_iff ha).mpr (by rw [mul_comm, hP2])
  have hnf : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hfac : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpow1 : (2 : ℚ) ^ (n + (a + 1)) = (2 : ℚ) ^ (n + 1 + a) := by congr 1; omega
  have hpow2 : (2 : ℚ) ^ ((n + 1) + (a + 2)) = 4 * (2 : ℚ) ^ (n + 1 + a) := by
    rw [show (n + 1) + (a + 2) = (n + 1 + a) + 2 by omega, pow_add]; ring
  rw [rhoNormCoeff_apply, rhoNormCoeff_apply, rhoNormCoeff_apply, hg1, hg2, hg3, hP1, hP2', hP3,
    hpow1, hpow2, hfac, show (n + 1) + a = n + 1 + a by rfl]
  field_simp [hnf, ha]; ring

/-- Multiplying $\epsilon(k)$ by $k^2 = -(-ik)^2$ shifts the `m`-index by $+2$ with a minus
sign. -/
theorem epsSeriesFromBeta_mulK2Op {R : Type*} [CommRing R] [Algebra ℚ R]
    (β : ℕ → ℕ → R) (s : ℕ) (m : ℤ) :
    epsSeriesFromBeta (mulK2Op β) s m = -epsSeriesFromBeta β s (m - 2) := by
  rw [epsSeriesFromBeta_apply, epsSeriesFromBeta_apply]
  have hsplit : (∑ n ∈ Finset.range (s + 1), if 0 ≤ m + (n : ℤ) then
        algebraMap ℚ R (rhoNormCoeff (m + (n : ℤ)).toNat n) *
          mulK2Op β (m + (n : ℤ)).toNat (s - n) else 0) =
      (∑ n ∈ Finset.range (s + 1), if 1 ≤ s - n then
        (if 2 ≤ m + (n : ℤ) then algebraMap ℚ R (rhoNormCoeff (m + (n : ℤ)).toNat n *
          (2 * (((m + (n : ℤ)).toNat : ℚ) - 1) * (2 * ((m + (n : ℤ)).toNat : ℚ) - 3))) *
          β ((m + (n : ℤ)).toNat - 1) (s - n - 1) else 0) else 0) -
      (∑ n ∈ Finset.range (s + 1), if 2 ≤ m + (n : ℤ) then
        algebraMap ℚ R (rhoNormCoeff (m + (n : ℤ)).toNat n *
          (4 * (((m + (n : ℤ)).toNat : ℚ) - 2) ^ 2 - 1)) *
          β ((m + (n : ℤ)).toNat - 2) (s - n) else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases h0 : 0 ≤ m + (n : ℤ)
    · by_cases h2 : 2 ≤ m + (n : ℤ)
      · have h2' : 2 ≤ (m + (n : ℤ)).toNat := by omega
        simp only [h0, h2, h2', ↓reduceIte, mulK2Op_apply]
        by_cases hj : 1 ≤ s - n
        · simp only [hj, and_self, ↓reduceIte, mul_sub, ← mul_assoc, ← map_mul]
        · simp only [hj, and_false, ↓reduceIte, zero_sub, mul_neg, ← mul_assoc, ← map_mul]
      · have h2' : ¬ 2 ≤ (m + (n : ℤ)).toNat := by omega
        simp only [h0, h2, h2', ↓reduceIte, false_and, mulK2Op_apply, sub_self, mul_zero,
          ite_self]
    · have h2 : ¬ 2 ≤ m + (n : ℤ) := by omega
      simp only [h0, h2, ↓reduceIte, ite_self, sub_self]
  rw [hsplit, sum_range_shift_ite s, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h0 : 0 ≤ (m - 2) + (k : ℤ)
  · have h2 : 2 ≤ m + (k : ℤ) := by omega
    have ha : (m + (k : ℤ)).toNat = ((m - 2) + (k : ℤ)).toNat + 2 := by omega
    rw [ite_eq_left h0, ite_eq_left h2, ha]
    set a := ((m - 2) + (k : ℤ)).toNat
    cases k with
    | zero =>
      have hr : rhoNormCoeff (a + 2) 0 * (4 * (((a + 2 : ℕ) : ℚ) - 2) ^ 2 - 1) =
          rhoNormCoeff a 0 := by rw [← rhoNormCoeff_mulK2Op_rel_zero a]; push_cast; ring
      rw [ite_eq_right (by omega : ¬ (1 : ℕ) ≤ 0), zero_sub, show a + 2 - 2 = a by omega, hr]
    | succ n =>
      rw [ite_eq_left (by omega : 1 ≤ n + 1), show n + 1 - 1 = n by omega,
        show a + 2 - 2 = a by omega, show s - n - 1 = s - (n + 1) by omega]
      by_cases hn2 : 2 ≤ m + (n : ℤ)
      · have ha1 : (m + (n : ℤ)).toNat = a + 1 := by omega
        have hr : rhoNormCoeff (a + 1) n * (2 * (((a + 1 : ℕ) : ℚ) - 1) *
            (2 * ((a + 1 : ℕ) : ℚ) - 3)) - rhoNormCoeff (a + 2) (n + 1) *
            (4 * (((a + 2 : ℕ) : ℚ) - 2) ^ 2 - 1) = -rhoNormCoeff a (n + 1) := by
          rw [← rhoNormCoeff_mulK2Op_rel_succ a n]; push_cast; ring
        rw [ite_eq_left hn2, ha1, show a + 1 - 1 = a by omega,
          ← sub_mul, ← map_sub, hr, map_neg, neg_mul]
      · have ha0 : a = 0 := by omega
        have hr : rhoNormCoeff (a + 2) (n + 1) *
            (4 * (((a + 2 : ℕ) : ℚ) - 2) ^ 2 - 1) = rhoNormCoeff a (n + 1) := by
          have hs := rhoNormCoeff_mulK2Op_rel_succ a n
          have h0q : (a : ℚ) = 0 := by exact_mod_cast ha0
          push_cast at hs ⊢; rw [h0q] at hs ⊢; linarith
        rw [ite_eq_right hn2, zero_sub, hr]
  · rw [ite_eq_right h0, ite_eq_right (by omega : ¬ 2 ≤ m + (k : ℤ)), neg_zero]
    cases k with
    | zero => simp
    | succ n =>
      simp only [show 1 ≤ n + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
        ite_eq_right (by omega : ¬ 2 ≤ m + (n : ℤ)), sub_self]

theorem epsSeriesFromBeta_mulK2Op_iterate {R : Type*} [CommRing R] [Algebra ℚ R]
    (β : ℕ → ℕ → R) (k s : ℕ) (m : ℤ) :
    epsSeriesFromBeta (mulK2Op^[k] β) s m =
      (-1 : R) ^ k * epsSeriesFromBeta β s (m - 2 * (k : ℤ)) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', epsSeriesFromBeta_mulK2Op, ih, pow_succ,
      show m - 2 - 2 * (k : ℤ) = m - 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring]; ring

/-- Action of an even formal power series $g(k) = \sum_{m \ge 0} g_{2m} (-k^2)^m$ on
coefficients `β : ℕ → ℕ → R` (`MTDSPCM.tex:269-284`). -/
noncomputable def evenAct {R : Type*} [CommRing R] [Algebra ℚ R]
    (g : R⟦X⟧) (β : ℕ → ℕ → R) (l j : ℕ) : R :=
  ∑ m ∈ Finset.range (l + 1), (-1 : R) ^ m * g.coeff (2 * m) * (mulK2Op^[m] β) l j

theorem evenAct_def {R : Type*} [CommRing R] [Algebra ℚ R] (g : R⟦X⟧) (β : ℕ → ℕ → R) :
    evenAct g β = fun l j ↦
      ∑ m ∈ Finset.range (l + 1), (-1 : R) ^ m * g.coeff (2 * m) * (mulK2Op^[m] β) l j := by rfl

@[simp] theorem evenAct_apply {R : Type*} [CommRing R] [Algebra ℚ R]
    (g : R⟦X⟧) (β : ℕ → ℕ → R) (l j : ℕ) : evenAct g β l j =
    ∑ m ∈ Finset.range (l + 1), (-1 : R) ^ m * g.coeff (2 * m) * (mulK2Op^[m] β) l j := by rfl

private lemma evenAct_eq_sum_of_lt {R : Type*} [CommRing R] [Algebra ℚ R]
    (g : R⟦X⟧) (β : ℕ → ℕ → R) {M l j : ℕ} (hM : l < M) : evenAct g β l j =
    ∑ m ∈ Finset.range M, (-1 : R) ^ m * g.coeff (2 * m) * (mulK2Op^[m] β) l j := by
  rw [evenAct_apply]; refine Finset.sum_subset (Finset.range_mono (by omega : l + 1 ≤ M)) ?_
  intro m _ hm; rw [Finset.mem_range] at hm
  rw [mulK2Op_iterate_eq_zero_of_le β (by omega) (by omega), mul_zero]

private lemma epsSeriesFromBeta_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (M : ℕ) (c : ℕ → R) (β : ℕ → ℕ → ℕ → R) (s : ℕ) (m : ℤ) :
    epsSeriesFromBeta (fun l j ↦ ∑ k ∈ Finset.range M, c k * β k l j) s m =
      ∑ k ∈ Finset.range M, c k * epsSeriesFromBeta (β k) s m := by
  simp only [epsSeriesFromBeta_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h : 0 ≤ m + (n : ℤ) <;> simp [h, mul_left_comm]

theorem evenAct_one_left {R : Type*} [CommRing R] [Algebra ℚ R] (β : ℕ → ℕ → R) :
    evenAct (1 : R⟦X⟧) β = β := by
  ext l j; rw [evenAct_apply, Finset.sum_range_succ']
  rw [Finset.sum_eq_zero fun m _ ↦ by simp [PowerSeries.coeff_one], zero_add]; simp

private lemma sum_range_two_mul {G : Type*} [AddCommMonoid G] (M : ℕ) (f : ℕ → G) :
    (∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1))) = ∑ d ∈ Finset.range (2 * M), f d := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (M + 1) = 2 * M + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

theorem epsSeriesFromBeta_evenAct {R : Type*} [CommRing R] [Algebra ℚ R]
    {g : R⟦X⟧} (hg : ∀ k, g.coeff (2 * k + 1) = 0) (β : ℕ → ℕ → R) (s : ℕ) (m : ℤ) :
    epsSeriesFromBeta (evenAct g β) s m =
      mulWSeries (fun n ↦ g.coeff n) (epsSeriesFromBeta β) s m := by
  set K : ℕ := (m + (s : ℤ) + 1).toNat; set M : ℕ := K + 1
  have h1 : epsSeriesFromBeta (evenAct g β) s m =
      epsSeriesFromBeta (fun l j ↦ ∑ k ∈ Finset.range M,
        (-1 : R) ^ k * g.coeff (2 * k) * (mulK2Op^[k] β) l j) s m := by
    rw [epsSeriesFromBeta_apply, epsSeriesFromBeta_apply]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hns : n ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    split_ifs with hm
    · congr 1; exact evenAct_eq_sum_of_lt g β (by omega)
    · rfl
  rw [h1, epsSeriesFromBeta_sum]
  have hlhs : (∑ k ∈ Finset.range M, (-1 : R) ^ k * g.coeff (2 * k) *
        epsSeriesFromBeta (mulK2Op^[k] β) s m) =
      ∑ k ∈ Finset.range M, g.coeff (2 * k) * epsSeriesFromBeta β s (m - 2 * (k : ℤ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [epsSeriesFromBeta_mulK2Op_iterate]
    have hsign : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : R) ^ k * g.coeff (2 * k) * ((-1 : R) ^ k * epsSeriesFromBeta β s (m - 2 * ↑k))
        = ((-1 : R) ^ k * (-1 : R) ^ k) *
            (g.coeff (2 * k) * epsSeriesFromBeta β s (m - 2 * ↑k)) := by ring
      _ = _ := by rw [hsign, one_mul]
  rw [hlhs, mulWSeries_apply]
  have hpad : (∑ k ∈ Finset.range M, g.coeff (2 * k) * epsSeriesFromBeta β s (m - 2 * (k : ℤ))) =
      ∑ d ∈ Finset.range (2 * M),
        (if d < K then (-1 : R) ^ d * g.coeff d * epsSeriesFromBeta β s (m - (d : ℤ)) else 0) := by
    rw [← sum_range_two_mul M]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (if 2 * k + 1 < K then (-1 : R) ^ (2 * k + 1) * g.coeff (2 * k + 1) *
        epsSeriesFromBeta β s (m - ((2 * k + 1 : ℕ) : ℤ)) else 0) = 0 by
      split_ifs <;> simp [hg k], add_zero]
    split_ifs with hk
    · rw [pow_mul, neg_one_sq, one_pow, one_mul]; push_cast; rfl
    · rw [epsSeriesFromBeta_eq_zero_of_lt β (by omega), mul_zero]
  rw [hpad, ← Finset.sum_subset (Finset.range_mono (by omega : K ≤ 2 * M))]
  · exact Finset.sum_congr rfl fun d hd ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hd) h
  · intro d _ hdK; exact ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr h) hdK

private lemma mul_coeff_odd_eq_zero {R : Type*} [CommRing R] {g₁ g₂ : R⟦X⟧}
    (hg₁ : ∀ k, g₁.coeff (2 * k + 1) = 0) (hg₂ : ∀ k, g₂.coeff (2 * k + 1) = 0) (k : ℕ) :
    (g₁ * g₂).coeff (2 * k + 1) = 0 := by
  rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hx
  rcases Nat.even_or_odd x.1 with ⟨a, ha⟩ | ⟨a, ha⟩
  · rw [show x.2 = 2 * (k - a) + 1 by omega, hg₂, mul_zero]
  · rw [ha, hg₁, zero_mul]

theorem evenAct_mul {R : Type*} [CommRing R] [Algebra ℚ R] {g₁ g₂ : R⟦X⟧}
    (hg₁ : ∀ k, g₁.coeff (2 * k + 1) = 0) (hg₂ : ∀ k, g₂.coeff (2 * k + 1) = 0)
    (β : ℕ → ℕ → R) : evenAct (g₁ * g₂) β = evenAct g₁ (evenAct g₂ β) := by
  apply epsSeriesFromBeta_injective; ext s m
  have heps2 : epsSeriesFromBeta (evenAct g₂ β) =
      mulWSeries (fun n ↦ g₂.coeff n) (epsSeriesFromBeta β) :=
    funext fun s' ↦ funext fun m' ↦ epsSeriesFromBeta_evenAct hg₂ β s' m'
  rw [epsSeriesFromBeta_evenAct (mul_coeff_odd_eq_zero hg₁ hg₂),
    epsSeriesFromBeta_evenAct hg₁, heps2, mulWSeries_mulWSeries]
  congr 1; funext n; rw [← coeff_mk_mul_mk,
    show PowerSeries.mk (fun d ↦ g₁.coeff d) = g₁ by ext d; simp,
    show PowerSeries.mk (fun d ↦ g₂.coeff d) = g₂ by ext d; simp]

theorem evenAct_whBetaWith {R : Type*} [CommRing R] [Algebra ℚ R]
    {g gInv : R⟦X⟧} {r rInv : ℕ → R} (hgg : g * gInv = 1)
    (hg : ∀ k, g.coeff (2 * k + 1) = 0)
    (hg0 : g.constantCoeff = 1) (hrr : PowerSeries.mk r * PowerSeries.mk rInv = 1) :
    evenAct g (whBetaWith r rInv) =
      whBetaWith (fun n ↦ (g * PowerSeries.mk r).coeff n)
        (fun n ↦ (gInv * PowerSeries.mk rInv).coeff n) := by
  set r' : ℕ → R := fun n ↦ (g * PowerSeries.mk r).coeff n
  set rInv' : ℕ → R := fun n ↦ (gInv * PowerSeries.mk rInv).coeff n
  set β : ℕ → ℕ → R := whBetaWith r rInv; set β' : ℕ → ℕ → R := evenAct g β
  have hmk_r' : PowerSeries.mk r' = g * PowerSeries.mk r := by ext n; simp [r']
  have hmk_rInv' : PowerSeries.mk rInv' = gInv * PowerSeries.mk rInv := by ext n; simp [rInv']
  have hrr' : PowerSeries.mk r' * PowerSeries.mk rInv' = 1 := by
    rw [hmk_r', hmk_rInv', show g * PowerSeries.mk r * (gInv * PowerSeries.mk rInv) =
      (g * gInv) * (PowerSeries.mk r * PowerSeries.mk rInv) by ring, hgg, hrr, mul_one]
  have h00 : β' 0 0 = 1 := by
    simp [β', β, evenAct_apply, PowerSeries.coeff_zero_eq_constantCoeff, hg0]
  have h0s : ∀ j, β' 0 (j + 1) = 0 := fun j ↦ by simp [β', β, evenAct_apply]
  have hwh_β := (satisfiesWhEqn_def _ _ _).mp (satisfiesWhEqn_epsSeriesFromBeta_whBetaWith hrr)
  have hmk_g : PowerSeries.mk (fun n ↦ g.coeff n) = g := by ext d; rw [PowerSeries.coeff_mk]
  have hconv1 : convSeq (fun n ↦ g.coeff n) r = r' := by
    funext n; rw [← coeff_mk_mul_mk, hmk_g]
  have hconv2 : convSeq rInv' (fun n ↦ g.coeff n) = rInv := by
    funext n; rw [← coeff_mk_mul_mk, hmk_rInv', hmk_g,
      show gInv * PowerSeries.mk rInv * g = (g * gInv) * PowerSeries.mk rInv by ring,
      hgg, one_mul, PowerSeries.coeff_mk]
  have heps : epsSeriesFromBeta β' = mulWSeries (fun n ↦ g.coeff n) (epsSeriesFromBeta β) :=
    funext fun s' ↦ funext fun m' ↦ epsSeriesFromBeta_evenAct hg β s' m'
  have hwh_β' : SatisfiesWhEqn r' rInv' (epsSeriesFromBeta β') :=
    (satisfiesWhEqn_def _ _ _).mpr fun s m ↦ by
      have hmul : mulWSeries rInv' (epsSeriesFromBeta β') =
          mulWSeries rInv (epsSeriesFromBeta β) := by
        ext s' m'; rw [heps, mulWSeries_mulWSeries, hconv2]
      rw [hmul]; conv_lhs =>
        rw [congrFun (congrFun heps s) m,
          show epsSeriesFromBeta β = mulWSeries r (whProj (mulWSeries rInv (epsSeriesFromBeta β)))
            from funext fun s' ↦ funext fun m' ↦ hwh_β s' m',
          mulWSeries_mulWSeries, hconv1]
  ext l j; exact whBetaWith_unique r' rInv' h00 h0s ((whEqn_iff_whSystem hrr' β').mp hwh_β') l j

private lemma symRInvSeries_eq_mul_symExpVLogTwoInvSeries :
    symRInvSeries = symUInvSeries * symExpVLogTwoInvSeries := by
  have h1 : symRSeries = symUSeries * symExpVLogTwoSeries := by
    rw [symRSeries_eq_mul, symExpVLogTwoSeries_def]; ring
  have hmul : symRSeries * (symUInvSeries * symExpVLogTwoInvSeries) = 1 := by
    rw [h1, show symUSeries * symExpVLogTwoSeries * (symUInvSeries * symExpVLogTwoInvSeries) =
      (symUSeries * symUInvSeries) * (symExpVLogTwoSeries * symExpVLogTwoInvSeries) by ring,
      symUSeries_mul_symUInvSeries, symExpVLogTwoSeries_mul_symExpVLogTwoInvSeries, mul_one]
  calc symRInvSeries = symRInvSeries * 1 := (mul_one _).symm
    _ = (symRInvSeries * symRSeries) * (symUInvSeries * symExpVLogTwoInvSeries) := by
      rw [← hmul]; ring
    _ = symUInvSeries * symExpVLogTwoInvSeries := by
        rw [mul_comm symRInvSeries symRSeries, symRSeries_mul_symRInvSeries, one_mul]

/-- Exact gauge-transformation relation $\beta = U \cdot \tilde{\beta}$ (`MTDSPCM.tex:269`). -/
theorem symBeta_eq_evenAct_symBetaTilde : symBeta = evenAct symUSeries symBetaTilde := by
  have h1 : symRSeries = symUSeries * symExpVLogTwoSeries := by
    rw [symRSeries_eq_mul, symExpVLogTwoSeries_def]; ring
  have hmk1 : PowerSeries.mk symExpVLogTwoCoeff = symExpVLogTwoSeries := by ext d; simp
  have hmk2 : PowerSeries.mk symExpVLogTwoInvCoeff = symExpVLogTwoInvSeries := by ext d; simp
  have hact := evenAct_whBetaWith (g := symUSeries) (gInv := symUInvSeries)
    (r := symExpVLogTwoCoeff) (rInv := symExpVLogTwoInvCoeff)
    symUSeries_mul_symUInvSeries
    (fun k ↦ by simpa [symUCoeff_apply] using symUCoeff_odd k)
    (by simp [symUSeries_def])
    (by rw [hmk1, hmk2]; exact symExpVLogTwoSeries_mul_symExpVLogTwoInvSeries)
  have hr : (fun n ↦ (symUSeries * PowerSeries.mk symExpVLogTwoCoeff).coeff n) = symRCoeff := by
    funext n; rw [hmk1, ← h1, symRCoeff_apply]
  have hrInv : (fun n ↦ (symUInvSeries * PowerSeries.mk symExpVLogTwoInvCoeff).coeff n) =
      symRInvCoeff := by
    funext n; rw [hmk2, ← symRInvSeries_eq_mul_symExpVLogTwoInvSeries, symRInvCoeff_apply]
  rw [hr, hrInv, ← symBetaTilde_def, ← symBeta_def] at hact; exact hact.symm

/-- Inverse gauge-transformation relation $\tilde{\beta} = U^{-1} \cdot \beta$
(`MTDSPCM.tex:269`). -/
theorem symBetaTilde_eq_evenAct_symBeta : symBetaTilde = evenAct symUInvSeries symBeta := by
  rw [symBeta_eq_evenAct_symBetaTilde, ← evenAct_mul
    (fun k ↦ by simpa [symUInvCoeff_apply] using symUInvCoeff_odd k)
    (fun k ↦ by simpa [symUCoeff_apply] using symUCoeff_odd k),
    mul_comm symUInvSeries symUSeries, symUSeries_mul_symUInvSeries, evenAct_one_left]

/-- Exact equality $\beta_{\frac{1}{2}, -j} = \tilde{\beta}_{\frac{1}{2}, -j}$
(`MTDSPCM.tex:288`). -/
theorem symBeta_zero_eq_symBetaTilde (j : ℕ) : symBeta 0 j = symBetaTilde 0 j := by
  rw [symBeta_eq_evenAct_symBetaTilde, evenAct_apply]; simp [symUSeries_def]

/-- Exact equality $\beta_{-\frac{1}{2}, 1-j} = \tilde{\beta}_{-\frac{1}{2}, 1-j}$
(`MTDSPCM.tex:288`). -/
theorem symBeta_one_eq_symBetaTilde (j : ℕ) : symBeta 1 j = symBetaTilde 1 j := by
  rw [symBeta_eq_evenAct_symBetaTilde, evenAct_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp [symUSeries_def]

theorem isPiFree_symBeta_zero (j : ℕ) : IsPiFree (symBeta 0 j) := by
  rw [symBeta_zero_eq_symBetaTilde]; exact isPiFree_symBetaTilde 0 j

theorem isPiFree_symBeta_one (j : ℕ) : IsPiFree (symBeta 1 j) := by
  rw [symBeta_one_eq_symBetaTilde]; exact isPiFree_symBetaTilde 1 j

/-! ### 2. Proposition 2: Upper Bound on $\deg_\pi(\beta_{\frac{1}{2}-l, l-j})$ -/

private lemma isWeightedHomogeneous_sum_local {σ R : Type*} [CommRing R] {w : σ → ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) {m : ℕ}
    (hf : ∀ i ∈ s, MvPolynomial.IsWeightedHomogeneous w (f i) m) :
    MvPolynomial.IsWeightedHomogeneous w (∑ i ∈ s, f i) m := by
  classical induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isWeightedHomogeneous_zero R w m
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma algebraMap_rat_mvPolynomial_eq {σ R : Type*} [CommRing R] [Algebra ℚ R] (q : ℚ) :
    algebraMap ℚ (MvPolynomial σ R) q = MvPolynomial.C (algebraMap ℚ R q) := by
  rw [IsScalarTower.algebraMap_apply ℚ R (MvPolynomial σ R), MvPolynomial.algebraMap_eq]

private lemma isWeightedHomogeneous_mulK2Op_sub {σ R : Type*} [CommRing R] [Algebra ℚ R]
    (w : σ → ℕ) (d : ℕ) {β : ℕ → ℕ → MvPolynomial σ R}
    (hβ : ∀ l j, MvPolynomial.IsWeightedHomogeneous w (β l j) (l + j - d)) (l j : ℕ) :
    MvPolynomial.IsWeightedHomogeneous w (mulK2Op β l j) (l + j - (d + 2)) := by
  by_cases hl2 : 2 ≤ l
  · rw [mulK2Op_apply]; simp only [hl2, true_and, ↓reduceIte]
    refine MvPolynomial.IsWeightedHomogeneous.sub ?_ ?_
    · split_ifs with hj
      · rw [algebraMap_rat_mvPolynomial_eq]
        have h := (hβ (l - 1) (j - 1)).C_mul
          (algebraMap ℚ R (2 * ((l : ℚ) - 1) * (2 * (l : ℚ) - 3)))
        rwa [show l - 1 + (j - 1) - d = l + j - (d + 2) by omega] at h
      · exact MvPolynomial.isWeightedHomogeneous_zero R w _
    · rw [algebraMap_rat_mvPolynomial_eq]
      have h := (hβ (l - 2) j).C_mul (algebraMap ℚ R (4 * ((l : ℚ) - 2) ^ 2 - 1))
      rwa [show l - 2 + j - d = l + j - (d + 2) by omega] at h
  · rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;>
      simp [MvPolynomial.isWeightedHomogeneous_zero]

/-- `mulK2Op` lowers transcendental weight by `2` (sending $l < 2$ to $0$). -/
theorem isWeightedHomogeneous_mulK2Op {σ R : Type*} [CommRing R] [Algebra ℚ R] (w : σ → ℕ)
    {β : ℕ → ℕ → MvPolynomial σ R}
    (hβ : ∀ l j, MvPolynomial.IsWeightedHomogeneous w (β l j) (l + j)) (l j : ℕ) :
    MvPolynomial.IsWeightedHomogeneous w (mulK2Op β l j) (l + j - 2) :=
  isWeightedHomogeneous_mulK2Op_sub w 0 (fun a b ↦ by simpa using hβ a b) l j

private lemma isPiFree_mulK2Op_iterate {β : ℕ → ℕ → ZetaPoly} (hβ : ∀ l j, IsPiFree (β l j))
    (m l j : ℕ) : IsPiFree ((mulK2Op^[m] β) l j) := by
  induction m generalizing l j with
  | zero => exact hβ l j
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    by_cases hl2 : 2 ≤ l
    · rw [mulK2Op_apply]; simp only [hl2, true_and, ↓reduceIte]
      refine IsPiFree.sub ?_ ((isPiFree_algebraMap _).mul (ih (l - 2) j))
      split_ifs with hj
      · exact (isPiFree_algebraMap _).mul (ih (l - 1) (j - 1))
      · exact isPiFree_zero
    · rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> simp

/-- Proposition 2 (`MTDSPCM.tex:298-301`, `\eqref{degpi}`): for all $l \ge 1$ and $j \ge 0$,
$\deg_\pi(\beta_{\frac{1}{2}-l, l-j}) \le \min(2(l - 1), 2 \lfloor (l + j)/2 \rfloor)$. -/
theorem piDeg_symBeta_le_min {l : ℕ} (hl : 1 ≤ l) (j : ℕ) :
    piDeg (symBeta l j) ≤ min (2 * (l - 1)) (2 * ((l + j) / 2)) := by
  refine le_min ?_ ?_
  · rw [symBeta_eq_evenAct_symBetaTilde, evenAct_apply, Finset.sum_range_succ,
      mulK2Op_iterate_eq_zero_of_le _ hl le_rfl, mul_zero, add_zero]
    refine (piDeg_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    have hml : m < l := Finset.mem_range.mp hm
    have hpi_free : piDeg ((mulK2Op^[m] symBetaTilde) l j) = 0 :=
      (isPiFree_iff_piDeg_eq_zero _).mp (isPiFree_mulK2Op_iterate isPiFree_symBetaTilde m l j)
    have hpow_free : piDeg ((-1 : ZetaPoly) ^ m) = 0 := by
      rcases neg_one_pow_eq_or ZetaPoly m with h | h <;> rw [h]
      · simpa using piDeg_C 1
      · rw [piDeg_neg]; simpa using piDeg_C 1
    calc piDeg ((-1 : ZetaPoly) ^ m * symUSeries.coeff (2 * m) * (mulK2Op^[m] symBetaTilde) l j)
        ≤ piDeg ((-1 : ZetaPoly) ^ m * symUSeries.coeff (2 * m)) +
            piDeg ((mulK2Op^[m] symBetaTilde) l j) := piDeg_mul_le _ _
      _ ≤ piDeg ((-1 : ZetaPoly) ^ m) + piDeg (symUSeries.coeff (2 * m)) + 0 := by
          rw [hpi_free]; exact Nat.add_le_add_right (piDeg_mul_le _ _) 0
      _ ≤ 0 + 2 * m + 0 := by
          rw [hpow_free]; simpa [symUCoeff_apply] using piDeg_symUCoeff_le (2 * m)
      _ ≤ 2 * (l - 1) := by omega
  · have hle := piDeg_symBeta_le l j; rw [piDeg_def] at hle ⊢; omega

/-- At $l = 0$, $\deg_\pi(\beta_{\frac{1}{2}, -j}) = 0$. -/
theorem piDeg_symBeta_zero (j : ℕ) : piDeg (symBeta 0 j) = 0 :=
  (isPiFree_iff_piDeg_eq_zero _).mp (isPiFree_symBeta_zero j)

/-! ### 3. Hidden Even Gauge Symmetries and Density -/

/-- Multiplicative abelian gauge group $\mathcal{G}_{\mathrm{even}}$ of even formal power series
with constant term `1` (`MTDSPCM.tex:327`). -/
noncomputable def evenGaugeSubgroup (R : Type*) [CommRing R] : Subgroup (R⟦X⟧)ˣ where
  carrier := {g : (R⟦X⟧)ˣ |
    (g : R⟦X⟧).constantCoeff = 1 ∧ PowerSeries.rescale (-1 : R) (g : R⟦X⟧) = (g : R⟦X⟧)}
  one_mem' := ⟨by simp, by simp⟩
  mul_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by rw [Units.val_mul, map_mul, ha.2, hb.2]⟩
  inv_mem' {a} ha := by
    have ha0 := congrArg (PowerSeries.constantCoeff (R := R)) a.mul_inv
    rw [map_mul, ha.1, one_mul, map_one] at ha0
    have hr := congrArg (PowerSeries.rescale (-1 : R)) a.mul_inv
    rw [map_mul, ha.2, map_one] at hr
    refine ⟨ha0, ?_⟩
    rw [← one_mul (PowerSeries.rescale (-1 : R) ((a⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)), ← Units.inv_mul a,
      mul_assoc, hr, mul_one]

theorem mem_evenGaugeSubgroup_iff_rescale {R : Type*} [CommRing R]
    (g : (R⟦X⟧)ˣ) : g ∈ evenGaugeSubgroup R ↔
      (g : R⟦X⟧).constantCoeff = 1 ∧ PowerSeries.rescale (-1 : R) (g : R⟦X⟧) = (g : R⟦X⟧) := by
  rfl

private lemma two_mul_eq_zero_iff {R : Type*} [CommRing R] [Algebra ℚ R] {x : R} :
    2 * x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_zero]⟩
  have h2 : algebraMap ℚ R (1 / 2) * (2 * x) = 0 := by rw [h, mul_zero]
  rwa [← mul_assoc, show (2 : R) = algebraMap ℚ R 2 from (map_ofNat (algebraMap ℚ R) 2).symm,
    ← map_mul, one_div_mul_cancel (by norm_num), map_one, one_mul] at h2

private lemma rescale_neg_one_eq_self_iff {R : Type*} [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) :
    PowerSeries.rescale (-1 : R) f = f ↔ ∀ k, f.coeff (2 * k + 1) = 0 := by
  constructor
  · intro h k; have hk := congrArg (PowerSeries.coeff (2 * k + 1)) h
    rw [PowerSeries.coeff_rescale, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
      neg_one_mul] at hk
    exact two_mul_eq_zero_iff.mp (by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp hk)
  · intro h; ext n; rw [PowerSeries.coeff_rescale]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · simp [h k]

theorem mem_evenGaugeSubgroup_iff {R : Type*} [CommRing R] [Algebra ℚ R] (g : (R⟦X⟧)ˣ) :
    g ∈ evenGaugeSubgroup R ↔
      (g : R⟦X⟧).constantCoeff = 1 ∧ ∀ k, (g : R⟦X⟧).coeff (2 * k + 1) = 0 := by
  rw [mem_evenGaugeSubgroup_iff_rescale, rescale_neg_one_eq_self_iff]

/-- Cutoff subgroup $\mathcal{G}_{\mathrm{even}}^{(m)}$ of gauge transformations congruent to
`1` modulo $X^{2m}$ (`MTDSPCM.tex:327`). -/
noncomputable def evenGaugeCutoffSubgroup (R : Type*) [CommRing R] (m : ℕ) :
    Subgroup (R⟦X⟧)ˣ where
  carrier := {g : (R⟦X⟧)ˣ |
    g ∈ evenGaugeSubgroup R ∧ ∀ d < 2 * m, ((g : R⟦X⟧) - 1).coeff d = 0}
  one_mem' := ⟨(evenGaugeSubgroup R).one_mem, fun d _ ↦ by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨(evenGaugeSubgroup R).mul_mem ha.1 hb.1, fun d hd ↦ ?_⟩
    rw [Units.val_mul, show (a : R⟦X⟧) * (b : R⟦X⟧) - 1 =
        ((a : R⟦X⟧) - 1) * (b : R⟦X⟧) + ((b : R⟦X⟧) - 1) by ring,
      map_add, PowerSeries.coeff_mul, hb.2 d hd, add_zero]
    exact Finset.sum_eq_zero fun x hx ↦ by
      have := Finset.mem_antidiagonal.mp hx; rw [ha.2 x.1 (by omega), zero_mul]
  inv_mem' {a} ha := by
    refine ⟨(evenGaugeSubgroup R).inv_mem ha.1, fun d hd ↦ ?_⟩
    have hinv : ((a⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) - 1 =
        -(((a⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * ((a : R⟦X⟧) - 1)) := by
      rw [mul_sub, mul_one, Units.inv_mul]; ring
    rw [hinv, map_neg, PowerSeries.coeff_mul, Finset.sum_eq_zero fun x hx ↦ ?_, neg_zero]
    have := Finset.mem_antidiagonal.mp hx; rw [ha.2 x.2 (by omega), mul_zero]

theorem mem_evenGaugeCutoffSubgroup_iff {R : Type*} [CommRing R] (m : ℕ)
    (g : (R⟦X⟧)ˣ) : g ∈ evenGaugeCutoffSubgroup R m ↔
      g ∈ evenGaugeSubgroup R ∧ ∀ d < 2 * m, ((g : R⟦X⟧) - 1).coeff d = 0 := by rfl

private lemma rescale_neg_one_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R] {h : R⟦X⟧}
    (hh : h.constantCoeff = 0) :
    PowerSeries.rescale (-1 : R) ((PowerSeries.exp R).subst h : R⟦X⟧) =
      ((PowerSeries.exp R).subst (PowerSeries.rescale (-1 : R) h) : R⟦X⟧) := by
  rw [PowerSeries.rescale_eq_subst, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hh)
      (PowerSeries.HasSubst.smul_X' (-1 : R))]

private lemma coeff_subst_of_lt {R : Type*} [CommRing R]
    (f h : R⟦X⟧) (hf0 : f.constantCoeff = 0) (hh0 : h.constantCoeff = 0)
    {M : ℕ} (hh : ∀ d < M, h.coeff d = 0) {d : ℕ} (hd : d < M) :
    PowerSeries.coeff d (f.subst h : R⟦X⟧) = 0 := by
  have hpow (k : ℕ) (hk : 1 ≤ k) : ∀ i < M, (h ^ k).coeff i = 0 := by
    induction k with
    | zero => omega
    | succ k ih =>
      intro i hi; rcases eq_or_ne k 0 with rfl | hk0
      · simpa using hh i hi
      · rw [pow_succ, PowerSeries.coeff_mul]; exact Finset.sum_eq_zero fun x hx ↦ by
          have := Finset.mem_antidiagonal.mp hx; rw [ih (by omega) x.1 (by omega), zero_mul]
  rw [PowerSeries.coeff_subst_eq_sum_range f hh0 d]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [PowerSeries.coeff_zero_eq_constantCoeff, hf0]
  · rw [hpow k (Nat.pos_of_ne_zero hk0) d hd, smul_zero]

/-- Exponential-logarithmic characterization of $\mathcal{G}_{\mathrm{even}}^{(m)}$ for
$m \ge 1$ (`MTDSPCM.tex:327`). -/
theorem mem_evenGaugeCutoffSubgroup_iff_exists_log {R : Type*} [CommRing R] [Algebra ℚ R]
    {m : ℕ} (hm : 1 ≤ m) (g : (R⟦X⟧)ˣ) :
    g ∈ evenGaugeCutoffSubgroup R m ↔
      ∃ h : R⟦X⟧, (∀ d < 2 * m, h.coeff d = 0) ∧ (∀ k, h.coeff (2 * k + 1) = 0) ∧
        (g : R⟦X⟧) = (PowerSeries.exp R).subst h := by
  constructor
  · intro ⟨hg, hcut⟩
    refine ⟨PowerSeries.logOf (g : R⟦X⟧), ?_, ?_,
      (PowerSeries.subst_exp_logOf ((mem_evenGaugeSubgroup_iff g).mp hg).1).symm⟩
    · intro d hd; rw [PowerSeries.logOf_eq]
      exact coeff_subst_of_lt (PowerSeries.log R) ((g : R⟦X⟧) - 1)
        PowerSeries.constantCoeff_log (by simp [(mem_evenGaugeSubgroup_iff g).mp hg |>.1]) hcut hd
    · have hlog0 : (PowerSeries.logOf (g : R⟦X⟧)).constantCoeff = 0 :=
        PowerSeries.constantCoeff_logOf ((mem_evenGaugeSubgroup_iff g).mp hg).1
      have hresc0 : (PowerSeries.rescale (-1 : R)
          (PowerSeries.logOf (g : R⟦X⟧))).constantCoeff = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero,
          one_mul, PowerSeries.coeff_zero_eq_constantCoeff, hlog0]
      have hresc : PowerSeries.rescale (-1 : R) (PowerSeries.logOf (g : R⟦X⟧)) =
          PowerSeries.logOf (g : R⟦X⟧) := by
        rw [← PowerSeries.logOf_subst_exp hresc0, ← rescale_neg_one_subst_exp hlog0,
          PowerSeries.subst_exp_logOf ((mem_evenGaugeSubgroup_iff g).mp hg).1,
          ((mem_evenGaugeSubgroup_iff_rescale g).mp hg).2]
      exact (rescale_neg_one_eq_self_iff _).mp hresc
  · rintro ⟨h, hcut, hodd, hg_eq⟩
    have hh0 : h.constantCoeff = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact hcut 0 (by omega)
    have hresc : PowerSeries.rescale (-1 : R) (g : R⟦X⟧) = (g : R⟦X⟧) := by
      rw [hg_eq, rescale_neg_one_subst_exp hh0, (rescale_neg_one_eq_self_iff h).mpr hodd]
    refine ⟨(mem_evenGaugeSubgroup_iff_rescale g).mpr
        ⟨hg_eq ▸ PowerSeries.constantCoeff_subst_exp hh0, hresc⟩, fun d hd ↦ ?_⟩
    rw [hg_eq]; rcases eq_or_ne d 0 with rfl | hd0
    · simp only [map_sub, PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.constantCoeff_subst_exp hh0, map_one, sub_self]
    · rw [map_sub, show (1 : R⟦X⟧).coeff d = 0 by simp [PowerSeries.coeff_one, hd0], sub_zero]
      have ha := PowerSeries.HasSubst.of_constantCoeff_zero' hh0
      have hexp_sub : PowerSeries.coeff d (((PowerSeries.exp R - 1).subst h : R⟦X⟧)) =
          PowerSeries.coeff d (((PowerSeries.exp R).subst h : R⟦X⟧)) := by
        rw [PowerSeries.subst_sub ha, ← PowerSeries.coe_substAlgHom ha, map_one, map_sub,
          show (1 : R⟦X⟧).coeff d = 0 by simp [PowerSeries.coeff_one, hd0], sub_zero]
      rw [← hexp_sub]
      exact coeff_subst_of_lt (PowerSeries.exp R - 1) h
        (by simp [PowerSeries.constantCoeff_exp]) hh0 hcut hd

private lemma isWeightedHomogeneous_coeff_inv_of_constantCoeff_one {g gInv : ZetaPoly⟦X⟧}
    (hinv : gInv * g = 1) (hg0 : g.constantCoeff = 1)
    (hg : ∀ n, MvPolynomial.IsWeightedHomogeneous zetaWeight (g.coeff n) n) (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous zetaWeight (gInv.coeff n) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have h0 := congrArg (PowerSeries.constantCoeff (R := ZetaPoly)) hinv
      rw [map_mul, hg0, mul_one, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff] at h0
      rw [h0]; exact MvPolynomial.isWeightedHomogeneous_one ℚ zetaWeight
    | succ m =>
      have hm1 := congrArg (PowerSeries.coeff (m + 1)) hinv
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ gInv.coeff i * g.coeff j),
        Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hg0,
        mul_one] at hm1
      rw [eq_neg_of_add_eq_zero_right hm1]
      refine MvPolynomial.IsWeightedHomogeneous.neg
        (isWeightedHomogeneous_sum_local _ _ fun i hi ↦ ?_)
      have him : i < m + 1 := Finset.mem_range.mp hi
      have hmul := (ih i him).mul (hg (m + 1 - i))
      rwa [show i + (m + 1 - i) = m + 1 by omega] at hmul

/-- Transcendentality-preserving even gauge subgroup $\mathcal{G}_{\mathrm{even}}^t \subseteq
\mathcal{G}_{\mathrm{even}}$ over `ZetaPoly` (`MTDSPCM.tex:327-329`). -/
noncomputable def evenGaugeTransSubgroup : Subgroup (ZetaPoly⟦X⟧)ˣ where
  carrier := {g : (ZetaPoly⟦X⟧)ˣ | g ∈ evenGaugeSubgroup ZetaPoly ∧
    ∀ n, MvPolynomial.IsWeightedHomogeneous zetaWeight ((g : ZetaPoly⟦X⟧).coeff n) n}
  one_mem' := ⟨(evenGaugeSubgroup ZetaPoly).one_mem, fun n ↦ by
    cases n with
    | zero => simpa using MvPolynomial.isWeightedHomogeneous_one ℚ zetaWeight
    | succ k => simp [PowerSeries.coeff_one, MvPolynomial.isWeightedHomogeneous_zero]⟩
  mul_mem' {a b} ha hb := by
    refine ⟨(evenGaugeSubgroup ZetaPoly).mul_mem ha.1 hb.1, fun n ↦ ?_⟩
    rw [Units.val_mul, PowerSeries.coeff_mul]
    refine isWeightedHomogeneous_sum_local _ _ fun x hx ↦ ?_
    have hmul := (ha.2 x.1).mul (hb.2 x.2); rwa [Finset.mem_antidiagonal.mp hx] at hmul
  inv_mem' {a} ha := ⟨(evenGaugeSubgroup ZetaPoly).inv_mem ha.1,
    isWeightedHomogeneous_coeff_inv_of_constantCoeff_one a.inv_val
      ((mem_evenGaugeSubgroup_iff a).mp ha.1).1 ha.2⟩

theorem mem_evenGaugeTransSubgroup_iff (g : (ZetaPoly⟦X⟧)ˣ) :
    g ∈ evenGaugeTransSubgroup ↔ g ∈ evenGaugeSubgroup ZetaPoly ∧
      ∀ n, MvPolynomial.IsWeightedHomogeneous zetaWeight ((g : ZetaPoly⟦X⟧).coeff n) n := by rfl

/-- Transcendentality-preserving cutoff gauge subgroup $\mathcal{G}_{\mathrm{even}}^{(m),t}$
(`MTDSPCM.tex:327`). -/
noncomputable def evenGaugeCutoffTransSubgroup (m : ℕ) : Subgroup (ZetaPoly⟦X⟧)ˣ where
  carrier := {g : (ZetaPoly⟦X⟧)ˣ | g ∈ evenGaugeCutoffSubgroup ZetaPoly m ∧
    ∀ n, MvPolynomial.IsWeightedHomogeneous zetaWeight ((g : ZetaPoly⟦X⟧).coeff n) n}
  one_mem' := ⟨(evenGaugeCutoffSubgroup ZetaPoly m).one_mem, evenGaugeTransSubgroup.one_mem.2⟩
  mul_mem' ha hb := ⟨(evenGaugeCutoffSubgroup ZetaPoly m).mul_mem ha.1 hb.1,
    (evenGaugeTransSubgroup.mul_mem ⟨ha.1.1, ha.2⟩ ⟨hb.1.1, hb.2⟩).2⟩
  inv_mem' ha := ⟨(evenGaugeCutoffSubgroup ZetaPoly m).inv_mem ha.1,
    (evenGaugeTransSubgroup.inv_mem ⟨ha.1.1, ha.2⟩).2⟩

theorem mem_evenGaugeCutoffTransSubgroup_iff (m : ℕ) (g : (ZetaPoly⟦X⟧)ˣ) :
    g ∈ evenGaugeCutoffTransSubgroup m ↔ g ∈ evenGaugeCutoffSubgroup ZetaPoly m ∧
      ∀ n, MvPolynomial.IsWeightedHomogeneous zetaWeight ((g : ZetaPoly⟦X⟧).coeff n) n := by rfl

/-- Unit element in `(ZetaPoly⟦X⟧)ˣ` corresponding to the even-zeta factor $U(X)$. -/
noncomputable def symUSeriesUnit : (ZetaPoly⟦X⟧)ˣ where
  val := symUSeries
  inv := symUInvSeries
  val_inv := symUSeries_mul_symUInvSeries
  inv_val := mul_comm symUSeries symUInvSeries ▸ symUSeries_mul_symUInvSeries

@[simp] theorem coe_symUSeriesUnit : (symUSeriesUnit : ZetaPoly⟦X⟧) = symUSeries := by rfl

theorem symUSeriesUnit_mem_evenGaugeTransSubgroup : symUSeriesUnit ∈ evenGaugeTransSubgroup := by
  refine ⟨(mem_evenGaugeSubgroup_iff symUSeriesUnit).mpr ⟨by simp [symUSeries_def],
    fun k ↦ by simpa [symUCoeff_apply] using symUCoeff_odd k⟩, fun n ↦ ?_⟩
  simpa [symUCoeff_apply] using isWeightedHomogeneous_symUCoeff n

theorem symUSeriesUnit_mem_evenGaugeCutoffTransSubgroup_one :
    symUSeriesUnit ∈ evenGaugeCutoffTransSubgroup 1 := by
  have htrans := symUSeriesUnit_mem_evenGaugeTransSubgroup
  refine ⟨⟨htrans.1, fun d hd ↦ ?_⟩, htrans.2⟩
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  · simp [symUSeries_def]
  · simpa [symUCoeff_apply, PowerSeries.coeff_one] using symUCoeff_odd 0

/-- Every gauge transformation in $\mathcal{G}_{\mathrm{even}}^{(m)}$ leaves
$\beta_{\frac{1}{2}-l, l-j}$ invariant for all $l \le m$ (`MTDSPCM.tex:327`). -/
theorem evenAct_invariant_of_mem_evenGaugeCutoffSubgroup {R : Type*} [CommRing R] [Algebra ℚ R]
    {m l : ℕ} (hl : l ≤ m) {g : (R⟦X⟧)ˣ}
    (hg : g ∈ evenGaugeCutoffSubgroup R m) (β : ℕ → ℕ → R) (j : ℕ) :
    evenAct (g : R⟦X⟧) β l j = β l j := by
  rw [evenAct_apply, Finset.sum_range_succ']
  have htail : (∑ k ∈ Finset.range l, (-1 : R) ^ (k + 1) * (g : R⟦X⟧).coeff (2 * (k + 1)) *
      (mulK2Op^[k + 1] β) l j) = 0 := Finset.sum_eq_zero fun k hk ↦ by
    have hkl : k + 1 ≤ l := Finset.mem_range.mp hk
    by_cases hkm : k + 1 < m
    · have hcut := hg.2 (2 * (k + 1)) (by omega)
      rw [map_sub, show (1 : R⟦X⟧).coeff (2 * (k + 1)) = 0 by
        simp [PowerSeries.coeff_one], sub_zero] at hcut
      rw [hcut, mul_zero, zero_mul]
    · rw [mulK2Op_iterate_eq_zero_of_le β (by omega) (by omega), mul_zero]
  have hg0 : (g : R⟦X⟧).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact ((mem_evenGaugeSubgroup_iff g).mp hg.1).1
  rw [htail, zero_add]; simp [hg0]

/-- Every transformation in $\mathcal{G}_{\mathrm{even}}^t$ preserves uniform transcendentality
$w(\beta_{\frac{1}{2}-l, l-j}) = l + j$ (`MTDSPCM.tex:327`). -/
theorem isWeightedHomogeneous_evenAct_of_mem_evenGaugeTransSubgroup
    {g : (ZetaPoly⟦X⟧)ˣ} (hg : g ∈ evenGaugeTransSubgroup) {β : ℕ → ℕ → ZetaPoly}
    (hβ : ∀ l j, MvPolynomial.IsWeightedHomogeneous zetaWeight (β l j) (l + j)) (l j : ℕ) :
    MvPolynomial.IsWeightedHomogeneous zetaWeight (evenAct (g : ZetaPoly⟦X⟧) β l j) (l + j) := by
  have hiter : ∀ m l j, MvPolynomial.IsWeightedHomogeneous zetaWeight
      ((mulK2Op^[m] β) l j) (l + j - 2 * m) := fun m ↦ by
    induction m with
    | zero => exact hβ
    | succ m ih =>
      intro a b; rw [Function.iterate_succ_apply']
      simpa [show 2 * m + 2 = 2 * (m + 1) by omega] using
        isWeightedHomogeneous_mulK2Op_sub zetaWeight (2 * m) ih a b
  rw [evenAct_apply]; refine isWeightedHomogeneous_sum_local _ _ fun m _ ↦ ?_
  by_cases hm : 2 * m ≤ l + j
  · have hmul := (hg.2 (2 * m)).mul (hiter m l j)
    rw [show 2 * m + (l + j - 2 * m) = l + j by omega] at hmul
    rcases neg_one_pow_eq_or ZetaPoly m with hsign | hsign <;> rw [hsign]
    · rwa [one_mul]
    · rw [neg_one_mul, neg_mul]; exact hmul.neg
  · rw [mulK2Op_iterate_eq_zero_of_weight_lt β (by omega), mul_zero]
    exact MvPolynomial.isWeightedHomogeneous_zero ℚ zetaWeight (l + j)

private lemma isWeightedHomogeneous_pow_coeff {f : ZetaPoly⟦X⟧}
    (hf : ∀ n, MvPolynomial.IsWeightedHomogeneous zetaWeight (f.coeff n) n) (k n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous zetaWeight ((f ^ k).coeff n) n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero]; cases n with
    | zero => simpa using MvPolynomial.isWeightedHomogeneous_one ℚ zetaWeight
    | succ n => simp [PowerSeries.coeff_one, MvPolynomial.isWeightedHomogeneous_zero]
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine isWeightedHomogeneous_sum_local _ _ fun x hx ↦ ?_
    have hmul := (ih x.1).mul (hf x.2); rwa [Finset.mem_antidiagonal.mp hx] at hmul

private lemma exp_subst_mem_evenGaugeTransSubgroup {h : ZetaPoly⟦X⟧}
    (hh0 : h.constantCoeff = 0) (hh_odd : ∀ k, h.coeff (2 * k + 1) = 0)
    (hh_wh : ∀ n, MvPolynomial.IsWeightedHomogeneous zetaWeight (h.coeff n) n) :
    ∃ g : (ZetaPoly⟦X⟧)ˣ, (g : ZetaPoly⟦X⟧) = (PowerSeries.exp ZetaPoly).subst h ∧
      g ∈ evenGaugeTransSubgroup := by
  have hh0_neg : (-h).constantCoeff = 0 := by simp [hh0]
  have hprod : ((PowerSeries.exp ZetaPoly).subst h : ZetaPoly⟦X⟧) *
      ((PowerSeries.exp ZetaPoly).subst (-h) : ZetaPoly⟦X⟧) = 1 := by
    have hc1 := PowerSeries.constantCoeff_subst_exp hh0
    have hc2 := PowerSeries.constantCoeff_subst_exp hh0_neg
    have hlog : PowerSeries.logOf (((PowerSeries.exp ZetaPoly).subst h : ZetaPoly⟦X⟧) *
        ((PowerSeries.exp ZetaPoly).subst (-h) : ZetaPoly⟦X⟧)) =
        PowerSeries.logOf (1 : ZetaPoly⟦X⟧) := by
      rw [PowerSeries.logOf_mul hc1 hc2, PowerSeries.logOf_subst_exp hh0,
        PowerSeries.logOf_subst_exp hh0_neg, add_neg_cancel, PowerSeries.logOf_one]
    exact (PowerSeries.logOf_inj (by rw [map_mul, hc1, hc2, mul_one]) (by simp)).mp hlog
  let g : (ZetaPoly⟦X⟧)ˣ :=
    { val := (PowerSeries.exp ZetaPoly).subst h, inv := (PowerSeries.exp ZetaPoly).subst (-h),
      val_inv := hprod, inv_val := (mul_comm _ _).trans hprod }
  refine ⟨g, rfl, (mem_evenGaugeSubgroup_iff_rescale g).mpr
      ⟨PowerSeries.constantCoeff_subst_exp hh0, by
        dsimp [g]; rw [rescale_neg_one_subst_exp hh0, (rescale_neg_one_eq_self_iff h).mpr hh_odd]⟩,
    fun n ↦ ?_⟩
  dsimp [g]; rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp ZetaPoly) hh0 n]
  refine isWeightedHomogeneous_sum_local _ _ fun k _ ↦ ?_
  rw [PowerSeries.coeff_exp, smul_eq_mul, algebraMap_rat_mvPolynomial_eq]
  exact (isWeightedHomogeneous_pow_coeff hh_wh k n).C_mul _

private lemma map_subst_exp {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →+* S) {h : R⟦X⟧} (hh : h.constantCoeff = 0) :
    PowerSeries.map φ ((PowerSeries.exp R).subst h : R⟦X⟧) =
      ((PowerSeries.exp S).subst (PowerSeries.map φ h) : S⟦X⟧) := by
  have hh' : (PowerSeries.map φ h).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hh, map_zero]
  ext d; rw [PowerSeries.coeff_map, PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp R) hh d,
    PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp S) hh' d, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_exp, PowerSeries.coeff_exp, smul_eq_mul, smul_eq_mul,
    map_mul, ringHom_algebraMap_rat, ← PowerSeries.coeff_map, map_pow]

/-- Density of $\mathcal{G}_{\mathrm{even}}^t$ in $\mathcal{G}_{\mathrm{even}}(\mathbb{R})$
under `PowerSeries.WithPiTopology` (`MTDSPCM.tex:327-329`). -/
theorem dense_zetaEval_evenGaugeTransSubgroup :
    closure ((fun g : (ZetaPoly⟦X⟧)ˣ ↦ PowerSeries.map zetaEval (g : ZetaPoly⟦X⟧)) ''
        (evenGaugeTransSubgroup : Set (ZetaPoly⟦X⟧)ˣ)) =
      {g : ℝ⟦X⟧ | g.constantCoeff = 1 ∧ ∀ k, g.coeff (2 * k + 1) = 0} := by
  set S : Set (ℝ⟦X⟧) := {g : ℝ⟦X⟧ | g.constantCoeff = 1 ∧ ∀ k, g.coeff (2 * k + 1) = 0}
  set im : Set (ℝ⟦X⟧) := (fun g : (ZetaPoly⟦X⟧)ˣ ↦ PowerSeries.map zetaEval (g : ZetaPoly⟦X⟧)) ''
    (evenGaugeTransSubgroup : Set (ZetaPoly⟦X⟧)ˣ)
  have him_sub : im ⊆ S := by
    rintro _ ⟨g, hg, rfl⟩; have hg' := (mem_evenGaugeSubgroup_iff g).mp hg.1
    refine ⟨?_, fun k ↦ by rw [PowerSeries.coeff_map, hg'.2 k, map_zero]⟩
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hg'.1, map_one]
  have hS_closed : IsClosed S := by
    rw [show S = {g : ℝ⟦X⟧ | g.constantCoeff = 1} ∩
      ⋂ k : ℕ, {g : ℝ⟦X⟧ | g.coeff (2 * k + 1) = 0} by ext g; simp [S]]
    exact (isClosed_singleton.preimage
      (PowerSeries.WithPiTopology.continuous_constantCoeff (R := ℝ))).inter
      (isClosed_iInter fun k ↦ isClosed_singleton.preimage
        (PowerSeries.WithPiTopology.continuous_coeff (R := ℝ) (2 * k + 1)))
  refine Set.Subset.antisymm (closure_minimal him_sub hS_closed) ?_
  intro g hg; set h : ℝ⟦X⟧ := PowerSeries.logOf g
  have hh0 : h.constantCoeff = 0 := PowerSeries.constantCoeff_logOf hg.1
  have hh_odd : ∀ k, h.coeff (2 * k + 1) = 0 := by
    have hresc0 : (PowerSeries.rescale (-1 : ℝ) h).constantCoeff = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, hh0]
    have hresc : PowerSeries.rescale (-1 : ℝ) h = h := by
      rw [← PowerSeries.logOf_subst_exp hresc0, ← rescale_neg_one_subst_exp hh0,
        PowerSeries.subst_exp_logOf hg.1, (rescale_neg_one_eq_self_iff g).mpr hg.2]
    exact (rescale_neg_one_eq_self_iff h).mp hresc
  have hq_exists (M n : ℕ) : ∃ q : ℚ,
      |(q : ℝ) * (Real.pi ^ 2) ^ n - h.coeff (2 * n)| < ((M : ℝ) + 1)⁻¹ := by
    have hpi_pos : 0 < (Real.pi ^ 2) ^ n := by positivity
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_dist_lt
      (h.coeff (2 * n) / (Real.pi ^ 2) ^ n)
      (by positivity : 0 < ((M : ℝ) + 1)⁻¹ / (Real.pi ^ 2) ^ n)
    refine ⟨q, ?_⟩
    calc |(q : ℝ) * (Real.pi ^ 2) ^ n - h.coeff (2 * n)|
        = |(h.coeff (2 * n) / (Real.pi ^ 2) ^ n - (q : ℝ)) * (Real.pi ^ 2) ^ n| := by
          rw [sub_mul, div_mul_cancel₀ _ hpi_pos.ne', abs_sub_comm]
      _ = |h.coeff (2 * n) / (Real.pi ^ 2) ^ n - (q : ℝ)| * (Real.pi ^ 2) ^ n := by
          rw [abs_mul, abs_of_pos hpi_pos]
      _ < (((M : ℝ) + 1)⁻¹ / (Real.pi ^ 2) ^ n) * (Real.pi ^ 2) ^ n :=
          mul_lt_mul_of_pos_right (by simpa [Real.dist_eq] using hq) hpi_pos
      _ = ((M : ℝ) + 1)⁻¹ := div_mul_cancel₀ _ hpi_pos.ne'
  choose q hq using hq_exists
  let hPoly (M : ℕ) : ZetaPoly⟦X⟧ := ∑ n ∈ Finset.Icc 1 M,
    PowerSeries.C (algebraMap ℚ ZetaPoly (q M n) * symPiSq ^ n) * PowerSeries.X ^ (2 * n)
  have hhPoly_coeff (M d : ℕ) : (hPoly M).coeff d =
      if ∃ n ∈ Finset.Icc 1 M, d = 2 * n then
        algebraMap ℚ ZetaPoly (q M (d / 2)) * symPiSq ^ (d / 2) else 0 := by
    simp only [hPoly, map_sum, PowerSeries.coeff_C_mul_X_pow]
    split_ifs with hex
    · obtain ⟨n, hn, rfl⟩ := hex
      rw [Finset.sum_eq_single n (fun k _ hkn ↦ ite_eq_right_iff.mpr fun _ ↦ absurd (by omega) hkn)
        (fun hni ↦ absurd hn hni), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Nat.mul_div_cancel_left _ (by norm_num)]
    · exact Finset.sum_eq_zero fun n hn ↦
        ite_eq_right_iff.mpr fun hdn ↦ False.elim (hex ⟨n, hn, hdn⟩)
  have hhPoly_coeff_even (M n : ℕ) (hn : n ∈ Finset.Icc 1 M) :
      (hPoly M).coeff (2 * n) = algebraMap ℚ ZetaPoly (q M n) * symPiSq ^ n := by
    rw [hhPoly_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨n, hn, rfl⟩ h),
      Nat.mul_div_cancel_left _ (by norm_num)]
  have hhPoly0 (M : ℕ) : (hPoly M).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hhPoly_coeff, ite_eq_right_iff]
    rintro ⟨n, hn, h0⟩; have := (Finset.mem_Icc.mp hn).1; omega
  have hhPoly_odd (M k : ℕ) : (hPoly M).coeff (2 * k + 1) = 0 := by
    rw [hhPoly_coeff, ite_eq_right_iff]; rintro ⟨n, _, h⟩; omega
  have hhPoly_wh (M d : ℕ) :
      MvPolynomial.IsWeightedHomogeneous zetaWeight ((hPoly M).coeff d) d := by
    rw [hhPoly_coeff]; split_ifs with hex
    · obtain ⟨n, _, rfl⟩ := hex
      rw [Nat.mul_div_cancel_left n (by norm_num : 0 < 2), algebraMap_rat_mvPolynomial_eq,
        show 2 * n = n * 2 by ring]
      exact (isWeightedHomogeneous_symPiSq.pow n).C_mul (q M n)
    · exact MvPolynomial.isWeightedHomogeneous_zero ℚ zetaWeight d
  choose gPoly hgPoly_eq hgPoly_mem using
    fun M ↦ exp_subst_mem_evenGaugeTransSubgroup (hhPoly0 M) (hhPoly_odd M) (hhPoly_wh M)
  have htend_h :
      Filter.Tendsto (fun M ↦ PowerSeries.map zetaEval (hPoly M)) Filter.atTop (𝓝 h) := by
    rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro d
    rcases Nat.even_or_odd d with ⟨n, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul]; rcases eq_or_ne n 0 with rfl | hn0
      · simp only [mul_zero, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
          hhPoly0, map_zero, hh0]; exact tendsto_const_nhds
      · rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨max N n, fun M hM ↦ ?_⟩
        rw [PowerSeries.coeff_map, hhPoly_coeff_even M n
          (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, le_trans (le_max_right _ _) hM⟩),
          map_mul, map_pow, zetaEval_algebraMap, zetaEval_symPiSq, Real.dist_eq]
        have hinv : ((M : ℝ) + 1)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
          rw [one_div]; refine inv_anti₀ (by positivity) ?_
          exact_mod_cast Nat.add_le_add_right (le_trans (le_max_left _ _) hM) 1
        exact (hq M n).trans_le (hinv.trans hN.le)
    · simp only [PowerSeries.coeff_map, hhPoly_odd, map_zero, hh_odd k]; exact tendsto_const_nhds
  have htend_g : Filter.Tendsto
      (fun M ↦ PowerSeries.map zetaEval ((gPoly M : (ZetaPoly⟦X⟧)ˣ) : ZetaPoly⟦X⟧))
      Filter.atTop (𝓝 g) := by
    have hmap (M : ℕ) : PowerSeries.map zetaEval ((gPoly M : (ZetaPoly⟦X⟧)ˣ) : ZetaPoly⟦X⟧) =
        ((PowerSeries.exp ℝ).subst (PowerSeries.map zetaEval (hPoly M)) : ℝ⟦X⟧) := by
      rw [hgPoly_eq M, map_subst_exp zetaEval (hhPoly0 M)]
    simp_rw [hmap]
    rw [← PowerSeries.subst_exp_logOf hg.1, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro d
    have hreal0 (M : ℕ) : (PowerSeries.map zetaEval (hPoly M)).constantCoeff = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, hhPoly0 M, map_zero]
    have hterm (M : ℕ) : PowerSeries.coeff d
        (((PowerSeries.exp ℝ).subst (PowerSeries.map zetaEval (hPoly M)) : ℝ⟦X⟧)) =
        ∑ k ∈ Finset.range (d + 1), (PowerSeries.exp ℝ).coeff k •
          ((PowerSeries.map zetaEval (hPoly M) ^ k).coeff d) :=
      PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp ℝ) (hreal0 M) d
    rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp ℝ) hh0 d]; simp_rw [hterm]
    have hsum : ∀ s : Finset ℕ, Filter.Tendsto (fun M ↦ ∑ k ∈ s,
        (PowerSeries.exp ℝ).coeff k • ((PowerSeries.map zetaEval (hPoly M) ^ k).coeff d))
        Filter.atTop (𝓝 (∑ k ∈ s, (PowerSeries.exp ℝ).coeff k • (h ^ k).coeff d)) :=
      fun s ↦ Finset.induction_on s (by simp) fun k s hks ih ↦ by
        simp only [Finset.sum_insert hks]
        exact (Filter.Tendsto.smul tendsto_const_nhds
          ((((PowerSeries.WithPiTopology.continuous_coeff (R := ℝ) d).comp
            (continuous_pow k)).tendsto h).comp htend_h)).add ih
    exact hsum _
  exact mem_closure_of_tendsto htend_g
    (Filter.Eventually.of_forall fun M ↦ ⟨gPoly M, hgPoly_mem M, rfl⟩)


end Papers.arxiv_2606_09972

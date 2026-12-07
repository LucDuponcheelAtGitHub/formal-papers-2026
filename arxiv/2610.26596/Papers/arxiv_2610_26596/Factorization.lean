module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht Verbeken, Arne Vanhoyweghen, Vincent
   Ginis, "Rational Dyck Excursion Counts as Sums of Generalized Fuss-Catalan Products",
   arXiv:2610.26596, https://arxiv.org/abs/2610.26596v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26596.FussCatalan
public import Papers.arxiv_2610_26596.WalkSplits
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Inverse

import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Walk Generating-Function Factorization, Grossman-Bizley Formula, and Endpoint Series

Formal power-series and Laurent-polynomial generating functions for unrestricted jump walks, weak
and strict excursions, initial-minimum walks, and meanders, together with the unique three-factor
Wiener-Hopf / Gessel exponential factorization, the Grossman-Bizley excursion formula, endpoint
exponential extraction identities, and Fuss-Catalan expansions of the logarithmic endpoint series,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_26596.weakExcursionSeries`, `strictExcursionSeries`,
  `weakExcursionSeries_mul_one_sub_strictExcursionSeries`, `strictExcursionSeries_eq_one_sub_inv`,
  `weakExcursionSeries_eq_exp_grossmanBizley`: excursion generating functions and Grossman-Bizley
  identity.
- `Papers.arxiv_2610_26596.stepLaurent`, `walkGenSeries`, `logWalkNeg`, `logWalkZero`,
  `logWalkPos`, `IsLaurentSupportedOn`, `walkGenSeries_eq_exp_mul`,
  `eq_exp_of_mul_eq_walkGenSeries`: Laurent step polynomial, unrestricted walk generating series,
  logarithmic splitting, and uniqueness of the three-factor decomposition.
- `Papers.arxiv_2610_26596.initialMinGenSeries`, `weakExcursionStepSeries`,
  `posMeanderGenSeries`, `weakMeanderGenSeries`, `weakExcursionStepSeries_eq_exp_logWalkZero`,
  `posMeanderGenSeries_eq_exp_logWalkPos`, `weakMeanderGenSeries_eq_exp_add`,
  `one_sub_mul_weakMeanderGenSeries_eq_exp_neg`: combinatorial factor generating functions.
- `Papers.arxiv_2610_26596.logEndpointUp`, `logEndpointDown`,
  `strictExcursionCount_eq_coeff_exp_logEndpointUp`,
  `weakExcursionCount_eq_neg_coeff_exp_logEndpointDown`,
  `firstEntryCount_eq_coeff_exp_logEndpointUp`, `coeff_logEndpointDown_eq_fussCatalan`,
  `coeff_logEndpointUp_eq_fussCatalan`, `coeff_prod_logEndpointDown`,
  `coeff_prod_logEndpointUp`: endpoint logarithmic series, bivariate exponential identities, and
  Fuss-Catalan expansions.

## Source correspondence

- Section 1: `weakExcursionSeries`,
  `strictExcursionSeries`, `weakExcursionSeries_mul_one_sub_strictExcursionSeries`,
  `strictExcursionSeries_eq_one_sub_inv`, `weakExcursionSeries_eq_exp_grossmanBizley`.
- Subsection 3.1 (`\label{secproof}`, Lemma 2 `\label{lemendpoints}`): `stepLaurent`,
  `stepLaurent_three_two_sq`, `coeff_stepLaurent_pow`,
  `walkGenSeries`, `coeff_succ_logOf_walkGenSeries`, `logWalkNeg`, `logWalkZero`, `logWalkPos`,
  `logOf_walkGenSeries_eq_add`, `walkGenSeries_eq_exp_mul`, `eq_exp_of_mul_eq_walkGenSeries`,
  `initialMinGenSeries`, `weakExcursionStepSeries`, `posMeanderGenSeries`, `weakMeanderGenSeries`,
  `initialMin_mul_weakExcursion_mul_posMeander`, `initialMinGenSeries_eq_exp_logWalkNeg`,
  `weakExcursionStepSeries_eq_exp_logWalkZero`, `posMeanderGenSeries_eq_exp_logWalkPos`,
  `weakMeanderGenSeries_eq_mul`, `weakMeanderGenSeries_eq_exp_add`,
  `one_sub_mul_weakMeanderGenSeries_eq_exp_neg`, `logEndpointUp`, `logEndpointDown`,
  `coeff_two_logEndpointUp_three_two_one`, `strictExcursionCount_eq_coeff_posMeanderGenSeries`,
  `mk_coeff_neg_q_exp_neg_logWalkNeg`, `strictExcursionCount_eq_coeff_exp_logEndpointUp`,
  `weakExcursionCount_eq_neg_coeff_exp_logEndpointDown`.
- Subsection 3.2: `coeff_logEndpointDown_eq_of_dvd`,
  `coeff_logEndpointDown_eq_zero_of_not_exists`, `coeff_logEndpointDown_eq_fussCatalan`,
  `coeff_logEndpointUp_eq_of_dvd`, `coeff_logEndpointUp_eq_zero_of_not_exists`,
  `coeff_logEndpointUp_eq_fussCatalan`, `coeff_prod_logEndpointDown`, `coeff_prod_logEndpointUp`.
- Section 7:
  `firstEntryCount_eq_coeff_posMeanderGenSeries`, `firstEntryCount_eq_coeff_exp_logWalkPos`,
  `firstEntryCount_eq_coeff_exp_logEndpointUp`, `firstEntryCount_eq_sum_partitions`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26596

open scoped PowerSeries

/-! ### Excursion Generating Functions and First-Return Inversion -/

/-- Formal power series `E(z) = ∑_{n ≥ 0} E_n^{(p, q)} z^n` enumerating weak excursions by size. -/
noncomputable def weakExcursionSeries (p q : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (weakExcursionCount p q n : ℚ)
/-- Explicit definition of `weakExcursionSeries`. -/
theorem weakExcursionSeries_def (p q : ℕ) :
    weakExcursionSeries p q = PowerSeries.mk fun n ↦ (weakExcursionCount p q n : ℚ) := by rfl
/-- Coefficient `[z^n] E(z)` equals `(weakExcursionCount p q n : ℚ)`. -/
@[simp, grind =] theorem coeff_weakExcursionSeries (p q n : ℕ) :
    PowerSeries.coeff n (weakExcursionSeries p q) = (weakExcursionCount p q n : ℚ) :=
  PowerSeries.coeff_mk n _
/-- Constant coefficient `E(0) = 1`. -/
@[simp, grind =] theorem constantCoeff_weakExcursionSeries (p q : ℕ) :
    PowerSeries.constantCoeff (weakExcursionSeries p q) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_weakExcursionSeries,
    weakExcursionCount_zero, Nat.cast_one]
/-- Formal power series `T(z) = ∑_{n ≥ 0} T_n^{(p, q)} z^n` enumerating strict excursions. -/
noncomputable def strictExcursionSeries (p q : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (strictExcursionCount p q n : ℚ)
/-- Explicit definition of `strictExcursionSeries`. -/
theorem strictExcursionSeries_def (p q : ℕ) :
    strictExcursionSeries p q = PowerSeries.mk fun n ↦ (strictExcursionCount p q n : ℚ) := by rfl
/-- Coefficient `[z^n] T(z)` equals `(strictExcursionCount p q n : ℚ)`. -/
@[simp, grind =] theorem coeff_strictExcursionSeries (p q n : ℕ) :
    PowerSeries.coeff n (strictExcursionSeries p q) = (strictExcursionCount p q n : ℚ) :=
  PowerSeries.coeff_mk n _
/-- Constant coefficient `T(0) = 0`. -/
@[simp, grind =] theorem constantCoeff_strictExcursionSeries (p q : ℕ) :
    PowerSeries.constantCoeff (strictExcursionSeries p q) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_strictExcursionSeries,
    strictExcursionCount_zero, Nat.cast_zero]
/-- First-return generating-function relation `E(z) (1 - T(z)) = 1` for coprime positive jumps. -/
theorem weakExcursionSeries_mul_one_sub_strictExcursionSeries {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) :
    weakExcursionSeries p q * (1 - strictExcursionSeries p q) = 1 := by
  ext n; rw [mul_sub, mul_one, map_sub]
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), coeff_weakExcursionSeries,
      mul_comm, PowerSeries.coeff_mul, weakExcursionCount_succ_eq_sum hp hq hpq (Nat.succ_pos m),
      Nat.cast_sum, sub_eq_zero]
    simp_rw [coeff_strictExcursionSeries, coeff_weakExcursionSeries, ← Nat.cast_mul]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ij hij hnot ↦ ?_
    have hij0 : ij.1 = 0 := by
      have h := Finset.mem_filter.not.mp hnot; push Not at h; have := h hij; omega
    simp [hij0]
/-- Multiplicative inverse relation `E(z) = (1 - T(z))⁻¹` in `ℚ⟦X⟧` for coprime positive jumps. -/
theorem weakExcursionSeries_eq_inv_one_sub {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) :
    weakExcursionSeries p q = (1 - strictExcursionSeries p q)⁻¹ :=
  (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
    (weakExcursionSeries_mul_one_sub_strictExcursionSeries hp hq hpq)
/-- Expressing the strict excursion series via the weak excursion series: `T(z) = 1 - E(z)⁻¹`. -/
theorem strictExcursionSeries_eq_one_sub_inv {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) :
    strictExcursionSeries p q = 1 - (weakExcursionSeries p q)⁻¹ := by
  have hinv : 1 - strictExcursionSeries p q = (weakExcursionSeries p q)⁻¹ :=
    (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
      (by rw [mul_comm]; exact weakExcursionSeries_mul_one_sub_strictExcursionSeries hp hq hpq)
  rw [← hinv, sub_sub_cancel]

/-! ### Laurent Step Polynomial, Walk Generating Series, and Three-Factor Splitting -/

private theorem laurent_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial ℚ)
    (r : ℤ) : (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r :=
  map_sum ({ toFun := fun g ↦ g.coeff r, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    LaurentPolynomial ℚ →+ ℚ) f s
/-- Laurent step polynomial `P(x) = x^p + x^{-q}` in `ℚ[T;T⁻¹]`. -/
noncomputable def stepLaurent (p q : ℕ) : LaurentPolynomial ℚ :=
  LaurentPolynomial.T (p : ℤ) + LaurentPolynomial.T (-(q : ℤ))
/-- Explicit definition of `stepLaurent`. -/
theorem stepLaurent_def (p q : ℕ) :
    stepLaurent p q = LaurentPolynomial.T (p : ℤ) + LaurentPolynomial.T (-(q : ℤ)) := by rfl
/-- Concrete two-step expansion `P(x)^2 = x^6 + 2 x + x^{-4}` for jumps `+3` and `-2`. -/
theorem stepLaurent_three_two_sq :
    (stepLaurent 3 2) ^ 2 =
      LaurentPolynomial.T 6 + 2 * LaurentPolynomial.T 1 + LaurentPolynomial.T (-4) := by
  rw [stepLaurent_def, sq]; simp only [add_mul, mul_add, ← LaurentPolynomial.T_add]; norm_num; ring
/-- Coefficient `[x^r] P(x)^K` counts unrestricted `+p`/`-q` walks of length `K` ending at `r`. -/
theorem coeff_stepLaurent_pow {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (K : ℕ) (r : ℤ) :
    ((stepLaurent p q) ^ K).coeff r = (unrestrictedWalkCount p q K r : ℚ) := by
  rw [stepLaurent_def, add_pow, laurent_coeff_sum]
  have hterm : ∀ u ∈ Finset.range (K + 1),
      (LaurentPolynomial.T (p : ℤ) ^ u * LaurentPolynomial.T (-(q : ℤ)) ^ (K - u) *
        (K.choose u : LaurentPolynomial ℚ)).coeff r =
        if (p : ℤ) * (u : ℤ) - (q : ℤ) * ((K - u : ℕ) : ℤ) = r then (K.choose u : ℚ) else 0 := by
    intro u _
    rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add, mul_comm,
      LaurentPolynomial.coeff_natCast_mul, LaurentPolynomial.T_apply,
      show (u : ℤ) * (p : ℤ) + ((K - u : ℕ) : ℤ) * -(q : ℤ) =
        (p : ℤ) * (u : ℤ) - (q : ℤ) * ((K - u : ℕ) : ℤ) by ring]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hex : ∃ u d : ℕ, u + d = K ∧ (p : ℤ) * (u : ℤ) - (q : ℤ) * (d : ℤ) = r
  · obtain ⟨u₀, d₀, hK₀, hr₀⟩ := hex
    have hd₀ : d₀ = K - u₀ := by omega
    subst hd₀; rw [unrestrictedWalkCount_eq_choose hp hq hK₀ hr₀, Finset.sum_eq_single u₀]
    · simp [hr₀]
    · intro u hu hne
      have huK : u ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      refine ite_eq_right fun h ↦ hne ?_
      rw [Int.ofNat_sub huK] at h; rw [Int.ofNat_sub (by omega)] at hr₀
      exact_mod_cast (by nlinarith : (u : ℤ) = (u₀ : ℤ))
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  · rw [unrestrictedWalkCount_eq_zero_of_not_exists hp hq hex, Nat.cast_zero]
    refine Finset.sum_eq_zero fun u hu ↦ ite_eq_right fun h ↦ hex ⟨u, K - u, ?_, h⟩
    have := Finset.mem_range.mp hu; omega
/-- Generating function `W(t, x) = ∑_{K ≥ 0} P(x)^K t^K` for unrestricted walks. -/
noncomputable def walkGenSeries (p q : ℕ) : PowerSeries (LaurentPolynomial ℚ) :=
  PowerSeries.mk fun K ↦ (stepLaurent p q) ^ K
/-- Explicit definition of `walkGenSeries`. -/
theorem walkGenSeries_def (p q : ℕ) :
    walkGenSeries p q = PowerSeries.mk fun K ↦ (stepLaurent p q) ^ K := by rfl
/-- Coefficient `[t^K] W(t, x)` equals `P(x)^K`. -/
@[simp, grind =] theorem coeff_walkGenSeries (p q K : ℕ) :
    PowerSeries.coeff K (walkGenSeries p q) = (stepLaurent p q) ^ K := PowerSeries.coeff_mk K _
/-- Constant coefficient `[t^0] W(t, x) = 1`. -/
@[simp, grind =] theorem constantCoeff_walkGenSeries (p q : ℕ) :
    PowerSeries.constantCoeff (walkGenSeries p q) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_walkGenSeries, pow_zero]
/-- Geometric-series identity `(1 - t P(x)) W(t, x) = 1`. -/
theorem one_sub_mul_walkGenSeries (p q : ℕ) :
    (1 - PowerSeries.C (stepLaurent p q) * PowerSeries.X) * walkGenSeries p q = 1 := by
  ext K : 1; rw [sub_mul, one_mul, map_sub]
  cases K with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), coeff_walkGenSeries, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_walkGenSeries, pow_succ',
      sub_self]
/-- Commuted geometric-series identity `W(t, x) (1 - t P(x)) = 1`. -/
theorem walkGenSeries_mul_one_sub (p q : ℕ) :
    walkGenSeries p q * (1 - PowerSeries.C (stepLaurent p q) * PowerSeries.X) = 1 := by
  rw [mul_comm, one_sub_mul_walkGenSeries]
/-- Unit-inverse representation `W(t, x) = (1 - t P(x))⁻¹` via `PowerSeries.invOfUnit`. -/
theorem walkGenSeries_eq_invOfUnit (p q : ℕ) :
    walkGenSeries p q =
      PowerSeries.invOfUnit (1 - PowerSeries.C (stepLaurent p q) * PowerSeries.X) 1 := by
  have h1 := PowerSeries.mul_invOfUnit (1 - PowerSeries.C (stepLaurent p q) * PowerSeries.X) 1
    (by simp)
  calc walkGenSeries p q
      = walkGenSeries p q *
          ((1 - PowerSeries.C (stepLaurent p q) * PowerSeries.X) *
            PowerSeries.invOfUnit (1 - PowerSeries.C (stepLaurent p q) * PowerSeries.X) 1) := by
        rw [h1, mul_one]
    _ = PowerSeries.invOfUnit (1 - PowerSeries.C (stepLaurent p q) * PowerSeries.X) 1 := by
        rw [← mul_assoc, walkGenSeries_mul_one_sub, one_mul]
/-- Power-series expansion `log W(t, x) = ∑_{K ≥ 1} (t^K / K) P(x)^K`. -/
theorem logOf_walkGenSeries_eq_mk (p q : ℕ) :
    PowerSeries.logOf (walkGenSeries p q) =
      PowerSeries.mk fun K ↦ (K : ℚ)⁻¹ • (stepLaurent p q) ^ K := by
  have hmul := PowerSeries.logOf_mul (f := 1 - PowerSeries.C (stepLaurent p q) * PowerSeries.X)
    (g := walkGenSeries p q) (by simp) (constantCoeff_walkGenSeries p q)
  rw [one_sub_mul_walkGenSeries, PowerSeries.logOf_one,
    PowerSeries.logOf_one_sub_C_mul_X] at hmul
  ext K : 1; rw [PowerSeries.coeff_mk]
  have hK := congrArg (PowerSeries.coeff K) hmul
  simp only [map_zero, map_add, PowerSeries.coeff_mk, smul_neg] at hK
  exact (neg_add_eq_zero.mp hK.symm).symm
/-- Constant coefficient `[t^0] log W(t, x) = 0`. -/
@[simp, grind =] theorem constantCoeff_logOf_walkGenSeries (p q : ℕ) :
    PowerSeries.constantCoeff (PowerSeries.logOf (walkGenSeries p q)) = 0 :=
  PowerSeries.constantCoeff_logOf (constantCoeff_walkGenSeries p q)
/-- Coefficient `[t^{K+1}] log W(t, x) = (K + 1)⁻¹ • P(x)^{K+1}`. -/
theorem coeff_succ_logOf_walkGenSeries (p q K : ℕ) :
    PowerSeries.coeff (K + 1) (PowerSeries.logOf (walkGenSeries p q)) =
      ((K + 1 : ℕ) : ℚ)⁻¹ • (stepLaurent p q) ^ (K + 1) := by
  rw [logOf_walkGenSeries_eq_mk, PowerSeries.coeff_mk]
/-- Negative-exponent part `∑_{r < 0} [x^r] f · x^r` of a Laurent polynomial `f`. -/
noncomputable def laurentNegPart (f : LaurentPolynomial ℚ) : LaurentPolynomial ℚ :=
  AddMonoidAlgebra.ofCoeff (f.coeff.filter (· < 0))
/-- Constant-exponent part `[x^0] f` of a Laurent polynomial `f`. -/
noncomputable def laurentZeroPart (f : LaurentPolynomial ℚ) : LaurentPolynomial ℚ :=
  LaurentPolynomial.C (f.coeff 0)
/-- Positive-exponent part `∑_{r > 0} [x^r] f · x^r` of a Laurent polynomial `f`. -/
noncomputable def laurentPosPart (f : LaurentPolynomial ℚ) : LaurentPolynomial ℚ :=
  AddMonoidAlgebra.ofCoeff (f.coeff.filter (0 < ·))
/-- Coefficient of `laurentNegPart f` at exponent `r`. -/
@[simp, grind =] theorem coeff_laurentNegPart (f : LaurentPolynomial ℚ) (r : ℤ) :
    (laurentNegPart f).coeff r = if r < 0 then f.coeff r else 0 :=
  Finsupp.filter_apply (· < 0) f.coeff r
/-- Coefficient of `laurentZeroPart f` at exponent `r`. -/
@[simp, grind =] theorem coeff_laurentZeroPart (f : LaurentPolynomial ℚ) (r : ℤ) :
    (laurentZeroPart f).coeff r = if r = 0 then f.coeff 0 else 0 := LaurentPolynomial.C_apply _ r
/-- Coefficient of `laurentPosPart f` at exponent `r`. -/
@[simp, grind =] theorem coeff_laurentPosPart (f : LaurentPolynomial ℚ) (r : ℤ) :
    (laurentPosPart f).coeff r = if 0 < r then f.coeff r else 0 :=
  Finsupp.filter_apply (0 < ·) f.coeff r
/-- Trichotomy decomposition `f = laurentNegPart f + laurentZeroPart f + laurentPosPart f`. -/
theorem laurent_eq_neg_add_zero_add_pos (f : LaurentPolynomial ℚ) :
    f = laurentNegPart f + laurentZeroPart f + laurentPosPart f := by
  apply LaurentPolynomial.ext; intro r
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_laurentNegPart,
    coeff_laurentZeroPart, coeff_laurentPosPart]
  rcases lt_trichotomy r 0 with h | rfl | h <;>
    simp [*, ne_of_lt, ne_of_gt, not_lt.mpr ∘ le_of_lt]
/-- Negative-exponent part `L_-(t, x)` of `log W(t, x)`. -/
noncomputable def logWalkNeg (p q : ℕ) : PowerSeries (LaurentPolynomial ℚ) :=
  PowerSeries.mk fun K ↦
    laurentNegPart (PowerSeries.coeff K (PowerSeries.logOf (walkGenSeries p q)))
/-- Zero-exponent part `L_0(t)` of `log W(t, x)`. -/
noncomputable def logWalkZero (p q : ℕ) : PowerSeries (LaurentPolynomial ℚ) :=
  PowerSeries.mk fun K ↦
    laurentZeroPart (PowerSeries.coeff K (PowerSeries.logOf (walkGenSeries p q)))
/-- Positive-exponent part `L_+(t, x)` of `log W(t, x)`. -/
noncomputable def logWalkPos (p q : ℕ) : PowerSeries (LaurentPolynomial ℚ) :=
  PowerSeries.mk fun K ↦
    laurentPosPart (PowerSeries.coeff K (PowerSeries.logOf (walkGenSeries p q)))
/-- Explicit definition of `logWalkNeg`. -/
theorem logWalkNeg_def (p q : ℕ) :
    logWalkNeg p q = PowerSeries.mk fun K ↦
      laurentNegPart (PowerSeries.coeff K (PowerSeries.logOf (walkGenSeries p q))) := by rfl
/-- Explicit definition of `logWalkZero`. -/
theorem logWalkZero_def (p q : ℕ) :
    logWalkZero p q = PowerSeries.mk fun K ↦
      laurentZeroPart (PowerSeries.coeff K (PowerSeries.logOf (walkGenSeries p q))) := by rfl
/-- Explicit definition of `logWalkPos`. -/
theorem logWalkPos_def (p q : ℕ) :
    logWalkPos p q = PowerSeries.mk fun K ↦
      laurentPosPart (PowerSeries.coeff K (PowerSeries.logOf (walkGenSeries p q))) := by rfl
/-- Coefficient `[t^K x^r] L_-(t, x)`. -/
@[simp, grind =] theorem coeff_logWalkNeg (p q K : ℕ) (r : ℤ) :
    (PowerSeries.coeff K (logWalkNeg p q)).coeff r =
      if r < 0 then (PowerSeries.coeff K (PowerSeries.logOf (walkGenSeries p q))).coeff r else 0 :=
  by rw [logWalkNeg_def, PowerSeries.coeff_mk, coeff_laurentNegPart]
/-- Coefficient `[t^K x^r] L_0(t)`. -/
@[simp, grind =] theorem coeff_logWalkZero (p q K : ℕ) (r : ℤ) :
    (PowerSeries.coeff K (logWalkZero p q)).coeff r =
      if r = 0 then (PowerSeries.coeff K (PowerSeries.logOf (walkGenSeries p q))).coeff 0 else 0 :=
  by rw [logWalkZero_def, PowerSeries.coeff_mk, coeff_laurentZeroPart]
/-- Coefficient `[t^K x^r] L_+(t, x)`. -/
@[simp, grind =] theorem coeff_logWalkPos (p q K : ℕ) (r : ℤ) :
    (PowerSeries.coeff K (logWalkPos p q)).coeff r =
      if 0 < r then (PowerSeries.coeff K (PowerSeries.logOf (walkGenSeries p q))).coeff r else 0 :=
  by rw [logWalkPos_def, PowerSeries.coeff_mk, coeff_laurentPosPart]
/-- Constant coefficient `[t^0] L_-(t, x) = 0`. -/
@[simp, grind =] theorem constantCoeff_logWalkNeg (p q : ℕ) :
    PowerSeries.constantCoeff (logWalkNeg p q) = 0 := by
  apply LaurentPolynomial.ext; intro r
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_logWalkNeg,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_logOf_walkGenSeries]; simp
/-- Constant coefficient `[t^0] L_0(t) = 0`. -/
@[simp, grind =] theorem constantCoeff_logWalkZero (p q : ℕ) :
    PowerSeries.constantCoeff (logWalkZero p q) = 0 := by
  apply LaurentPolynomial.ext; intro r
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_logWalkZero,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_logOf_walkGenSeries]; simp
/-- Constant coefficient `[t^0] L_+(t, x) = 0`. -/
@[simp, grind =] theorem constantCoeff_logWalkPos (p q : ℕ) :
    PowerSeries.constantCoeff (logWalkPos p q) = 0 := by
  apply LaurentPolynomial.ext; intro r
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_logWalkPos,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_logOf_walkGenSeries]; simp
/-- Additive splitting `log W(t, x) = L_-(t, x) + L_0(t) + L_+(t, x)`. -/
theorem logOf_walkGenSeries_eq_add (p q : ℕ) :
    PowerSeries.logOf (walkGenSeries p q) = logWalkNeg p q + logWalkZero p q + logWalkPos p q := by
  ext K : 1; rw [map_add, map_add, logWalkNeg_def, logWalkZero_def, logWalkPos_def,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← laurent_eq_neg_add_zero_add_pos]
/-- Exponential factorization `W(t, x) = exp(L_-) exp(L_0) exp(L_+)`. -/
theorem walkGenSeries_eq_exp_mul (p q : ℕ) :
    walkGenSeries p q =
      (PowerSeries.exp (LaurentPolynomial ℚ)).subst (logWalkNeg p q) *
        (PowerSeries.exp (LaurentPolynomial ℚ)).subst (logWalkZero p q) *
        (PowerSeries.exp (LaurentPolynomial ℚ)).subst (logWalkPos p q) := by
  conv_lhs => rw [← exp_subst_logOf (constantCoeff_walkGenSeries p q), logOf_walkGenSeries_eq_add]
  rw [exp_subst_add (by simp) (constantCoeff_logWalkPos p q),
    exp_subst_add (constantCoeff_logWalkNeg p q) (constantCoeff_logWalkZero p q)]

/-! ### Support Closure and Uniqueness of the Three-Factor Decomposition -/

/-- Predicate that every nonconstant `t`-coefficient `[t^K] F` (`K ≥ 1`) of
`F : PowerSeries (LaurentPolynomial ℚ)` has `x`-exponents satisfying `P`. -/
def IsLaurentSupportedOn (P : ℤ → Prop) (F : PowerSeries (LaurentPolynomial ℚ)) : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∀ r : ℤ, (PowerSeries.coeff K F).coeff r ≠ 0 → P r
/-- Explicit definition of `IsLaurentSupportedOn`. -/
theorem IsLaurentSupportedOn_def (P : ℤ → Prop) (F : PowerSeries (LaurentPolynomial ℚ)) :
    IsLaurentSupportedOn P F =
      (∀ K : ℕ, 1 ≤ K → ∀ r : ℤ, (PowerSeries.coeff K F).coeff r ≠ 0 → P r) := by rfl
/-- Equivalence characterization of `IsLaurentSupportedOn`. -/
@[simp, grind =] theorem isLaurentSupportedOn_iff {P : ℤ → Prop}
    {F : PowerSeries (LaurentPolynomial ℚ)} :
    IsLaurentSupportedOn P F ↔
      ∀ K : ℕ, 1 ≤ K → ∀ r : ℤ, (PowerSeries.coeff K F).coeff r ≠ 0 → P r := by rfl
private theorem laurent_mul_supp {P : ℤ → Prop} (hP : ∀ a b, P a → P b → P (a + b))
    {f g : LaurentPolynomial ℚ} (hf : ∀ a, f.coeff a ≠ 0 → P a) (hg : ∀ b, g.coeff b ≠ 0 → P b)
    {r : ℤ} (hr : (f * g).coeff r ≠ 0) : P r := by
  by_contra hnP; apply hr
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun hab ↦ ?_
  exact hnP (hab ▸ hP a b (hf a (Finsupp.mem_support_iff.mp ha))
    (hg b (Finsupp.mem_support_iff.mp hb)))
private theorem ps_pow_supp {P : ℤ → Prop} (hP : ∀ a b, P a → P b → P (a + b))
    {b : PowerSeries (LaurentPolynomial ℚ)}
    (hb : ∀ K r, (PowerSeries.coeff K b).coeff r ≠ 0 → P r) :
    ∀ d : ℕ, 1 ≤ d → ∀ K r, (PowerSeries.coeff K (b ^ d)).coeff r ≠ 0 → P r
  | 0, hd, _, _, _ => absurd hd (by omega)
  | 1, _, K, r, h => by rw [pow_one] at h; exact hb K r h
  | d + 2, _, K, r, h => by
    rw [pow_succ, PowerSeries.coeff_mul, laurent_coeff_sum] at h
    obtain ⟨ij, _, hij⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact laurent_mul_supp hP (ps_pow_supp hP hb (d + 1) (Nat.succ_pos d) ij.1) (hb ij.2) hij
private theorem subst_laurentSupportedOn {P : ℤ → Prop} (hP : ∀ a b, P a → P b → P (a + b))
    {g b : PowerSeries (LaurentPolynomial ℚ)}
    (hg : ∀ d : ℕ, 1 ≤ d → ∃ c : ℚ, PowerSeries.coeff d g = LaurentPolynomial.C c)
    (hb0 : PowerSeries.constantCoeff b = 0) (hbP : IsLaurentSupportedOn P b) :
    IsLaurentSupportedOn P (g.subst b) := by
  have hb_all : ∀ K r, (PowerSeries.coeff K b).coeff r ≠ 0 → P r := fun K r h ↦ by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, hb0] at h; simp at h
    · exact isLaurentSupportedOn_iff.mp hbP K hK r h
  refine isLaurentSupportedOn_iff.mpr fun K hK r hner ↦ ?_
  have hbs : PowerSeries.HasSubst b := .of_constantCoeff_zero' hb0
  have hfin := PowerSeries.coeff_subst_finite' hbs g K
  rw [PowerSeries.coeff_subst' hbs g K, finsum_eq_sum _ hfin, laurent_coeff_sum] at hner
  obtain ⟨d, _, hd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hner
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · rw [pow_zero, PowerSeries.coeff_one, ite_eq_right (by omega), smul_zero] at hd_ne
    simp at hd_ne
  · obtain ⟨c, hc⟩ := hg d hd1
    rw [smul_eq_mul, hc, LaurentPolynomial.coeff_C_mul] at hd_ne
    exact ps_pow_supp hP hb_all d hd1 K r (right_ne_zero_of_mul hd_ne)
private theorem logOf_laurentSupportedOn {P : ℤ → Prop} (hP : ∀ a b, P a → P b → P (a + b))
    {F : PowerSeries (LaurentPolynomial ℚ)} (hF0 : PowerSeries.constantCoeff F = 1)
    (hFP : IsLaurentSupportedOn P F) :
    IsLaurentSupportedOn P (PowerSeries.logOf F) := by
  rw [PowerSeries.logOf_eq]
  refine subst_laurentSupportedOn hP (fun d hd ↦ ⟨(-1 : ℚ) ^ (d + 1) / (d : ℚ), ?_⟩)
    (by rw [map_sub, hF0, map_one, sub_self]) (isLaurentSupportedOn_iff.mpr fun K hK r h ↦ ?_)
  · rw [PowerSeries.coeff_log, ite_eq_right (by omega)]; rfl
  · rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero] at h
    exact isLaurentSupportedOn_iff.mp hFP K hK r h
/-- Uniqueness of the three-factor Wiener-Hopf / Gessel decomposition of `W(t, x)`: any three
series with constant term `1` and nonconstant `t`-coefficients supported on `r < 0`, `r = 0`, and
`r > 0` whose product equals `walkGenSeries p q` must equal `exp(L_-)`, `exp(L_0)`, and `exp(L_+)`.
-/
theorem eq_exp_of_mul_eq_walkGenSeries {p q : ℕ}
    {F_neg F_zero F_pos : PowerSeries (LaurentPolynomial ℚ)}
    (h_neg_c : PowerSeries.constantCoeff F_neg = 1)
    (h_zero_c : PowerSeries.constantCoeff F_zero = 1)
    (h_pos_c : PowerSeries.constantCoeff F_pos = 1)
    (h_neg_supp : IsLaurentSupportedOn (· < 0) F_neg)
    (h_zero_supp : IsLaurentSupportedOn (· = 0) F_zero)
    (h_pos_supp : IsLaurentSupportedOn (0 < ·) F_pos)
    (hmul : F_neg * F_zero * F_pos = walkGenSeries p q) :
    F_neg = (PowerSeries.exp (LaurentPolynomial ℚ)).subst (logWalkNeg p q) ∧
      F_zero = (PowerSeries.exp (LaurentPolynomial ℚ)).subst (logWalkZero p q) ∧
      F_pos = (PowerSeries.exp (LaurentPolynomial ℚ)).subst (logWalkPos p q) := by
  have h12_c : PowerSeries.constantCoeff (F_neg * F_zero) = 1 := by
    rw [map_mul, h_neg_c, h_zero_c, mul_one]
  have hlog : PowerSeries.logOf F_neg + PowerSeries.logOf F_zero + PowerSeries.logOf F_pos =
      PowerSeries.logOf (walkGenSeries p q) := by
    rw [← PowerSeries.logOf_mul h_neg_c h_zero_c, ← PowerSeries.logOf_mul h12_c h_pos_c, hmul]
  have hLn := isLaurentSupportedOn_iff.mp
    (logOf_laurentSupportedOn (P := (· < 0)) (fun _ _ ha hb ↦ add_neg ha hb) h_neg_c h_neg_supp)
  have hLz := isLaurentSupportedOn_iff.mp
    (logOf_laurentSupportedOn (P := (· = 0)) (fun _ _ ha hb ↦ by omega) h_zero_c h_zero_supp)
  have hLp := isLaurentSupportedOn_iff.mp
    (logOf_laurentSupportedOn (P := (0 < ·)) (fun _ _ ha hb ↦ add_pos ha hb) h_pos_c h_pos_supp)
  have hs : ∀ K r, (PowerSeries.coeff K (PowerSeries.logOf F_neg)).coeff r +
      (PowerSeries.coeff K (PowerSeries.logOf F_zero)).coeff r +
      (PowerSeries.coeff K (PowerSeries.logOf F_pos)).coeff r =
      (PowerSeries.coeff K (PowerSeries.logOf (walkGenSeries p q))).coeff r := fun K r ↦ by
    simpa only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] using
      congrArg (fun S ↦ (PowerSeries.coeff K S).coeff r) hlog
  have hvn : ∀ K, 1 ≤ K → ∀ r, 0 ≤ r →
      (PowerSeries.coeff K (PowerSeries.logOf F_neg)).coeff r = 0 := fun K hK r hr ↦ by
    by_contra h; have := hLn K hK r h; omega
  have hvz : ∀ K, 1 ≤ K → ∀ r, r ≠ 0 →
      (PowerSeries.coeff K (PowerSeries.logOf F_zero)).coeff r = 0 := fun K hK r hr ↦ by
    by_contra h; exact hr (hLz K hK r h)
  have hvp : ∀ K, 1 ≤ K → ∀ r, r ≤ 0 →
      (PowerSeries.coeff K (PowerSeries.logOf F_pos)).coeff r = 0 := fun K hK r hr ↦ by
    by_contra h; have := hLp K hK r h; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [← exp_subst_logOf h_neg_c]; congr 1; ext K : 1; apply LaurentPolynomial.ext
    intro r; rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [PowerSeries.constantCoeff_logOf h_neg_c]
    · rw [coeff_logWalkNeg]; split_ifs with hr
      · have h := hs K r; rw [hvz K hK r (ne_of_lt hr), hvp K hK r (le_of_lt hr)] at h; linarith
      · exact hvn K hK r (not_lt.mp hr)
  · rw [← exp_subst_logOf h_zero_c]; congr 1; ext K : 1; apply LaurentPolynomial.ext
    intro r; rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [PowerSeries.constantCoeff_logOf h_zero_c]
    · rw [coeff_logWalkZero]; split_ifs with hr
      · subst hr; have h := hs K 0; rw [hvn K hK 0 le_rfl, hvp K hK 0 le_rfl] at h; linarith
      · exact hvz K hK r hr
  · rw [← exp_subst_logOf h_pos_c]; congr 1; ext K : 1; apply LaurentPolynomial.ext
    intro r; rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [PowerSeries.constantCoeff_logOf h_pos_c]
    · rw [coeff_logWalkPos]; split_ifs with hr
      · have h := hs K r; rw [hvn K hK r (le_of_lt hr), hvz K hK r (ne_of_gt hr)] at h; linarith
      · exact hvp K hK r (not_lt.mp hr)

/-! ### Combinatorial Factor Series, Grossman-Bizley Formula, and Meander Identities -/

private noncomputable def laurentOfWalkCount (p q K : ℕ) (cnt : ℤ → ℕ)
    (hsupp : ∀ r : ℤ, cnt r ≠ 0 → ∃ w : JumpWalk p q K, walkHeight w K = r) :
    LaurentPolynomial ℚ :=
  AddMonoidAlgebra.ofCoeff <|
    Finsupp.onFinset ((Finset.univ : Finset (JumpWalk p q K)).image (fun w ↦ walkHeight w K))
      (fun r ↦ (cnt r : ℚ)) fun r hr ↦ by
        obtain ⟨w, rfl⟩ := hsupp r (Nat.cast_ne_zero.mp hr)
        exact Finset.mem_image_of_mem _ (Finset.mem_univ w)
@[simp] private theorem coeff_laurentOfWalkCount (p q K : ℕ) (cnt : ℤ → ℕ)
    (hsupp : ∀ r : ℤ, cnt r ≠ 0 → ∃ w : JumpWalk p q K, walkHeight w K = r) (r : ℤ) :
    (laurentOfWalkCount p q K cnt hsupp).coeff r = (cnt r : ℚ) := by
  simp [laurentOfWalkCount]
private theorem laurent_coeff_mul_eq_sum {f g : LaurentPolynomial ℚ} (S : Finset ℤ)
    (hS : ∀ a : ℤ, f.coeff a ≠ 0 → a ∈ S) (r : ℤ) :
    (f * g).coeff r = ∑ η ∈ S, f.coeff η * g.coeff (r - η) := by
  rw [AddMonoidAlgebra.coeff_mul]
  have hinner : ∀ a (ra : ℚ),
      (g.coeff.sum fun b rb ↦ if a + b = r then ra * rb else 0) = ra * g.coeff (r - a) := fun a ra ↦
    (Finsupp.sum_eq_single (r - a) (fun b _ hne ↦ ite_eq_right fun h ↦ hne (by omega))
      (fun _ ↦ by simp)).trans (by simp)
  simp_rw [hinner]
  exact Finsupp.sum_of_support_subset f.coeff (fun a ha ↦ hS a (Finsupp.mem_support_iff.mp ha))
    (fun η rη ↦ rη * g.coeff (r - η)) (fun _ _ ↦ by simp)
/-- Generating series for initial-minimum walks: `[t^K x^r] = initialMinWalkCount p q K r`. -/
noncomputable def initialMinGenSeries (p q : ℕ) : PowerSeries (LaurentPolynomial ℚ) :=
  PowerSeries.mk fun K ↦ laurentOfWalkCount p q K (initialMinWalkCount p q K) fun r hr ↦ by
    rw [initialMinWalkCount_def] at hr
    obtain ⟨w, _, hwr⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hr); exact ⟨w, hwr⟩
/-- Generating series `E(t^{p+q})` for weak excursions indexed by step length `K`. -/
noncomputable def weakExcursionStepSeries (p q : ℕ) : PowerSeries (LaurentPolynomial ℚ) :=
  PowerSeries.mk fun K ↦
    LaurentPolynomial.C (Fintype.card { w : JumpWalk p q K // IsWeakExcursion w } : ℚ)
/-- Generating series `M_>(t, x)` for positive meanders: `[t^K x^r] = posMeanderCount p q K r`. -/
noncomputable def posMeanderGenSeries (p q : ℕ) : PowerSeries (LaurentPolynomial ℚ) :=
  PowerSeries.mk fun K ↦ laurentOfWalkCount p q K (posMeanderCount p q K) fun r hr ↦ by
    rw [posMeanderCount_def] at hr
    obtain ⟨w, _, hwr⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hr); exact ⟨w, hwr⟩
/-- Generating series `M_≥(t, x)` for weak meanders: `[t^K x^r] = weakMeanderCount p q K r`. -/
noncomputable def weakMeanderGenSeries (p q : ℕ) : PowerSeries (LaurentPolynomial ℚ) :=
  PowerSeries.mk fun K ↦ laurentOfWalkCount p q K (weakMeanderCount p q K) fun r hr ↦ by
    rw [weakMeanderCount_def] at hr
    obtain ⟨w, _, hwr⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hr); exact ⟨w, hwr⟩
/-- Coefficient `[t^K x^r]` of `initialMinGenSeries`. -/
@[simp, grind =] theorem coeff_initialMinGenSeries (p q K : ℕ) (r : ℤ) :
    (PowerSeries.coeff K (initialMinGenSeries p q)).coeff r = (initialMinWalkCount p q K r : ℚ) :=
  by rw [initialMinGenSeries, PowerSeries.coeff_mk, coeff_laurentOfWalkCount]
/-- Coefficient `[t^K]` of `weakExcursionStepSeries`. -/
@[simp, grind =] theorem coeff_weakExcursionStepSeries (p q K : ℕ) :
    PowerSeries.coeff K (weakExcursionStepSeries p q) =
      LaurentPolynomial.C (Fintype.card { w : JumpWalk p q K // IsWeakExcursion w } : ℚ) :=
  PowerSeries.coeff_mk K _
/-- Coefficient `[t^K x^r]` of `posMeanderGenSeries`. -/
@[simp, grind =] theorem coeff_posMeanderGenSeries (p q K : ℕ) (r : ℤ) :
    (PowerSeries.coeff K (posMeanderGenSeries p q)).coeff r = (posMeanderCount p q K r : ℚ) := by
  rw [posMeanderGenSeries, PowerSeries.coeff_mk, coeff_laurentOfWalkCount]
/-- Coefficient `[t^K x^r]` of `weakMeanderGenSeries`. -/
@[simp, grind =] theorem coeff_weakMeanderGenSeries (p q K : ℕ) (r : ℤ) :
    (PowerSeries.coeff K (weakMeanderGenSeries p q)).coeff r = (weakMeanderCount p q K r : ℚ) := by
  rw [weakMeanderGenSeries, PowerSeries.coeff_mk, coeff_laurentOfWalkCount]
/-- Constant coefficient of `initialMinGenSeries` is `1`. -/
@[simp, grind =] theorem constantCoeff_initialMinGenSeries (p q : ℕ) :
    PowerSeries.constantCoeff (initialMinGenSeries p q) = 1 := by
  apply LaurentPolynomial.ext; intro r
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_initialMinGenSeries,
    LaurentPolynomial.coeff_one]
  split_ifs with hr
  · subst hr; simp
  · rw [initialMinWalkCount_def, Fintype.card_eq_zero_iff.mpr
      ⟨fun ⟨w, _, hwr⟩ ↦ hr (by simpa using hwr.symm)⟩, Nat.cast_zero]
/-- Constant coefficient of `weakExcursionStepSeries` is `1`. -/
@[simp, grind =] theorem constantCoeff_weakExcursionStepSeries (p q : ℕ) :
    PowerSeries.constantCoeff (weakExcursionStepSeries p q) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_weakExcursionStepSeries]
  have h0 : Fintype.card { w : JumpWalk p q 0 // IsWeakExcursion w } = weakExcursionCount p q 0 :=
    by rw [weakExcursionCount_def, Nat.mul_zero]
  rw [h0, weakExcursionCount_zero, Nat.cast_one, map_one]
/-- Constant coefficient of `posMeanderGenSeries` is `1`. -/
@[simp, grind =] theorem constantCoeff_posMeanderGenSeries (p q : ℕ) :
    PowerSeries.constantCoeff (posMeanderGenSeries p q) = 1 := by
  apply LaurentPolynomial.ext; intro r
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_posMeanderGenSeries,
    LaurentPolynomial.coeff_one]
  split_ifs with hr
  · subst hr; simp
  · rw [posMeanderCount_def, Fintype.card_eq_zero_iff.mpr
      ⟨fun ⟨w, _, hwr⟩ ↦ hr (by simpa using hwr.symm)⟩, Nat.cast_zero]
private theorem mvMap_eq_map {R S : Type*} [Semiring R] [Semiring S] (h : R →+* S)
    (φ : PowerSeries R) : MvPowerSeries.map h φ = PowerSeries.map h φ := by
  ext n
  rw [← PowerSeries.coeff_coeToMvPowerSeries, MvPowerSeries.coeff_map,
    PowerSeries.coeff_coeToMvPowerSeries, PowerSeries.coeff_map]

private theorem ps_map_subst {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    {a : PowerSeries R} (ha : PowerSeries.HasSubst a) (f : PowerSeries R) :
    PowerSeries.map h (f.subst a) = (PowerSeries.map h f).subst (PowerSeries.map h a) := by
  simpa only [mvMap_eq_map] using PowerSeries.map_subst ha (h := h) f

private theorem ps_coeff_neg {R : Type*} [Ring R] (n : ℕ) (φ : PowerSeries R) :
    PowerSeries.coeff n (-φ) = -PowerSeries.coeff n φ := by
  apply add_left_cancel (a := PowerSeries.coeff n φ)
  rw [← map_add, add_neg_cancel, map_zero, add_neg_cancel]

/-- For coprime positive jumps `p, q`, `weakExcursionStepSeries p q` equals `E(t^{p+q})`. -/
theorem weakExcursionStepSeries_eq_subst {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) :
    weakExcursionStepSeries p q =
      (PowerSeries.map LaurentPolynomial.C (weakExcursionSeries p q)).subst
        (PowerSeries.X ^ (p + q)) := by
  ext K : 1; rw [coeff_weakExcursionStepSeries, PowerSeries.coeff_subst_X_pow (by omega)]
  split_ifs with hdvd
  · rw [Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_map, coeff_weakExcursionSeries,
      weakExcursionCount_def, Nat.mul_div_cancel' hdvd]
  · have h0 : Fintype.card { w : JumpWalk p q K // IsWeakExcursion w } = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun ⟨w, hw⟩ ↦ hdvd (dvd_length_of_isReturningWalk hp hq hpq
        (isReturningWalk_iff.mpr (isWeakExcursion_iff.mp hw).1))⟩
    rw [h0, Nat.cast_zero, map_zero]
private theorem walkHeight_lower_bound {p q K : ℕ} (w : JumpWalk p q K) :
    -(q : ℤ) * (K : ℤ) ≤ walkHeight w K := by
  rw [walkHeight_end]
  have hle : ∑ _i : Fin K, -(q : ℤ) ≤ ∑ i : Fin K, w.1 i :=
    Finset.sum_le_sum fun i _ ↦ by
      rcases w.2 i with h | h
      · rw [h]; omega
      · rw [h]
  simpa [mul_comm] using hle
/-- Combinatorial three-piece product identity matching global-minimum walk splitting. -/
theorem initialMin_mul_weakExcursion_mul_posMeander {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    initialMinGenSeries p q * weakExcursionStepSeries p q * posMeanderGenSeries p q =
      walkGenSeries p q := by
  ext K : 1; apply LaurentPolynomial.ext; intro r
  rw [coeff_walkGenSeries, coeff_stepLaurent_pow hp hq K r, unrestrictedWalkCount_eq_sum_minSplit,
    Nat.cast_sum, PowerSeries.coeff_mul, laurent_coeff_sum]
  simp_rw [PowerSeries.coeff_mul, Finset.sum_mul, laurent_coeff_sum]
  rw [← Finset.sum_sigma (Finset.antidiagonal K) (fun x ↦ Finset.antidiagonal x.1)
    (fun s ↦ (PowerSeries.coeff s.2.1 (initialMinGenSeries p q) *
      PowerSeries.coeff s.2.2 (weakExcursionStepSeries p q) *
      PowerSeries.coeff s.1.2 (posMeanderGenSeries p q)).coeff r)]
  refine Finset.sum_bij (fun s _ ↦ ![s.2.1, s.2.2, s.1.2]) ?_ ?_ ?_ ?_
  · rintro ⟨⟨m₁, m₂⟩, ⟨i, j⟩⟩ hs; rcases Finset.mem_sigma.mp hs with ⟨hm, hij⟩
    dsimp only at hm hij ⊢
    have := Finset.mem_antidiagonal.mp hm; have := Finset.mem_antidiagonal.mp hij
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]; dsimp; omega
  · rintro ⟨⟨m₁, m₂⟩, ⟨i₁, j₁⟩⟩ hs₁ ⟨⟨n₁, n₂⟩, ⟨i₂, j₂⟩⟩ hs₂ h
    dsimp only at hs₁ hs₂ h ⊢
    have hi : i₁ = i₂ := congrFun h 0; have hj : j₁ = j₂ := congrFun h 1
    have hk : m₂ = n₂ := congrFun h 2; subst hi hj hk
    have h1 := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs₁).2
    have h2 := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs₂).2
    dsimp only at h1 h2
    have hm_eq : m₁ = n₁ := by omega
    subst hm_eq; rfl
  · intro t ht
    have ht' : t 0 + t 1 + t 2 = K := by
      simpa [Fin.sum_univ_three, add_assoc] using Finset.Nat.mem_antidiagonalTuple.mp ht
    refine ⟨⟨(t 0 + t 1, t 2), (t 0, t 1)⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_antidiagonal.mpr ht', Finset.mem_antidiagonal.mpr rfl⟩, ?_⟩
    ext a; fin_cases a <;> rfl
  · rintro ⟨⟨m₁, m₂⟩, ⟨i, j⟩⟩ hs; rcases Finset.mem_sigma.mp hs with ⟨hm, hij⟩
    dsimp only at hm hij ⊢
    have hiK : i ≤ K := by
      have := Finset.mem_antidiagonal.mp hm; have := Finset.mem_antidiagonal.mp hij; omega
    have ht0 : (![i, j, m₂] : Fin 3 → ℕ) 0 = i := rfl
    have ht1 : (![i, j, m₂] : Fin 3 → ℕ) 1 = j := rfl
    have ht2 : (![i, j, m₂] : Fin 3 → ℕ) 2 = m₂ := rfl
    rw [ht0, ht1, ht2]
    rw [coeff_weakExcursionStepSeries, mul_comm (PowerSeries.coeff i _), mul_assoc,
      LaurentPolynomial.coeff_C_mul]
    have hsupp : ∀ a : ℤ, (PowerSeries.coeff i (initialMinGenSeries p q)).coeff a ≠ 0 →
        a ∈ Finset.Icc (-(q : ℤ) * (K : ℤ)) 0 := fun a ha ↦ by
      rw [coeff_initialMinGenSeries, Nat.cast_ne_zero] at ha
      have ha' := ha; rw [initialMinWalkCount_def] at ha'
      obtain ⟨w, _, hwa⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero ha')
      have hlo : -(q : ℤ) * (K : ℤ) ≤ a := by
        have h1 := walkHeight_lower_bound w
        have h2 : (q : ℤ) * (i : ℤ) ≤ (q : ℤ) * (K : ℤ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hiK) (by positivity)
        linarith
      have hhi : a ≤ 0 := by
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · have := walkHeight_zero w; omega
        · by_contra hgt; exact ha (initialMinWalkCount_eq_zero_of_pos_of_nonneg hipos (by omega))
      exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
    rw [laurent_coeff_mul_eq_sum (Finset.Icc (-(q : ℤ) * (K : ℤ)) 0) hsupp r,
      ← Finset.sum_subset (fun η hη ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hη).1,
        le_trans (Finset.mem_Icc.mp hη).2 (min_le_left 0 r)⟩)]
    · rw [Finset.mul_sum, Nat.cast_sum]; refine Finset.sum_congr rfl fun η _ ↦ ?_
      have hcard : Fintype.card { w : JumpWalk p q j // IsWeakExcursion w } =
          Fintype.card { w₀ : JumpWalk p q j // IsWeakExcursion w₀ } :=
        Fintype.card_congr (Equiv.refl _)
      rw [hcard, coeff_initialMinGenSeries, coeff_posMeanderGenSeries, Nat.cast_mul, Nat.cast_mul]
      ring
    · intro η hη hnot
      have hrlt : r - η < 0 := by
        have h1 := Finset.mem_Icc.mp hη; have h2 := Finset.mem_Icc.not.mp hnot; push Not at h2
        have := h2 h1.1; omega
      have hpm0 : posMeanderCount p q m₂ (r - η) = 0 := by
        rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
        · rw [posMeanderCount_def, Fintype.card_eq_zero_iff]
          exact ⟨fun ⟨w, _, hwr⟩ ↦ by rw [walkHeight_zero] at hwr; omega⟩
        · exact posMeanderCount_eq_zero_of_pos_of_nonpos hm₂ (le_of_lt hrlt)
      rw [coeff_posMeanderGenSeries, hpm0, Nat.cast_zero, mul_zero]
private theorem factors_eq_exp {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    initialMinGenSeries p q = (PowerSeries.exp (LaurentPolynomial ℚ)).subst (logWalkNeg p q) ∧
      weakExcursionStepSeries p q =
        (PowerSeries.exp (LaurentPolynomial ℚ)).subst (logWalkZero p q) ∧
      posMeanderGenSeries p q = (PowerSeries.exp (LaurentPolynomial ℚ)).subst (logWalkPos p q) := by
  refine eq_exp_of_mul_eq_walkGenSeries (constantCoeff_initialMinGenSeries p q)
    (constantCoeff_weakExcursionStepSeries p q) (constantCoeff_posMeanderGenSeries p q)
    (isLaurentSupportedOn_iff.mpr fun K hK r hr ↦ ?_)
    (isLaurentSupportedOn_iff.mpr fun K _ r hr ↦ ?_)
    (isLaurentSupportedOn_iff.mpr fun K hK r hr ↦ ?_)
    (initialMin_mul_weakExcursion_mul_posMeander hp hq)
  · rw [coeff_initialMinGenSeries, Nat.cast_ne_zero] at hr; by_contra hge
    exact hr (initialMinWalkCount_eq_zero_of_pos_of_nonneg hK (not_lt.mp hge))
  · rw [coeff_weakExcursionStepSeries, LaurentPolynomial.C_apply] at hr
    by_contra hne; simp [hne] at hr
  · rw [coeff_posMeanderGenSeries, Nat.cast_ne_zero] at hr; by_contra hle
    exact hr (posMeanderCount_eq_zero_of_pos_of_nonpos hK (not_lt.mp hle))
/-- The initial-minimum walk generating series equals `exp(L_-(t, x))`. -/
theorem initialMinGenSeries_eq_exp_logWalkNeg {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    initialMinGenSeries p q = (PowerSeries.exp (LaurentPolynomial ℚ)).subst (logWalkNeg p q) :=
  (factors_eq_exp hp hq).1
/-- The weak-excursion step series `E(t^{p+q})` equals `exp(L_0(t))`. -/
theorem weakExcursionStepSeries_eq_exp_logWalkZero {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    weakExcursionStepSeries p q =
      (PowerSeries.exp (LaurentPolynomial ℚ)).subst (logWalkZero p q) := (factors_eq_exp hp hq).2.1
/-- The positive-meander generating series `M_>(t, x)` equals `exp(L_+(t, x))`. -/
theorem posMeanderGenSeries_eq_exp_logWalkPos {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    posMeanderGenSeries p q = (PowerSeries.exp (LaurentPolynomial ℚ)).subst (logWalkPos p q) :=
  (factors_eq_exp hp hq).2.2
/-- Grossman-Bizley exponential formula `E(z) = exp(∑_{j ≥ 1} (1 / (hj)) C(hj, qj) z^j)` for the
weak-excursion generating series when `p, q > 0` are coprime. -/
theorem weakExcursionSeries_eq_exp_grossmanBizley {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) :
    weakExcursionSeries p q =
      (PowerSeries.exp ℚ).subst
        (PowerSeries.mk fun j ↦
          if j = 0 then 0
          else (1 / (((p + q) * j : ℕ) : ℚ)) * (((p + q) * j).choose (q * j) : ℚ)) := by
  let gbArg : PowerSeries ℚ := PowerSeries.mk fun j ↦
    if j = 0 then 0 else (1 / (((p + q) * j : ℕ) : ℚ)) * (((p + q) * j).choose (q * j) : ℚ)
  have hgb0 : PowerSeries.constantCoeff gbArg = 0 := by simp [gbArg]
  have hL0 : logWalkZero p q =
      (PowerSeries.map LaurentPolynomial.C gbArg).subst (PowerSeries.X ^ (p + q)) := by
    ext K : 1; apply LaurentPolynomial.ext; intro r
    rw [coeff_logWalkZero, PowerSeries.coeff_subst_X_pow (by omega : p + q ≠ 0)]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · dsimp [gbArg]; simp [constantCoeff_logOf_walkGenSeries]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
      rw [coeff_succ_logOf_walkGenSeries, Algebra.smul_def, LaurentPolynomial.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, LaurentPolynomial.coeff_C_mul,
        coeff_stepLaurent_pow hp hq (m + 1) 0,
        show unrestrictedWalkCount p q (m + 1) 0 =
          Fintype.card { w : JumpWalk p q (m + 1) // IsReturningWalk w } from by
          rw [unrestrictedWalkCount_def]
          exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ isReturningWalk_iff.symm)]
      by_cases hdvd : p + q ∣ m + 1
      · have hj_ne : (m + 1) / (p + q) ≠ 0 := fun h0 ↦ by
          have := Nat.mul_div_cancel' hdvd; rw [h0, Nat.mul_zero] at this; omega
        have hlen := (Nat.mul_div_cancel' hdvd).symm
        have hcard : Fintype.card { w : JumpWalk p q (m + 1) // IsReturningWalk w } =
            ((p + q) * ((m + 1) / (p + q))).choose (q * ((m + 1) / (p + q))) := by
          conv_lhs => rw [hlen]; exact card_returningWalk_eq_choose hp hq
        rw [ite_eq_left hdvd, Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_map,
          LaurentPolynomial.C_apply, hcard]
        dsimp only [gbArg]; rw [PowerSeries.coeff_mk, ite_eq_right hj_ne, ← hlen, one_div]
      · have hcard0 : Fintype.card { w : JumpWalk p q (m + 1) // IsReturningWalk w } = 0 :=
          Fintype.card_eq_zero_iff.mpr ⟨fun ⟨w, hw⟩ ↦
            hdvd (dvd_length_of_isReturningWalk hp hq hpq hw)⟩
        rw [ite_eq_right hdvd, hcard0, Nat.cast_zero, mul_zero]; simp
  let xp : PowerSeries (LaurentPolynomial ℚ) := PowerSeries.X ^ (p + q)
  have hexp_eq :
      (PowerSeries.map (LaurentPolynomial.C (R := ℚ)) ((PowerSeries.exp ℚ).subst gbArg)).subst xp =
      (PowerSeries.map (LaurentPolynomial.C (R := ℚ)) (weakExcursionSeries p q)).subst xp := by
    have h1 : PowerSeries.HasSubst (PowerSeries.map (LaurentPolynomial.C (R := ℚ)) gbArg) :=
      .of_constantCoeff_zero' (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff, hgb0, map_zero])
    have hxp : PowerSeries.HasSubst xp := .X_pow (by omega)
    rw [ps_map_subst (LaurentPolynomial.C (R := ℚ)) (.of_constantCoeff_zero' hgb0)
        (PowerSeries.exp ℚ),
      PowerSeries.map_exp, PowerSeries.subst_comp_subst_apply h1 hxp]
    dsimp only [xp]
    rw [← hL0, ← weakExcursionStepSeries_eq_exp_logWalkZero hp hq,
      weakExcursionStepSeries_eq_subst hp hq hpq]
  ext j
  have hj := congrArg (fun S ↦ (PowerSeries.coeff ((p + q) * j) S).coeff 0) hexp_eq
  dsimp only [xp] at hj
  rw [PowerSeries.coeff_subst_X_pow (by omega : p + q ≠ 0),
    PowerSeries.coeff_subst_X_pow (by omega : p + q ≠ 0), ite_eq_left (dvd_mul_right _ _),
    Nat.mul_div_cancel_left j (by omega : 0 < p + q)] at hj
  simpa [gbArg] using hj.symm
/-- Last-zero factorization `M_≥(t, x) = E(t^{p+q}) M_>(t, x)`. -/
theorem weakMeanderGenSeries_eq_mul (p q : ℕ) :
    weakMeanderGenSeries p q = weakExcursionStepSeries p q * posMeanderGenSeries p q := by
  ext K : 1; apply LaurentPolynomial.ext; intro r
  rw [coeff_weakMeanderGenSeries, weakMeanderCount_eq_sum, Nat.cast_sum, PowerSeries.coeff_mul,
    laurent_coeff_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [coeff_weakExcursionStepSeries, LaurentPolynomial.coeff_C_mul, coeff_posMeanderGenSeries,
    Nat.cast_mul]
/-- Exponential representation `M_≥(t, x) = exp(L_0(t) + L_+(t, x))` for positive jumps `p, q`. -/
theorem weakMeanderGenSeries_eq_exp_add {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    weakMeanderGenSeries p q =
      (PowerSeries.exp (LaurentPolynomial ℚ)).subst (logWalkZero p q + logWalkPos p q) := by
  rw [weakMeanderGenSeries_eq_mul, weakExcursionStepSeries_eq_exp_logWalkZero hp hq,
    posMeanderGenSeries_eq_exp_logWalkPos hp hq,
    ← exp_subst_add (constantCoeff_logWalkZero p q) (constantCoeff_logWalkPos p q)]
/-- Reciprocal negative-factor identity `(1 - t P(x)) M_≥(t, x) = exp(-L_-(t, x))`. -/
theorem one_sub_mul_weakMeanderGenSeries_eq_exp_neg {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (1 - PowerSeries.C (stepLaurent p q) * PowerSeries.X) * weakMeanderGenSeries p q =
      (PowerSeries.exp (LaurentPolynomial ℚ)).subst (-logWalkNeg p q) := by
  have hinv := exp_subst_mul_neg (constantCoeff_logWalkNeg p q)
  have hW : walkGenSeries p q =
      (PowerSeries.exp (LaurentPolynomial ℚ)).subst (logWalkNeg p q) * weakMeanderGenSeries p q :=
    by rw [walkGenSeries_eq_exp_mul, mul_assoc, ← weakExcursionStepSeries_eq_exp_logWalkZero hp hq,
        ← posMeanderGenSeries_eq_exp_logWalkPos hp hq, ← weakMeanderGenSeries_eq_mul]
  calc (1 - PowerSeries.C (stepLaurent p q) * PowerSeries.X) * weakMeanderGenSeries p q
      = ((1 - PowerSeries.C (stepLaurent p q) * PowerSeries.X) * weakMeanderGenSeries p q) *
          ((PowerSeries.exp (LaurentPolynomial ℚ)).subst (logWalkNeg p q) *
            (PowerSeries.exp (LaurentPolynomial ℚ)).subst (-logWalkNeg p q)) := by
        rw [hinv, mul_one]
    _ = ((1 - PowerSeries.C (stepLaurent p q) * PowerSeries.X) * walkGenSeries p q) *
          (PowerSeries.exp (LaurentPolynomial ℚ)).subst (-logWalkNeg p q) := by rw [hW]; ring
    _ = (PowerSeries.exp (LaurentPolynomial ℚ)).subst (-logWalkNeg p q) := by
        rw [one_sub_mul_walkGenSeries, one_mul]

/-! ### Logarithmic Endpoint Series and Bivariate Exponential Identities -/

/-- Logarithmic endpoint series `L_r^↑(t) = [x^r] log W(t, x)` at height `+r`. -/
noncomputable def logEndpointUp (p q r : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun K ↦ (PowerSeries.coeff K (PowerSeries.logOf (walkGenSeries p q))).coeff (r : ℤ)
/-- Logarithmic endpoint series `L_r^↓(t) = [x^{-r}] log W(t, x)` at height `-r`. -/
noncomputable def logEndpointDown (p q r : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun K ↦
    (PowerSeries.coeff K (PowerSeries.logOf (walkGenSeries p q))).coeff (-(r : ℤ))
/-- Explicit definition of `logEndpointUp`. -/
theorem logEndpointUp_def (p q r : ℕ) :
    logEndpointUp p q r = PowerSeries.mk fun K ↦
      (PowerSeries.coeff K (PowerSeries.logOf (walkGenSeries p q))).coeff (r : ℤ) := by rfl
/-- Explicit definition of `logEndpointDown`. -/
theorem logEndpointDown_def (p q r : ℕ) :
    logEndpointDown p q r = PowerSeries.mk fun K ↦
      (PowerSeries.coeff K (PowerSeries.logOf (walkGenSeries p q))).coeff (-(r : ℤ)) := by rfl
/-- Coefficient `[t^K] L_r^↑(t)` equals `[t^K x^r] log W(t, x)`. -/
@[simp, grind =] theorem coeff_logEndpointUp (p q r K : ℕ) :
    PowerSeries.coeff K (logEndpointUp p q r) =
      (PowerSeries.coeff K (PowerSeries.logOf (walkGenSeries p q))).coeff (r : ℤ) :=
  PowerSeries.coeff_mk K _
/-- Coefficient `[t^K] L_r^↓(t)` equals `[t^K x^{-r}] log W(t, x)`. -/
@[simp, grind =] theorem coeff_logEndpointDown (p q r K : ℕ) :
    PowerSeries.coeff K (logEndpointDown p q r) =
      (PowerSeries.coeff K (PowerSeries.logOf (walkGenSeries p q))).coeff (-(r : ℤ)) :=
  PowerSeries.coeff_mk K _
/-- Constant coefficient `L_r^↑(0) = 0`. -/
@[simp, grind =] theorem constantCoeff_logEndpointUp (p q r : ℕ) :
    PowerSeries.constantCoeff (logEndpointUp p q r) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_logEndpointUp,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_logOf_walkGenSeries]; rfl
/-- Constant coefficient `L_r^↓(0) = 0`. -/
@[simp, grind =] theorem constantCoeff_logEndpointDown (p q r : ℕ) :
    PowerSeries.constantCoeff (logEndpointDown p q r) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_logEndpointDown,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_logOf_walkGenSeries]; rfl
/-- Nonconstant coefficient formula `[t^{K+1}] L_r^↑(t) = (K + 1)⁻¹ [x^r] P(x)^{K+1}`. -/
theorem coeff_succ_logEndpointUp (p q r K : ℕ) :
    PowerSeries.coeff (K + 1) (logEndpointUp p q r) =
      ((K + 1 : ℕ) : ℚ)⁻¹ * ((stepLaurent p q) ^ (K + 1)).coeff (r : ℤ) := by
  rw [coeff_logEndpointUp, coeff_succ_logOf_walkGenSeries, Algebra.smul_def,
    LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    LaurentPolynomial.coeff_C_mul]
/-- Nonconstant coefficient formula `[t^{K+1}] L_r^↓(t) = (K + 1)⁻¹ [x^{-r}] P(x)^{K+1}`. -/
theorem coeff_succ_logEndpointDown (p q r K : ℕ) :
    PowerSeries.coeff (K + 1) (logEndpointDown p q r) =
      ((K + 1 : ℕ) : ℚ)⁻¹ * ((stepLaurent p q) ^ (K + 1)).coeff (-(r : ℤ)) := by
  rw [coeff_logEndpointDown, coeff_succ_logOf_walkGenSeries, Algebra.smul_def,
    LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    LaurentPolynomial.coeff_C_mul]
/-- Concrete check `[t^2] L_1^↑(t) = 1` for jumps `+3` and `-2`. -/
theorem coeff_two_logEndpointUp_three_two_one :
    PowerSeries.coeff 2 (logEndpointUp 3 2 1) = 1 := by
  rw [coeff_succ_logEndpointUp 3 2 1 1, stepLaurent_three_two_sq, two_mul]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.T_apply]; norm_num
/-- Step-reversal duality `L_r^↑(t)` for `(p, q)` equals `L_r^↓(t)` for `(q, p)`. -/
theorem logEndpointUp_eq_logEndpointDown_swap (p q r : ℕ) :
    logEndpointUp p q r = logEndpointDown q p r := by
  have hstep : LaurentPolynomial.invert (stepLaurent q p) = stepLaurent p q := by
    simp [stepLaurent_def, add_comm]
  ext K; rcases K with _ | K
  · simp
  · rw [coeff_succ_logEndpointUp, coeff_succ_logEndpointDown, ← hstep, ← map_pow,
      LaurentPolynomial.invert_apply]

private noncomputable def toBivarUp (F : PowerSeries (LaurentPolynomial ℚ)) :
    PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun r ↦ PowerSeries.mk fun K ↦ (PowerSeries.coeff K F).coeff (r : ℤ)
private theorem toBivarUp_mul {F G : PowerSeries (LaurentPolynomial ℚ)}
    (hF : ∀ K s, s < 0 → (PowerSeries.coeff K F).coeff s = 0)
    (hG : ∀ K s, s < 0 → (PowerSeries.coeff K G).coeff s = 0) :
    toBivarUp (F * G) = toBivarUp F * toBivarUp G := by
  ext r K; simp only [toBivarUp, PowerSeries.coeff_mk, PowerSeries.coeff_mul, laurent_coeff_sum]
  have hprod : ∀ ij : ℕ × ℕ,
      (PowerSeries.coeff ij.1 F * PowerSeries.coeff ij.2 G).coeff (r : ℤ) =
        ∑ ab ∈ Finset.antidiagonal r,
          (PowerSeries.coeff ij.1 F).coeff (ab.1 : ℤ) *
            (PowerSeries.coeff ij.2 G).coeff (ab.2 : ℤ) := fun ij ↦ by
    let f := PowerSeries.coeff ij.1 F; let g := PowerSeries.coeff ij.2 G
    change (f * g).coeff (r : ℤ) =
      ∑ ab ∈ Finset.antidiagonal r, f.coeff (ab.1 : ℤ) * g.coeff (ab.2 : ℤ)
    rw [AddMonoidAlgebra.coeff_mul]
    have hinner : ∀ a (ra : ℚ), (g.coeff.sum fun b rb ↦ if a + b = (r : ℤ) then ra * rb else 0) =
        ra * g.coeff ((r : ℤ) - a) := fun a ra ↦
      (Finsupp.sum_eq_single ((r : ℤ) - a) (fun b _ hne ↦ ite_eq_right fun h ↦ hne (by omega))
        (fun _ ↦ by simp)).trans (by simp)
    simp_rw [hinner]; rw [Finsupp.sum]
    have h1 : ∑ a ∈ f.coeff.support, f.coeff a * g.coeff ((r : ℤ) - a) =
        ∑ a ∈ f.coeff.support ∩ Finset.Icc (0 : ℤ) (r : ℤ), f.coeff a * g.coeff ((r : ℤ) - a) :=
      (Finset.sum_subset Finset.inter_subset_left fun a ha hnot ↦ by
        have ha0 : 0 ≤ a := by
          by_contra hlt; exact Finsupp.mem_support_iff.mp ha (hF ij.1 a (not_le.mp hlt))
        have hgt : (r : ℤ) < a := by
          have := Finset.mem_inter.not.mp hnot; push Not at this
          have := Finset.mem_Icc.not.mp (this ha); push Not at this; exact this ha0
        rw [hG ij.2 ((r : ℤ) - a) (by omega), mul_zero]).symm
    have h2 : ∑ a ∈ f.coeff.support ∩ Finset.Icc (0 : ℤ) (r : ℤ),
        f.coeff a * g.coeff ((r : ℤ) - a) =
        ∑ a ∈ Finset.Icc (0 : ℤ) (r : ℤ), f.coeff a * g.coeff ((r : ℤ) - a) :=
      Finset.sum_subset Finset.inter_subset_right fun a ha hnot ↦ by
        have hns : a ∉ f.coeff.support := fun hs ↦ hnot (Finset.mem_inter.mpr ⟨hs, ha⟩)
        rw [Finsupp.mem_support_iff, not_not] at hns; rw [hns, zero_mul]
    rw [h1, h2]; symm
    refine Finset.sum_bij (fun ab _ ↦ (ab.1 : ℤ)) ?_ ?_ ?_ ?_
    · intro ab hab; have := Finset.mem_antidiagonal.mp hab
      exact Finset.mem_Icc.mpr ⟨Nat.cast_nonneg _, by omega⟩
    · intro ab₁ hab₁ ab₂ hab₂ h; have h1 : ab₁.1 = ab₂.1 := Nat.cast_inj.mp h
      have := Finset.mem_antidiagonal.mp hab₁; have := Finset.mem_antidiagonal.mp hab₂
      exact Prod.ext h1 (by omega)
    · intro a ha; obtain ⟨ha0, har⟩ := Finset.mem_Icc.mp ha
      exact ⟨(a.toNat, r - a.toNat), Finset.mem_antidiagonal.mpr (by omega), by omega⟩
    · intro ab hab; have := Finset.mem_antidiagonal.mp hab
      rw [show (r : ℤ) - (ab.1 : ℤ) = (ab.2 : ℤ) by omega]
  simp_rw [hprod]; rw [Finset.sum_comm, map_sum]
  exact Finset.sum_congr rfl fun ab _ ↦ by rw [PowerSeries.coeff_mul]; simp
private theorem toBivarUp_pow {L : PowerSeries (LaurentPolynomial ℚ)}
    (hL : ∀ K s, s < 0 → (PowerSeries.coeff K L).coeff s = 0) :
    ∀ d : ℕ, toBivarUp (L ^ d) = (toBivarUp L) ^ d
  | 0 => by
    ext r K; simp only [pow_zero, toBivarUp, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases eq_or_ne r 0 with rfl | hr <;> rcases eq_or_ne K 0 with rfl | hK <;> simp [*]
  | d + 1 => by
    have hd : ∀ K s, s < 0 → (PowerSeries.coeff K (L ^ d)).coeff s = 0 := fun K s hs ↦ by
      by_contra hne
      have hP : ∀ K' r', (PowerSeries.coeff K' L).coeff r' ≠ 0 → 0 ≤ r' := fun K' r' h ↦ by
        by_contra hlt; exact h (hL K' r' (not_le.mp hlt))
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · rw [pow_zero, PowerSeries.coeff_one] at hne; split_ifs at hne with hK0
        · rw [LaurentPolynomial.coeff_one, ite_eq_right (ne_of_lt hs)] at hne; exact hne rfl
        · simp at hne
      · have := ps_pow_supp (fun _ _ ha hb ↦ add_nonneg ha hb) hP d hdpos K s hne; omega
    rw [pow_succ, toBivarUp_mul hd hL, toBivarUp_pow hL d, pow_succ]
private theorem coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {U : PowerSeries R}
    (hU : PowerSeries.constantCoeff U = 0) : ∀ d m : ℕ, m < d → PowerSeries.coeff m (U ^ d) = 0
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | d + 1, m, hm => by
    rw [pow_succ, PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have := Finset.mem_antidiagonal.mp hab
    rcases Nat.eq_zero_or_pos ab.2 with h0 | hpos
    · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, hU, mul_zero]
    · rw [coeff_pow_eq_zero_of_lt hU d ab.1 (by omega), zero_mul]
private theorem coeff_pow_eq_of_coeff_le_eq {R : Type*} [CommRing R] {U V : PowerSeries R} {m : ℕ}
    (h : ∀ r ≤ m, PowerSeries.coeff r U = PowerSeries.coeff r V) :
    ∀ d : ℕ, ∀ r ≤ m, PowerSeries.coeff r (U ^ d) = PowerSeries.coeff r (V ^ d)
  | 0, _, _ => rfl
  | d + 1, r, hr => by
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have := Finset.mem_antidiagonal.mp hab
    rw [coeff_pow_eq_of_coeff_le_eq h d ab.1 (by omega), h ab.2 (by omega)]
private theorem coeff_exp_subst_pos_eq_bivar {L : PowerSeries (LaurentPolynomial ℚ)}
    (hL0 : PowerSeries.constantCoeff L = 0) (hLpos : IsLaurentSupportedOn (0 < ·) L) (K m : ℕ) :
    (PowerSeries.coeff K ((PowerSeries.exp (LaurentPolynomial ℚ)).subst L)).coeff (m : ℤ) =
      PowerSeries.coeff K
        (PowerSeries.coeff m
          ((PowerSeries.exp (PowerSeries ℚ)).subst
            (∑ r ∈ Finset.Icc 1 m,
              PowerSeries.C (PowerSeries.mk fun j ↦ (PowerSeries.coeff j L).coeff (r : ℤ)) *
                PowerSeries.X ^ r))) := by
  let B : ℕ → PowerSeries ℚ := fun r ↦ PowerSeries.mk fun j ↦ (PowerSeries.coeff j L).coeff (r : ℤ)
  let U : PowerSeries (PowerSeries ℚ) := toBivarUp L
  let Um : PowerSeries (PowerSeries ℚ) :=
    ∑ r ∈ Finset.Icc 1 m, PowerSeries.C (B r) * PowerSeries.X ^ r
  have hL_nonneg : ∀ j s, s < 0 → (PowerSeries.coeff j L).coeff s = 0 := fun j s hs ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, hL0]; rfl
    · by_contra hne; have := isLaurentSupportedOn_iff.mp hLpos j hj s hne; omega
  have hU0 : PowerSeries.constantCoeff U = 0 := by
    ext j; rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_zero]; dsimp [U, toBivarUp]
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, hL0]; rfl
    · by_contra hne; have := isLaurentSupportedOn_iff.mp hLpos j hj 0 hne; omega
  have hUm0 : PowerSeries.constantCoeff Um = 0 := by
    dsimp [Um]; rw [map_sum]
    exact Finset.sum_eq_zero fun r hr ↦ by simp [Nat.ne_of_gt (Finset.mem_Icc.mp hr).1]
  have hU_eq_Um : ∀ r ≤ m, PowerSeries.coeff r U = PowerSeries.coeff r Um := fun r hr ↦ by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp [hU0, hUm0]
    · dsimp [U, Um, toBivarUp, B]; rw [PowerSeries.coeff_mk, map_sum, Finset.sum_eq_single r]
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
      · intro i _ hne
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hne.symm, mul_zero]
      · intro hnot; exfalso; exact hnot (Finset.mem_Icc.mpr ⟨hrpos, hr⟩)
  have hsubst_eq : PowerSeries.coeff m ((PowerSeries.exp (PowerSeries ℚ)).subst U) =
      PowerSeries.coeff m ((PowerSeries.exp (PowerSeries ℚ)).subst Um) := by
    rw [PowerSeries.coeff_subst' (.of_constantCoeff_zero' hU0),
      PowerSeries.coeff_subst' (.of_constantCoeff_zero' hUm0)]
    refine finsum_congr fun d ↦ congrArg _ ?_
    rcases le_or_gt d m with hdm | hdm
    · exact coeff_pow_eq_of_coeff_le_eq hU_eq_Um d m le_rfl
    · rw [coeff_pow_eq_zero_of_lt hU0 d m hdm, coeff_pow_eq_zero_of_lt hUm0 d m hdm]
  rw [← hsubst_eq]; let N := max K m + 1
  have hLHS : PowerSeries.coeff K ((PowerSeries.exp (LaurentPolynomial ℚ)).subst L) =
      ∑ d ∈ Finset.range N, PowerSeries.coeff d (PowerSeries.exp (LaurentPolynomial ℚ)) •
        PowerSeries.coeff K (L ^ d) := by
    rw [PowerSeries.coeff_subst' (.of_constantCoeff_zero' hL0)]
    refine finsum_eq_sum_of_support_subset _ (s := Finset.range N) fun d hd ↦ ?_
    by_contra hnot
    have hgt : K < d := by have := Finset.mem_range.not.mp hnot; dsimp [N] at this; omega
    exact Function.mem_support.mp hd (by rw [coeff_pow_eq_zero_of_lt hL0 d K hgt, smul_zero])
  have hRHS : PowerSeries.coeff m ((PowerSeries.exp (PowerSeries ℚ)).subst U) =
      ∑ d ∈ Finset.range N, PowerSeries.coeff d (PowerSeries.exp (PowerSeries ℚ)) •
        PowerSeries.coeff m (U ^ d) := by
    rw [PowerSeries.coeff_subst' (.of_constantCoeff_zero' hU0)]
    refine finsum_eq_sum_of_support_subset _ (s := Finset.range N) fun d hd ↦ ?_
    by_contra hnot
    have hgt : m < d := by have := Finset.mem_range.not.mp hnot; dsimp [N] at this; omega
    exact Function.mem_support.mp hd (by rw [coeff_pow_eq_zero_of_lt hU0 d m hgt, smul_zero])
  rw [hLHS, hRHS, laurent_coeff_sum, map_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [PowerSeries.coeff_exp, PowerSeries.coeff_exp, smul_eq_mul, smul_eq_mul,
    LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    LaurentPolynomial.coeff_C_mul, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, PowerSeries.coeff_C_mul, ← toBivarUp_pow hL_nonneg d]
  dsimp [toBivarUp]; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
private theorem sum_C_mk_logWalkPos_eq (p q m : ℕ) :
    (∑ r ∈ Finset.Icc 1 m,
      PowerSeries.C (PowerSeries.mk fun j ↦ (PowerSeries.coeff j (logWalkPos p q)).coeff (r : ℤ)) *
        PowerSeries.X ^ r) =
      ∑ r ∈ Finset.Icc 1 m, PowerSeries.C (logEndpointUp p q r) * PowerSeries.X ^ r := by
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrpos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
  have hser : (PowerSeries.mk fun j ↦ (PowerSeries.coeff j (logWalkPos p q)).coeff (r : ℤ)) =
      logEndpointUp p q r := by
    ext j; rw [PowerSeries.coeff_mk, coeff_logWalkPos, ite_eq_left hrpos, coeff_logEndpointUp]
  rw [hser]
/-- Strict excursion count `T_n^{(p, q)}` (`n ≥ 1`) equals `[t^{(p+q)n-1} x^q] M_>(t, x)`. -/
theorem strictExcursionCount_eq_coeff_posMeanderGenSeries {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hn : 1 ≤ n) :
    (strictExcursionCount p q n : ℚ) =
      (PowerSeries.coeff ((p + q) * n - 1) (posMeanderGenSeries p q)).coeff (q : ℤ) := by
  rw [coeff_posMeanderGenSeries, strictExcursionCount_eq_posMeanderCount hp hq hn]
/-- Bivariate exponential endpoint identity for strict excursion counts (`n ≥ 1`):
`T_n^{(p, q)} = [t^{(p+q)n - 1} y^q] exp(∑_{r = 1}^q L_r^↑(t) y^r)`. -/
theorem strictExcursionCount_eq_coeff_exp_logEndpointUp {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hn : 1 ≤ n) :
    (strictExcursionCount p q n : ℚ) =
      PowerSeries.coeff ((p + q) * n - 1)
        (PowerSeries.coeff q
          ((PowerSeries.exp (PowerSeries ℚ)).subst
            (∑ r ∈ Finset.Icc 1 q,
              PowerSeries.C (logEndpointUp p q r) * PowerSeries.X ^ r))) := by
  rw [strictExcursionCount_eq_coeff_posMeanderGenSeries hp hq hn,
    posMeanderGenSeries_eq_exp_logWalkPos hp hq,
    coeff_exp_subst_pos_eq_bivar (constantCoeff_logWalkPos p q)
      (isLaurentSupportedOn_iff.mpr fun K _ r hr ↦ by
        rw [coeff_logWalkPos] at hr; by_contra hle; simp [hle] at hr),
    sum_C_mk_logWalkPos_eq]
private theorem coeff_succ_neg_q_exp_neg_logWalkNeg {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (K : ℕ) :
    (PowerSeries.coeff (K + 1)
      ((PowerSeries.exp (LaurentPolynomial ℚ)).subst (-logWalkNeg p q))).coeff (-(q : ℤ)) =
      -(Fintype.card { w : JumpWalk p q K // IsWeakExcursion w } : ℚ) := by
  rw [← one_sub_mul_weakMeanderGenSeries_eq_exp_neg hp hq, sub_mul, one_mul, mul_assoc, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, stepLaurent_def, add_mul,
    AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_weakMeanderGenSeries, LaurentPolynomial.coeff_T_mul, LaurentPolynomial.coeff_T_mul,
    coeff_weakMeanderGenSeries, coeff_weakMeanderGenSeries]
  have hwm_neg : ∀ m : ℕ, ∀ s : ℤ, s < 0 → weakMeanderCount p q m s = 0 := fun m s hs ↦ by
    rw [weakMeanderCount_def, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨w, hw, hws⟩ ↦ by have := isWeakMeander_iff.mp hw m le_rfl; omega⟩
  have h1 : weakMeanderCount p q (K + 1) (-(q : ℤ)) = 0 := hwm_neg (K + 1) _ (by omega)
  have h2 : weakMeanderCount p q K (-(q : ℤ) - (p : ℤ)) = 0 := hwm_neg K _ (by omega)
  have h3 : -(q : ℤ) - -(q : ℤ) = 0 := by ring
  have h4 : weakMeanderCount p q K 0 = Fintype.card { w : JumpWalk p q K // IsWeakExcursion w } :=
    by rw [weakMeanderCount_def]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ by
      rw [isWeakExcursion_iff, isWeakMeander_iff, and_comm])
  rw [h1, h2, h3, h4]; simp
/-- Generating-series extraction `[x^{-q}] exp(-L_-(t, x)) = -t E(t^{p+q})` for coprime `p, q > 0`.
-/
theorem mk_coeff_neg_q_exp_neg_logWalkNeg {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) :
    PowerSeries.mk
      (fun K ↦ (PowerSeries.coeff K
        ((PowerSeries.exp (LaurentPolynomial ℚ)).subst (-logWalkNeg p q))).coeff (-(q : ℤ))) =
      -PowerSeries.X * (weakExcursionSeries p q).subst (PowerSeries.X ^ (p + q)) := by
  ext K; rw [PowerSeries.coeff_mk, neg_mul, ps_coeff_neg]
  cases K with
  | zero =>
    have h0 : MvPowerSeries.constantCoeff (-logWalkNeg p q) = 0 := by
      change PowerSeries.constantCoeff (-logWalkNeg p q) = 0; simp
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_zero_X_mul, neg_zero]
    change (MvPowerSeries.constantCoeff
      ((PowerSeries.exp (LaurentPolynomial ℚ)).subst (-logWalkNeg p q))).coeff (-(q : ℤ)) = 0
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0, PowerSeries.constantCoeff_exp,
      map_one, LaurentPolynomial.coeff_one, ite_eq_right (by omega)]
  | succ m =>
    rw [coeff_succ_neg_q_exp_neg_logWalkNeg hp hq m, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_subst_X_pow (by omega : p + q ≠ 0), neg_inj]
    split_ifs with hdvd
    · rw [Algebra.algebraMap_self, RingHom.id_apply, coeff_weakExcursionSeries,
        weakExcursionCount_def, Nat.mul_div_cancel' hdvd]
    · have h0 : Fintype.card { w : JumpWalk p q m // IsWeakExcursion w } = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun ⟨w, hw⟩ ↦ hdvd (dvd_length_of_isReturningWalk hp hq hpq
          (isReturningWalk_iff.mpr (isWeakExcursion_iff.mp hw).1))⟩
      rw [h0, Nat.cast_zero]
/-- Bivariate exponential endpoint identity for weak excursion counts (`n ≥ 0`):
`E_n^{(p, q)} = -[t^{(p+q)n + 1} y^q] exp(-∑_{r = 1}^q L_r^↓(t) y^r)`. -/
theorem weakExcursionCount_eq_neg_coeff_exp_logEndpointDown {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (n : ℕ) :
    (weakExcursionCount p q n : ℚ) =
      -PowerSeries.coeff ((p + q) * n + 1)
        (PowerSeries.coeff q
          ((PowerSeries.exp (PowerSeries ℚ)).subst
            (-∑ r ∈ Finset.Icc 1 q,
              PowerSeries.C (logEndpointDown p q r) * PowerSeries.X ^ r))) := by
  let fInv : LaurentPolynomial ℚ →+* LaurentPolynomial ℚ :=
    (LaurentPolynomial.invert (R := ℚ)).toRingHom
  let L : PowerSeries (LaurentPolynomial ℚ) := PowerSeries.map fInv (-logWalkNeg p q)
  have hL_coeff : ∀ j : ℕ, PowerSeries.coeff j L =
      LaurentPolynomial.invert (-PowerSeries.coeff j (logWalkNeg p q)) := fun j ↦ by
    dsimp only [L]; rw [PowerSeries.coeff_map, ps_coeff_neg]; rfl
  have hL0 : PowerSeries.constantCoeff L = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hL_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_logWalkNeg, neg_zero, map_zero]
  have hLpos : IsLaurentSupportedOn (0 < ·) L := by
    refine isLaurentSupportedOn_iff.mpr fun K _ r hr ↦ ?_
    rw [hL_coeff, LaurentPolynomial.invert_apply, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
      neg_ne_zero, coeff_logWalkNeg] at hr
    by_contra hle
    have hge : ¬ (-r < 0) := by omega
    rw [ite_eq_right hge] at hr
    exact hr rfl
  have hexp_inv :
      (PowerSeries.coeff ((p + q) * n + 1)
        ((PowerSeries.exp (LaurentPolynomial ℚ)).subst L)).coeff (q : ℤ) =
      (PowerSeries.coeff ((p + q) * n + 1)
        ((PowerSeries.exp (LaurentPolynomial ℚ)).subst (-logWalkNeg p q))).coeff (-(q : ℤ)) := by
    have hns : PowerSeries.HasSubst (-logWalkNeg p q) := .of_constantCoeff_zero' (by simp)
    have hm :
        PowerSeries.map fInv
          ((PowerSeries.exp (LaurentPolynomial ℚ)).subst (-logWalkNeg p q)) =
        (PowerSeries.exp (LaurentPolynomial ℚ)).subst L := by
      rw [ps_map_subst fInv hns (PowerSeries.exp (LaurentPolynomial ℚ)), PowerSeries.map_exp]
    rw [← hm, PowerSeries.coeff_map]; exact LaurentPolynomial.invert_apply _ _
  have hbiv := coeff_exp_subst_pos_eq_bivar hL0 hLpos ((p + q) * n + 1) q
  rw [hexp_inv, coeff_succ_neg_q_exp_neg_logWalkNeg hp hq ((p + q) * n),
    ← weakExcursionCount_def] at hbiv
  have hsum : (∑ r ∈ Finset.Icc 1 q,
      PowerSeries.C (PowerSeries.mk fun j ↦ (PowerSeries.coeff j L).coeff (r : ℤ)) *
        PowerSeries.X ^ r) =
      -∑ r ∈ Finset.Icc 1 q, PowerSeries.C (logEndpointDown p q r) * PowerSeries.X ^ r := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrneg : -(r : ℤ) < 0 := by have := (Finset.mem_Icc.mp hr).1; omega
    have hser : (PowerSeries.mk fun j ↦ (PowerSeries.coeff j L).coeff (r : ℤ)) =
        -logEndpointDown p q r := by
      ext j; rw [PowerSeries.coeff_mk, hL_coeff, LaurentPolynomial.invert_apply,
        AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, coeff_logWalkNeg, ite_eq_left hrneg,
        ps_coeff_neg, coeff_logEndpointDown]
    rw [hser, map_neg, neg_mul]
  rw [hsum] at hbiv; linarith
/-- First-entry count `N_{K, s}` equals `[t^K x^{q - s}] M_>(t, x)` for `1 ≤ K` and `s < q`. -/
theorem firstEntryCount_eq_coeff_posMeanderGenSeries {p q K s : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hK : 1 ≤ K) (hs : s < q) :
    (firstEntryCount p q K s : ℚ) =
      (PowerSeries.coeff K (posMeanderGenSeries p q)).coeff ((q - s : ℕ) : ℤ) := by
  rw [coeff_posMeanderGenSeries, firstEntryCount_eq_posMeanderCount hp hq hK hs]
/-- First-entry count `N_{K, s}` equals `[t^K x^{q - s}] exp(L_+(t, x))` for `1 ≤ K` and `s < q`. -/
theorem firstEntryCount_eq_coeff_exp_logWalkPos {p q K s : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hK : 1 ≤ K) (hs : s < q) :
    (firstEntryCount p q K s : ℚ) =
      (PowerSeries.coeff K
        ((PowerSeries.exp (LaurentPolynomial ℚ)).subst (logWalkPos p q))).coeff
          ((q - s : ℕ) : ℤ) := by
  rw [firstEntryCount_eq_coeff_posMeanderGenSeries hp hq hK hs,
    posMeanderGenSeries_eq_exp_logWalkPos hp hq]
/-- First-entry bivariate exponential identity: for `1 ≤ K` and `s < q`,
`N_{K, s} = [t^K y^{q - s}] exp(∑_{r = 1}^{q - s} L_r^↑(t) y^r)`. -/
theorem firstEntryCount_eq_coeff_exp_logEndpointUp {p q K s : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hK : 1 ≤ K) (hs : s < q) :
    (firstEntryCount p q K s : ℚ) =
      PowerSeries.coeff K
        (PowerSeries.coeff (q - s)
          ((PowerSeries.exp (PowerSeries ℚ)).subst
            (∑ r ∈ Finset.Icc 1 (q - s),
              PowerSeries.C (logEndpointUp p q r) * PowerSeries.X ^ r))) := by
  rw [firstEntryCount_eq_coeff_exp_logWalkPos hp hq hK hs,
    coeff_exp_subst_pos_eq_bivar (constantCoeff_logWalkPos p q)
      (isLaurentSupportedOn_iff.mpr fun j _ r hr ↦ by
        rw [coeff_logWalkPos] at hr; by_contra hle; simp [hle] at hr),
    sum_C_mk_logWalkPos_eq]
/-- Partition expansion of `firstEntryCount p q K s` over integer partitions of `q - s`. -/
theorem firstEntryCount_eq_sum_partitions {p q K s : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hK : 1 ≤ K) (hs : s < q) :
    (firstEntryCount p q K s : ℚ) =
      ∑ μ : Nat.Partition (q - s),
        (1 / (partMultFactProd μ : ℚ)) *
          PowerSeries.coeff K (∏ j : Fin (partLen μ), logEndpointUp p q (partGet μ j)) := by
  rw [firstEntryCount_eq_coeff_exp_logEndpointUp hp hq hK hs,
    ← one_smul (PowerSeries ℚ) (∑ r ∈ Finset.Icc 1 (q - s), _),
    coeff_exp_sum_eq_sum_partitions (q - s) (1 : PowerSeries ℚ) (logEndpointUp p q), map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [one_pow, mul_one, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    PowerSeries.coeff_C_mul]

/-! ### Fuss-Catalan Endpoint Series Identities and Product Convolutions -/

/-- Single-term Fuss-Catalan formula for `[t^K] L_r^↓(t)` when `q ∣ p * u + r` and
`((p + q) * u + r) / q = K`. -/
theorem coeff_logEndpointDown_eq_of_dvd {p q r u K : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 1 ≤ r)
    (hdvd : q ∣ p * u + r) (hK : ((p + q) * u + r) / q = K) :
    PowerSeries.coeff K (logEndpointDown p q r) =
      ((q : ℚ) / (r : ℚ)) *
        fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ)) ((r : ℚ) / (q : ℚ)) u := by
  obtain ⟨d, hqd⟩ := hdvd
  have hd_pos : 0 < d := by
    rcases d with _ | d
    · simp at hqd; omega
    · omega
  have htot : (p + q) * u + r = q * (u + d) := by
    calc (p + q) * u + r = q * u + (p * u + r) := by ring
      _ = q * (u + d) := by rw [hqd]; ring
  have hK_eq : K = u + d := by rw [← hK, htot, Nat.mul_div_cancel_left _ hq]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hm' : K = m + 1 := hm
  have hqdZ : (q : ℤ) * (d : ℤ) = (p : ℤ) * (u : ℤ) + (r : ℤ) := by exact_mod_cast hqd.symm
  have hdiff : (p : ℤ) * (u : ℤ) - (q : ℤ) * (d : ℤ) = -(r : ℤ) := by linarith
  have hfc := mul_fussCatalanCoeff_of_step_diff_neg hq hr hdiff
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hm', coeff_succ_logEndpointDown, coeff_stepLaurent_pow hp hq (m + 1) (-(r : ℤ)), ← hm',
    unrestrictedWalkCount_eq_choose hp hq hK_eq.symm hdiff, hK_eq]
  apply mul_left_cancel₀ hr_ne
  calc (r : ℚ) * ((((u + d : ℕ) : ℚ))⁻¹ * ((u + d).choose u : ℚ))
      = ((r : ℚ) / ((u + d : ℕ) : ℚ)) * ((u + d).choose u : ℚ) := by
        rw [← mul_assoc, div_eq_mul_inv]
    _ = (q : ℚ) * fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ)) ((r : ℚ) / (q : ℚ)) u := hfc.symm
    _ = (r : ℚ) * (((q : ℚ) / (r : ℚ)) *
          fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ)) ((r : ℚ) / (q : ℚ)) u) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hr_ne]
/-- Vanishing of `[t^K] L_r^↓(t)` when no `u : ℕ` satisfies `q ∣ p * u + r` and
`((p + q) * u + r) / q = K`. -/
theorem coeff_logEndpointDown_eq_zero_of_not_exists {p q r K : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hnot : ¬ ∃ u : ℕ, q ∣ p * u + r ∧ ((p + q) * u + r) / q = K) :
    PowerSeries.coeff K (logEndpointDown p q r) = 0 := by
  rcases K with _ | m
  · simp
  · rw [coeff_succ_logEndpointDown, coeff_stepLaurent_pow hp hq (m + 1) (-(r : ℤ)),
      unrestrictedWalkCount_eq_zero_of_not_exists hp hq, Nat.cast_zero, mul_zero]
    rintro ⟨u, d, hsum, hdiff⟩
    have hpu : p * u + r = q * d := by omega
    have htot : (p + q) * u + r = q * (m + 1) := by
      calc (p + q) * u + r = q * u + (p * u + r) := by ring
        _ = q * (u + d) := by rw [hpu]; ring
        _ = q * (m + 1) := by rw [hsum]
    exact hnot ⟨u, ⟨d, hpu⟩, by rw [htot, Nat.mul_div_cancel_left _ hq]⟩
/-- Fuss-Catalan sum formula for every coefficient `[t^K] L_r^↓(t)` (`r ≥ 1`). -/
theorem coeff_logEndpointDown_eq_fussCatalan {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 1 ≤ r)
    (K : ℕ) :
    PowerSeries.coeff K (logEndpointDown p q r) =
      ((q : ℚ) / (r : ℚ)) *
        ∑ u ∈ (Finset.range (K + 1)).filter
            (fun u ↦ q ∣ p * u + r ∧ ((p + q) * u + r) / q = K),
          fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ)) ((r : ℚ) / (q : ℚ)) u := by
  by_cases hex : ∃ u : ℕ, q ∣ p * u + r ∧ ((p + q) * u + r) / q = K
  · obtain ⟨u₀, hdvd₀, hK₀⟩ := hex
    have htot₀ : q * K = (p + q) * u₀ + r := by
      rw [← hK₀]; exact Nat.mul_div_cancel' (by
        rw [show (p + q) * u₀ + r = q * u₀ + (p * u₀ + r) by ring]
        exact dvd_add (dvd_mul_right q u₀) hdvd₀)
    have hu₀_le : u₀ ≤ K := by nlinarith
    rw [coeff_logEndpointDown_eq_of_dvd hp hq hr hdvd₀ hK₀, Finset.sum_eq_single u₀]
    · intro u hu hne; exfalso; apply hne
      obtain ⟨_, hdvd, hK⟩ := Finset.mem_filter.mp hu
      have htot : q * K = (p + q) * u + r := by
        rw [← hK]; exact Nat.mul_div_cancel' (by
          rw [show (p + q) * u + r = q * u + (p * u + r) by ring]
          exact dvd_add (dvd_mul_right q u) hdvd)
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p + q) (by omega : (p + q) * u = (p + q) * u₀)
    · intro hnot; exfalso
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdvd₀, hK₀⟩)
  · rw [coeff_logEndpointDown_eq_zero_of_not_exists hp hq hex, Finset.sum_eq_zero, mul_zero]
    intro u hu; obtain ⟨_, hdvd, hK⟩ := Finset.mem_filter.mp hu; exact absurd ⟨u, hdvd, hK⟩ hex
/-- Single-term Fuss-Catalan formula for `[t^K] L_r^↑(t)` when `p ∣ q * d + r` and
`((p + q) * d + r) / p = K`. -/
theorem coeff_logEndpointUp_eq_of_dvd {p q r d K : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 1 ≤ r)
    (hdvd : p ∣ q * d + r) (hK : ((p + q) * d + r) / p = K) :
    PowerSeries.coeff K (logEndpointUp p q r) =
      ((p : ℚ) / (r : ℚ)) *
        fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((r : ℚ) / (p : ℚ)) d := by
  rw [logEndpointUp_eq_logEndpointDown_swap,
    coeff_logEndpointDown_eq_of_dvd hq hp hr hdvd (by rwa [add_comm q p]), add_comm q p]
/-- Vanishing of `[t^K] L_r^↑(t)` when no `d : ℕ` satisfies `p ∣ q * d + r` and
`((p + q) * d + r) / p = K`. -/
theorem coeff_logEndpointUp_eq_zero_of_not_exists {p q r K : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hnot : ¬ ∃ d : ℕ, p ∣ q * d + r ∧ ((p + q) * d + r) / p = K) :
    PowerSeries.coeff K (logEndpointUp p q r) = 0 := by
  rw [logEndpointUp_eq_logEndpointDown_swap]
  exact coeff_logEndpointDown_eq_zero_of_not_exists hq hp fun ⟨d, hdvd, hK⟩ ↦
    hnot ⟨d, hdvd, by rwa [add_comm p q]⟩
/-- Fuss-Catalan sum formula for every coefficient `[t^K] L_r^↑(t)` (`r ≥ 1`). -/
theorem coeff_logEndpointUp_eq_fussCatalan {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 1 ≤ r)
    (K : ℕ) :
    PowerSeries.coeff K (logEndpointUp p q r) =
      ((p : ℚ) / (r : ℚ)) *
        ∑ d ∈ (Finset.range (K + 1)).filter
            (fun d ↦ p ∣ q * d + r ∧ ((p + q) * d + r) / p = K),
          fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((r : ℚ) / (p : ℚ)) d := by
  rw [logEndpointUp_eq_logEndpointDown_swap, coeff_logEndpointDown_eq_fussCatalan hq hp hr K,
    add_comm q p]
/-- Convolution formula for `[t^M] ∏_{j = 1}^ℓ L_{r_j}^↓(t)` as a congruence-filtered sum of
Fuss-Catalan products. -/
theorem coeff_prod_logEndpointDown {p q ℓ : ℕ} (hp : 0 < p) (hq : 0 < q) {r : Fin ℓ → ℕ}
    (hr : ∀ j : Fin ℓ, 1 ≤ r j) (M : ℕ) :
    PowerSeries.coeff M (∏ j : Fin ℓ, logEndpointDown p q (r j)) =
      (∏ j : Fin ℓ, (q : ℚ) / (r j : ℚ)) *
        ∑ u ∈ (Fintype.piFinset fun _ : Fin ℓ ↦ Finset.range (M + 1)).filter
            (fun u ↦ (∀ j : Fin ℓ, q ∣ p * u j + r j) ∧
              ∑ j : Fin ℓ, ((p + q) * u j + r j) / q = M),
          ∏ j : Fin ℓ,
            fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ)) ((r j : ℚ) / (q : ℚ)) (u j) := by
  rw [PowerSeries.coeff_prod]
  let S : Fin ℓ → ℕ → Finset ℕ := fun j K ↦
    (Finset.range (K + 1)).filter (fun u ↦ q ∣ p * u + r j ∧ ((p + q) * u + r j) / q = K)
  let fc : Fin ℓ → ℕ → ℚ := fun j u ↦
    fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ)) ((r j : ℚ) / (q : ℚ)) u
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin ℓ)).finsuppAntidiag M,
      (∏ j : Fin ℓ, PowerSeries.coeff (k j) (logEndpointDown p q (r j))) =
        (∏ j : Fin ℓ, (q : ℚ) / (r j : ℚ)) *
          ∑ u ∈ Fintype.piFinset (fun j : Fin ℓ ↦ S j (k j)), ∏ j : Fin ℓ, fc j (u j) := by
    intro k _; simp_rw [fun j ↦ coeff_logEndpointDown_eq_fussCatalan hp hq (hr j) (k j)]
    rw [Finset.prod_mul_distrib, Finset.prod_univ_sum]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← Finset.sum_sigma (Finset.univ.finsuppAntidiag M)
      (fun k ↦ Fintype.piFinset fun j ↦ S j (k j)) (fun s ↦ ∏ j, fc j (s.2 j))]
  congr 1
  refine Finset.sum_bij (fun s _ ↦ s.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨k, u⟩ hs; rcases Finset.mem_sigma.mp hs with ⟨hk, hu⟩
    dsimp only at hk hu ⊢
    have hk_sum := (Finset.mem_finsuppAntidiag.mp hk).1
    have hu' : ∀ j : Fin ℓ, u j ∈ S j (k j) := Fintype.mem_piFinset.mp hu
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_,
      ⟨fun j ↦ (Finset.mem_filter.mp (hu' j)).2.1, ?_⟩⟩
    · have hj_lt := Finset.mem_range.mp (Finset.mem_filter.mp (hu' j)).1
      have hkj_le : k j ≤ M :=
        hk_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      exact Finset.mem_range.mpr (by omega)
    · rw [← hk_sum]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mem_filter.mp (hu' j)).2.2
  · rintro ⟨k₁, u₁⟩ hs₁ ⟨k₂, u₂⟩ hs₂ h; dsimp only at hs₁ hs₂ h; subst h
    have hu₁ := Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hs₁).2
    have hu₂ := Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hs₂).2
    dsimp only at hu₁ hu₂
    have hk_eq : k₁ = k₂ := Finsupp.ext fun j ↦
      ((Finset.mem_filter.mp (hu₁ j)).2.2).symm.trans (Finset.mem_filter.mp (hu₂ j)).2.2
    subst hk_eq; rfl
  · intro u hu; obtain ⟨_, hdvd, hsum⟩ := Finset.mem_filter.mp hu
    let k : Fin ℓ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ ((p + q) * u j + r j) / q
    have hk_apply : ∀ j : Fin ℓ, k j = ((p + q) * u j + r j) / q := fun _ ↦ rfl
    refine ⟨⟨k, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_finsuppAntidiag.mpr
      ⟨by simpa [hk_apply] using hsum, Finset.subset_univ _⟩,
      Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_filter.mpr ⟨?_, hdvd j, rfl⟩⟩, rfl⟩
    dsimp only
    have hdvd_tot : q ∣ (p + q) * u j + r j := by
      rw [show (p + q) * u j + r j = q * u j + (p * u j + r j) by ring]
      exact dvd_add (dvd_mul_right q (u j)) (hdvd j)
    have hmul := Nat.mul_div_cancel' hdvd_tot
    have huj_le : u j ≤ k j := by rw [hk_apply]; nlinarith
    exact Finset.mem_range.mpr (by omega)
/-- Convolution formula for `[t^M] ∏_{j = 1}^ℓ L_{r_j}^↑(t)` as a congruence-filtered sum of
Fuss-Catalan products. -/
theorem coeff_prod_logEndpointUp {p q ℓ : ℕ} (hp : 0 < p) (hq : 0 < q) {r : Fin ℓ → ℕ}
    (hr : ∀ j : Fin ℓ, 1 ≤ r j) (M : ℕ) :
    PowerSeries.coeff M (∏ j : Fin ℓ, logEndpointUp p q (r j)) =
      (∏ j : Fin ℓ, (p : ℚ) / (r j : ℚ)) *
        ∑ d ∈ (Fintype.piFinset fun _ : Fin ℓ ↦ Finset.range (M + 1)).filter
            (fun d ↦ (∀ j : Fin ℓ, p ∣ q * d j + r j) ∧
              ∑ j : Fin ℓ, ((p + q) * d j + r j) / p = M),
          ∏ j : Fin ℓ,
            fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((r j : ℚ) / (p : ℚ)) (d j) := by
  simp_rw [logEndpointUp_eq_logEndpointDown_swap]
  rw [coeff_prod_logEndpointDown hq hp hr M, add_comm q p]

end Papers.arxiv_2610_26596

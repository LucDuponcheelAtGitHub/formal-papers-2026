module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Gu, Minh Quang Nguyên, "An explicit
   power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH",
   arXiv:2609.14471, https://arxiv.org/abs/2609.14471. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2609_14471.CoeffDefs
public import Papers.arxiv_2609_14471.CoprimeHarmonic
public import Papers.arxiv_2609_14471.ShortIntervalExpSum

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Squarefree
import Papers.arxiv_2609_14471.CoeffEuler

/-!
# Multiplicative Short-Interval Sums

This module defines the Euler-product main terms $H_0^{(1)}(q, a)$, $H_0^{(2)}(q, a)$, and
$H_0(q, a)$, and formalizes Proposition 6.12 of Qijun Gu and
Minh Quang Nguyễn's conditional power-saving bound for Sárközy's theorem on shifted primes
(`arXiv:2609.14471v4`, `conditional_paper_v4.tex`, lines 1313–1404) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_14471.localFreeFactor`,
  `Papers.arxiv_2609_14471.shortIntervalMainHOneZero`,
  `Papers.arxiv_2609_14471.shortIntervalMainHTwoZero`,
  `Papers.arxiv_2609_14471.shortIntervalMainHZero`:
  The local squarefree-prime factor and the real-valued Euler-product main terms
  $H_0^{(1)}(q, a)$, $H_0^{(2)}(q, a)$, and $H_0(q, a) = H_0^{(1)}(q, a) + H_0^{(2)}(q, a)$.
- `Papers.arxiv_2609_14471.sum_reducedTriple_exp_mainTerm_eq`,
  `Papers.arxiv_2609_14471.sum_reducedTriple_exp_mainTerm_two_mul_odd_eq`:
  Proposition 6.12 evaluating the CRT exponential sums weighted
  by $h(q_1 q_2)\,k(q_3)$ in both the $q$ and $2m$ ($m$ odd) cases.

## Source correspondence

- `conditional_paper_v4.tex`, Section 5 (lines 775–784) and
  Section 6C (lines 1313–1404): Proposition 6.12.

## Formalization Notes

None in the declarations of this module.
-/

public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-! ### Main-term Euler product definitions $H_0^{(1)}, H_0^{(2)}, H_0$ -/

/-- Local squarefree-prime factor
$\frac{3p^2 - 3p + 1}{(p - 1)^2} - 2\frac{p - 1}{p}\cos\!\left(\frac{2\pi a \overline{(q/p)}^{(p)}}
{p}\right)$ appearing at primes $p$ with $\nu_p(q) = 1$ in Proposition 6.12. -/
@[expose] noncomputable def localFreeFactor (q p : ℕ) (a : ℤ) : ℝ :=
  (3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 -
    2 * (((p : ℝ) - 1) / (p : ℝ)) *
      Real.cos (2 * Real.pi * (a : ℝ) * (Nat.modInvNat (q / p) p : ℝ) / (p : ℝ))

/-- Definitional expansion of `localFreeFactor`. -/
theorem localFreeFactor_def (q p : ℕ) (a : ℤ) :
    localFreeFactor q p a =
      (3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 -
        2 * (((p : ℝ) - 1) / (p : ℝ)) *
          Real.cos (2 * Real.pi * (a : ℝ) * (Nat.modInvNat (q / p) p : ℝ) / (p : ℝ)) :=
  rfl

/-- The first Euler-product main term $H_0^{(1)}(q, a)$ (`\eqref{eq:final form for H01}`). -/
@[expose] noncomputable def shortIntervalMainHOneZero (q : ℕ) (a : ℤ) : ℝ :=
  if q = 0 then 0
  else (eulerConstC q / (q : ℝ)) *
    (∏ p ∈ q.primeFactors.filter (fun p ↦ 2 ≤ q.factorization p),
      localFactorTheta (q.factorization p) p) *
    (∏ p ∈ q.primeFactors.filter (fun p ↦ q.factorization p = 1), localFreeFactor q p a)

/-- Definitional expansion of `shortIntervalMainHOneZero`. -/
theorem shortIntervalMainHOneZero_def (q : ℕ) (a : ℤ) :
    shortIntervalMainHOneZero q a =
      if q = 0 then 0
      else (eulerConstC q / (q : ℝ)) *
        (∏ p ∈ q.primeFactors.filter (fun p ↦ 2 ≤ q.factorization p),
          localFactorTheta (q.factorization p) p) *
        (∏ p ∈ q.primeFactors.filter (fun p ↦ q.factorization p = 1), localFreeFactor q p a) :=
  rfl

/-- The second Euler-product main term $H_0^{(2)}(q, a)$ (`\eqref{eq:final form for H02}`). -/
@[expose] noncomputable def shortIntervalMainHTwoZero (q : ℕ) (a : ℤ) : ℝ :=
  if q = 0 ∨ 4 ∣ q then 0
  else if Odd q then (1 / 14 : ℝ) * shortIntervalMainHOneZero q a
  else (CircleMethod.stdExp ((a : ℝ) / 2)).re *
    (eulerConstC (q / 2) / (14 * ((q / 2 : ℕ) : ℝ))) *
    (∏ p ∈ (q / 2).primeFactors.filter (fun p ↦ 2 ≤ (q / 2).factorization p),
      localFactorTheta ((q / 2).factorization p) p) *
    (∏ p ∈ (q / 2).primeFactors.filter (fun p ↦ (q / 2).factorization p = 1),
      localFreeFactor q p a)

/-- Definitional expansion of `shortIntervalMainHTwoZero`. -/
theorem shortIntervalMainHTwoZero_def (q : ℕ) (a : ℤ) :
    shortIntervalMainHTwoZero q a =
      if q = 0 ∨ 4 ∣ q then 0
      else if Odd q then (1 / 14 : ℝ) * shortIntervalMainHOneZero q a
      else (CircleMethod.stdExp ((a : ℝ) / 2)).re *
        (eulerConstC (q / 2) / (14 * ((q / 2 : ℕ) : ℝ))) *
        (∏ p ∈ (q / 2).primeFactors.filter (fun p ↦ 2 ≤ (q / 2).factorization p),
          localFactorTheta ((q / 2).factorization p) p) *
        (∏ p ∈ (q / 2).primeFactors.filter (fun p ↦ (q / 2).factorization p = 1),
          localFreeFactor q p a) :=
  rfl

/-- Combined real main term $H_0(q, a) = H_0^{(1)}(q, a) + H_0^{(2)}(q, a)$. -/
@[expose] noncomputable def shortIntervalMainHZero (q : ℕ) (a : ℤ) : ℝ :=
  shortIntervalMainHOneZero q a + shortIntervalMainHTwoZero q a

/-- Definitional expansion of `shortIntervalMainHZero`. -/
theorem shortIntervalMainHZero_def (q : ℕ) (a : ℤ) :
    shortIntervalMainHZero q a = shortIntervalMainHOneZero q a + shortIntervalMainHTwoZero q a :=
  rfl

/-! ### Multiplicative exponential sums -/

private lemma prod_primes_dvd_int_iff {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (z : ℤ) :
    ((∏ p ∈ P, p : ℕ) : ℤ) ∣ z ↔ ∀ p ∈ P, (p : ℤ) ∣ z := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp_pr : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hP r (Finset.mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr ↦
      (Nat.coprime_primes hp_pr (hs_pr r hr)).mpr (fun heq ↦ hp (heq ▸ hr))
    have hcop_int : ((p * ∏ r ∈ s, r : ℕ) : ℤ) ∣ z ↔ (p : ℤ) ∣ z ∧ ((∏ r ∈ s, r : ℕ) : ℤ) ∣ z := by
      rw [Nat.cast_mul]
      exact ⟨fun h ↦ ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
        fun ⟨hpz, hsz⟩ ↦
          (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)).mul_dvd hpz hsz⟩
    rw [Finset.prod_insert hp, hcop_int, ih hs_pr]
    simp [Finset.mem_insert]

private lemma prime_dvd_finset_prod_pow {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (e : ℕ → ℕ)
    (hdvd : p ∣ ∏ r ∈ s, r ^ e r) : ∃ r ∈ s, p ∣ r ^ e r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (Nat.eq_one_of_dvd_one hdvd) hp.ne_one
  | @insert r s hr ih =>
    rw [Finset.prod_insert hr] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpr | hps
    · exact ⟨r, Finset.mem_insert_self r s, hpr⟩
    · obtain ⟨u, hus, hpu⟩ := ih hps
      exact ⟨u, Finset.mem_insert_of_mem hus, hpu⟩

private lemma stdExp_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    CircleMethod.stdExp (∑ i ∈ s, f i) = ∏ i ∈ s, CircleMethod.stdExp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CircleMethod.stdExp_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, CircleMethod.stdExp_add, ih]

private lemma stdExp_modInvNat_prod_primes {l B c m : ℕ} (_ : 1 ≤ l) (hsq : Squarefree l)
    (hBc : B.Coprime l) (hBcm : ∀ p ∈ l.primeFactors, B * (l / p) = c * m / p) (s : ℤ) :
    CircleMethod.stdExp ((s : ℝ) * (Nat.modInvNat B l : ℝ) / (l : ℝ)) =
      ∏ p ∈ l.primeFactors,
        CircleMethod.stdExp ((s : ℝ) * (Nat.modInvNat (c * m / p) p : ℝ) / (p : ℝ)) := by
  have hl0 : l ≠ 0 := hsq.ne_zero
  let P := l.primeFactors
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hl_prod : l = ∏ p ∈ P, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
  let S : ℤ := ∑ p ∈ P, ((l / p : ℕ) : ℤ) * (Nat.modInvNat (c * m / p) p : ℤ)
  have hmod_l : S ≡ (Nat.modInvNat B l : ℤ) [ZMOD (l : ℤ)] := by
    have hBmod_p : ∀ p ∈ P, (p : ℤ) ∣ (B : ℤ) * (S - (Nat.modInvNat B l : ℤ)) := by
      intro p hp
      have hp_pr := hP_pr p hp
      have hpdvd_l : p ∣ l := Nat.dvd_of_mem_primeFactors hp
      have hp_not_dvd_div : ¬(p ∣ l / p) := by
        intro hdiv
        have hpp : p * p ∣ l := (Nat.mul_div_cancel' hpdvd_l) ▸ (mul_dvd_mul_left p hdiv)
        exact hp_pr.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
      have hcop_div : (l / p).Coprime p :=
        (hp_pr.coprime_iff_not_dvd.mpr hp_not_dvd_div).symm
      have hcop_Bp : B.Coprime p := hBc.coprime_dvd_right hpdvd_l
      have hcop_cm : (c * m / p).Coprime p := (hBcm p hp) ▸ (hcop_Bp.mul_left hcop_div)
      have hinv1 := Nat.mul_modInvNat_modEq_one hcop_cm
      have hinv2 := (Nat.mul_modInvNat_modEq_one hBc).of_dvd hpdvd_l
      have : NeZero p := ⟨hp_pr.ne_zero⟩
      have hS_zmod : (B : ZMod p) * (S : ZMod p) = 1 := by
        have hS_sum : (S : ZMod p) =
            ∑ r ∈ P, ((l / r : ℕ) : ZMod p) * (Nat.modInvNat (c * m / r) r : ZMod p) := by
          dsimp only [S]
          simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
        rw [hS_sum, Finset.mul_sum]
        refine (Finset.sum_eq_single p ?_ (fun hn ↦ absurd hp hn)).trans ?_
        · intro r hr hrp
          have hrdvd_l : r ∣ l := Nat.dvd_of_mem_primeFactors hr
          have hpr_eq : p * r ∣ l :=
            ((Nat.coprime_primes hp_pr (hP_pr r hr)).mpr hrp.symm).mul_dvd_of_dvd_of_dvd
              hpdvd_l hrdvd_l
          have hpdvd_div : p ∣ l / r := Nat.dvd_div_of_mul_dvd (mul_comm p r ▸ hpr_eq)
          have hz0 : ((l / r : ℕ) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff (l / r) p).mpr hpdvd_div
          rw [hz0, zero_mul, mul_zero]
        · have hz_eq : (B : ZMod p) * (((l / p : ℕ) : ZMod p) *
                (Nat.modInvNat (c * m / p) p : ZMod p)) =
              (((c * m / p) * Nat.modInvNat (c * m / p) p : ℕ) : ZMod p) := by
            have h1 : (B : ZMod p) * ((l / p : ℕ) : ZMod p) = ((B * (l / p) : ℕ) : ZMod p) :=
              (Nat.cast_mul B (l / p)).symm
            rw [← mul_assoc, h1, hBcm p hp, Nat.cast_mul]
          rw [hz_eq, (ZMod.natCast_eq_natCast_iff _ _ p).mpr hinv1, Nat.cast_one]
      have hBinv_zmod : (B : ZMod p) * (Nat.modInvNat B l : ZMod p) = 1 := by
        simpa [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ p).mpr hinv2
      have hdiff_zmod : (((B : ℤ) * (S - (Nat.modInvNat B l : ℤ))) : ZMod p) = 0 := by
        calc (((B : ℤ) * (S - (Nat.modInvNat B l : ℤ))) : ZMod p)
            = (B : ZMod p) * (S : ZMod p) - (B : ZMod p) * (Nat.modInvNat B l : ZMod p) := by
              push_cast; ring
          _ = 1 - 1 := by rw [hS_zmod, hBinv_zmod]
          _ = 0 := sub_self 1
      have hdiff_mod : (B : ℤ) * (S - (Nat.modInvNat B l : ℤ)) ≡ 0 [ZMOD (p : ℤ)] :=
        (ZMod.intCast_eq_intCast_iff _ _ p).mp (by simpa using hdiff_zmod)
      simpa using hdiff_mod.symm.dvd
    have hdvd_B : (l : ℤ) ∣ (B : ℤ) * (S - (Nat.modInvNat B l : ℤ)) := by
      conv_lhs => rw [hl_prod]
      exact (prod_primes_dvd_int_iff hP_pr _).mpr hBmod_p
    have hdvd_diff : (l : ℤ) ∣ S - (Nat.modInvNat B l : ℤ) :=
      (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hBc.symm)).dvd_of_dvd_mul_left hdvd_B
    exact Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr hdvd_diff)
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod_l
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl0
  have hreal : (s : ℝ) * (Nat.modInvNat B l : ℝ) / (l : ℝ) =
      (∑ p ∈ P, (s : ℝ) * (Nat.modInvNat (c * m / p) p : ℝ) / (p : ℝ)) + ((s * k : ℤ) : ℝ) := by
    have hk_r : (Nat.modInvNat B l : ℝ) = (S : ℝ) + (l : ℝ) * (k : ℝ) := by
      have hr : (Nat.modInvNat B l : ℝ) - (S : ℝ) = (l : ℝ) * (k : ℝ) := by exact_mod_cast hk
      linarith
    have hS_cast : (S : ℝ) = ∑ p ∈ P, ((l / p : ℕ) : ℝ) * (Nat.modInvNat (c * m / p) p : ℝ) := by
      dsimp only [S]
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    have hS_div : (s : ℝ) * (S : ℝ) / (l : ℝ) =
        ∑ p ∈ P, (s : ℝ) * (Nat.modInvNat (c * m / p) p : ℝ) / (p : ℝ) := by
      rw [hS_cast, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hP_pr p hp).ne_zero
      have hdiv_ne : ((l / p : ℕ) : ℝ) ≠ 0 := by
        have hpos : 0 < l / p :=
          Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hl0) (Nat.dvd_of_mem_primeFactors hp))
            (hP_pr p hp).pos
        exact Nat.cast_ne_zero.mpr hpos.ne'
      have hpl : (p : ℝ) * ((l / p : ℕ) : ℝ) = (l : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
      have hratio : ((l / p : ℕ) : ℝ) / (l : ℝ) = 1 / (p : ℝ) := by
        rw [← hpl]
        field_simp [hp_ne, hdiv_ne]
      calc (s : ℝ) * (((l / p : ℕ) : ℝ) * (Nat.modInvNat (c * m / p) p : ℝ)) / (l : ℝ)
          = (s : ℝ) * (Nat.modInvNat (c * m / p) p : ℝ) * (((l / p : ℕ) : ℝ) / (l : ℝ)) := by ring
        _ = (s : ℝ) * (Nat.modInvNat (c * m / p) p : ℝ) / (p : ℝ) := by rw [hratio]; ring
    rw [hk_r, mul_add, add_div, hS_div]
    congr 1
    push_cast
    field_simp [hl_ne]
  rw [hreal, CircleMethod.stdExp_add_intCast, stdExp_sum_finset]

private lemma stdExp_add_neg_eq_two_mul_cos (x : ℝ) :
    CircleMethod.stdExp x + CircleMethod.stdExp (-x) =
      ((2 * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
  rw [CircleMethod.stdExp_def, CircleMethod.stdExp_def]
  have h1 : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (2 : ℂ) * Real.pi * Complex.I * (-x : ℝ) =
      ((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

private lemma localFreeFactor_complex_eq {q p : ℕ} (hp : p.Prime) (a : ℤ) :
    ((1 / (p : ℝ) : ℝ) : ℂ) * ((localFreeFactor q p a : ℝ) : ℂ) =
      ((multFuncH p : ℝ) : ℂ) *
          CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (q / p) p : ℝ) / (p : ℝ)) +
        ((multFuncH p : ℝ) : ℂ) *
          CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (q / p) p : ℝ) / (p : ℝ)) +
        ((multFuncK p : ℝ) : ℂ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hk_val : multFuncK p = ((p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2) * (1 - (1 - 1 / (p : ℝ)) ^ 3) := by
    simpa [pow_one, localFactorXi_one p hp.ne_zero] using multFuncK_prime_pow hp (le_refl 1)
  have hphase_neg :
      -(a : ℝ) * (Nat.modInvNat (q / p) p : ℝ) / (p : ℝ) =
        -((a : ℝ) * (Nat.modInvNat (q / p) p : ℝ) / (p : ℝ)) := by ring
  rw [hphase_neg, ← mul_add, stdExp_add_neg_eq_two_mul_cos, multFuncH_prime hp, hk_val,
    localFreeFactor_def]
  set cs : ℝ := Real.cos (2 * Real.pi * (a : ℝ) * (Nat.modInvNat (q / p) p : ℝ) / (p : ℝ))
  have hcs_arg : 2 * Real.pi * ((a : ℝ) * (Nat.modInvNat (q / p) p : ℝ) / (p : ℝ)) =
      2 * Real.pi * (a : ℝ) * (Nat.modInvNat (q / p) p : ℝ) / (p : ℝ) := by ring
  rw [hcs_arg]
  have hid :
      (1 / (p : ℝ)) * ((3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 -
          2 * (((p : ℝ) - 1) / (p : ℝ)) * cs) =
        -((p : ℝ) - 1) / (p : ℝ) ^ 2 * (2 * cs) +
          ((p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2) * (1 - (1 - 1 / (p : ℝ)) ^ 3) := by
    field_simp [hp_ne, hp1_ne]
    ring
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  rw [hid]
  ring

private lemma prod_primeFactors_multFuncH {n : ℕ} (hn : 1 ≤ n) (hsq : Squarefree n) :
    multFuncH n = ∏ p ∈ n.primeFactors, multFuncH p := by
  rw [multFuncH_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd hsq h)]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [multFuncH_prime (Nat.prime_of_mem_primeFactors hp)]

private lemma powerfulPart_eq_prod_primeFactors {m : ℕ} (hm : 1 ≤ m) :
    PaperLib.Nat.powerfulPart m =
      ∏ p ∈ m.primeFactors.filter (fun p ↦ 2 ≤ m.factorization p), p ^ m.factorization p := by
  have hfac_prod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    (Nat.prod_primeFactors_pow_factorization (by omega)).symm
  have hsf_eq : PaperLib.Nat.squarefreePart m =
      ∏ p ∈ m.primeFactors.filter (fun p ↦ ¬(2 ≤ m.factorization p)), p ^ m.factorization p := by
    rw [PaperLib.Nat.squarefreePart_def]
    have hfilt : m.primeFactors.filter (fun p ↦ ¬ p ^ 2 ∣ m) =
        m.primeFactors.filter (fun p ↦ ¬(2 ≤ m.factorization p)) := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors]
      refine and_congr_right fun ⟨hp_pr, _, hm0⟩ ↦ ?_
      rw [← hp_pr.pow_dvd_iff_le_factorization hm0]
    rw [hfilt]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
    have hpos : 1 ≤ m.factorization p := hp.1.1.factorization_pos_of_dvd hp.1.2.2 hp.1.2.1
    have h1 : m.factorization p = 1 := by omega
    rw [h1, pow_one]
  have hmul :
      PaperLib.Nat.squarefreePart m *
        (∏ p ∈ m.primeFactors.filter (fun p ↦ 2 ≤ m.factorization p),
          p ^ m.factorization p) = m := by
    rw [hsf_eq, mul_comm, Finset.prod_filter_mul_prod_filter_not]
    exact hfac_prod
  rw [PaperLib.Nat.powerfulPart_def]
  exact Nat.div_eq_of_eq_mul_right (PaperLib.Nat.squarefreePart_pos m) hmul.symm

private lemma multFuncK_powerfulPart_eq {m : ℕ} (hm : 1 ≤ m) :
    multFuncK (PaperLib.Nat.powerfulPart m) =
      (∏ p ∈ m.primeFactors.filter (fun p ↦ 2 ≤ m.factorization p),
        localFactorTheta (m.factorization p) p) / (PaperLib.Nat.powerfulPart m : ℝ) := by
  let Sfull := m.primeFactors.filter (fun p ↦ 2 ≤ m.factorization p)
  have hpf_sub : ∀ s : Finset ℕ, s ⊆ Sfull →
      multFuncK (∏ p ∈ s, p ^ m.factorization p) =
        (∏ p ∈ s, localFactorTheta (m.factorization p) p) /
          ((∏ p ∈ s, p ^ m.factorization p : ℕ) : ℝ) := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p t hp ih =>
      have hp_mem := Finset.mem_filter.mp (hs (Finset.mem_insert_self p t))
      have hp_pr := Nat.prime_of_mem_primeFactors hp_mem.1
      have hcop : (p ^ m.factorization p).Coprime (∏ r ∈ t, r ^ m.factorization r) := by
        rw [Nat.coprime_prod_right_iff]
        intro r hr
        have hr_mem := Finset.mem_filter.mp (hs (Finset.mem_insert_of_mem hr))
        have hr_pr := Nat.prime_of_mem_primeFactors hr_mem.1
        have hne : p ≠ r := fun heq ↦ hp (heq ▸ hr)
        exact ((Nat.coprime_primes hp_pr hr_pr).mpr hne).pow _ _
      rw [Finset.prod_insert hp, Finset.prod_insert hp, multFuncK_mul_of_coprime hcop,
        ih (fun r hr ↦ hs (Finset.mem_insert_of_mem hr)),
        multFuncK_prime_pow_eq_theta hp_pr (by omega : 1 ≤ m.factorization p)]
      push_cast
      ring
  have hprod_eq := powerfulPart_eq_prod_primeFactors hm
  simpa [Sfull, ← hprod_eq] using hpf_sub Sfull Finset.Subset.rfl

private noncomputable def reducedTripleToFin (m : ℕ) (t : ↥(natReducedTripleSet m)) :
    ↥(m.primeFactors.filter (fun p ↦ m.factorization p = 1)) → Fin 3 :=
  fun p ↦ if (p : ℕ) ∣ t.1.1 then 0 else if (p : ℕ) ∣ t.1.2.1 then 1 else 2

private def finToReducedTriple (m : ℕ)
    (f : ↥(m.primeFactors.filter (fun p ↦ m.factorization p = 1)) → Fin 3) : ℕ × ℕ × ℕ :=
  let S := (m.primeFactors.filter (fun p ↦ m.factorization p = 1)).attach
  (∏ p ∈ S.filter (fun p ↦ f p = 0), (p : ℕ),
   ∏ p ∈ S.filter (fun p ↦ f p = 1), (p : ℕ),
   PaperLib.Nat.powerfulPart m * ∏ p ∈ S.filter (fun p ↦ f p = 2), (p : ℕ))

private lemma finToReducedTriple_props {m : ℕ} (hm : 1 ≤ m)
    (f : ↥(m.primeFactors.filter (fun p ↦ m.factorization p = 1)) → Fin 3) :
    let t := finToReducedTriple m f
    t ∈ natReducedTripleSet m ∧
    t.1.primeFactors =
      (m.primeFactors.filter (fun p ↦ m.factorization p = 1)).filter
        (fun p ↦ ∃ h, f ⟨p, h⟩ = 0) ∧
    t.2.1.primeFactors =
      (m.primeFactors.filter (fun p ↦ m.factorization p = 1)).filter
        (fun p ↦ ∃ h, f ⟨p, h⟩ = 1) ∧
    (t.2.2 / PaperLib.Nat.powerfulPart m).primeFactors =
      (m.primeFactors.filter (fun p ↦ m.factorization p = 1)).filter
        (fun p ↦ ∃ h, f ⟨p, h⟩ = 2) := by
  classical
  let Sfree := m.primeFactors.filter (fun p ↦ m.factorization p = 1)
  let S := Sfree.attach
  have hdisj01 : Disjoint (S.filter (fun p ↦ f p = 0)) (S.filter (fun p ↦ f p = 1)) := by
    rw [Finset.disjoint_filter]
    intro p _ h0 h1; exact absurd (h0.symm.trans h1) (by decide)
  have hdisj02 : Disjoint (S.filter (fun p ↦ f p = 0)) (S.filter (fun p ↦ f p = 2)) := by
    rw [Finset.disjoint_filter]
    intro p _ h0 h2; exact absurd (h0.symm.trans h2) (by decide)
  have hdisj12 : Disjoint (S.filter (fun p ↦ f p = 1)) (S.filter (fun p ↦ f p = 2)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; exact absurd (h1.symm.trans h2) (by decide)
  have hunion : S.filter (fun p ↦ f p = 0) ∪ S.filter (fun p ↦ f p = 1) ∪
      S.filter (fun p ↦ f p = 2) = S := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    · intro hp
      by_cases h0 : f p = 0
      · exact Or.inl (Or.inl ⟨hp, h0⟩)
      · by_cases h1 : f p = 1
        · exact Or.inl (Or.inr ⟨hp, h1⟩)
        · have h2 : f p = 2 := Fin.ext (by have := (f p).isLt; omega)
          exact Or.inr ⟨hp, h2⟩
  have hSfree_eq : Sfree = m.primeFactors.filter (fun p ↦ ¬ p ^ 2 ∣ m) := by
    ext p
    simp only [Sfree, Finset.mem_filter, Nat.mem_primeFactors]
    refine and_congr_right fun ⟨hp_pr, _, hm0⟩ ↦ ?_
    have hpos : 1 ≤ m.factorization p := hp_pr.factorization_pos_of_dvd hm0 ‹_›
    rw [hp_pr.pow_dvd_iff_le_factorization hm0]
    omega
  have hprod_S : (∏ p ∈ S, (p : ℕ)) = PaperLib.Nat.squarefreePart m := by
    dsimp only [S]
    rw [Finset.prod_attach Sfree (fun p : ℕ ↦ p), PaperLib.Nat.squarefreePart_def, hSfree_eq]
  have hprod_val :
      (∏ p ∈ S.filter (fun p ↦ f p = 0), (p : ℕ)) *
        (∏ p ∈ S.filter (fun p ↦ f p = 1), (p : ℕ)) *
        (PaperLib.Nat.powerfulPart m * ∏ p ∈ S.filter (fun p ↦ f p = 2), (p : ℕ)) = m := by
    calc (∏ p ∈ S.filter (fun p ↦ f p = 0), (p : ℕ)) *
          (∏ p ∈ S.filter (fun p ↦ f p = 1), (p : ℕ)) *
          (PaperLib.Nat.powerfulPart m * ∏ p ∈ S.filter (fun p ↦ f p = 2), (p : ℕ))
        = (∏ p ∈ S.filter (fun p ↦ f p = 0), (p : ℕ)) *
            (∏ p ∈ S.filter (fun p ↦ f p = 1), (p : ℕ)) *
            (∏ p ∈ S.filter (fun p ↦ f p = 2), (p : ℕ)) * PaperLib.Nat.powerfulPart m := by ring
      _ = (∏ p ∈ S, (p : ℕ)) * PaperLib.Nat.powerfulPart m := by
          rw [← Finset.prod_union hdisj01,
            ← Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩), hunion]
      _ = PaperLib.Nat.squarefreePart m * PaperLib.Nat.powerfulPart m := by rw [hprod_S]
      _ = m := PaperLib.Nat.squarefreePart_mul_powerfulPart m
  have hcop_filt : ∀ A B : Finset ↥Sfree, Disjoint A B →
      (∏ p ∈ A, (p : ℕ)).Coprime (∏ p ∈ B, (p : ℕ)) := fun A B hAB ↦ by
    rw [Nat.coprime_prod_left_iff]
    intro a ha
    rw [Nat.coprime_prod_right_iff]
    intro b hb
    have ha_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp a.2).1
    have hb_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp b.2).1
    have hne : (a : ℕ) ≠ (b : ℕ) := fun heq ↦
      Finset.disjoint_left.mp hAB ha ((Subtype.ext heq).symm ▸ hb)
    exact (Nat.coprime_primes ha_pr hb_pr).mpr hne
  have hcop_full : ∀ A : Finset ↥Sfree,
      (∏ p ∈ A, (p : ℕ)).Coprime (PaperLib.Nat.powerfulPart m) := fun A ↦ by
    have hdvd : (∏ p ∈ A, (p : ℕ)) ∣ PaperLib.Nat.squarefreePart m := by
      rw [← hprod_S]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
    exact (PaperLib.Nat.coprime_squarefreePart_powerfulPart m).coprime_dvd_left hdvd
  have hmem : finToReducedTriple m f ∈ natReducedTripleSet m := by
    rw [natReducedTripleSet_def, Finset.mem_filter, mem_natTripleMulSet_iff hm]
    refine ⟨hprod_val, dvd_mul_right _ _,
      hcop_filt _ _ hdisj01,
      (hcop_full _).mul_right (hcop_filt _ _ hdisj12),
      (hcop_full _).mul_right (hcop_filt _ _ hdisj02)⟩
  have hqfull_pos : 0 < PaperLib.Nat.powerfulPart m := PaperLib.Nat.powerfulPart_pos hm
  have hpf_filt : ∀ j : Fin 3,
      (∏ p ∈ S.filter (fun p ↦ f p = j), (p : ℕ)).primeFactors =
        Sfree.filter (fun p ↦ ∃ h : p ∈ Sfree, f ⟨p, h⟩ = j) := fun j ↦ by
    have himg : (∏ p ∈ S.filter (fun p ↦ f p = j), (p : ℕ)) =
        ∏ p ∈ Sfree.filter (fun p ↦ ∃ h : p ∈ Sfree, f ⟨p, h⟩ = j), p := by
      refine Finset.prod_nbij (fun p ↦ (p : ℕ)) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        (fun _ _ ↦ rfl)
      · intro p hp
        rw [Finset.mem_filter] at hp
        exact Finset.mem_filter.mpr ⟨p.2, p.2, hp.2⟩
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter] at hp
        rcases hp.2 with ⟨hmem_p, hf⟩
        exact ⟨⟨p, hmem_p⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_attach _ _, hf⟩), rfl⟩
    rw [himg]
    exact Nat.primeFactors_prod fun p hp ↦
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  refine ⟨hmem, hpf_filt 0, hpf_filt 1, ?_⟩
  have hdiv_eq : (PaperLib.Nat.powerfulPart m * ∏ p ∈ S.filter (fun p ↦ f p = 2), (p : ℕ)) /
      PaperLib.Nat.powerfulPart m = ∏ p ∈ S.filter (fun p ↦ f p = 2), (p : ℕ) :=
    Nat.mul_div_cancel_left _ hqfull_pos
  rw [show (finToReducedTriple m f).2.2 =
      PaperLib.Nat.powerfulPart m * ∏ p ∈ S.filter (fun p ↦ f p = 2), (p : ℕ)
    from rfl, hdiv_eq]
  exact hpf_filt 2

private noncomputable def reducedTripleEquiv {m : ℕ} (hm : 1 ≤ m) :
    (↥(m.primeFactors.filter (fun p ↦ m.factorization p = 1)) → Fin 3) ≃
      ↥(natReducedTripleSet m) where
  toFun f := ⟨finToReducedTriple m f, (finToReducedTriple_props hm f).1⟩
  invFun := reducedTripleToFin m
  left_inv f := by
    ext p
    have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p.2).1
    have hprops := finToReducedTriple_props hm f
    have hmem_pf : ∀ {n : ℕ}, 1 ≤ n → ((p : ℕ) ∣ n ↔ (p : ℕ) ∈ n.primeFactors) := fun hn ↦
      ⟨fun h ↦ Nat.mem_primeFactors.mpr ⟨hp_pr, h, by omega⟩, fun h ↦ Nat.dvd_of_mem_primeFactors h⟩
    have hpos := mem_natReducedTripleSet_props hm hprops.1
    have hd1 : (p : ℕ) ∣ (finToReducedTriple m f).1 ↔ f p = 0 := by
      rw [hmem_pf hpos.1, hprops.2.1, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hf⟩ ↦ hf, fun hf ↦ ⟨p.2, p.2, hf⟩⟩
    have hd2 : (p : ℕ) ∣ (finToReducedTriple m f).2.1 ↔ f p = 1 := by
      rw [hmem_pf hpos.2.1, hprops.2.2.1, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hf⟩ ↦ hf, fun hf ↦ ⟨p.2, p.2, hf⟩⟩
    dsimp only [reducedTripleToFin]
    by_cases hfp0 : f p = 0
    · have hdv1 : (p : ℕ) ∣ (finToReducedTriple m f).1 := hd1.mpr hfp0
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdv1 h), hfp0]
    · have hnd1 : ¬((p : ℕ) ∣ (finToReducedTriple m f).1) := fun h ↦ hfp0 (hd1.mp h)
      by_cases hfp1 : f p = 1
      · have hdv2 : (p : ℕ) ∣ (finToReducedTriple m f).2.1 := hd2.mpr hfp1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnd1),
          ite_eq_left_iff.mpr (fun h ↦ absurd hdv2 h), hfp1]
      · have hnd2 : ¬((p : ℕ) ∣ (finToReducedTriple m f).2.1) := fun h ↦ hfp1 (hd2.mp h)
        have hfp2 : f p = 2 := Fin.ext (by have := (f p).isLt; omega)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnd1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnd2), hfp2]
  right_inv t := by
    apply Subtype.ext
    rcases t with ⟨⟨q₁, q₂, q₃⟩, ht⟩
    have ht' := ht
    rw [natReducedTripleSet_def, Finset.mem_filter, mem_natTripleMulSet_iff hm] at ht'
    rcases ht' with ⟨hprod, hfull, hc12, hc23, hc13⟩
    have hpos := mem_natReducedTripleSet_props hm ht
    dsimp only at hprod hfull hc12 hc23 hc13 hpos ⊢
    let Sfree := m.primeFactors.filter (fun p ↦ m.factorization p = 1)
    have hqfree_part : ∀ {x : ℕ}, 1 ≤ x → Squarefree x →
        x.Coprime (PaperLib.Nat.powerfulPart m) → x ∣ m →
        x = ∏ p ∈ Sfree.attach.filter (fun p : ↥Sfree ↦ (p : ℕ) ∣ x), (p : ℕ) := by
      intro x hx1 hxsq hxcop hxdvd
      have hxpf : x.primeFactors = Sfree.filter (· ∣ x) := by
        ext p
        simp only [Nat.mem_primeFactors, Finset.mem_filter, Sfree]
        constructor
        · rintro ⟨hp_pr, hpx, _⟩
          have hpm : p ∣ m := hpx.trans hxdvd
          have hmf_pos : 0 < m.factorization p := hp_pr.factorization_pos_of_dvd (by omega) hpm
          have hnot_full : ¬(2 ≤ m.factorization p) := fun h2 ↦ by
            have hp_full : p ∣ PaperLib.Nat.powerfulPart m := by
              rw [powerfulPart_eq_prod_primeFactors hm]
              have hmem_full : p ∈ m.primeFactors.filter (fun r ↦ 2 ≤ m.factorization r) :=
                Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hpm, by omega⟩, h2⟩
              exact dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hmem_full)
            exact hp_pr.not_dvd_one (hxcop ▸ Nat.dvd_gcd hpx hp_full)
          exact ⟨⟨⟨hp_pr, hpm, by omega⟩, by omega⟩, hpx⟩
        · rintro ⟨⟨hp_m, _⟩, hpx⟩
          exact ⟨hp_m.1, hpx, by omega⟩
      have hprod_filt :
          (∏ p ∈ Sfree.attach.filter (fun p : ↥Sfree ↦ (p : ℕ) ∣ x), (p : ℕ)) =
            ∏ p ∈ Sfree.filter (· ∣ x), p := by
        refine Finset.prod_bij (fun (p : ↥Sfree) _ ↦ (p : ℕ)) ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
          ?_ (fun _ _ ↦ rfl)
        · intro p hp; rw [Finset.mem_filter] at hp ⊢; exact ⟨p.2, hp.2⟩
        · intro p hp; rw [Finset.mem_filter] at hp
          exact ⟨⟨p, hp.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hp.2⟩, rfl⟩
      rw [hprod_filt, ← hxpf]
      exact (Nat.prod_primeFactors_of_squarefree hxsq).symm
    have hq1_eq : (finToReducedTriple m (reducedTripleToFin m ⟨(q₁, q₂, q₃), ht⟩)).1 = q₁ := by
      change ∏ p ∈ Sfree.attach.filter (fun p : ↥Sfree ↦
          reducedTripleToFin m ⟨(q₁, q₂, q₃), ht⟩ p = 0), (p : ℕ) = q₁
      have hfilt : Sfree.attach.filter (fun p : ↥Sfree ↦
            reducedTripleToFin m ⟨(q₁, q₂, q₃), ht⟩ p = 0) =
          Sfree.attach.filter (fun p : ↥Sfree ↦ (p : ℕ) ∣ q₁) := by
        ext p; simp only [Finset.mem_filter, reducedTripleToFin]
        constructor
        · rintro ⟨hp, hif⟩
          by_cases h1 : (p : ℕ) ∣ q₁
          · exact ⟨hp, h1⟩
          · by_cases h2 : (p : ℕ) ∣ q₂ <;> simp [h1, h2] at hif
        · rintro ⟨hp, h1⟩
          exact ⟨hp, by simp [h1]⟩
      rw [hfilt]
      exact (hqfree_part hpos.1 hpos.2.2.2.1 (hc13.coprime_dvd_right hfull)
        (hprod ▸ (dvd_mul_right _ _).trans (dvd_mul_right _ _))).symm
    have hq2_eq : (finToReducedTriple m (reducedTripleToFin m ⟨(q₁, q₂, q₃), ht⟩)).2.1 = q₂ := by
      change ∏ p ∈ Sfree.attach.filter (fun p : ↥Sfree ↦
          reducedTripleToFin m ⟨(q₁, q₂, q₃), ht⟩ p = 1), (p : ℕ) = q₂
      have hfilt : Sfree.attach.filter (fun p : ↥Sfree ↦
            reducedTripleToFin m ⟨(q₁, q₂, q₃), ht⟩ p = 1) =
          Sfree.attach.filter (fun p : ↥Sfree ↦ (p : ℕ) ∣ q₂) := by
        ext p; simp only [Finset.mem_filter, reducedTripleToFin]
        have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p.2).1
        constructor
        · rintro ⟨hp, hif⟩
          by_cases h1 : (p : ℕ) ∣ q₁
          · simp [h1] at hif
          · by_cases h2 : (p : ℕ) ∣ q₂
            · exact ⟨hp, h2⟩
            · simp [h1, h2] at hif
        · rintro ⟨hp, h2⟩
          have h1 : ¬((p : ℕ) ∣ q₁) := fun h1' ↦ hp_pr.not_dvd_one (hc12 ▸ Nat.dvd_gcd h1' h2)
          exact ⟨hp, by simp [h1, h2]⟩
      rw [hfilt]
      exact (hqfree_part hpos.2.1 hpos.2.2.2.2 (hc23.coprime_dvd_right hfull)
        (hprod ▸ (dvd_mul_left _ _).trans (dvd_mul_right _ _))).symm
    have hmem_fin := (finToReducedTriple_props hm (reducedTripleToFin m ⟨(q₁, q₂, q₃), ht⟩)).1
    have hprod_of_mem : ∀ s : ℕ × ℕ × ℕ, s ∈ natReducedTripleSet m → s.1 * s.2.1 * s.2.2 = m :=
      fun s hs ↦ by
        rw [natReducedTripleSet_def, Finset.mem_filter, mem_natTripleMulSet_iff hm] at hs
        exact hs.1
    have hprod_fin := hprod_of_mem _ hmem_fin
    rw [hq1_eq, hq2_eq] at hprod_fin
    have hq3_eq : (finToReducedTriple m (reducedTripleToFin m ⟨(q₁, q₂, q₃), ht⟩)).2.2 = q₃ := by
      have hq12_ne : q₁ * q₂ ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      exact mul_left_cancel₀ hq12_ne (hprod_fin.trans hprod.symm)
    exact Prod.ext hq1_eq (Prod.ext hq2_eq hq3_eq)

private lemma sum_reducedTriple_exp_phase_eq {m c : ℕ} (hm : 1 ≤ m) (hcm : c.Coprime m) (a : ℤ) :
    ∑ t ∈ natReducedTripleSet m,
      CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (c * t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
        CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (c * t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)) *
        ((multFuncH (t.1 * t.2.1) * multFuncK t.2.2 : ℝ) : ℂ) =
      (((1 / (m : ℝ) : ℝ) *
        (∏ p ∈ m.primeFactors.filter (fun p ↦ 2 ≤ m.factorization p),
          localFactorTheta (m.factorization p) p) *
        (∏ p ∈ m.primeFactors.filter (fun p ↦ m.factorization p = 1),
          localFreeFactor (c * m) p a) : ℝ) : ℂ) := by
  classical
  let Sfree := m.primeFactors.filter (fun p ↦ m.factorization p = 1)
  have hSfree_pr : ∀ p ∈ Sfree, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  let G : ↥Sfree → Fin 3 → ℂ := fun p j ↦
    if j = 0 then ((multFuncH (p : ℕ) : ℝ) : ℂ) *
      CircleMethod.stdExp
        ((a : ℝ) * (Nat.modInvNat (c * m / (p : ℕ)) (p : ℕ) : ℝ) / ((p : ℕ) : ℝ))
    else if j = 1 then ((multFuncH (p : ℕ) : ℝ) : ℂ) *
      CircleMethod.stdExp
        (-(a : ℝ) * (Nat.modInvNat (c * m / (p : ℕ)) (p : ℕ) : ℝ) / ((p : ℕ) : ℝ))
    else ((multFuncK (p : ℕ) : ℝ) : ℂ)
  have hterm_eq : ∀ f : ↥Sfree → Fin 3,
      let t := finToReducedTriple m f
      CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (c * t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
        CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (c * t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)) *
        ((multFuncH (t.1 * t.2.1) * multFuncK t.2.2 : ℝ) : ℂ) =
        ((multFuncK (PaperLib.Nat.powerfulPart m) : ℝ) : ℂ) * ∏ p : ↥Sfree, G p (f p) := by
    intro f
    have hprops := finToReducedTriple_props hm f
    set t := finToReducedTriple m f
    have ht_red := Finset.mem_filter.mp (natReducedTripleSet_def m ▸ hprops.1)
    have hprod := (mem_natTripleMulSet_iff hm).mp ht_red.1
    rcases ht_red.2 with ⟨hfull, hc12, hc23, hc13⟩
    have hpos := mem_natReducedTripleSet_props hm hprops.1
    dsimp only at hprod hfull hc12 hc23 hc13 hpos ⊢
    have hc_cop_q1 : c.Coprime t.1 :=
      hcm.coprime_dvd_right (hprod ▸ (dvd_mul_right _ _).trans (dvd_mul_right _ _))
    have hc_cop_q2 : c.Coprime t.2.1 :=
      hcm.coprime_dvd_right (hprod ▸ (dvd_mul_left _ _).trans (dvd_mul_right _ _))
    have hexp1 :
        CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (c * t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) =
          ∏ p ∈ t.1.primeFactors,
            CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (c * m / p) p : ℝ) / (p : ℝ)) := by
      refine stdExp_modInvNat_prod_primes hpos.1 hpos.2.2.2.1
        ((hc_cop_q1.mul_left hc12.symm).mul_left hc13.symm) (fun p hp ↦ ?_) a
      have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
      refine Nat.eq_div_of_mul_eq_right hp0 ?_
      have hpl : p * (t.1 / p) = t.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
      calc p * (c * t.2.1 * t.2.2 * (t.1 / p)) = c * (p * (t.1 / p)) * t.2.1 * t.2.2 := by ring
        _ = c * (t.1 * t.2.1 * t.2.2) := by rw [hpl]; ring
        _ = c * m := by rw [hprod]
    have hexp2 :
        CircleMethod.stdExp
            (-(a : ℝ) * (Nat.modInvNat (c * t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)) =
          ∏ p ∈ t.2.1.primeFactors,
            CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (c * m / p) p : ℝ) / (p : ℝ)) := by
      simpa only [Int.cast_neg] using stdExp_modInvNat_prod_primes hpos.2.1 hpos.2.2.2.2
        ((hc_cop_q2.mul_left hc12).mul_left hc23.symm) (fun p hp ↦ by
          have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
          refine Nat.eq_div_of_mul_eq_right hp0 ?_
          have hpl : p * (t.2.1 / p) = t.2.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
          calc p * (c * t.1 * t.2.2 * (t.2.1 / p)) =
                c * t.1 * (p * (t.2.1 / p)) * t.2.2 := by ring
            _ = c * (t.1 * t.2.1 * t.2.2) := by rw [hpl]; ring
            _ = c * m := by rw [hprod]) (-a)
    have hq3_div : t.2.2 = PaperLib.Nat.powerfulPart m * (t.2.2 / PaperLib.Nat.powerfulPart m) :=
      (Nat.mul_div_cancel' hfull).symm
    have hcop_full_q3' :
        (PaperLib.Nat.powerfulPart m).Coprime (t.2.2 / PaperLib.Nat.powerfulPart m) := by
      have hnot : ∀ p : ℕ, p.Prime → p ∣ PaperLib.Nat.powerfulPart m →
          ¬(p ∣ t.2.2 / PaperLib.Nat.powerfulPart m) :=
          fun p hp_pr hp_full hdiv ↦ by
        have hp_m : 2 ≤ m.factorization p := by
          rw [powerfulPart_eq_prod_primeFactors hm] at hp_full
          obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod_pow hp_pr _ _ hp_full
          rw [Finset.mem_filter, Nat.mem_primeFactors] at hr
          have heq : p = r := ((Nat.dvd_prime hr.1.1).mp (hp_pr.dvd_of_dvd_pow hpr)).resolve_left
            hp_pr.ne_one
          exact heq ▸ hr.2
        have hnot_free : p ∉ Sfree := fun hf ↦ by
          have := (Finset.mem_filter.mp hf).2; omega
        have hp_pf : p ∈ (t.2.2 / PaperLib.Nat.powerfulPart m).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_pr, hdiv,
            (Nat.div_pos (Nat.le_of_dvd hpos.2.2.1 hfull)
              (Nat.pos_of_dvd_of_pos hfull hpos.2.2.1)).ne'⟩
        rw [hprops.2.2.2, Finset.mem_filter] at hp_pf
        exact hnot_free hp_pf.1
      by_contra hnc
      set g := Nat.gcd (PaperLib.Nat.powerfulPart m) (t.2.2 / PaperLib.Nat.powerfulPart m)
      exact hnot g.minFac (Nat.minFac_prime hnc)
        ((Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _))
        ((Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _))
    have hq3'_sq : Squarefree (t.2.2 / PaperLib.Nat.powerfulPart m) := by
      have hprod_eq : t.2.2 / PaperLib.Nat.powerfulPart m =
          ∏ p ∈ (m.primeFactors.filter (fun p ↦ m.factorization p = 1)).attach.filter
            (fun p ↦ f p = 2), (p : ℕ) := by
        dsimp only [t, finToReducedTriple]
        have hqfull_pos : 0 < PaperLib.Nat.powerfulPart m := Nat.pos_of_dvd_of_pos hfull hpos.2.2.1
        exact Nat.mul_div_cancel_left _ hqfull_pos
      rw [hprod_eq]
      exact (Nat.squarefree_prod_primeFactors m).squarefree_of_dvd (by
        have himg : (∏ p ∈ Sfree.attach.filter (fun p ↦ f p = 2), (p : ℕ)) ∣
            ∏ p ∈ Sfree, p := by
          have h1 : (∏ p ∈ Sfree.attach.filter (fun p ↦ f p = 2), (p : ℕ)) =
              ∏ p ∈ Sfree.filter (fun p ↦ ∃ h : p ∈ Sfree, f ⟨p, h⟩ = 2), p := by
            refine Finset.prod_nbij (fun p ↦ (p : ℕ)) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
              (fun _ _ ↦ rfl)
            · intro p hp; rw [Finset.mem_filter] at hp ⊢; exact ⟨p.2, p.2, hp.2⟩
            · intro p hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
              rcases hp.2 with ⟨hmem, hf⟩
              exact ⟨⟨p, hmem⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_attach _ _, hf⟩), rfl⟩
          rw [h1]
          exact Finset.prod_dvd_prod_of_subset _ _ (fun p ↦ p) (Finset.filter_subset _ _)
        exact himg.trans
          (Finset.prod_dvd_prod_of_subset _ _ (fun p ↦ p) (Finset.filter_subset _ _)))
    have hK_prod : multFuncK t.2.2 =
        multFuncK (PaperLib.Nat.powerfulPart m) *
          ∏ p ∈ (t.2.2 / PaperLib.Nat.powerfulPart m).primeFactors, multFuncK p := by
      conv_lhs => rw [hq3_div]
      rw [multFuncK_mul_of_coprime hcop_full_q3']
      congr 1
      have hq3'_ne : t.2.2 / PaperLib.Nat.powerfulPart m ≠ 0 := hq3'_sq.ne_zero
      rw [multFuncK_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hq3'_ne h))]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hfac1 : (t.2.2 / PaperLib.Nat.powerfulPart m).factorization p = 1 := by
        have hpos_f : 1 ≤ (t.2.2 / PaperLib.Nat.powerfulPart m).factorization p :=
          hp_pr.factorization_pos_of_dvd hq3'_ne (Nat.dvd_of_mem_primeFactors hp)
        have hnot2 : ¬(2 ≤ (t.2.2 / PaperLib.Nat.powerfulPart m).factorization p) := fun h2 ↦ by
          have hdvd2 : p * p ∣ t.2.2 / PaperLib.Nat.powerfulPart m := by
            rw [← sq]
            exact (Nat.pow_dvd_pow p h2).trans
              (Nat.ordProj_dvd (t.2.2 / PaperLib.Nat.powerfulPart m) p)
          exact hp_pr.ne_one (Nat.isUnit_iff.mp (hq3'_sq p hdvd2))
        omega
      have hk1 := multFuncK_prime_pow hp_pr (le_refl 1)
      rw [pow_one] at hk1
      rw [hfac1, hk1]
    have hH_prod : multFuncH (t.1 * t.2.1) =
        (∏ p ∈ t.1.primeFactors, multFuncH p) * (∏ p ∈ t.2.1.primeFactors, multFuncH p) := by
      rw [multFuncH_mul_of_coprime hc12,
        prod_primeFactors_multFuncH hpos.1 hpos.2.2.2.1,
        prod_primeFactors_multFuncH hpos.2.1 hpos.2.2.2.2]
    have hG_part : ∏ p : ↥Sfree, G p (f p) =
        (∏ p ∈ Sfree.attach.filter (fun p ↦ f p = 0), G p 0) *
        (∏ p ∈ Sfree.attach.filter (fun p ↦ f p = 1), G p 1) *
        (∏ p ∈ Sfree.attach.filter (fun p ↦ f p = 2), G p 2) := by
      have hfin01 : Disjoint (Finset.univ.filter (fun p : ↥Sfree ↦ f p = 0))
          (Finset.univ.filter (fun p : ↥Sfree ↦ f p = 1)) := by
        rw [Finset.disjoint_filter]; intro p _ h0 h1; exact absurd (h0.symm.trans h1) (by decide)
      have hfin02 : Disjoint (Finset.univ.filter (fun p : ↥Sfree ↦ f p = 0))
          (Finset.univ.filter (fun p : ↥Sfree ↦ f p = 2)) := by
        rw [Finset.disjoint_filter]; intro p _ h0 h2; exact absurd (h0.symm.trans h2) (by decide)
      have hfin12 : Disjoint (Finset.univ.filter (fun p : ↥Sfree ↦ f p = 1))
          (Finset.univ.filter (fun p : ↥Sfree ↦ f p = 2)) := by
        rw [Finset.disjoint_filter]; intro p _ h1 h2; exact absurd (h1.symm.trans h2) (by decide)
      have hcov : Finset.univ.filter (fun p : ↥Sfree ↦ f p = 0) ∪
            Finset.univ.filter (fun p : ↥Sfree ↦ f p = 1) ∪
            Finset.univ.filter (fun p : ↥Sfree ↦ f p = 2) = Finset.univ := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases h0 : f p = 0
        · exact Or.inl (Or.inl h0)
        · by_cases h1 : f p = 1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Fin.ext (by have := (f p).isLt; omega))
      have heq_f : ∀ p : ↥Sfree, G p (f p) =
          if f p = 0 then G p 0 else if f p = 1 then G p 1 else G p 2 := fun p ↦ by
        by_cases h0 : f p = 0
        · simp [h0]
        · by_cases h1 : f p = 1
          · simp [h1]
          · have h2 : f p = 2 := Fin.ext (by have := (f p).isLt; omega)
            simp [h2]
      have hfin_eq : ∀ j : Fin 3,
          Finset.univ.filter (fun p : ↥Sfree ↦ f p = j) =
            Sfree.attach.filter (fun p ↦ f p = j) := fun j ↦ by
        ext p; simp
      have h0 : ∏ p ∈ Finset.univ.filter (fun p : ↥Sfree ↦ f p = 0),
          (if f p = 0 then G p 0 else if f p = 1 then G p 1 else G p 2) =
          ∏ p ∈ Sfree.attach.filter (fun p ↦ f p = 0), G p 0 := by
        rw [hfin_eq 0]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        simp [(Finset.mem_filter.mp hp).2]
      have h1 : ∏ p ∈ Finset.univ.filter (fun p : ↥Sfree ↦ f p = 1),
          (if f p = 0 then G p 0 else if f p = 1 then G p 1 else G p 2) =
          ∏ p ∈ Sfree.attach.filter (fun p ↦ f p = 1), G p 1 := by
        rw [hfin_eq 1]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hf1 := (Finset.mem_filter.mp hp).2
        simp [hf1]
      have h2 : ∏ p ∈ Finset.univ.filter (fun p : ↥Sfree ↦ f p = 2),
          (if f p = 0 then G p 0 else if f p = 1 then G p 1 else G p 2) =
          ∏ p ∈ Sfree.attach.filter (fun p ↦ f p = 2), G p 2 := by
        rw [hfin_eq 2]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hf2 := (Finset.mem_filter.mp hp).2
        simp [hf2]
      rw [Finset.prod_congr rfl fun p _ ↦ heq_f p, ← hcov,
        Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hfin02, hfin12⟩),
        Finset.prod_union hfin01, h0, h1, h2]
    have hnbij : ∀ j : Fin 3, ∀ g : ℕ → ℂ,
        ∏ p ∈ Sfree.attach.filter (fun p ↦ f p = j), g (p : ℕ) =
          ∏ p ∈ Sfree.filter (fun p ↦ ∃ h : p ∈ Sfree, f ⟨p, h⟩ = j), g p := fun j g ↦ by
      refine Finset.prod_bij (fun (p : ↥Sfree) _ ↦ (p : ℕ)) ?_
        (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
      · intro p hp
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨p.2, p.2, hp.2⟩
      · intro p hp
        rw [Finset.mem_filter] at hp
        rcases hp.2 with ⟨hmem, hf⟩
        exact ⟨⟨p, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hf⟩, rfl⟩
    have hpair0 :
        (∏ p ∈ Sfree.attach.filter (fun p ↦ f p = 0),
          CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (c * m / p) p : ℝ) / (p : ℝ))) *
        (∏ p ∈ Sfree.attach.filter (fun p ↦ f p = 0), ((multFuncH (p : ℕ) : ℝ) : ℂ)) =
        ∏ p ∈ Sfree.attach.filter (fun p ↦ f p = 0), G p 0 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      simp [G, mul_comm]
    have hpair1 :
        (∏ p ∈ Sfree.attach.filter (fun p ↦ f p = 1),
          CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (c * m / p) p : ℝ) / (p : ℝ))) *
        (∏ p ∈ Sfree.attach.filter (fun p ↦ f p = 1), ((multFuncH (p : ℕ) : ℝ) : ℂ)) =
        ∏ p ∈ Sfree.attach.filter (fun p ↦ f p = 1), G p 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      simp [G, show (1 : Fin 3) ≠ 0 by decide, mul_comm]
    have hpair2 :
        (∏ p ∈ Sfree.attach.filter (fun p ↦ f p = 2), ((multFuncK (p : ℕ) : ℝ) : ℂ)) =
        ∏ p ∈ Sfree.attach.filter (fun p ↦ f p = 2), G p 2 := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      simp [G, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    rw [hexp1, hexp2, Complex.ofReal_mul, hH_prod, hK_prod]
    push_cast
    rw [hprops.2.1, hprops.2.2.1, hprops.2.2.2,
      ← hnbij 0 (fun p ↦ CircleMethod.stdExp
        ((a : ℝ) * (Nat.modInvNat (c * m / p) p : ℝ) / (p : ℝ))),
      ← hnbij 1 (fun p ↦ CircleMethod.stdExp
        (-(a : ℝ) * (Nat.modInvNat (c * m / p) p : ℝ) / (p : ℝ))),
      ← hnbij 0 (fun p ↦ (multFuncH p : ℂ)),
      ← hnbij 1 (fun p ↦ (multFuncH p : ℂ)),
      ← hnbij 2 (fun p ↦ (multFuncK p : ℂ)),
      hG_part, ← hpair0, ← hpair1, ← hpair2]
    ring
  have hsum_bij :
      ∑ t ∈ natReducedTripleSet m,
        CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (c * t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
          CircleMethod.stdExp
            (-(a : ℝ) * (Nat.modInvNat (c * t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)) *
          ((multFuncH (t.1 * t.2.1) * multFuncK t.2.2 : ℝ) : ℂ) =
        ∑ f : ↥Sfree → Fin 3,
          ((multFuncK (PaperLib.Nat.powerfulPart m) : ℝ) : ℂ) * ∏ p : ↥Sfree, G p (f p) := by
    let φ : ↥(natReducedTripleSet m) → ℂ := fun t ↦
      CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (c * t.1.2.1 * t.1.2.2) t.1.1 : ℝ) /
          (t.1.1 : ℝ)) *
        CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (c * t.1.1 * t.1.2.2) t.1.2.1 : ℝ) /
          (t.1.2.1 : ℝ)) *
        ((multFuncH (t.1.1 * t.1.2.1) * multFuncK t.1.2.2 : ℝ) : ℂ)
    calc ∑ t ∈ natReducedTripleSet m,
          CircleMethod.stdExp
              ((a : ℝ) * (Nat.modInvNat (c * t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
            CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (c * t.1 * t.2.2) t.2.1 : ℝ) /
              (t.2.1 : ℝ)) *
            ((multFuncH (t.1 * t.2.1) * multFuncK t.2.2 : ℝ) : ℂ)
        = ∑ t : ↥(natReducedTripleSet m), φ t :=
            (Finset.sum_coe_sort (natReducedTripleSet m) _).symm
      _ = ∑ f : ↥Sfree → Fin 3, φ (reducedTripleEquiv hm f) :=
          (Equiv.sum_comp (reducedTripleEquiv hm) φ).symm
      _ = ∑ f : ↥Sfree → Fin 3,
            ((multFuncK (PaperLib.Nat.powerfulPart m) : ℝ) : ℂ) * ∏ p : ↥Sfree, G p (f p) := by
          refine Fintype.sum_congr _ _ fun f ↦ ?_
          exact hterm_eq f
  have hprod_sum : (∑ f : ↥Sfree → Fin 3, ∏ p : ↥Sfree, G p (f p)) =
      ∏ p : ↥Sfree, ∑ j : Fin 3, G p j := (Fintype.prod_sum G).symm
  have hlocal_sum : ∀ p : ↥Sfree, ∑ j : Fin 3, G p j =
      ((1 / ((p : ℕ) : ℝ) : ℝ) : ℂ) * ((localFreeFactor (c * m) (p : ℕ) a : ℝ) : ℂ) := by
    intro p
    rw [Fin.sum_univ_three]
    dsimp only [G]
    simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    exact (localFreeFactor_complex_eq (hSfree_pr p.1 p.2) a).symm
  rw [hsum_bij, ← Finset.mul_sum, hprod_sum, Finset.prod_congr rfl fun p _ ↦ hlocal_sum p,
    Finset.prod_mul_distrib, Finset.prod_coe_sort Sfree (fun p ↦ ((1 / (p : ℝ) : ℝ) : ℂ)),
    Finset.prod_coe_sort Sfree (fun p ↦ ((localFreeFactor (c * m) p a : ℝ) : ℂ)),
    multFuncK_powerfulPart_eq hm]
  have hqfull_ne : (PaperLib.Nat.powerfulPart m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (PaperLib.Nat.powerfulPart_pos hm).ne'
  have hSfree_eq : Sfree = m.primeFactors.filter (fun p ↦ ¬ p ^ 2 ∣ m) := by
    ext p
    simp only [Sfree, Finset.mem_filter, Nat.mem_primeFactors]
    refine and_congr_right fun ⟨hp_pr, _, hm0⟩ ↦ ?_
    have hpos : 1 ≤ m.factorization p := hp_pr.factorization_pos_of_dvd hm0 ‹_›
    rw [hp_pr.pow_dvd_iff_le_factorization hm0]
    omega
  have hqfree_prod :
      (∏ p ∈ Sfree, ((1 / (p : ℝ) : ℝ) : ℂ)) =
        ((1 / (PaperLib.Nat.squarefreePart m : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod, Finset.prod_div_distrib, Finset.prod_const_one,
      PaperLib.Nat.squarefreePart_def, ← hSfree_eq]
    push_cast
    rfl
  rw [hqfree_prod]
  have hm_cast : (m : ℝ) =
      (PaperLib.Nat.squarefreePart m : ℝ) * (PaperLib.Nat.powerfulPart m : ℝ) := by
    exact_mod_cast (PaperLib.Nat.squarefreePart_mul_powerfulPart m).symm
  have hqfree_ne : (PaperLib.Nat.squarefreePart m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (PaperLib.Nat.squarefreePart_pos m).ne'
  rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [hm_cast]
  field_simp [hqfull_ne, hqfree_ne]
  ring

/-- Proposition 6.12 (`\label{prop:multiplicative sums}`, first formula
`\eqref{eq:exponential phases interacting with S1main}`): for every $q \ge 1$ and
$a \in \mathbb{Z}$, the CRT exponential sum weighted by $h(q_1 q_2)\,k(q_3)$ factors as
$\frac{1}{q} \prod_{\nu_p(q) \ge 2} \Theta_{\nu_p(q)}(p)
\prod_{\nu_p(q) = 1} \left(\frac{3p^2 - 3p + 1}{(p-1)^2} -
2\frac{p-1}{p}\cos\!\left(\frac{2\pi a \overline{(q/p)}^{(p)}}{p}\right)\right)$. -/
theorem sum_reducedTriple_exp_mainTerm_eq {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    ∑ t ∈ natReducedTripleSet q,
      CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
        CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)) *
        ((multFuncH (t.1 * t.2.1) * multFuncK t.2.2 : ℝ) : ℂ) =
      (((1 / (q : ℝ) : ℝ) *
        (∏ p ∈ q.primeFactors.filter (fun p ↦ 2 ≤ q.factorization p),
          localFactorTheta (q.factorization p) p) *
        (∏ p ∈ q.primeFactors.filter (fun p ↦ q.factorization p = 1),
          localFreeFactor q p a) : ℝ) : ℂ) := by
  simpa only [one_mul] using sum_reducedTriple_exp_phase_eq hq (Nat.coprime_one_left q) a

/-- Proposition 6.12 (`\label{prop:multiplicative sums}`, second formula
`\eqref{eq:exponential phases interact with S2main}`): for odd $m \in \mathbb{N}$ and
$a \in \mathbb{Z}$, the $2$-shifted CRT exponential sum weighted by $h(q_1 q_2)\,k(q_3)$
factors as $\frac{1}{m} \prod_{\nu_p(m) \ge 2} \Theta_{\nu_p(m)}(p)
\prod_{\nu_p(m) = 1} \left(\frac{3p^2 - 3p + 1}{(p-1)^2} -
2\frac{p-1}{p}\cos\!\left(\frac{2\pi a \overline{(2m/p)}^{(p)}}{p}\right)\right)$. -/
theorem sum_reducedTriple_exp_mainTerm_two_mul_odd_eq {m : ℕ} (hm : Odd m) (a : ℤ) :
    ∑ t ∈ natReducedTripleSet m,
      CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (2 * t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
        CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (2 * t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)) *
        ((multFuncH (t.1 * t.2.1) * multFuncK t.2.2 : ℝ) : ℂ) =
      (((1 / (m : ℝ) : ℝ) *
        (∏ p ∈ m.primeFactors.filter (fun p ↦ 2 ≤ m.factorization p),
          localFactorTheta (m.factorization p) p) *
        (∏ p ∈ m.primeFactors.filter (fun p ↦ m.factorization p = 1),
          localFreeFactor (2 * m) p a) : ℝ) : ℂ) := by
  have hm1 : 1 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
  have hc : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
  simpa only [mul_assoc] using sum_reducedTriple_exp_phase_eq hm1 hc a

end Papers.arxiv_2609_14471

end

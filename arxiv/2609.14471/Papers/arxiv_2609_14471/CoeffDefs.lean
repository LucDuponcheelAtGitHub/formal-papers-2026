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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2609_14471.CoprimeHarmonic
public import Papers.arxiv_2609_14471.ShortIntervalExpSum

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Squarefree
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Coefficient Decomposition Definitions and Euler Constant for `arXiv:2609.14471`

This module introduces the main and error term definitions from Definition 6.8, together with the
multiplicative functions $h, k$ and Euler product constant $C(q)$ from Proposition 6.9 of
Qijun Gu and Minh Quang Nguyễn's conditional power-saving bound for Sárközy's theorem on shifted
primes (`arXiv:2609.14471v4`, `conditional_paper_v4.tex`, lines 1117–1163) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2609_14471.mainTermOne`, `Papers.arxiv_2609_14471.mainTermTwo`,
  `Papers.arxiv_2609_14471.coeffSMainOne`, `Papers.arxiv_2609_14471.coeffSErrOne`,
  `Papers.arxiv_2609_14471.coeffSErrTwo`, `Papers.arxiv_2609_14471.coeffSMainTwo`,
  `Papers.arxiv_2609_14471.coeffSErrOneTwo`, `Papers.arxiv_2609_14471.coeffSErrTwoTwo`:
  Main and error terms in the decomposition of $S^{(1)}(q_1, q_2, q_3)$ and
  $S^{(2)}(q_1, q_2, q_3)$ (Definition 6.8).
- `Papers.arxiv_2609_14471.multFuncH`, `Papers.arxiv_2609_14471.multFuncK`,
  `Papers.arxiv_2609_14471.eulerConstC`, `Papers.arxiv_2609_14471.eulerConstC_ge_log_two_cube`,
  `Papers.arxiv_2609_14471.eulerConstC_pos`, `Papers.arxiv_2609_14471.eulerConstC_le_one_apply`,
  `Papers.arxiv_2609_14471.eulerConstC_two_mul_of_odd`:
  Multiplicative functions $h, k$ and convergent Euler product $C(q)$ with positivity and
  dyadic-scaling properties.

## Source correspondence

- `conditional_paper_v4.tex`, Section 6 (lines 1117–1163):
  `\label{def:main and error terms for S coeffs}` and definitions of $h, k, C(q)$ in
  `\label{prop:main terms for S}`.

## Formalization Notes

None in the declarations of this module.
-/

public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-! ### Definition 6.8: main and error terms for $S^{(i)}(q_1, q_2, q_3)$ -/

/-- Untangled summand for $S_{\mathrm{main}}^{(1)}(q_1, q_2, q_3)$. -/
@[expose] noncomputable def mainTermOne (q₁ q₂ q₃ : ℕ) (p : ℕ × ℕ × ℕ) : ℝ :=
  (ArithmeticFunction.moebius p.1 : ℝ) * (ArithmeticFunction.moebius p.2.1 : ℝ) *
    (ArithmeticFunction.moebius p.2.2 : ℝ) *
    ((ArithmeticFunction.moebius (natLcm3 q₁ p.1 p.2.1) : ℝ) /
      ((natLcm3 q₁ p.1 p.2.1).totient : ℝ)) *
    ((ArithmeticFunction.moebius (natLcm3 q₂ p.1 p.2.2) : ℝ) /
      ((natLcm3 q₂ p.1 p.2.2).totient : ℝ)) *
    gammaApprox (natLcm3 q₃ p.2.2 p.2.1)

/-- Definitional expansion of `mainTermOne`. -/
theorem mainTermOne_def (q₁ q₂ q₃ : ℕ) (p : ℕ × ℕ × ℕ) :
    mainTermOne q₁ q₂ q₃ p =
      (ArithmeticFunction.moebius p.1 : ℝ) * (ArithmeticFunction.moebius p.2.1 : ℝ) *
        (ArithmeticFunction.moebius p.2.2 : ℝ) *
        ((ArithmeticFunction.moebius (natLcm3 q₁ p.1 p.2.1) : ℝ) /
          ((natLcm3 q₁ p.1 p.2.1).totient : ℝ)) *
        ((ArithmeticFunction.moebius (natLcm3 q₂ p.1 p.2.2) : ℝ) /
          ((natLcm3 q₂ p.1 p.2.2).totient : ℝ)) *
        gammaApprox (natLcm3 q₃ p.2.2 p.2.1) :=
  rfl

/-- Untangled summand for $S_{\mathrm{main}}^{(2)}(q_1, q_2, q_3)$ (before the outer factor $2$).
-/
@[expose] noncomputable def mainTermTwo (q₁ q₂ q₃ : ℕ) (p : ℕ × ℕ × ℕ) : ℝ :=
  if Odd p.1 ∧ Odd p.2.1 ∧ Odd p.2.2 then
    (ArithmeticFunction.moebius p.1 : ℝ) * (ArithmeticFunction.moebius p.2.1 : ℝ) *
      (ArithmeticFunction.moebius p.2.2 : ℝ) *
      ((ArithmeticFunction.moebius (natLcm3 q₁ p.1 p.2.1) : ℝ) /
        ((natLcm3 q₁ p.1 p.2.1).totient : ℝ)) *
      ((ArithmeticFunction.moebius (natLcm3 q₂ p.1 p.2.2) : ℝ) /
        ((natLcm3 q₂ p.1 p.2.2).totient : ℝ)) *
      (gammaApprox (natLcm3 q₃ p.2.2 p.2.1) - gammaApprox (2 * natLcm3 q₃ p.2.2 p.2.1))
  else 0

/-- Definitional expansion of `mainTermTwo`. -/
theorem mainTermTwo_def (q₁ q₂ q₃ : ℕ) (p : ℕ × ℕ × ℕ) :
    mainTermTwo q₁ q₂ q₃ p =
      if Odd p.1 ∧ Odd p.2.1 ∧ Odd p.2.2 then
        (ArithmeticFunction.moebius p.1 : ℝ) * (ArithmeticFunction.moebius p.2.1 : ℝ) *
          (ArithmeticFunction.moebius p.2.2 : ℝ) *
          ((ArithmeticFunction.moebius (natLcm3 q₁ p.1 p.2.1) : ℝ) /
            ((natLcm3 q₁ p.1 p.2.1).totient : ℝ)) *
          ((ArithmeticFunction.moebius (natLcm3 q₂ p.1 p.2.2) : ℝ) /
            ((natLcm3 q₂ p.1 p.2.2).totient : ℝ)) *
          (gammaApprox (natLcm3 q₃ p.2.2 p.2.1) - gammaApprox (2 * natLcm3 q₃ p.2.2 p.2.1))
      else 0 :=
  rfl

/-- The infinite untruncated main-term series $S_{\mathrm{main}}^{(1)}(q_1, q_2, q_3)$ from
Definition 6.8. -/
@[expose] noncomputable def coeffSMainOne (q₁ q₂ q₃ : ℕ) : ℝ :=
  ∑' p : ℕ × ℕ × ℕ, mainTermOne q₁ q₂ q₃ p

/-- Definitional expansion of `coeffSMainOne`. -/
theorem coeffSMainOne_def (q₁ q₂ q₃ : ℕ) :
    coeffSMainOne q₁ q₂ q₃ = ∑' p : ℕ × ℕ × ℕ, mainTermOne q₁ q₂ q₃ p :=
  rfl

/-- The $\gamma$-approximation error term $E_1^{(1)}(q_1, q_2, q_3)$ from Definition 6.8. -/
@[expose] noncomputable def coeffSErrOne (R Q T : ℝ) (q₁ q₂ q₃ : ℕ) : ℝ :=
  ∑ u ∈ Finset.Icc 1 ⌊R⌋₊, ∑ v ∈ Finset.Icc 1 ⌊R⌋₊, ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊,
    if (natLcm3 q₁ u v : ℝ) ≤ R ∧ (natLcm3 q₂ u r : ℝ) ≤ Q then
      (ArithmeticFunction.moebius u : ℝ) * (ArithmeticFunction.moebius v : ℝ) *
        (ArithmeticFunction.moebius r : ℝ) *
        ((ArithmeticFunction.moebius (natLcm3 q₁ u v) : ℝ) /
          ((natLcm3 q₁ u v).totient : ℝ)) *
        ((ArithmeticFunction.moebius (natLcm3 q₂ u r) : ℝ) /
          ((natLcm3 q₂ u r).totient : ℝ)) *
        (gammaSum T (natLcm3 q₃ r v) - gammaApprox (natLcm3 q₃ r v))
    else 0

/-- Definitional expansion of `coeffSErrOne`. -/
theorem coeffSErrOne_def (R Q T : ℝ) (q₁ q₂ q₃ : ℕ) :
    coeffSErrOne R Q T q₁ q₂ q₃ =
      ∑ u ∈ Finset.Icc 1 ⌊R⌋₊, ∑ v ∈ Finset.Icc 1 ⌊R⌋₊, ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊,
        if (natLcm3 q₁ u v : ℝ) ≤ R ∧ (natLcm3 q₂ u r : ℝ) ≤ Q then
          (ArithmeticFunction.moebius u : ℝ) * (ArithmeticFunction.moebius v : ℝ) *
            (ArithmeticFunction.moebius r : ℝ) *
            ((ArithmeticFunction.moebius (natLcm3 q₁ u v) : ℝ) /
              ((natLcm3 q₁ u v).totient : ℝ)) *
            ((ArithmeticFunction.moebius (natLcm3 q₂ u r) : ℝ) /
              ((natLcm3 q₂ u r).totient : ℝ)) *
            (gammaSum T (natLcm3 q₃ r v) - gammaApprox (natLcm3 q₃ r v))
        else 0 :=
  rfl

/-- The tail-truncation error term $E_2^{(1)}(q_1, q_2, q_3)$ from Definition 6.8. -/
@[expose] noncomputable def coeffSErrTwo (R Q : ℝ) (q₁ q₂ q₃ : ℕ) : ℝ :=
  -∑' p : ℕ × ℕ × ℕ,
    if ¬((natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q) then
      mainTermOne q₁ q₂ q₃ p
    else 0

/-- Definitional expansion of `coeffSErrTwo`. -/
theorem coeffSErrTwo_def (R Q : ℝ) (q₁ q₂ q₃ : ℕ) :
    coeffSErrTwo R Q q₁ q₂ q₃ =
      -∑' p : ℕ × ℕ × ℕ,
        if ¬((natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q) then
          mainTermOne q₁ q₂ q₃ p
        else 0 :=
  rfl

/-- The infinite untruncated main-term series $S_{\mathrm{main}}^{(2)}(q_1, q_2, q_3)$ from
Definition 6.8. -/
@[expose] noncomputable def coeffSMainTwo (q₁ q₂ q₃ : ℕ) : ℝ :=
  2 * ∑' p : ℕ × ℕ × ℕ, mainTermTwo q₁ q₂ q₃ p

/-- Definitional expansion of `coeffSMainTwo`. -/
theorem coeffSMainTwo_def (q₁ q₂ q₃ : ℕ) :
    coeffSMainTwo q₁ q₂ q₃ = 2 * ∑' p : ℕ × ℕ × ℕ, mainTermTwo q₁ q₂ q₃ p :=
  rfl

/-- The $\gamma$-approximation error term $E_1^{(2)}(q_1, q_2, q_3)$ from Definition 6.8. -/
@[expose] noncomputable def coeffSErrOneTwo (R Q T : ℝ) (q₁ q₂ q₃ : ℕ) : ℝ :=
  2 * ∑ u ∈ (Finset.Icc 1 ⌊R / 2⌋₊).filter Odd,
    ∑ v ∈ (Finset.Icc 1 ⌊R / 2⌋₊).filter Odd,
    ∑ r ∈ (Finset.Icc 1 ⌊Q / 2⌋₊).filter Odd,
      if (natLcm3 q₁ u v : ℝ) ≤ R / 2 ∧ (natLcm3 q₂ u r : ℝ) ≤ Q / 2 then
        (ArithmeticFunction.moebius u : ℝ) * (ArithmeticFunction.moebius v : ℝ) *
          (ArithmeticFunction.moebius r : ℝ) *
          ((ArithmeticFunction.moebius (natLcm3 q₁ u v) : ℝ) /
            ((natLcm3 q₁ u v).totient : ℝ)) *
          ((ArithmeticFunction.moebius (natLcm3 q₂ u r) : ℝ) /
            ((natLcm3 q₂ u r).totient : ℝ)) *
          ((gammaSum T (natLcm3 q₃ r v) - gammaSum T (2 * natLcm3 q₃ r v)) -
            (gammaApprox (natLcm3 q₃ r v) - gammaApprox (2 * natLcm3 q₃ r v)))
      else 0

/-- Definitional expansion of `coeffSErrOneTwo`. -/
theorem coeffSErrOneTwo_def (R Q T : ℝ) (q₁ q₂ q₃ : ℕ) :
    coeffSErrOneTwo R Q T q₁ q₂ q₃ =
      2 * ∑ u ∈ (Finset.Icc 1 ⌊R / 2⌋₊).filter Odd,
        ∑ v ∈ (Finset.Icc 1 ⌊R / 2⌋₊).filter Odd,
        ∑ r ∈ (Finset.Icc 1 ⌊Q / 2⌋₊).filter Odd,
          if (natLcm3 q₁ u v : ℝ) ≤ R / 2 ∧ (natLcm3 q₂ u r : ℝ) ≤ Q / 2 then
            (ArithmeticFunction.moebius u : ℝ) * (ArithmeticFunction.moebius v : ℝ) *
              (ArithmeticFunction.moebius r : ℝ) *
              ((ArithmeticFunction.moebius (natLcm3 q₁ u v) : ℝ) /
                ((natLcm3 q₁ u v).totient : ℝ)) *
              ((ArithmeticFunction.moebius (natLcm3 q₂ u r) : ℝ) /
                ((natLcm3 q₂ u r).totient : ℝ)) *
              ((gammaSum T (natLcm3 q₃ r v) - gammaSum T (2 * natLcm3 q₃ r v)) -
                (gammaApprox (natLcm3 q₃ r v) - gammaApprox (2 * natLcm3 q₃ r v)))
          else 0 :=
  rfl

/-- The tail-truncation error term $E_2^{(2)}(q_1, q_2, q_3)$ from Definition 6.8. -/
@[expose] noncomputable def coeffSErrTwoTwo (R Q : ℝ) (q₁ q₂ q₃ : ℕ) : ℝ :=
  -(2 * ∑' p : ℕ × ℕ × ℕ,
    if ¬((natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R / 2 ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q / 2) then
      mainTermTwo q₁ q₂ q₃ p
    else 0)

/-- Definitional expansion of `coeffSErrTwoTwo`. -/
theorem coeffSErrTwoTwo_def (R Q : ℝ) (q₁ q₂ q₃ : ℕ) :
    coeffSErrTwoTwo R Q q₁ q₂ q₃ =
      -(2 * ∑' p : ℕ × ℕ × ℕ,
        if ¬((natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R / 2 ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q / 2) then
          mainTermTwo q₁ q₂ q₃ p
        else 0) :=
  rfl

/-! ### Multiplicative functions $h, k$ and Euler constant $C(q)$ -/

/-- The multiplicative function $h(n)$ with $h(p) = -\frac{p-1}{p^2}$ at primes and supported on
squarefree positive integers. -/
@[expose] noncomputable def multFuncH (n : ℕ) : ℝ :=
  if n = 0 then 0
  else if Squarefree n then ∏ p ∈ n.primeFactors, -(((p : ℝ) - 1) / (p : ℝ) ^ 2) else 0

/-- Definitional expansion of `multFuncH`. -/
theorem multFuncH_def (n : ℕ) :
    multFuncH n = if n = 0 then 0
      else if Squarefree n then ∏ p ∈ n.primeFactors, -(((p : ℝ) - 1) / (p : ℝ) ^ 2) else 0 :=
  rfl

@[simp]
theorem multFuncH_one : multFuncH 1 = 1 := by
  simp [multFuncH_def]

@[simp]
theorem multFuncH_prime {p : ℕ} (hp : p.Prime) :
    multFuncH p = -(((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
  rw [multFuncH_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hp.ne_zero h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp.squarefree)), hp.primeFactors,
    Finset.prod_singleton]

/-- Coprime multiplicativity $h(ab) = h(a) h(b)$ for $\gcd(a, b) = 1$. -/
theorem multFuncH_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    multFuncH (a * b) = multFuncH a * multFuncH b := by
  by_cases ha : a = 0
  · subst ha; simp [multFuncH_def]
  by_cases hb : b = 0
  · subst hb; simp [multFuncH_def]
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  rw [multFuncH_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hab0 h)),
    multFuncH_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (ha h)),
    multFuncH_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hb h))]
  by_cases hsq : Squarefree (a * b)
  · have hsq_ab := (Nat.squarefree_mul hab).mp hsq
    simp only [hsq, hsq_ab.1, hsq_ab.2, ↓reduceIte]
    rw [Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]
  · rw [Nat.squarefree_mul hab] at hsq
    simp only [Nat.squarefree_mul hab, hsq, ↓reduceIte]
    by_cases hsqa : Squarefree a
    · have hsqb : ¬Squarefree b := fun hb' ↦ hsq ⟨hsqa, hb'⟩
      simp [hsqb]
    · simp [hsqa]

/-- The multiplicative function $k(n)$ with $k(p^\ell) = \frac{p^2}{(p-1)^2}\Xi_\ell(p)$ for prime
powers ($\ell \ge 1$). -/
@[expose] noncomputable def multFuncK (n : ℕ) : ℝ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors, ((p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2) *
    localFactorXi (n.factorization p) p

/-- Definitional expansion of `multFuncK`. -/
theorem multFuncK_def (n : ℕ) :
    multFuncK n = if n = 0 then 0
      else ∏ p ∈ n.primeFactors, ((p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2) *
        localFactorXi (n.factorization p) p :=
  rfl

@[simp]
theorem multFuncK_one : multFuncK 1 = 1 := by
  simp [multFuncK_def]

/-- Evaluation of $k(p^\ell)$ at a prime power ($p$ prime, $\ell \ge 1$). -/
theorem multFuncK_prime_pow {p ℓ : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ) :
    multFuncK (p ^ ℓ) = ((p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2) * localFactorXi ℓ p := by
  have hne : p ^ ℓ ≠ 0 := pow_ne_zero ℓ hp.ne_zero
  rw [multFuncK_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)),
    Nat.primeFactors_pow p (by omega : ℓ ≠ 0), hp.primeFactors, Finset.prod_singleton,
    Nat.factorization_pow_self hp]

/-- Coprime multiplicativity $k(ab) = k(a) k(b)$ for $\gcd(a, b) = 1$. -/
theorem multFuncK_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    multFuncK (a * b) = multFuncK a * multFuncK b := by
  by_cases ha : a = 0
  · subst ha; simp [multFuncK_def]
  by_cases hb : b = 0
  · subst hb; simp [multFuncK_def]
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  rw [multFuncK_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hab0 h)),
    multFuncK_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (ha h)),
    multFuncK_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hb h)),
    Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_dvd : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hp_not_dvd : ¬p ∣ b := fun hpb ↦
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one (hab ▸ Nat.dvd_gcd hp_dvd hpb)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hp_not_dvd, add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_dvd : p ∣ b := Nat.dvd_of_mem_primeFactors hp
    have hp_not_dvd : ¬p ∣ a := fun hpa ↦
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one (hab ▸ Nat.dvd_gcd hpa hp_dvd)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hp_not_dvd, zero_add]

/-- Relation $k(p^\ell) = \Theta_\ell(p) / p^\ell$ for $p$ prime and $\ell \ge 1$. -/
theorem multFuncK_prime_pow_eq_theta {p ℓ : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ) :
    multFuncK (p ^ ℓ) = localFactorTheta ℓ p / (p : ℝ) ^ ℓ := by
  rw [multFuncK_prime_pow hp hℓ, localFactorTheta_eq_mul_localFactorXi ℓ hp.two_le]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hpow : (p : ℝ) ^ (ℓ + 2) = (p : ℝ) ^ ℓ * (p : ℝ) ^ 2 := by ring
  rw [hpow]
  field_simp [hp_pos.ne', hp1_ne]

/-- The Euler product constant
$C(q) = (\log 2)^3 \prod_{p \nmid q} \left(1 + \frac{5p^2 - 6p + 2}{p^2 (p - 1)^2}\right)$
from Proposition 6.9. -/
@[expose] noncomputable def eulerConstC (q : ℕ) : ℝ :=
  (Real.log 2) ^ 3 * ∏' p : Nat.Primes,
    if ¬((p : ℕ) ∣ q) then
      1 + (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2)
    else 1

/-- Definitional expansion of `eulerConstC`. -/
theorem eulerConstC_def (q : ℕ) :
    eulerConstC q = (Real.log 2) ^ 3 * ∏' p : Nat.Primes,
      if ¬((p : ℕ) ∣ q) then
        1 + (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2)
      else 1 :=
  rfl

private noncomputable def eulerFactorC (p : ℕ) : ℝ :=
  1 + (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2)

private lemma eulerTermC_nonneg {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hnum : 0 ≤ 5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2 := by nlinarith
  positivity

private lemma one_le_eulerFactorC {p : ℕ} (hp : 2 ≤ p) : 1 ≤ eulerFactorC p := by
  rw [eulerFactorC]
  linarith [eulerTermC_nonneg hp]

private lemma eulerTermC_le_inv_sq {p : ℕ} (hp : 2 ≤ p) :
    (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2) ≤
      20 / ((p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_ge : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
  have hp1_sq : (p : ℝ) ^ 2 / 4 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
  have hnum : 5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2 ≤ 5 * (p : ℝ) ^ 2 := by linarith
  have hden_pos : 0 < (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 / 4) := by positivity
  calc (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2)
      ≤ (5 * (p : ℝ) ^ 2) / ((p : ℝ) ^ 2 * ((p : ℝ) ^ 2 / 4)) :=
        div_le_div₀ (by positivity) hnum hden_pos
          (mul_le_mul_of_nonneg_left hp1_sq (sq_nonneg _))
    _ = 20 / (p : ℝ) ^ 2 := by field_simp [hp_pos.ne']; ring

private lemma summable_eulerTermC (q : ℕ) :
    Summable (fun p : Nat.Primes ↦
      if ¬((p : ℕ) ∣ q) then
        (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2)
      else 0) := by
  have hnat : Summable (fun n : ℕ ↦ (20 : ℝ) / (n : ℝ) ^ 2) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).const_smul 20).congr fun n ↦ by
      simp [div_eq_mul_inv]
  have hsub : Summable (fun p : Nat.Primes ↦ (20 : ℝ) / ((p : ℕ) : ℝ) ^ 2) := hnat.subtype _
  refine hsub.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · by_cases hp : (p : ℕ) ∣ q <;> simp [hp, eulerTermC_nonneg p.2.two_le]
  · by_cases hp : (p : ℕ) ∣ q
    · simp only [hp, not_true_eq_false, ↓reduceIte]; positivity
    · simp only [hp, not_false_eq_true, ↓reduceIte]; exact eulerTermC_le_inv_sq p.2.two_le

private lemma tprod_eulerC_eq_exp_tsum (q : ℕ) :
    (∏' p : Nat.Primes, if ¬((p : ℕ) ∣ q) then eulerFactorC p else 1) =
      Real.exp (∑' p : Nat.Primes,
        Real.log (if ¬((p : ℕ) ∣ q) then eulerFactorC p else 1)) := by
  have hpos : ∀ p : Nat.Primes, 0 < if ¬((p : ℕ) ∣ q) then eulerFactorC p else 1 := fun p ↦ by
    by_cases hp : (p : ℕ) ∣ q <;> [simp [hp];
      (simp only [hp, not_false_eq_true, ↓reduceIte]; linarith [one_le_eulerFactorC p.2.two_le])]
  have hlog : Summable (fun p : Nat.Primes ↦
      Real.log (if ¬((p : ℕ) ∣ q) then eulerFactorC p else 1)) := by
    refine (Real.summable_log_one_add_of_summable (summable_eulerTermC q)).congr fun p ↦ ?_
    by_cases hp : (p : ℕ) ∣ q <;> simp [hp, eulerFactorC]
  exact (Real.rexp_tsum_eq_tprod hpos hlog).symm

/-- Lower bound $(\log 2)^3 \le C(q)$ for every $q \in \mathbb{N}$. -/
theorem eulerConstC_ge_log_two_cube (q : ℕ) : (Real.log 2) ^ 3 ≤ eulerConstC q := by
  rw [eulerConstC_def]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hprod_ge1 : 1 ≤ ∏' p : Nat.Primes, if ¬((p : ℕ) ∣ q) then eulerFactorC p else 1 := by
    rw [tprod_eulerC_eq_exp_tsum q]
    refine Real.one_le_exp (tsum_nonneg fun p ↦ Real.log_nonneg ?_)
    by_cases hp : (p : ℕ) ∣ q <;> simp [hp, one_le_eulerFactorC p.2.two_le]
  exact le_mul_of_one_le_right (pow_nonneg hlog2 3) hprod_ge1

/-- Strict positivity $0 < C(q)$ for every $q \in \mathbb{N}$. -/
theorem eulerConstC_pos (q : ℕ) : 0 < eulerConstC q :=
  lt_of_lt_of_le (pow_pos (Real.log_pos one_lt_two) 3) (eulerConstC_ge_log_two_cube q)

/-- Monotone upper bound $C(q) \le C(1)$ for every $q \in \mathbb{N}$. -/
theorem eulerConstC_le_one_apply (q : ℕ) : eulerConstC q ≤ eulerConstC 1 := by
  rw [eulerConstC_def, eulerConstC_def]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlog2 3)
  have h0 : (∏' p : Nat.Primes, if ¬((p : ℕ) ∣ q) then
      1 + (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2) else 1) =
      ∏' p : Nat.Primes, if ¬((p : ℕ) ∣ q) then eulerFactorC p else 1 :=
    tprod_congr fun p ↦ by by_cases hp : (p : ℕ) ∣ q <;> simp [hp, eulerFactorC]
  have h1 : (∏' p : Nat.Primes, if ¬((p : ℕ) ∣ 1) then
      1 + (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2) else 1) =
      ∏' p : Nat.Primes, if ¬((p : ℕ) ∣ 1) then eulerFactorC p else 1 :=
    tprod_congr fun p ↦ by by_cases hp : (p : ℕ) ∣ 1 <;> simp [hp, eulerFactorC]
  rw [h0, h1, tprod_eulerC_eq_exp_tsum q, tprod_eulerC_eq_exp_tsum 1, Real.exp_le_exp]
  have hsum_log : ∀ r : ℕ, Summable (fun p : Nat.Primes ↦
      Real.log (if ¬((p : ℕ) ∣ r) then eulerFactorC p else 1)) := fun r ↦
    (Real.summable_log_one_add_of_summable (summable_eulerTermC r)).congr fun p ↦ by
      by_cases hp : (p : ℕ) ∣ r <;> simp [hp, eulerFactorC]
  refine (hsum_log q).tsum_le_tsum (fun p ↦ Real.log_le_log ?_ ?_) (hsum_log 1)
  · by_cases hp : (p : ℕ) ∣ q <;> [simp [hp];
      (simp only [hp, not_false_eq_true, ↓reduceIte]; linarith [one_le_eulerFactorC p.2.two_le])]
  · have hnot1 : ¬((p : ℕ) ∣ 1) := p.2.not_dvd_one
    by_cases hp : (p : ℕ) ∣ q <;> simp [hp, hnot1, one_le_eulerFactorC p.2.two_le]

/-- Even-multiplier relation $C(2m) = \frac{2}{7} C(m)$ for odd $m$. -/
theorem eulerConstC_two_mul_of_odd {m : ℕ} (hm : Odd m) :
    eulerConstC (2 * m) = (2 / 7 : ℝ) * eulerConstC m := by
  have hlog_sum : ∀ r : ℕ, Summable (fun p : Nat.Primes ↦
      Real.log (if ¬((p : ℕ) ∣ r) then eulerFactorC p else 1)) := fun r ↦
    (Real.summable_log_one_add_of_summable (summable_eulerTermC r)).congr fun p ↦ by
      by_cases hp : (p : ℕ) ∣ r <;> simp [hp, eulerFactorC]
  have h0 : (∏' p : Nat.Primes, if ¬((p : ℕ) ∣ 2 * m) then
      1 + (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2) else 1) =
      ∏' p : Nat.Primes, if ¬((p : ℕ) ∣ 2 * m) then eulerFactorC p else 1 :=
    tprod_congr fun p ↦ by by_cases hp : (p : ℕ) ∣ 2 * m <;> simp [hp, eulerFactorC]
  have h1 : (∏' p : Nat.Primes, if ¬((p : ℕ) ∣ m) then
      1 + (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2) else 1) =
      ∏' p : Nat.Primes, if ¬((p : ℕ) ∣ m) then eulerFactorC p else 1 :=
    tprod_congr fun p ↦ by by_cases hp : (p : ℕ) ∣ m <;> simp [hp, eulerFactorC]
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hdiff_eq : (fun p : Nat.Primes ↦
      Real.log (if ¬((p : ℕ) ∣ 2 * m) then eulerFactorC p else 1) -
        Real.log (if ¬((p : ℕ) ∣ m) then eulerFactorC p else 1)) =
      fun p : Nat.Primes ↦ if p = p2 then -Real.log (7 / 2) else 0 := by
    ext p
    by_cases hp : p = p2
    · subst hp
      have hp2_d : ((p2 : Nat.Primes) : ℕ) ∣ 2 * m := dvd_mul_right 2 m
      have hp2_n : ¬(((p2 : Nat.Primes) : ℕ) ∣ m) := hm.not_two_dvd_nat
      have he2 : eulerFactorC 2 = 7 / 2 := by rw [eulerFactorC]; norm_num
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd hp2_d h),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp2_n)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), Real.log_one, zero_sub,
        show ((p2 : Nat.Primes) : ℕ) = 2 from rfl, he2]
    · have hcop : ((p : ℕ)).Coprime 2 := by
        rw [Nat.coprime_comm]
        exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p ↦
          hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq Nat.prime_two p.2).mp h2p).symm)
      have hdvd_iff : (p : ℕ) ∣ 2 * m ↔ (p : ℕ) ∣ m := hcop.dvd_mul_left
      simp [hp, hdvd_iff]
  have htsum_diff :
      (∑' p : Nat.Primes, Real.log (if ¬((p : ℕ) ∣ 2 * m) then eulerFactorC p else 1)) -
        (∑' p : Nat.Primes, Real.log (if ¬((p : ℕ) ∣ m) then eulerFactorC p else 1)) =
      -Real.log (7 / 2) := by
    rw [← (hlog_sum (2 * m)).tsum_sub (hlog_sum m), hdiff_eq, tsum_ite_eq]
  have htsum_eq :
      ∑' p : Nat.Primes, Real.log (if ¬((p : ℕ) ∣ 2 * m) then eulerFactorC p else 1) =
        -Real.log (7 / 2) +
          ∑' p : Nat.Primes, Real.log (if ¬((p : ℕ) ∣ m) then eulerFactorC p else 1) := by
    linarith
  rw [eulerConstC_def, eulerConstC_def, h0, h1,
    tprod_eulerC_eq_exp_tsum (2 * m), tprod_eulerC_eq_exp_tsum m, htsum_eq, Real.exp_add,
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 7 / 2)]
  ring

end Papers.arxiv_2609_14471

end

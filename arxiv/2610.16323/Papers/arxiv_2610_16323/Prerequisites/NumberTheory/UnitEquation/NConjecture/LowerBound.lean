module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "A Lean formalisation of the
   disproof of Ramaekers's conjecture", arXiv:2610.16323 (v1), https://arxiv.org/abs/2610.16323v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
   Companion mechanization note: incorporates definitions presented in arXiv:2610.16323 from Jeremy Tan's Redhill Lean 4 library (https://github.com/Parcly-Taxel/Redhill; Copyright (c) 2026 Jeremy Tan, MIT / Apache-2.0).
-/

public import Papers.arxiv_2610_16323.Prerequisites.NumberTheory.UnitEquation.NConjecture.Conjectures
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Browkin and Brzeziński's Lower Bound for the $n$-Conjecture

This module establishes Browkin and Brzeziński's unconditional lower bound
$\mathrm{quality}(A(n)) \ge 2n - 5$ for every arity $n \ge 3$ (together with
$\mathrm{quality}(A(n)) = 0$ for $n < 3$) and deduces the unconditional equivalence of both
`DiophantineQuality.NConjecture 3` and `DiophantineQuality.RamaekersConjecture 3` with
`TauCeti.AbcConjecture`:

1. **Girard–Waring recurrence polynomials**: the polynomial sequence $(P_k)_{k \ge 0}$ in
   $\mathbb{Z}[u]$ defined by $P_0(u) = 2$, $P_1(u) = 1$, and
   $P_{k+2}(u) = P_{k+1}(u) + u P_k(u)$ (`DiophantineQuality.girardWaringPoly`), satisfying the
   polynomial identity $P_k(x(x - 1)) = x^k + (-1)^k (x - 1)^k$, degree
   $\deg P_k = \lfloor k / 2 \rfloor$, strictly positive coefficients $c_{k, j} \ge 1$ for
   $0 \le j \le \lfloor k / 2 \rfloor$, and unit constant term $P_k(0) = c_{k, 0} = 1$ for
   $k \ge 1$.
2. **Browkin–Brzeziński lower bound**: specializing the odd-index identity
   $x^{2m+1} - (x - 1)^{2m+1} = \sum_{j=0}^m c_{2m+1, j} x^j (x - 1)^j$ at $x_k = 2^{k+2}$ yields
   an infinite family of globally coprime nondegenerate zero-sum $(m + 3)$-tuples whose maximum
   absolute value is $x_k^{2m+1}$ while the product radical is $O(x_k)$, proving
   $\mathrm{quality}(A(n)) \ge 2n - 5$ for all $n \ge 3$
   (`DiophantineQuality.quality_nConjectureTuples_ge`).
3. **Unconditional equivalence at $n = 3$**: combining $\mathrm{quality}(A(3)) \ge 1$ with
   `DiophantineQuality.nConjecture_three_iff_abcConjecture_of_one_le` and
   `DiophantineQuality.ramaekersConjecture_three_iff_abcConjecture_of_one_le` shows that both
   `DiophantineQuality.NConjecture 3` and `DiophantineQuality.RamaekersConjecture 3` are
   unconditionally equivalent to `TauCeti.AbcConjecture`.

## Main declarations

- `DiophantineQuality.girardWaringPoly`, `DiophantineQuality.girardWaringPoly_comp_mul_sub_one`,
  `DiophantineQuality.girardWaringPoly_eval_mul_sub_one`,
  `DiophantineQuality.one_le_coeff_girardWaringPoly`,
  `DiophantineQuality.coeff_girardWaringPoly_eq_zero`,
  `DiophantineQuality.natDegree_girardWaringPoly`,
  `DiophantineQuality.coeff_girardWaringPoly_zero`,
  `DiophantineQuality.girardWaringPoly_eval_zero`:
  Girard–Waring recurrence polynomials in $\mathbb{Z}[u]$ and their identity, degree, and
  coefficient positivity properties.
- `DiophantineQuality.quality_nConjectureTuples_eq_zero_of_lt_three`,
  `DiophantineQuality.quality_nConjectureTuples_ge`: vanishing of $\mathrm{quality}(A(n))$ for
  $n < 3$ and Browkin and Brzeziński's unconditional lower bound
  $\mathrm{quality}(A(n)) \ge 2n - 5$ for $n \ge 3$.
- `DiophantineQuality.nConjecture_three_iff_abcConjecture`,
  `DiophantineQuality.ramaekersConjecture_three_iff_abcConjecture`: unconditional equivalences of
  the $3$-conjecture and Ramaekers's conjecture at $n = 3$ with `TauCeti.AbcConjecture`.
-/

public section

open UniqueFactorizationMonoid
open TauCeti (AbcConjecture)

namespace DiophantineQuality

/-! ### Girard–Waring recurrence polynomials -/

/-- The Girard–Waring recurrence polynomials $P_k \in \mathbb{Z}[u]$ defined by $P_0 = 2$,
$P_1 = 1$, and $P_{k+2}(u) = P_{k+1}(u) + u P_k(u)$, satisfying
$P_k(x(x - 1)) = x^k + (-1)^k (x - 1)^k$. -/
noncomputable def girardWaringPoly : ℕ → Polynomial ℤ
  | 0 => 2
  | 1 => 1
  | k + 2 => girardWaringPoly (k + 1) + Polynomial.X * girardWaringPoly k

/-- Base case $P_0(u) = 2$ of `DiophantineQuality.girardWaringPoly`. -/
@[simp, grind =]
theorem girardWaringPoly_zero : girardWaringPoly 0 = 2 := by
  rfl

/-- Base case $P_1(u) = 1$ of `DiophantineQuality.girardWaringPoly`. -/
@[simp, grind =]
theorem girardWaringPoly_one : girardWaringPoly 1 = 1 := by
  rfl

/-- Two-step recurrence $P_{k+2}(u) = P_{k+1}(u) + u P_k(u)$ for
`DiophantineQuality.girardWaringPoly`. -/
@[simp, grind =]
theorem girardWaringPoly_add_two (k : ℕ) :
    girardWaringPoly (k + 2) = girardWaringPoly (k + 1) + Polynomial.X * girardWaringPoly k := by
  rfl

/-- Polynomial composition identity $P_k(X(X - 1)) = X^k + (-1)^k (X - 1)^k$ in $\mathbb{Z}[X]$. -/
theorem girardWaringPoly_comp_mul_sub_one (k : ℕ) :
    (girardWaringPoly k).comp (Polynomial.X * (Polynomial.X - 1)) =
      Polynomial.X ^ k + (-1) ^ k * (Polynomial.X - 1) ^ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      simp only [girardWaringPoly_zero, pow_zero, mul_one]
      change (Polynomial.C (2 : ℤ)).comp (Polynomial.X * (Polynomial.X - 1)) = 1 + 1
      rw [Polynomial.C_comp]
      norm_num
    | 1 =>
      simp only [girardWaringPoly_one, pow_one, Polynomial.one_comp]
      ring
    | k + 2 =>
      rw [girardWaringPoly_add_two, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp,
        ih (k + 1) (by omega), ih k (by omega)]
      simp only [pow_succ]
      ring

/-- Integer evaluation identity $P_k(x(x - 1)) = x^k + (-1)^k (x - 1)^k$ for all $x \in \mathbb{Z}$.
-/
theorem girardWaringPoly_eval_mul_sub_one (k : ℕ) (x : ℤ) :
    (girardWaringPoly k).eval (x * (x - 1)) = x ^ k + (-1) ^ k * (x - 1) ^ k := by
  have hcomp := congrArg (Polynomial.eval x) (girardWaringPoly_comp_mul_sub_one k)
  simpa [Polynomial.eval_comp] using hcomp

private lemma coeff_girardWaringPoly_bounds (k : ℕ) :
    (∀ j ≤ k / 2, 1 ≤ (girardWaringPoly k).coeff j) ∧
      (∀ j, k / 2 < j → (girardWaringPoly k).coeff j = 0) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have hj0 : j = 0 := by omega
        subst hj0
        change (1 : ℤ) ≤ (Polynomial.C (2 : ℤ)).coeff 0
        simp
      · change (Polynomial.C (2 : ℤ)).coeff j = 0
        exact Polynomial.coeff_C_of_ne_zero (by omega)
    · refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have hj0 : j = 0 := by omega
        subst hj0
        simp
      · rw [girardWaringPoly_one]
        change (Polynomial.C (1 : ℤ)).coeff j = 0
        exact Polynomial.coeff_C_of_ne_zero (by omega)
    · obtain ⟨ih1_pos, ih1_zero⟩ := ih (k + 1) (by omega)
      obtain ⟨ih0_pos, ih0_zero⟩ := ih k (by omega)
      have hnonneg1 : ∀ j, 0 ≤ (girardWaringPoly (k + 1)).coeff j := fun j ↦ by
        rcases le_or_gt j ((k + 1) / 2) with hle | hgt
        · exact zero_le_one.trans (ih1_pos j hle)
        · rw [ih1_zero j hgt]
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · rw [girardWaringPoly_add_two, Polynomial.coeff_add]
        rcases j with _ | m
        · rw [Polynomial.coeff_X_mul_zero, add_zero]
          exact ih1_pos 0 (Nat.zero_le _)
        · rw [Polynomial.coeff_X_mul]
          have hm : m ≤ k / 2 := by omega
          exact le_add_of_nonneg_of_le (hnonneg1 (m + 1)) (ih0_pos m hm)
      · rw [girardWaringPoly_add_two, Polynomial.coeff_add]
        rcases j with _ | m
        · omega
        · rw [Polynomial.coeff_X_mul, ih1_zero (m + 1) (by omega), ih0_zero m (by omega), add_zero]

/-- For every $0 \le j \le \lfloor k / 2 \rfloor$, the $j$-th coefficient of $P_k$ satisfies
$c_{k, j} \ge 1$. -/
theorem one_le_coeff_girardWaringPoly {k j : ℕ} (hj : j ≤ k / 2) :
    1 ≤ (girardWaringPoly k).coeff j :=
  (coeff_girardWaringPoly_bounds k).1 j hj

/-- For every $j > \lfloor k / 2 \rfloor$, the $j$-th coefficient of $P_k$ vanishes. -/
theorem coeff_girardWaringPoly_eq_zero {k j : ℕ} (hj : k / 2 < j) :
    (girardWaringPoly k).coeff j = 0 :=
  (coeff_girardWaringPoly_bounds k).2 j hj

/-- The degree of $P_k$ equals $\lfloor k / 2 \rfloor$ for every $k \in \mathbb{N}$. -/
theorem natDegree_girardWaringPoly (k : ℕ) :
    (girardWaringPoly k).natDegree = k / 2 := by
  have h1 : 1 ≤ (girardWaringPoly k).coeff (k / 2) := one_le_coeff_girardWaringPoly le_rfl
  have hne : girardWaringPoly k ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at h1
    omega
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by omega))
  by_contra! hgt
  exact Polynomial.leadingCoeff_ne_zero.mpr hne (coeff_girardWaringPoly_eq_zero hgt)

/-- For every $k \ge 1$, the constant coefficient of $P_k$ equals $1$. -/
theorem coeff_girardWaringPoly_zero {k : ℕ} (hk : 1 ≤ k) :
    (girardWaringPoly k).coeff 0 = 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · omega
    · simp
    · rw [girardWaringPoly_add_two, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero]
      exact ih (k + 1) (by omega) (by omega)

/-- For every $k \ge 1$, evaluating $P_k$ at $0$ gives $P_k(0) = 1$. -/
theorem girardWaringPoly_eval_zero {k : ℕ} (hk : 1 ≤ k) :
    (girardWaringPoly k).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_girardWaringPoly_zero hk]

/-! ### Vanishing for $n < 3$ and Browkin–Brzeziński's lower bound for $n \ge 3$ -/

/-- For arities $n < 3$ ($n \in \{0, 1, 2\}$), Browkin and Brzeziński's set $A(n)$ is finite and
therefore has set quality $\mathrm{quality}(A(n)) = 0$. -/
theorem quality_nConjectureTuples_eq_zero_of_lt_three {n : ℕ} (hn : n < 3) :
    quality (nConjectureTuples n) = 0 := by
  apply quality_eq_zero_of_finite
  match n with
  | 0 =>
    refine Set.Finite.subset Set.finite_empty fun a ha ↦ ?_
    have hgcd := (mem_nConjectureTuples_iff.mp ha).2.2
    simp at hgcd
  | 1 =>
    refine Set.Finite.subset Set.finite_empty fun a ha ↦ ?_
    obtain ⟨hsum, -, hgcd⟩ := mem_nConjectureTuples_iff.mp ha
    rw [Fin.sum_univ_one] at hsum
    have ha0 : a = 0 := by
      ext i
      rw [Subsingleton.elim i 0]
      exact hsum
    subst ha0
    simp at hgcd
  | 2 =>
    have hbox : (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 : ℤ) 1).Finite :=
      Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
    refine hbox.subset fun a ha ↦ ?_
    obtain ⟨hsum, -, hgcd⟩ := mem_nConjectureTuples_iff.mp ha
    rw [Fin.sum_univ_two] at hsum
    have ha1 : a 1 = -a 0 := by omega
    have hdvd : a 0 ∣ Finset.univ.gcd a := Finset.dvd_gcd fun i _ ↦ by
      fin_cases i
      · exact dvd_rfl
      · exact ha1 ▸ dvd_neg.mpr dvd_rfl
    rw [hgcd] at hdvd
    have hunit : IsUnit (a 0) := isUnit_of_dvd_one hdvd
    have hnat0 : (a 0).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hunit
    intro i _
    fin_cases i
    · dsimp only
      rw [Fin.zero_eta]
      exact ⟨by omega, by omega⟩
    · dsimp only
      rw [Fin.mk_one, ha1]
      exact ⟨by omega, by omega⟩
  | n + 3 => omega

private noncomputable def bbTuple (m : ℕ) (x : ℤ) : Fin (m + 3) → ℤ :=
  Fin.cons (x ^ (2 * m + 1))
    (Fin.cons (-(x - 1) ^ (2 * m + 1))
      fun j : Fin (m + 1) ↦ -(girardWaringPoly (2 * m + 1)).coeff j.1 * (x * (x - 1)) ^ j.1)

private lemma sum_bbTuple (m : ℕ) (x : ℤ) : ∑ i, bbTuple m x i = 0 := by
  have heval := girardWaringPoly_eval_mul_sub_one (2 * m + 1) x
  have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
  rw [hodd] at heval
  rw [Polynomial.eval_eq_sum_range, natDegree_girardWaringPoly,
    show (2 * m + 1) / 2 = m by omega, ← Fin.sum_univ_eq_sum_range] at heval
  simp only [bbTuple, Fin.sum_cons, neg_mul, Finset.sum_neg_distrib]
  linarith

private lemma bbTuple_mem_nConjectureTuples (m : ℕ) {x : ℤ} (hx : 2 ≤ x) :
    bbTuple m x ∈ nConjectureTuples (m + 3) := by
  have hsum : ∑ i, bbTuple m x i = 0 := sum_bbTuple m x
  have hx_pos : 0 < x := by omega
  have hx1_pos : 0 < x - 1 := by omega
  have hprod_pos : 0 < x * (x - 1) := mul_pos hx_pos hx1_pos
  have h0_pos : 0 < bbTuple m x 0 := pow_pos hx_pos (2 * m + 1)
  have hneg : ∀ i : Fin (m + 3), i ≠ 0 → bbTuple m x i < 0 := by
    intro i
    refine Fin.cases (fun hi ↦ (hi rfl).elim) (fun i' _ ↦ ?_) i
    refine Fin.cases ?_ (fun j ↦ ?_) i'
    · simp only [bbTuple, Fin.cons_succ, Fin.cons_zero]
      exact neg_lt_zero.mpr (pow_pos hx1_pos (2 * m + 1))
    · simp only [bbTuple, Fin.cons_succ]
      have hcoeff : 1 ≤ (girardWaringPoly (2 * m + 1)).coeff j.1 :=
        one_le_coeff_girardWaringPoly (by omega)
      have hpow : 0 < (x * (x - 1)) ^ j.1 := pow_pos hprod_pos j.1
      have hmul : 0 < (girardWaringPoly (2 * m + 1)).coeff j.1 * (x * (x - 1)) ^ j.1 :=
        mul_pos (zero_lt_one.trans_le hcoeff) hpow
      linarith
  have hssc : SSC (bbTuple m x) := (ssc_of_unique_pos hsum h0_pos hneg).2
  have hentry2 : bbTuple m x ((0 : Fin (m + 1)).succ.succ) = -1 := by
    simp only [bbTuple, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one]
    rw [coeff_girardWaringPoly_zero (by omega)]
  have hdvd : Finset.univ.gcd (bbTuple m x) ∣ -1 :=
    hentry2 ▸ Finset.gcd_dvd (Finset.mem_univ ((0 : Fin (m + 1)).succ.succ))
  have hunit : IsUnit (Finset.univ.gcd (bbTuple m x)) :=
    isUnit_of_dvd_unit hdvd (isUnit_one.neg)
  have hgcd : Finset.univ.gcd (bbTuple m x) = 1 := by
    rw [← Finset.normalize_gcd, normalize_eq_one.mpr hunit]
  exact mem_nConjectureTuples_iff.mpr ⟨hsum, hssc, hgcd⟩

private lemma prod_bbTuple (m : ℕ) (x : ℤ) :
    ∏ i, bbTuple m x i =
      (-(∏ j : Fin (m + 1), -(girardWaringPoly (2 * m + 1)).coeff j.1)) *
        x ^ (2 * m + 1 + ∑ j : Fin (m + 1), j.1) *
        (x - 1) ^ (2 * m + 1 + ∑ j : Fin (m + 1), j.1) := by
  simp only [bbTuple, Fin.prod_cons, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  set P : ℤ := ∏ j : Fin (m + 1), -(girardWaringPoly (2 * m + 1)).coeff j.1
  set S : ℕ := ∑ j : Fin (m + 1), j.1
  rw [mul_pow, pow_add x (2 * m + 1) S, pow_add (x - 1) (2 * m + 1) S]
  ring

private lemma quality_nConjectureTuples_add_three_ge (m : ℕ) :
    ((2 * m + 1 : ℕ) : ENNReal) ≤ quality (nConjectureTuples (m + 3)) := by
  let xZ : ℕ → ℤ := fun k ↦ (2 : ℤ) ^ (k + 2)
  let xR : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (k + 2)
  have hxR_tendsto : Filter.Tendsto xR Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun k : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    have hk : k ≤ 2 ^ (k + 2) :=
      (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    change (k : ℝ) ≤ (2 : ℝ) ^ (k + 2)
    exact_mod_cast hk
  set P : ℤ := -(∏ j : Fin (m + 1), -(girardWaringPoly (2 * m + 1)).coeff j.1)
  set S : ℕ := ∑ j : Fin (m + 1), j.1
  set E : ℕ := 2 * m + 1 + S
  have hE : E ≠ 0 := by omega
  set C : ℝ := ((2 * radical P : ℤ) : ℝ)
  have hC_pos : 0 < C := by
    have hradP : 0 < radical P := Int.radical_pos P
    exact Int.cast_pos.mpr (by omega)
  have hP_ne : P ≠ 0 := by
    have hprod_ne : (∏ j : Fin (m + 1), -(girardWaringPoly (2 * m + 1)).coeff j.1) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      have hj := one_le_coeff_girardWaringPoly (k := 2 * m + 1) (j := j.1) (by omega)
      omega
    exact neg_ne_zero.mpr hprod_ne
  have hmem : ∀ᶠ k in Filter.atTop, bbTuple m (xZ k) ∈ nConjectureTuples (m + 3) := by
    refine Filter.Eventually.of_forall fun k ↦ bbTuple_mem_nConjectureTuples m ?_
    have h4 : (4 : ℤ) ≤ xZ k := by
      simpa [xZ] using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega : 2 ≤ k + 2)
    omega
  have hprod : ∀ᶠ k in Filter.atTop, 1 < (∏ i, bbTuple m (xZ k) i).natAbs := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have h4 : (4 : ℤ) ≤ xZ k := by
      simpa [xZ] using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega : 2 ≤ k + 2)
    have hP1 : 1 ≤ P.natAbs := Int.natAbs_pos.mpr hP_ne
    have hxE : 4 ≤ ((xZ k) ^ E).natAbs := by
      have hpow : (4 : ℤ) ≤ (xZ k) ^ E := by
        calc (4 : ℤ) = 4 ^ 1 := (pow_one 4).symm
          _ ≤ (xZ k) ^ 1 := by simpa using h4
          _ ≤ (xZ k) ^ E := pow_le_pow_right₀ (by omega) (by omega : 1 ≤ E)
      omega
    have hx1E : 1 ≤ ((xZ k - 1) ^ E).natAbs :=
      Int.natAbs_pos.mpr (pow_ne_zero E (by omega))
    have hprod_eq : ∏ i, bbTuple m (xZ k) i = P * xZ k ^ E * (xZ k - 1) ^ E :=
      prod_bbTuple m (xZ k)
    have hPx : 4 ≤ P.natAbs * (xZ k ^ E).natAbs := by nlinarith
    rw [hprod_eq, Int.natAbs_mul, Int.natAbs_mul]
    nlinarith
  have hmax : ∀ᶠ k in Filter.atTop,
      xR k ^ ((2 * m + 1 : ℕ) : ℝ) ≤ (maxAbs (bbTuple m (xZ k)) : ℝ) := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    rw [Real.rpow_natCast]
    have hx_nonneg : 0 ≤ xZ k := pow_nonneg (by decide) _
    have h0_eq : ((bbTuple m (xZ k) 0).natAbs : ℝ) = xR k ^ (2 * m + 1) := by
      have hpow_nonneg : 0 ≤ (xZ k) ^ (2 * m + 1) := pow_nonneg hx_nonneg _
      have hnat : ((xZ k ^ (2 * m + 1)).natAbs : ℤ) = (xZ k) ^ (2 * m + 1) :=
        Int.natAbs_of_nonneg hpow_nonneg
      have hreal : (((xZ k ^ (2 * m + 1)).natAbs : ℤ) : ℝ) = xR k ^ (2 * m + 1) := by
        rw [hnat]
        simp [xZ, xR]
      simpa [bbTuple] using hreal
    rw [← h0_eq]
    exact_mod_cast natAbs_le_maxAbs (bbTuple m (xZ k)) 0
  have hrad : ∀ᶠ k in Filter.atTop,
      ((radical (∏ i, bbTuple m (xZ k) i) : ℤ) : ℝ) ≤ C * xR k ^ (1 : ℝ) := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    rw [Real.rpow_one]
    have h4 : (4 : ℤ) ≤ xZ k := by
      simpa [xZ] using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega : 2 ≤ k + 2)
    have hrad_prod : radical (∏ i, bbTuple m (xZ k) i) ≤ 2 * radical P * xZ k := by
      rw [prod_bbTuple]
      have h1 : radical (P * xZ k ^ E * (xZ k - 1) ^ E) ≤
          radical (P * xZ k ^ E) * radical ((xZ k - 1) ^ E) :=
        Int.radical_mul_le _ _
      have h2 : radical (P * xZ k ^ E) ≤ radical P * radical (xZ k ^ E) :=
        Int.radical_mul_le _ _
      have hrad_xE : radical (xZ k ^ E) = radical (2 : ℤ) := by
        rw [Int.radical_pow_eq _ hE, Int.radical_pow_eq 2 (by omega)]
      have hrad_2 : radical (2 : ℤ) ≤ 2 :=
        Int.radical_le_natAbs (by decide : (2 : ℤ) ≠ 0)
      have hrad_x1E : radical ((xZ k - 1) ^ E) ≤ xZ k := by
        rw [Int.radical_pow_eq _ hE]
        have hle := Int.radical_le_natAbs (show xZ k - 1 ≠ 0 by omega)
        have hnat : ((xZ k - 1).natAbs : ℤ) = xZ k - 1 := Int.natAbs_of_nonneg (by omega)
        omega
      have hposP : 0 ≤ radical P := (Int.radical_pos P).le
      have hposX1 : 0 ≤ radical ((xZ k - 1) ^ E) := (Int.radical_pos _).le
      calc radical (P * xZ k ^ E * (xZ k - 1) ^ E)
          ≤ radical (P * xZ k ^ E) * radical ((xZ k - 1) ^ E) := h1
        _ ≤ (radical P * radical (xZ k ^ E)) * radical ((xZ k - 1) ^ E) :=
            mul_le_mul_of_nonneg_right h2 hposX1
        _ = (radical P * radical (2 : ℤ)) * radical ((xZ k - 1) ^ E) := by rw [hrad_xE]
        _ ≤ (radical P * 2) * xZ k :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrad_2 hposP) hrad_x1E hposX1
              (mul_nonneg hposP (by decide))
        _ = 2 * radical P * xZ k := by ring
    have hcast : (((2 * radical P * xZ k : ℤ)) : ℝ) = C * xR k := by
      simp [C, xZ, xR, mul_assoc]
    rw [← hcast]
    exact_mod_cast hrad_prod
  have hseq := div_le_quality_of_seq_bound (fun k ↦ bbTuple m (xZ k)) xR hxR_tendsto
    (c := ((2 * m + 1 : ℕ) : ℝ)) (d := 1) (C := C) (by positivity) zero_lt_one hC_pos
    hmem hprod hmax hrad
  rwa [div_one, ENNReal.ofReal_natCast] at hseq

/-- **Browkin and Brzeziński's lower bound** (1994): for every arity $n \ge 3$, the set quality of
$A(n)$ satisfies $\mathrm{quality}(A(n)) \ge 2n - 5$. -/
theorem quality_nConjectureTuples_ge {n : ℕ} (hn : 3 ≤ n) :
    ((2 * n - 5 : ℕ) : ENNReal) ≤ quality (nConjectureTuples n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h2m : 2 * (m + 3) - 5 = 2 * m + 1 := by omega
  rw [h2m]
  exact quality_nConjectureTuples_add_three_ge m

/-! ### Unconditional equivalences at $n = 3$ -/

/-- Unconditional equivalence at $n = 3$: Browkin and Brzeziński's $3$-conjecture (`NConjecture 3`)
holds if and only if the Masser–Oesterlé $abc$-conjecture (`TauCeti.AbcConjecture`) holds. -/
theorem nConjecture_three_iff_abcConjecture : NConjecture 3 ↔ AbcConjecture :=
  nConjecture_three_iff_abcConjecture_of_one_le
    (by simpa using quality_nConjectureTuples_ge (by decide : 3 ≤ 3))

/-- Unconditional equivalence at $n = 3$: Ramaekers's conjecture at arity $3$
(`RamaekersConjecture 3`) holds if and only if the Masser–Oesterlé $abc$-conjecture
(`TauCeti.AbcConjecture`) holds. -/
theorem ramaekersConjecture_three_iff_abcConjecture : RamaekersConjecture 3 ↔ AbcConjecture :=
  ramaekersConjecture_three_iff_abcConjecture_of_one_le
    (by simpa using quality_nConjectureTuples_ge (by decide : 3 ≤ 3))

end DiophantineQuality

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "The generating function
   of A348410 in OEIS using the diagonal method and another sequence (A001008) from OEIS",
   arXiv:2605.21255, https://arxiv.org/abs/2605.21255. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.GeneralizedBinomial
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Bala's $m$-Representation of the Harmonic Numbers (OEIS A001008)

This module formalizes Helmut Prodinger's generating-function proof of Bala's parametric
binomial-sum identity for the harmonic numbers $H_n = \sum_{j=1}^n \frac{1}{j}$ (whose numerators
form OEIS sequence A001008) in `arXiv:2605.21255`, proved under standard Lean axioms:
$$H_n = \frac{1}{m} \sum_{k=1}^n \frac{(-1)^{k+1}}{k} \binom{mk}{k} \binom{n + (m - 1)k}{n - k}
\qquad (m \ge 1, \; n \ge 0).$$

Starting from the right-hand side generating series $\mathcal{S}(z)$, reindexing $n = k + j$ and
summing $\sum_{j \ge 0} \binom{j + mk}{j} z^j = (1 - z)^{-(mk + 1)}$ expresses $\mathcal{S}(z)$
through the logarithmic $m$-binomial series at $u = -z(1 - z)^{-m}$. Passing to $w = -z$ with
$u = w(1 + w)^{-m}$, identifying the Raney generalized binomial series $\mathcal{B}_m(u) = 1 + w$,
evaluating $\sum_{k \ge 0} \binom{mk}{k} u^k = \frac{1 + w}{1 + w - wm}$, dividing out $u$ to
obtain the $u$-derivative of the logarithmic series, and integrating via the formal chain rule
yields $\frac{1}{m} \sum_{k \ge 1} \frac{1}{k} \binom{mk}{k} u^k = \log(1 + w)$, whence
$\mathcal{S}(z) = -(1 - z)^{-1}\log(1 - z) = \sum_{n \ge 1} H_n z^n$.

## Main declarations

- `Papers.arxiv_2605_21255.balaHarmonicSum`,
  `Papers.arxiv_2605_21255.balaGeneratingSeries`:
  Bala's finite alternating binomial sum and its ordinary generating series $\mathcal{S}(z)$.
- `Papers.arxiv_2605_21255.balaSubstZ`, `Papers.arxiv_2605_21255.balaSubstW`,
  `Papers.arxiv_2605_21255.raneyCatalanSeries_subst_balaSubstZ`,
  `Papers.arxiv_2605_21255.raneyCatalanSeries_subst_balaSubstW`,
  `Papers.arxiv_2605_21255.balaGeneratingSeries_eq_subst_logMulBinomSeries`:
  the formal power series substitutions $u = -z(1 - z)^{-m}$ and $u = w(1 + w)^{-m}$, evaluation
  of $\mathcal{B}_m(u)$, and the reindexed generating-series reduction.
- `Papers.arxiv_2605_21255.centralMulBinomSeries_subst_balaSubstW`,
  `Papers.arxiv_2605_21255.one_div_mul_sub_one_centralMulBinomSeries_subst_balaSubstW`,
  `Papers.arxiv_2605_21255.one_div_mul_derivative_logMulBinomSeries_subst_balaSubstW`,
  `Papers.arxiv_2605_21255.one_div_mul_logMulBinomSeries_subst_balaSubstW`:
  Prodinger's rational and differential evaluation steps in $w = -z$.
- `Papers.arxiv_2605_21255.balaGeneratingSeries_eq_neg_inv_one_sub_mul_logOf`,
  `Papers.arxiv_2605_21255.balaGeneratingSeries_eq_harmonicSeries`,
  `Papers.arxiv_2605_21255.harmonic_eq_balaHarmonicSum`,
  `Papers.arxiv_2605_21255.harmonic_eq_one_div_mul_sum_choose`,
  `Papers.arxiv_2605_21255.mul_harmonic_eq_sum_choose`:
  identification of $\mathcal{S}(z)$ with the harmonic generating series and Bala's $m$-identity
  for $H_n$ together with OEIS A001008 numerator checks.

## Source correspondence

Compiled source `A348410.tex` (`arXiv:2605.21255`), Section 3
(`Sequence A001008`, lines 182–230):
- Lines 186, 190 (Bala's sum and generating function $\mathcal{S}$):
  `balaHarmonicSum`, `add_sub_one_mul_eq_sub_add_mul`, `cast_add_sub_one_mul_eq`,
  `balaGeneratingSeries`.
- Lines 191–203 (reindexing $n = k + j$, negative-binomial series, $u = -z(1 - z)^{-m}$,
  $\mathcal{B} = 1 + u\mathcal{B}^m$, and $w = -z$):
  `balaSubstZ`, `balaSubstW`, `balaSubstZ_eq_subst_neg_X`, `balaSubstZ_mul_one_sub_X_pow`,
  `one_add_balaSubstZ_mul_one_sub_X_pow`, `raneyCatalanSeries_subst_balaSubstZ`,
  `raneyCatalanSeries_subst_balaSubstW`, `coeff_inv_one_sub_X_pow_succ`,
  `coeff_X_pow_mul_inv_one_sub_X_pow_succ`, `inv_one_sub_X_mul_balaSubstZ_pow`,
  `balaGeneratingSeries_eq_subst_logMulBinomSeries`.
- Lines 204–224 (closed evaluation of $\sum_{k \ge 0} \binom{mk}{k} u^k$, differentiated form,
  and $\frac{1}{m}\sum_{k \ge 1} \frac{1}{k}\binom{mk}{k} u^k = \log(1 + w)$):
  `centralMulBinomSeries_subst_balaSubstW_eq_inv`, `centralMulBinomSeries_subst_balaSubstW`,
  `one_div_mul_sub_one_centralMulBinomSeries_subst_balaSubstW`,
  `one_div_mul_derivative_logMulBinomSeries_subst_balaSubstW`, `derivative_balaSubstW`,
  `one_div_mul_logMulBinomSeries_subst_balaSubstW`.
- Lines 226–229 & 186 (conclusion $\mathcal{S}(z) = -(1 - z)^{-1}\log(1 - z) = \sum_{n \ge 1}
  H_n z^n$, Bala's identity, and OEIS A001008 numerators):
  `balaGeneratingSeries_eq_neg_inv_one_sub_mul_logOf`,
  `balaGeneratingSeries_eq_harmonicSeries`, `harmonic_eq_balaHarmonicSum`,
  `harmonic_eq_one_div_mul_sum_choose`, `mul_harmonic_eq_sum_choose`,
  `num_balaHarmonicSum`, `num_harmonic_one`, `num_harmonic_two`, `num_harmonic_three`,
  `num_harmonic_four`, `num_harmonic_five`, `num_harmonic_six`.
-/

public section

namespace Papers.arxiv_2605_21255

open PowerSeries

/-! ### 1. Bala's finite sum and generating series $\mathcal{S}(z)$ -/

/-- Bala's parametric finite binomial sum
$\frac{1}{m} \sum_{k=1}^n \frac{(-1)^{k+1}}{k} \binom{mk}{k} \binom{n + (m - 1)k}{n - k} \in
\mathbb{Q}$. -/
def balaHarmonicSum (m n : ℕ) : ℚ :=
  (1 / (m : ℚ)) *
    ∑ k ∈ Finset.Icc 1 n,
      ((-1 : ℚ) ^ (k + 1) / (k : ℚ)) *
        ((m * k).choose k : ℚ) * ((n + (m - 1) * k).choose (n - k) : ℚ)

/-- Explicit unfolding formula for `balaHarmonicSum`. -/
theorem balaHarmonicSum_def (m n : ℕ) :
    balaHarmonicSum m n =
      (1 / (m : ℚ)) *
        ∑ k ∈ Finset.Icc 1 n,
          ((-1 : ℚ) ^ (k + 1) / (k : ℚ)) *
            ((m * k).choose k : ℚ) * ((n + (m - 1) * k).choose (n - k) : ℚ) := by rfl

/-- At $n = 0$, the summation range `Finset.Icc 1 0` is empty so `balaHarmonicSum m 0 = 0`. -/
@[simp, grind =]
theorem balaHarmonicSum_zero_right (m : ℕ) : balaHarmonicSum m 0 = 0 := by simp [balaHarmonicSum]

/-- At $m = 0$, `balaHarmonicSum 0 n = 0`. -/
@[simp]
theorem balaHarmonicSum_zero_left (n : ℕ) : balaHarmonicSum 0 n = 0 := by simp [balaHarmonicSum]

/-- On the intended domain $1 \le m$ and $k \le n$, `n + (m - 1) * k` equals `n - k + m * k`
with no truncated-subtraction distortion. -/
theorem add_sub_one_mul_eq_sub_add_mul {m n k : ℕ} (hm : 1 ≤ m) (hkn : k ≤ n) :
    n + (m - 1) * k = n - k + m * k := by zify [hm, hkn]; ring

/-- For $1 \le m$, the natural upper binomial index `n + (m - 1) * k` agrees with the exact
integer expression $n + (m - 1) k$. -/
theorem cast_add_sub_one_mul_eq {m : ℕ} (hm : 1 ≤ m) (n k : ℕ) :
    ((n + (m - 1) * k : ℕ) : ℤ) = (n : ℤ) + ((m : ℤ) - 1) * (k : ℤ) := by zify [hm]

/-- The ordinary generating series $\mathcal{S}(X) = \sum_{n \ge 0} \mathrm{balaHarmonicSum}(m, n)
X^n \in \mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def balaGeneratingSeries (m : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (balaHarmonicSum m)

/-- Explicit unfolding formula for `balaGeneratingSeries`. -/
theorem balaGeneratingSeries_def (m : ℕ) :
    balaGeneratingSeries m = PowerSeries.mk (balaHarmonicSum m) := by rfl

/-- Extracting the $n$-th coefficient of `balaGeneratingSeries m` yields `balaHarmonicSum m n`. -/
@[simp, grind =]
theorem coeff_balaGeneratingSeries (m n : ℕ) :
    coeff n (balaGeneratingSeries m) = balaHarmonicSum m n := coeff_mk n _

/-- The constant coefficient of `balaGeneratingSeries m` vanishes. -/
@[simp, grind =]
theorem constantCoeff_balaGeneratingSeries (m : ℕ) :
    constantCoeff (balaGeneratingSeries m) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_balaGeneratingSeries, balaHarmonicSum_zero_right]

/-- At $m = 0$, `balaGeneratingSeries 0` vanishes identically. -/
@[simp]
theorem balaGeneratingSeries_zero : balaGeneratingSeries 0 = 0 := by ext n; simp

/-! ### 2. Substitution series $u = -z(1 - z)^{-m}$, $u = w(1 + w)^{-m}$, and reindexing -/

/-- The substitution power series $u(z) = -z (1 - z)^{-m} \in
\mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def balaSubstZ (m : ℕ) : ℚ⟦X⟧ := -X * (1 - X)⁻¹ ^ m

/-- Explicit unfolding formula for `balaSubstZ`. -/
theorem balaSubstZ_def (m : ℕ) : balaSubstZ m = -X * (1 - X)⁻¹ ^ m := by rfl

/-- The sign-reflected substitution power series $u(w) = w (1 + w)^{-m} \in
\mathbb{Q}\llbracket X \rrbracket$ in $w = -z$. -/
noncomputable def balaSubstW (m : ℕ) : ℚ⟦X⟧ := X * (1 + X)⁻¹ ^ m

/-- Explicit unfolding formula for `balaSubstW`. -/
theorem balaSubstW_def (m : ℕ) : balaSubstW m = X * (1 + X)⁻¹ ^ m := by rfl

/-- The constant coefficient of `balaSubstZ m` is `0`. -/
@[simp, grind =]
theorem constantCoeff_balaSubstZ (m : ℕ) : constantCoeff (balaSubstZ m) = 0 := by
  simp [balaSubstZ]

/-- `balaSubstZ m` is valid for formal power series substitution. -/
theorem hasSubst_balaSubstZ (m : ℕ) : HasSubst (balaSubstZ m) :=
  .of_constantCoeff_zero' (constantCoeff_balaSubstZ m)

/-- The constant coefficient of `balaSubstW m` is `0`. -/
@[simp, grind =]
theorem constantCoeff_balaSubstW (m : ℕ) : constantCoeff (balaSubstW m) = 0 := by
  simp [balaSubstW]

/-- `balaSubstW m` is valid for formal power series substitution. -/
theorem hasSubst_balaSubstW (m : ℕ) : HasSubst (balaSubstW m) :=
  .of_constantCoeff_zero' (constantCoeff_balaSubstW m)

private theorem hasSubst_neg_X : HasSubst (-X : ℚ⟦X⟧) := .of_constantCoeff_zero' (by simp)

private theorem subst_neg_X_inv_one_add_X :
    ((1 + X : ℚ⟦X⟧)⁻¹).subst (-X : ℚ⟦X⟧) = (1 - X : ℚ⟦X⟧)⁻¹ := by
  have h1 : constantCoeff (1 - X : ℚ⟦X⟧) ≠ 0 := by simp
  have h2 : constantCoeff (1 + X : ℚ⟦X⟧) ≠ 0 := by simp
  rw [eq_inv_iff_mul_eq_one h1]
  have hmul := congrArg (substAlgHom hasSubst_neg_X) (PowerSeries.inv_mul_cancel (1 + X) h2)
  simp only [map_mul, map_add, map_one, substAlgHom_X, coe_substAlgHom] at hmul
  have hsub : (1 : ℚ⟦X⟧) + -X = 1 - X := by ring
  rwa [hsub] at hmul

/-- Substituting $w = -z$ into `balaSubstW m` recovers `balaSubstZ m`. -/
theorem balaSubstZ_eq_subst_neg_X (m : ℕ) :
    balaSubstZ m = (balaSubstW m).subst (-X : ℚ⟦X⟧) := by
  rw [balaSubstW_def, ← coe_substAlgHom hasSubst_neg_X, map_mul, map_pow, substAlgHom_X,
    coe_substAlgHom, subst_neg_X_inv_one_add_X, balaSubstZ_def]

/-- Algebraic relation $u(z) (1 - z)^m = -z$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem balaSubstZ_mul_one_sub_X_pow (m : ℕ) : balaSubstZ m * (1 - X) ^ m = -X := by
  have hne : constantCoeff (1 - X : ℚ⟦X⟧) ≠ 0 := by simp
  calc
    balaSubstZ m * (1 - X) ^ m = -X * ((1 - X)⁻¹ * (1 - X)) ^ m := by
      rw [balaSubstZ_def, mul_pow]; ring
    _ = -X := by rw [PowerSeries.inv_mul_cancel (1 - X) hne, one_pow, mul_one]

/-- Fixed-point equation $1 + u(z) (1 - z)^m = 1 - z$ for $\mathcal{B} = 1 - z$. -/
theorem one_add_balaSubstZ_mul_one_sub_X_pow (m : ℕ) :
    1 + balaSubstZ m * (1 - X) ^ m = 1 - X := by rw [balaSubstZ_mul_one_sub_X_pow]; ring

/-- Algebraic relation $u(w) (1 + w)^m = w$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem balaSubstW_mul_one_add_X_pow (m : ℕ) : balaSubstW m * (1 + X) ^ m = X := by
  have hne : constantCoeff (1 + X : ℚ⟦X⟧) ≠ 0 := by simp
  calc
    balaSubstW m * (1 + X) ^ m = X * ((1 + X)⁻¹ * (1 + X)) ^ m := by
      rw [balaSubstW_def, mul_pow]; ring
    _ = X := by rw [PowerSeries.inv_mul_cancel (1 + X) hne, one_pow, mul_one]

/-- Fixed-point equation $1 + u(w) (1 + w)^m = 1 + w$ for $\mathcal{B} = 1 + w$. -/
theorem one_add_balaSubstW_mul_one_add_X_pow (m : ℕ) :
    1 + balaSubstW m * (1 + X) ^ m = 1 + X := by rw [balaSubstW_mul_one_add_X_pow]

private theorem coeff_pow_congr {R : Type*} [CommRing R] {f g : R⟦X⟧} :
    ∀ (m k : ℕ), (∀ j ≤ k, coeff j f = coeff j g) → coeff k (f ^ m) = coeff k (g ^ m)
  | 0, _, _ => by simp
  | m + 1, k, hfg => by
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_eq : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
    rw [coeff_pow_congr m ij.1 (fun j hj ↦ hfg j (by omega)), hfg ij.2 (by omega)]

private theorem eq_of_eq_one_add_mul_pow {R : Type*} [CommRing R] {u S₁ S₂ : R⟦X⟧} {m : ℕ}
    (hu : constantCoeff u = 0) (h₁ : S₁ = 1 + u * S₁ ^ m) (h₂ : S₂ = 1 + u * S₂ ^ m) :
    S₁ = S₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · have hc₁ := congrArg constantCoeff h₁
      have hc₂ := congrArg constantCoeff h₂
      simp only [coeff_zero_eq_constantCoeff, map_add, map_one, map_mul, hu, zero_mul,
        add_zero] at hc₁ hc₂ ⊢
      exact hc₁.trans hc₂.symm
    · rw [h₁, h₂, map_add, map_add]
      have h1 : coeff (n + 1) (1 : R⟦X⟧) = 0 := by simp
      rw [h1, zero_add, zero_add, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hij_eq : ij.1 + ij.2 = n + 1 := Finset.mem_antidiagonal.mp hij
      rcases eq_or_ne ij.1 0 with h0 | hne
      · rw [h0, coeff_zero_eq_constantCoeff, hu, zero_mul, zero_mul]
      · exact congrArg _ (coeff_pow_congr m ij.2 fun j hj ↦ ih j (by omega))

/-- Evaluating the generalized binomial series $\mathcal{B}_m$ at $u = -z(1 - z)^{-m}$ yields
$1 - z$. -/
theorem raneyCatalanSeries_subst_balaSubstZ (m : ℕ) :
    ((raneyCatalanSeries m).map (Nat.castRingHom ℚ)).subst (balaSubstZ m) = 1 - X := by
  have hsub := congrArg (substAlgHom (hasSubst_balaSubstZ m))
    ((eq_map_raneyCatalanSeries_iff (R := ℚ) m).mp rfl)
  simp only [map_add, map_one, map_mul, map_pow, substAlgHom_X, coe_substAlgHom] at hsub
  exact eq_of_eq_one_add_mul_pow (constantCoeff_balaSubstZ m) hsub
    (one_add_balaSubstZ_mul_one_sub_X_pow m).symm

/-- Evaluating the generalized binomial series $\mathcal{B}_m$ at $u = w(1 + w)^{-m}$ yields
$1 + w$. -/
theorem raneyCatalanSeries_subst_balaSubstW (m : ℕ) :
    ((raneyCatalanSeries m).map (Nat.castRingHom ℚ)).subst (balaSubstW m) = 1 + X := by
  have hsub := congrArg (substAlgHom (hasSubst_balaSubstW m))
    ((eq_map_raneyCatalanSeries_iff (R := ℚ) m).mp rfl)
  simp only [map_add, map_one, map_mul, map_pow, substAlgHom_X, coe_substAlgHom] at hsub
  exact eq_of_eq_one_add_mul_pow (constantCoeff_balaSubstW m) hsub
    (one_add_balaSubstW_mul_one_add_X_pow m).symm

private theorem inv_one_sub_X_pow_succ (d : ℕ) :
    (1 - X : ℚ⟦X⟧)⁻¹ ^ (d + 1) = (invOneSubPow ℚ (d + 1)).val := by
  have hne : constantCoeff ((1 - X : ℚ⟦X⟧) ^ (d + 1)) ≠ 0 := by simp
  rw [PowerSeries.inv_pow, eq_comm, eq_inv_iff_mul_eq_one hne]
  have h := (invOneSubPow ℚ (d + 1)).val_inv
  rwa [invOneSubPow_inv_eq_one_sub_pow] at h

/-- Negative-binomial power series expansion $[z^j] (1 - z)^{-(d + 1)} = \binom{j + d}{j}$. -/
theorem coeff_inv_one_sub_X_pow_succ (d j : ℕ) :
    coeff j ((1 - X : ℚ⟦X⟧)⁻¹ ^ (d + 1)) = ((j + d).choose j : ℚ) := by
  rw [inv_one_sub_X_pow_succ, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, add_comm j d,
    Nat.choose_symm_add]

/-- Shifted negative-binomial coefficient $[z^n]\bigl(z^k (1 - z)^{-(d + 1)}\bigr) =
\binom{n - k + d}{n - k}$ for $k \le n$. -/
theorem coeff_X_pow_mul_inv_one_sub_X_pow_succ (d : ℕ) {k n : ℕ} (hkn : k ≤ n) :
    coeff n (X ^ k * (1 - X : ℚ⟦X⟧)⁻¹ ^ (d + 1)) = ((n - k + d).choose (n - k) : ℚ) := by
  rw [coeff_X_pow_mul']; split_ifs; exact coeff_inv_one_sub_X_pow_succ d (n - k)

/-- Factoring identity $(1 - z)^{-1} u(z)^k = (-1)^k z^k (1 - z)^{-(mk + 1)}$ for
$u(z) = -z(1 - z)^{-m}$. -/
theorem inv_one_sub_X_mul_balaSubstZ_pow (m k : ℕ) :
    (1 - X : ℚ⟦X⟧)⁻¹ * balaSubstZ m ^ k =
      (-1 : ℚ⟦X⟧) ^ k * (X ^ k * (1 - X : ℚ⟦X⟧)⁻¹ ^ (m * k + 1)) := by
  have hpow : (-X * (1 - X : ℚ⟦X⟧)⁻¹ ^ m) ^ k =
      (-1 : ℚ⟦X⟧) ^ k * X ^ k * ((1 - X : ℚ⟦X⟧)⁻¹ ^ m) ^ k := by ring
  calc
    (1 - X : ℚ⟦X⟧)⁻¹ * balaSubstZ m ^ k
      = (1 - X : ℚ⟦X⟧)⁻¹ * ((-1 : ℚ⟦X⟧) ^ k * X ^ k * ((1 - X : ℚ⟦X⟧)⁻¹ ^ m) ^ k) := by
          rw [balaSubstZ_def, hpow]
    _ = (-1 : ℚ⟦X⟧) ^ k * (X ^ k * ((1 - X : ℚ⟦X⟧)⁻¹ ^ (m * k) * (1 - X : ℚ⟦X⟧)⁻¹)) := by
          rw [← pow_mul]; ring
    _ = (-1 : ℚ⟦X⟧) ^ k * (X ^ k * (1 - X : ℚ⟦X⟧)⁻¹ ^ (m * k + 1)) := by rw [← pow_succ]

private theorem coeff_mul_subst_eq_sum (Ψ L v : ℚ⟦X⟧) (n : ℕ) :
    coeff n (Ψ * L.subst (X * v)) =
      ∑ k ∈ Finset.range (n + 1), coeff k L * coeff n (Ψ * (X * v) ^ k) := by
  let u : ℚ⟦X⟧ := X * v
  have hu : HasSubst u := .of_constantCoeff_zero' (by simp [u])
  have hvanish : ∀ {e k : ℕ}, e < k → coeff e (u ^ k) = 0 := by
    intro e k hek
    have hpow : u ^ k = X ^ k * v ^ k := by simp [u, mul_pow]
    rw [hpow, coeff_X_pow_mul']; split_ifs <;> [omega; rfl]
  have htrunc : ∀ e ≤ n,
      coeff e (L.subst u) =
        coeff e (∑ k ∈ Finset.range (n + 1), C (coeff k L) * u ^ k) := by
    intro e he
    rw [coeff_subst' hu, map_sum]
    simp only [smul_eq_mul, coeff_C_mul]
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hkn
    exact hk (by rw [hvanish (by omega), mul_zero])
  have hmul :
      coeff n (Ψ * L.subst u) =
        coeff n (Ψ * ∑ k ∈ Finset.range (n + 1), C (coeff k L) * u ^ k) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_eq : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    rw [htrunc ij.2 (by omega)]
  rw [hmul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomm : Ψ * (C (coeff k L) * u ^ k) = C (coeff k L) * (Ψ * u ^ k) := by ring
  rw [hcomm, coeff_C_mul]

/-- Reindexed generating-series identity
$\mathcal{S}(z) = -\frac{1}{m(1 - z)} \sum_{k \ge 1} \frac{1}{k} \binom{mk}{k} u(z)^k$ with
$u(z) = -z(1 - z)^{-m}$. -/
theorem balaGeneratingSeries_eq_subst_logMulBinomSeries (m : ℕ) :
    balaGeneratingSeries m =
      -((m : ℚ)⁻¹ • (1 - X)⁻¹) * (logMulBinomSeries ℚ m).subst (balaSubstZ m) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hu_eq : balaSubstZ m = X * (-(1 - X : ℚ⟦X⟧)⁻¹ ^ m) := by rw [balaSubstZ_def]; ring
    ext n
    rw [coeff_balaGeneratingSeries, hu_eq, coeff_mul_subst_eq_sum, ← hu_eq]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [Finset.sum_range_succ', coeff_zero_eq_constantCoeff, constantCoeff_logMulBinomSeries,
        zero_mul, add_zero, balaHarmonicSum_def, Finset.mul_sum]
      have hIcc : Finset.Icc 1 n = (Finset.range n).map ⟨(· + 1), add_left_injective 1⟩ := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        exact ⟨fun _ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨_, _, hk⟩ ↦ by omega⟩
      rw [hIcc, Finset.sum_map]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      let k := j + 1
      have hkn : k ≤ n := by omega
      symm
      change coeff k (logMulBinomSeries ℚ m) *
          coeff n (-((m : ℚ)⁻¹ • (1 - X : ℚ⟦X⟧)⁻¹) * balaSubstZ m ^ k) =
        1 / (m : ℚ) *
          ((-1 : ℚ) ^ (k + 1) / (k : ℚ) * ((m * k).choose k : ℚ) *
            ((n + (m - 1) * k).choose (n - k) : ℚ))
      have hcoeff_log : coeff k (logMulBinomSeries ℚ m) = ((m * k).choose k : ℚ) / (k : ℚ) := by
        simp [k]
      have hseries :
          -((m : ℚ)⁻¹ • (1 - X : ℚ⟦X⟧)⁻¹) * balaSubstZ m ^ k =
            (-(m : ℚ)⁻¹ * (-1 : ℚ) ^ k) • (X ^ k * (1 - X : ℚ⟦X⟧)⁻¹ ^ (m * k + 1)) := by
        have hneg1 : (-1 : ℚ⟦X⟧) ^ k = C ((-1 : ℚ) ^ k) := by simp
        calc
          -((m : ℚ)⁻¹ • (1 - X : ℚ⟦X⟧)⁻¹) * balaSubstZ m ^ k
            = (-(m : ℚ)⁻¹) • ((1 - X : ℚ⟦X⟧)⁻¹ * balaSubstZ m ^ k) := by
                simp [smul_eq_C_mul]; ring
          _ = (-(m : ℚ)⁻¹) • ((-1 : ℚ⟦X⟧) ^ k * (X ^ k * (1 - X : ℚ⟦X⟧)⁻¹ ^ (m * k + 1))) := by
                rw [inv_one_sub_X_mul_balaSubstZ_pow]
          _ = (-(m : ℚ)⁻¹ * (-1 : ℚ) ^ k) • (X ^ k * (1 - X : ℚ⟦X⟧)⁻¹ ^ (m * k + 1)) := by
                rw [hneg1]; simp [smul_eq_C_mul]; ring
      rw [hcoeff_log, hseries, coeff_smul, smul_eq_mul,
        coeff_X_pow_mul_inv_one_sub_X_pow_succ (m * k) hkn,
        ← add_sub_one_mul_eq_sub_add_mul hm1 hkn, pow_succ (-1 : ℚ) k]
      ring

/-! ### 3. Prodinger's rational and differential evaluations in $w = -z$ -/

/-- Reciprocal-sum evaluation
$\sum_{k \ge 0} \binom{mk}{k} u(w)^k = \bigl(1 - m + m(1 + w)^{-1}\bigr)^{-1}$ for
$u(w) = w(1 + w)^{-m}$. -/
theorem centralMulBinomSeries_subst_balaSubstW_eq_inv (m : ℕ) :
    (centralMulBinomSeries ℚ m).subst (balaSubstW m) =
      (1 - (m : ℚ⟦X⟧) + (m : ℚ) • (1 + X : ℚ⟦X⟧)⁻¹)⁻¹ := by
  let B : ℚ⟦X⟧ := (raneyCatalanSeries m).map (Nat.castRingHom ℚ)
  let ψ : ℚ⟦X⟧ := 1 - (m : ℚ⟦X⟧) + (m : ℚ) • (1 + X : ℚ⟦X⟧)⁻¹
  have hψ : constantCoeff ψ ≠ 0 := by simp [ψ]
  have hne1 : constantCoeff (1 + X : ℚ⟦X⟧) ≠ 0 := by simp
  have hu1 : IsUnit (1 + X : ℚ⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
  rw [eq_inv_iff_mul_eq_one hψ]
  refine hu1.mul_right_cancel ?_
  have hBsub : B.subst (balaSubstW m) = 1 + X := raneyCatalanSeries_subst_balaSubstW m
  have hdenom :
      (substAlgHom (hasSubst_balaSubstW m)) (((1 : ℚ) - (m : ℚ)) • B + C (m : ℚ)) =
        ψ * (1 + X) := by
    rw [map_add, AlgHom.map_smul_of_tower, coe_substAlgHom, hBsub, subst_C]
    symm
    calc
      ψ * (1 + X)
        = (1 - (m : ℚ⟦X⟧)) * (1 + X) + (m : ℚ) • ((1 + X : ℚ⟦X⟧)⁻¹ * (1 + X)) := by
            simp only [ψ, smul_eq_C_mul]; ring
      _ = ((1 : ℚ) - (m : ℚ)) • (1 + X : ℚ⟦X⟧) + C (m : ℚ) := by
            rw [PowerSeries.inv_mul_cancel (1 + X) hne1]
            simp only [smul_eq_C_mul, map_sub, map_one, map_natCast]; ring
  have hsub := congrArg (substAlgHom (hasSubst_balaSubstW m))
    (centralMulBinomSeries_mul_raneyCatalan_denom ℚ m)
  rw [map_mul, hdenom, coe_substAlgHom] at hsub
  change (centralMulBinomSeries ℚ m).subst (balaSubstW m) * (ψ * (1 + X)) =
      B.subst (balaSubstW m) at hsub
  rw [hBsub, ← mul_assoc] at hsub
  simpa only [one_mul] using hsub

/-- Rational closed form $\sum_{k \ge 0} \binom{mk}{k} u(w)^k = \frac{1 + w}{1 + w - wm}$ for
$u(w) = w(1 + w)^{-m}$. -/
theorem centralMulBinomSeries_subst_balaSubstW (m : ℕ) :
    (centralMulBinomSeries ℚ m).subst (balaSubstW m) =
      (1 + X) * (1 + X - (m : ℚ⟦X⟧) * X)⁻¹ := by
  let B : ℚ⟦X⟧ := (raneyCatalanSeries m).map (Nat.castRingHom ℚ)
  have hD : constantCoeff (1 + X - (m : ℚ⟦X⟧) * X) ≠ 0 := by simp
  rw [eq_mul_inv_iff_mul_eq hD]
  have hsub := congrArg (substAlgHom (hasSubst_balaSubstW m))
    (centralMulBinomSeries_mul_raneyCatalan_denom ℚ m)
  have hBsub : B.subst (balaSubstW m) = 1 + X := raneyCatalanSeries_subst_balaSubstW m
  have hdenom :
      (substAlgHom (hasSubst_balaSubstW m)) (((1 : ℚ) - (m : ℚ)) • B + C (m : ℚ)) =
        1 + X - (m : ℚ⟦X⟧) * X := by
    rw [map_add, AlgHom.map_smul_of_tower, coe_substAlgHom, hBsub, subst_C]
    simp only [smul_eq_C_mul, map_sub, map_one, map_natCast]; ring
  rw [map_mul, hdenom, coe_substAlgHom] at hsub
  change (centralMulBinomSeries ℚ m).subst (balaSubstW m) * (1 + X - (m : ℚ⟦X⟧) * X) =
      B.subst (balaSubstW m) at hsub
  rwa [hBsub] at hsub

/-- Subtracting the $k = 0$ term and dividing by $m > 0$ yields
$\frac{1}{m} \sum_{k \ge 1} \binom{mk}{k} u(w)^k = \frac{w}{1 + w - wm}$. -/
theorem one_div_mul_sub_one_centralMulBinomSeries_subst_balaSubstW {m : ℕ} (hm : 0 < m) :
    (1 / (m : ℚ)) • ((centralMulBinomSeries ℚ m).subst (balaSubstW m) - 1) =
      X * (1 + X - (m : ℚ⟦X⟧) * X)⁻¹ := by
  let D : ℚ⟦X⟧ := 1 + X - (m : ℚ⟦X⟧) * X
  have hD : constantCoeff D ≠ 0 := by simp [D]
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsub1 : (1 + X) * D⁻¹ - 1 = (m : ℚ) • (X * D⁻¹) := by
    calc
      (1 + X) * D⁻¹ - 1 = (1 + X) * D⁻¹ - D * D⁻¹ := by rw [PowerSeries.mul_inv_cancel D hD]
      _ = (1 + X - D) * D⁻¹ := by ring
      _ = ((m : ℚ⟦X⟧) * X) * D⁻¹ := by simp only [D]; ring
      _ = (m : ℚ) • (X * D⁻¹) := by simp [smul_eq_C_mul, mul_assoc]
  rw [centralMulBinomSeries_subst_balaSubstW, hsub1, smul_smul, one_div_mul_cancel hm_ne,
    one_smul]

/-- Differentiated evaluation
$\frac{1}{m} \sum_{k \ge 1} \binom{mk}{k} u(w)^{k-1} = \frac{(1 + w)^{m+1}}{1 + w - wm} \cdot
\frac{1}{1 + w}$ for $m > 0$. -/
theorem one_div_mul_derivative_logMulBinomSeries_subst_balaSubstW {m : ℕ} (hm : 0 < m) :
    (1 / (m : ℚ)) • (d⁄dX (logMulBinomSeries ℚ m)).subst (balaSubstW m) =
      ((1 + X) ^ (m + 1) * (1 + X - (m : ℚ⟦X⟧) * X)⁻¹) * (1 + X)⁻¹ := by
  let D : ℚ⟦X⟧ := 1 + X - (m : ℚ⟦X⟧) * X
  have hne1 : constantCoeff (1 + X : ℚ⟦X⟧) ≠ 0 := by simp
  have hbridge := congrArg (substAlgHom (hasSubst_balaSubstW m))
    (X_mul_derivative_logMulBinomSeries ℚ m)
  simp only [map_mul, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at hbridge
  have hscaled := congrArg ((1 / (m : ℚ)) • ·) hbridge
  rw [← mul_smul_comm, one_div_mul_sub_one_centralMulBinomSeries_subst_balaSubstW hm] at hscaled
  refine mul_left_cancel₀ PowerSeries.X_ne_zero ?_
  calc
    X * ((1 / (m : ℚ)) • (d⁄dX (logMulBinomSeries ℚ m)).subst (balaSubstW m))
      = (balaSubstW m * (1 + X) ^ m) *
          ((1 / (m : ℚ)) • (d⁄dX (logMulBinomSeries ℚ m)).subst (balaSubstW m)) := by
          rw [balaSubstW_mul_one_add_X_pow]
    _ = (balaSubstW m *
          ((1 / (m : ℚ)) • (d⁄dX (logMulBinomSeries ℚ m)).subst (balaSubstW m))) *
          (1 + X) ^ m := by ring
    _ = (X * D⁻¹) * ((1 + X) ^ m * ((1 + X) * (1 + X)⁻¹)) := by
          rw [hscaled, PowerSeries.mul_inv_cancel (1 + X) hne1, mul_one]
    _ = X * (((1 + X) ^ (m + 1) * D⁻¹) * (1 + X)⁻¹) := by rw [pow_succ]; ring

/-- Formal derivative $\frac{du}{dw} = (1 + w - wm) (1 + w)^{-(m + 1)}$ of `balaSubstW m`. -/
theorem derivative_balaSubstW (m : ℕ) :
    d⁄dX (balaSubstW m) = (1 + X - (m : ℚ⟦X⟧) * X) * (1 + X : ℚ⟦X⟧)⁻¹ ^ (m + 1) := by
  have hne1 : constantCoeff (1 + X : ℚ⟦X⟧) ≠ 0 := by simp
  have hu1 : IsUnit ((1 + X : ℚ⟦X⟧) ^ (m + 1)) := isUnit_iff_constantCoeff.mpr (by simp)
  refine hu1.mul_right_cancel ?_
  have hrhs :
      ((1 + X - (m : ℚ⟦X⟧) * X) * (1 + X : ℚ⟦X⟧)⁻¹ ^ (m + 1)) * (1 + X) ^ (m + 1) =
        1 + X - (m : ℚ⟦X⟧) * X := by
    calc
      ((1 + X - (m : ℚ⟦X⟧) * X) * (1 + X : ℚ⟦X⟧)⁻¹ ^ (m + 1)) * (1 + X) ^ (m + 1)
        = (1 + X - (m : ℚ⟦X⟧) * X) * ((1 + X : ℚ⟦X⟧)⁻¹ * (1 + X)) ^ (m + 1) := by
            rw [mul_pow]; ring
      _ = 1 + X - (m : ℚ⟦X⟧) * X := by
            rw [PowerSeries.inv_mul_cancel (1 + X) hne1, one_pow, mul_one]
  rw [hrhs]
  have hd := congrArg (d⁄dX ·) (balaSubstW_mul_one_add_X_pow m)
  rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul] at hd
  have hpow : (1 + X : ℚ⟦X⟧) * d⁄dX ((1 + X : ℚ⟦X⟧) ^ m) = (m : ℚ⟦X⟧) * (1 + X) ^ m := by
    cases m with
    | zero => simp
    | succ k =>
      rw [derivative_pow, Nat.add_sub_cancel, map_add, derivative_one, derivative_X, zero_add,
        mul_one]
      calc
        (1 + X : ℚ⟦X⟧) * (↑(k + 1) * (1 + X) ^ k) = ↑(k + 1) * ((1 + X) * (1 + X) ^ k) := by ring
        _ = ↑(k + 1) * (1 + X) ^ (k + 1) := by rw [← pow_succ']
  have hd_mul := congrArg (· * (1 + X : ℚ⟦X⟧)) hd
  calc
    d⁄dX (balaSubstW m) * (1 + X) ^ (m + 1)
      = (1 + X) ^ m * d⁄dX (balaSubstW m) * (1 + X) := by rw [pow_succ]; ring
    _ = 1 * (1 + X) - balaSubstW m * ((1 + X) * d⁄dX ((1 + X) ^ m)) := by
          linear_combination hd_mul
    _ = 1 + X - (m : ℚ⟦X⟧) * (balaSubstW m * (1 + X) ^ m) := by rw [hpow]; ring
    _ = 1 + X - (m : ℚ⟦X⟧) * X := by rw [balaSubstW_mul_one_add_X_pow]

/-- Logarithmic identity $\frac{1}{m} \sum_{k \ge 1} \frac{1}{k} \binom{mk}{k} u(w)^k =
\log(1 + w)$ for $u(w) = w(1 + w)^{-m}$ and $m > 0$, proved via Prodinger's differential step and
the formal chain rule. -/
theorem one_div_mul_logMulBinomSeries_subst_balaSubstW {m : ℕ} (hm : 0 < m) :
    (1 / (m : ℚ)) • (logMulBinomSeries ℚ m).subst (balaSubstW m) = log ℚ := by
  let D : ℚ⟦X⟧ := 1 + X - (m : ℚ⟦X⟧) * X
  have hD : constantCoeff D ≠ 0 := by simp [D]
  have hne1 : constantCoeff (1 + X : ℚ⟦X⟧) ≠ 0 := by simp
  refine derivative.ext ?_ ?_
  · have hsmul :
        d⁄dX ((1 / (m : ℚ)) • (logMulBinomSeries ℚ m).subst (balaSubstW m)) =
          (1 / (m : ℚ)) • d⁄dX ((logMulBinomSeries ℚ m).subst (balaSubstW m)) := by
      rw [smul_eq_C_mul, Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul,
        ← smul_eq_C_mul]
    rw [hsmul, derivative_subst (hasSubst_balaSubstW m), ← smul_mul_assoc,
      one_div_mul_derivative_logMulBinomSeries_subst_balaSubstW hm, derivative_balaSubstW,
      (eq_inv_iff_mul_eq_one hne1).mpr derivative_log_mul_one_add_X]
    calc
      (((1 + X : ℚ⟦X⟧) ^ (m + 1) * D⁻¹) * (1 + X)⁻¹) * (D * (1 + X)⁻¹ ^ (m + 1))
        = (D⁻¹ * D) * ((1 + X : ℚ⟦X⟧) * (1 + X)⁻¹) ^ (m + 1) * (1 + X)⁻¹ := by
            rw [mul_pow]; ring
      _ = (1 + X : ℚ⟦X⟧)⁻¹ := by
            rw [PowerSeries.inv_mul_cancel D hD, PowerSeries.mul_inv_cancel (1 + X) hne1,
              one_pow, one_mul, one_mul]
  · rw [smul_eq_C_mul, map_mul, constantCoeff_C, constantCoeff_eq,
      constantCoeff_subst_eq_zero (constantCoeff_balaSubstW m) _
        (constantCoeff_logMulBinomSeries ℚ m),
      mul_zero, constantCoeff_log]

/-! ### 4. Harmonic generating series conclusion and Bala's theorem -/

/-- Closed logarithmic formula $\mathcal{S}(z) = -(1 - z)^{-1} \log(1 - z)$ for $m > 0$. -/
theorem balaGeneratingSeries_eq_neg_inv_one_sub_mul_logOf {m : ℕ} (hm : 0 < m) :
    balaGeneratingSeries m = -(1 - X)⁻¹ * logOf (1 - X) := by
  have hsub := congrArg (PowerSeries.subst (-X : ℚ⟦X⟧))
    (one_div_mul_logMulBinomSeries_subst_balaSubstW hm)
  rw [subst_smul hasSubst_neg_X, subst_comp_subst_apply (hasSubst_balaSubstW m) hasSubst_neg_X,
    ← balaSubstZ_eq_subst_neg_X, one_div] at hsub
  have hlog : (log ℚ).subst (-X : ℚ⟦X⟧) = logOf (1 - X) := by
    have h1 : (1 - X : ℚ⟦X⟧) - 1 = -X := by ring
    rw [logOf_eq, h1]
  rw [hlog] at hsub
  calc
    balaGeneratingSeries m
      = -((m : ℚ)⁻¹ • (1 - X)⁻¹) * (logMulBinomSeries ℚ m).subst (balaSubstZ m) :=
          balaGeneratingSeries_eq_subst_logMulBinomSeries m
    _ = -(1 - X)⁻¹ * ((m : ℚ)⁻¹ • (logMulBinomSeries ℚ m).subst (balaSubstZ m)) := by
          simp [smul_eq_C_mul]; ring
    _ = -(1 - X)⁻¹ * logOf (1 - X) := by rw [hsub]

/-- For every $m > 0$, `balaGeneratingSeries m` equals the ordinary harmonic generating series
$\sum_{n \ge 0} H_n z^n$. -/
theorem balaGeneratingSeries_eq_harmonicSeries {m : ℕ} (hm : 0 < m) :
    balaGeneratingSeries m = harmonicSeries ℚ := by
  rw [balaGeneratingSeries_eq_neg_inv_one_sub_mul_logOf hm,
    harmonicSeries_eq_neg_inv_one_sub_mul_logOf ℚ]

/-- **Bala's $m$-representation of the harmonic numbers.** For every $m > 0$ and
$n \in \mathbb{N}$, $H_n$ equals `balaHarmonicSum m n`. -/
theorem harmonic_eq_balaHarmonicSum {m : ℕ} (hm : 0 < m) (n : ℕ) :
    harmonic n = balaHarmonicSum m n := by
  have h := congrArg (coeff n) (balaGeneratingSeries_eq_harmonicSeries hm)
  simpa only [coeff_balaGeneratingSeries, coeff_harmonicSeries, Algebra.algebraMap_self,
    RingHom.id_apply] using h.symm

/-- **Bala's $m$-representation of the harmonic numbers (expanded binomial-sum form).** For every
$m > 0$ and $n \in \mathbb{N}$,
$$H_n = \frac{1}{m} \sum_{k=1}^n \frac{(-1)^{k+1}}{k} \binom{mk}{k}
\binom{n + (m - 1)k}{n - k}.$$ -/
theorem harmonic_eq_one_div_mul_sum_choose {m : ℕ} (hm : 0 < m) (n : ℕ) :
    harmonic n =
      (1 / (m : ℚ)) *
        ∑ k ∈ Finset.Icc 1 n,
          ((-1 : ℚ) ^ (k + 1) / (k : ℚ)) *
            ((m * k).choose k : ℚ) * ((n + (m - 1) * k).choose (n - k) : ℚ) :=
  harmonic_eq_balaHarmonicSum hm n

/-- Division-free form of Bala's harmonic number identity valid for all $m, n \in \mathbb{N}$
(including $m = 0$):
$$m H_n = \sum_{k=1}^n \frac{(-1)^{k+1}}{k} \binom{mk}{k} \binom{n + (m - 1)k}{n - k}.$$ -/
theorem mul_harmonic_eq_sum_choose (m n : ℕ) :
    (m : ℚ) * harmonic n =
      ∑ k ∈ Finset.Icc 1 n,
        ((-1 : ℚ) ^ (k + 1) / (k : ℚ)) *
          ((m * k).choose k : ℚ) * ((n + (m - 1) * k).choose (n - k) : ℚ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    simp [Nat.choose_eq_zero_of_lt (by omega : 0 < k)]
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    rw [harmonic_eq_one_div_mul_sum_choose hm n, ← mul_assoc, mul_one_div_cancel hm_ne, one_mul]

/-! ### 5. OEIS sequence A001008 initial numerators -/

/-- For every $m > 0$ and $n \in \mathbb{N}$, the reduced numerator of `balaHarmonicSum m n`
agrees with the harmonic numerator `(harmonic n).num` (OEIS A001008). -/
theorem num_balaHarmonicSum {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (balaHarmonicSum m n).num = (harmonic n).num := by
  rw [← harmonic_eq_balaHarmonicSum hm]

private theorem harmonic_one_eq : harmonic 1 = 1 := by
  rw [harmonic_succ, harmonic_zero]; norm_num

private theorem harmonic_two_eq : harmonic 2 = 3 / 2 := by
  rw [harmonic_succ, harmonic_one_eq]; norm_num

private theorem harmonic_three_eq : harmonic 3 = 11 / 6 := by
  rw [harmonic_succ, harmonic_two_eq]; norm_num

private theorem harmonic_four_eq : harmonic 4 = 25 / 12 := by
  rw [harmonic_succ, harmonic_three_eq]; norm_num

private theorem harmonic_five_eq : harmonic 5 = 137 / 60 := by
  rw [harmonic_succ, harmonic_four_eq]; norm_num

private theorem harmonic_six_eq : harmonic 6 = 49 / 20 := by
  rw [harmonic_succ, harmonic_five_eq]; norm_num

/-- OEIS A001008 term $n = 1$: the numerator of $H_1 = 1$ is `1`. -/
theorem num_harmonic_one : (harmonic 1).num = 1 := by rw [harmonic_one_eq]; rfl

/-- OEIS A001008 term $n = 2$: the numerator of $H_2 = \frac{3}{2}$ is `3`. -/
theorem num_harmonic_two : (harmonic 2).num = 3 := by
  rw [harmonic_two_eq]; exact Rat.num_div_eq_of_coprime (by norm_num) (by decide)

/-- OEIS A001008 term $n = 3$: the numerator of $H_3 = \frac{11}{6}$ is `11`. -/
theorem num_harmonic_three : (harmonic 3).num = 11 := by
  rw [harmonic_three_eq]; exact Rat.num_div_eq_of_coprime (by norm_num) (by decide)

/-- OEIS A001008 term $n = 4$: the numerator of $H_4 = \frac{25}{12}$ is `25`. -/
theorem num_harmonic_four : (harmonic 4).num = 25 := by
  rw [harmonic_four_eq]; exact Rat.num_div_eq_of_coprime (by norm_num) (by decide)

/-- OEIS A001008 term $n = 5$: the numerator of $H_5 = \frac{137}{60}$ is `137`. -/
theorem num_harmonic_five : (harmonic 5).num = 137 := by
  rw [harmonic_five_eq]; exact Rat.num_div_eq_of_coprime (by norm_num) (by decide)

/-- OEIS A001008 term $n = 6$: the numerator of $H_6 = \frac{49}{20}$ is `49`. -/
theorem num_harmonic_six : (harmonic 6).num = 49 := by
  rw [harmonic_six_eq]; exact Rat.num_div_eq_of_coprime (by norm_num) (by decide)

end Papers.arxiv_2605_21255

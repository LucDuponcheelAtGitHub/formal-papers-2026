module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liubomir Chiriac and Andrei Jorza,
"Lacunary recurrences and 2-adic properties of Eisenstein series", arXiv:2605.09738
(2026-06-02), https://arxiv.org/abs/2605.09738v2. Original paper copyright (c) 2026 Liubomir
Chiriac and Andrei Jorza, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import PaperLib.NumberTheory.ModularForms.EisensteinRecurrence
public import Papers.arxiv_2605_09738.BinaryValuation
public import Papers.arxiv_2605_09738.ModularFaber

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational Eisenstein Expansion Coefficients $w(a, k)$ and Valuation Targets $\lambda(k), \mu(k)$

For every even integer weight $k \ge 4$, the Hurwitz-normalized level-one Eisenstein series
$G_k = 2\zeta(k) E_k$ expands uniquely as a $\mathbb{Q}$-linear combination of monomials
$G_4^a G_6^b$ ($4a + 6b = k$):
$$G_k = \sum_{4a + 6b = k} w(a, k)\,G_4^a G_6^b.$$
This module establishes the Euler rationality formula for $2\zeta(k)/\pi^k$, defines the exact
rational coefficients $w(a, k)$ (`wCoeff a k`) and $W_{k, b} = w((k - 6b)/4, k)$ (`WCoeff k b`),
proves expansion, uniqueness, convolution across quadratic recurrences, low-weight values
($k \in \{4, 6, 8, 10, 12\}$), the bridge to `ratEisensteinRepr` at weights $12 D$, and the
target valuation functions $\lambda(k)$ and $\mu(k)$.

## Main declarations

- `twoZetaDivPiPow`, `twoZetaDivPiPow_ne_zero`, `coe_twoZetaDivPiPow_mul_pi_pow`: rational
  representation $(-1)^{k/2 + 1} 2^k B_k / k!$ of $2\zeta(k)/\pi^k$ for even $k \ge 4$.
- `wCoeff`, `wCoeff_eq_of_four_mul_add_six_mul`, `wCoeff_eq_zero_of_not_exists`,
  `eisensteinG_eq_sum_wCoeff`, `eq_wCoeff_of_eisensteinG_eq_sum`,
  `wCoeff_of_eisensteinG_eq_sum_mul`: rational coefficients $w(a, k)$ in
  $G_k = \sum_{4a + 6b = k} w(a, k) G_4^a G_6^b$, uniqueness, and quadratic convolution identity.
- `wCoeff_four`, `wCoeff_six`, `wCoeff_eight`, `wCoeff_ten`, `wCoeff_twelve`,
  `ratEisensteinRepr_E_twelve_mul`: low-weight evaluations and the weight-$12 D$ bridge to
  `ratEisensteinRepr`.
- `lambda`, `mu`, `WCoeff`: target minimal valuation $\lambda(k)$, minimal-$G_6$ exponent
  $\mu(k)$, and $G_6$-indexed coefficient $W_{k, b}$.

## Source correspondence

- `EisenRecCoefv3.tex`:
  - Section 1 (lines 65–66): $G_k = \sum_{4a + 6b = k} w(a, k) G_4^a G_6^b$.
  - Section 2 (lines 123–124): convolution extraction of $w(a, k)$ from quadratic Eisenstein
    identities.
  - Section 4 (lines 323–337): $\lambda(k)$, $\mu(k)$, and $W_{k, b} := w((k - 6b)/4, k)$.
  - Section 5 (lines 415–417): conversion between $w(3a, 12D)$ and the $E_4^{3a} E_6^{2(D - a)}$
    coefficients of $E_{12D}$.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2605_09738

open UpperHalfPlane EisensteinSeries _root_.ModularForm
open scoped MatrixGroups ModularForm Papers.arxiv_2605_09738

/-! ### 1. Euler Ratio $2\zeta(k) / \pi^k \in \mathbb{Q}^\times$ -/

/-- The rational number $(-1)^{k / 2 + 1} 2^k B_k / k!$, equal for even $k \ge 4$ to
$2\zeta(k) / \pi^k$. -/
def twoZetaDivPiPow (k : ℕ) : ℚ :=
  (-1 : ℚ) ^ (k / 2 + 1) * ((2 : ℚ) ^ k * bernoulli k / (k.factorial : ℚ))

theorem twoZetaDivPiPow_def (k : ℕ) :
    twoZetaDivPiPow k =
      (-1 : ℚ) ^ (k / 2 + 1) * ((2 : ℚ) ^ k * bernoulli k / (k.factorial : ℚ)) := by
  rw [twoZetaDivPiPow]

private lemma bernoulli_ne_zero_of_even_pos {k : ℕ} (hk : Even k) (hk0 : 0 < k) :
    bernoulli k ≠ 0 := by
  rcases hk with ⟨m, rfl⟩
  have hm : 0 < m := by omega
  intro h0
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd : 2 ∣ (bernoulli (2 * m)).den := Bernoulli.dvd_den_bernoulli hm (one_dvd _)
  rw [show m + m = 2 * m by ring] at h0
  rw [h0, Rat.den_zero] at hdvd
  omega

/-- `twoZetaDivPiPow k` is nonzero for every even $k \ge 4$. -/
theorem twoZetaDivPiPow_ne_zero {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) :
    twoZetaDivPiPow k ≠ 0 := by
  rw [twoZetaDivPiPow_def]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
      (bernoulli_ne_zero_of_even_pos hk (by omega)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))

/-- Euler's zeta value identity: for even $k \ge 4$,
`((twoZetaDivPiPow k : ℚ) : ℂ) * π ^ k = 2 * riemannZeta k`. -/
theorem coe_twoZetaDivPiPow_mul_pi_pow {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) :
    ((twoZetaDivPiPow k : ℚ) : ℂ) * (Real.pi : ℂ) ^ k = 2 * riemannZeta k := by
  rcases hk with ⟨m, rfl⟩
  have hm : m ≠ 0 := by omega
  have hzeta := riemannZeta_two_mul_nat hm
  have hdiv : (2 * m) / 2 = m := Nat.mul_div_right m two_pos
  have hpow2 : (2 : ℂ) * (2 : ℂ) ^ (2 * m - 1) = (2 : ℂ) ^ (2 * m) := by
    rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
  have hfac : (((2 * m).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [show m + m = 2 * m by ring, twoZetaDivPiPow_def, hdiv]
  push_cast
  rw [hzeta]
  field_simp [hfac]
  rw [← hpow2]; ring

/-- At weight $4$, `twoZetaDivPiPow 4 = 1 / 45`. -/
theorem twoZetaDivPiPow_four : twoZetaDivPiPow 4 = 1 / 45 := by
  have h : ((twoZetaDivPiPow 4 : ℚ) : ℂ) * (Real.pi : ℂ) ^ 4 =
      ((1 / 45 : ℚ) : ℂ) * (Real.pi : ℂ) ^ 4 := by
    rw [coe_twoZetaDivPiPow_mul_pi_pow ⟨2, rfl⟩ (by decide),
      show ((4 : ℕ) : ℂ) = 4 by norm_num, riemannZeta_four]
    push_cast; ring
  have hpi : (Real.pi : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact Rat.cast_injective (mul_right_cancel₀ hpi h)

/-- At weight $6$, `twoZetaDivPiPow 6 = 2 / 945`. -/
theorem twoZetaDivPiPow_six : twoZetaDivPiPow 6 = 2 / 945 := by
  have h : ((twoZetaDivPiPow 6 : ℚ) : ℂ) * (Real.pi : ℂ) ^ 6 =
      ((2 / 945 : ℚ) : ℂ) * (Real.pi : ℂ) ^ 6 := by
    rw [coe_twoZetaDivPiPow_mul_pi_pow ⟨3, rfl⟩ (by decide)]
    have h6 : 2 * riemannZeta 6 * E₆ UpperHalfPlane.ρ =
        (2 * (Real.pi : ℂ) ^ 6 / 945) * E₆ UpperHalfPlane.ρ := by
      rw [show (6 : ℂ) = ((6 : ℕ) : ℂ) by norm_num,
        ← _root_.ModularForm.coe_eisensteinG (by decide : 3 ≤ 6),
        _root_.ModularForm.eisensteinG_six_apply]
    have hE6 : E₆ UpperHalfPlane.ρ ≠ 0 := TauCeti.ModularForm.E₆_ρ_ne_zero
    have hz6 := mul_right_cancel₀ hE6 h6
    rw [show ((6 : ℕ) : ℂ) = 6 by norm_num]
    push_cast; linear_combination hz6
  have hpi : (Real.pi : ℂ) ^ 6 ≠ 0 := pow_ne_zero 6 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact Rat.cast_injective (mul_right_cancel₀ hpi h)

/-- At weight $12 D$ ($D \ge 1$), `twoZetaDivPiPow (12 * D)` and
`ModularForm.piPowDivZetaTwelve D / 2` are multiplicative inverses. -/
theorem twoZetaDivPiPow_twelve_mul_mul_piPowDivZetaTwelve {D : ℕ} (hD : 1 ≤ D) :
    twoZetaDivPiPow (12 * D) * ModularForm.piPowDivZetaTwelve D = 2 := by
  have h1 := coe_twoZetaDivPiPow_mul_pi_pow (k := 12 * D) ⟨6 * D, by ring⟩ (by omega)
  push_cast at h1
  have h2 := ModularForm.coe_piPowDivZetaTwelve hD
  have hpi : (Real.pi : ℂ) ^ (12 * D) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hz : riemannZeta (12 * D) ≠ 0 := by
    refine riemannZeta_ne_zero_of_one_lt_re ?_
    norm_num
    exact_mod_cast (show 1 < 12 * D by omega)
  have hc : (((twoZetaDivPiPow (12 * D) * ModularForm.piPowDivZetaTwelve D : ℚ) : ℂ)) =
      ((2 : ℚ) : ℂ) := by
    push_cast
    rw [h2]
    calc ((twoZetaDivPiPow (12 * D) : ℚ) : ℂ) * ((Real.pi : ℂ) ^ (12 * D) / riemannZeta (12 * D))
      _ = (((twoZetaDivPiPow (12 * D) : ℚ) : ℂ) * (Real.pi : ℂ) ^ (12 * D)) /
            riemannZeta (12 * D) := by ring
      _ = (2 * riemannZeta (12 * D)) / riemannZeta (12 * D) := by rw [h1]
      _ = 2 := mul_div_cancel_right₀ 2 hz
  exact Rat.cast_injective hc

/-! ### 2. Rational Expansion Coefficients $w(a, k)$ -/

/-- The unique rational coefficient $w(a, k) \in \mathbb{Q}$ of $G_4^a G_6^b$ ($b = (k - 4a)/6$)
when $G_k$ ($k \ge 4$ even) is expanded in the monomial basis $\{G_4^a G_6^b\}_{4a + 6b = k}$,
and $0$ when no $b \in \mathbb{N}$ satisfies $4a + 6b = k$. -/
def wCoeff (a k : ℕ) : ℚ :=
  if h : 4 ≤ k ∧ 4 * a ≤ k ∧ 6 ∣ k - 4 * a then
    let b := (k - 4 * a) / 6
    have hab : (a, b) ∈ _root_.ModularForm.monomialBasisFinset k :=
      _root_.ModularForm.mem_monomialBasisFinset_iff.mpr (by omega)
    twoZetaDivPiPow k * ((45 : ℚ) ^ a * (945 : ℚ) ^ b / (2 : ℚ) ^ b) *
      ModularForm.ratEisensteinRepr k ⟨(a, b), hab⟩
        ⟨_root_.ModularForm.E (by omega),
          ModularForm.E_mem_ratModularForms (by omega) ⟨k / 2, by omega⟩⟩
  else 0

/-- Explicit formula for `wCoeff a k` when $k \ge 4$ and $4a + 6b = k$. -/
theorem wCoeff_eq_of_four_mul_add_six_mul {a b k : ℕ} (hk4 : 4 ≤ k) (hab : 4 * a + 6 * b = k) :
    wCoeff a k =
      twoZetaDivPiPow k * ((45 : ℚ) ^ a * (945 : ℚ) ^ b / (2 : ℚ) ^ b) *
        ModularForm.ratEisensteinRepr k
          ⟨(a, b), _root_.ModularForm.mem_monomialBasisFinset_iff.mpr hab⟩
          ⟨_root_.ModularForm.E (by omega),
            ModularForm.E_mem_ratModularForms (by omega) ⟨k / 2, by omega⟩⟩ := by
  have hcond : 4 ≤ k ∧ 4 * a ≤ k ∧ 6 ∣ k - 4 * a := ⟨hk4, by omega, ⟨b, by omega⟩⟩
  rw [wCoeff]
  split_ifs
  have hb : (k - 4 * a) / 6 = b := by omega
  simp only [hb]

/-- When no $b \in \mathbb{N}$ satisfies $4a + 6b = k$, `wCoeff a k = 0`. -/
theorem wCoeff_eq_zero_of_not_exists {a k : ℕ} (h : ¬ ∃ b : ℕ, 4 * a + 6 * b = k) :
    wCoeff a k = 0 := by
  rw [wCoeff]
  split_ifs with hc
  · rcases hc with ⟨_, _, ⟨b, hb⟩⟩
    exact absurd ⟨b, by omega⟩ h
  · rfl

private lemma eisensteinG_four_pow_mul_six_pow (a b : ℕ) (τ : ℍ) :
    _root_.ModularForm.eisensteinG (by decide : 3 ≤ 4) τ ^ a *
        _root_.ModularForm.eisensteinG (by decide : 3 ≤ 6) τ ^ b =
      ((Real.pi : ℂ) ^ (4 * a + 6 * b) *
        ((((2 : ℚ) ^ b / ((45 : ℚ) ^ a * (945 : ℚ) ^ b) : ℚ) : ℂ))) *
        (E₄ τ ^ a * E₆ τ ^ b) := by
  rw [_root_.ModularForm.eisensteinG_four_apply, _root_.ModularForm.eisensteinG_six_apply,
    mul_pow, mul_pow, div_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]
  push_cast
  ring

/-- **Polynomial expansion of $G_k$ in $G_4$ and $G_6$**: for every even $k \ge 4$ and
$\tau \in \mathbb{H}$,
$G_k(\tau) = \sum_{4a + 6b = k} w(a, k)\,G_4(\tau)^a G_6(\tau)^b$. -/
theorem eisensteinG_eq_sum_wCoeff {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (τ : ℍ) :
    _root_.ModularForm.eisensteinG (by omega : 3 ≤ k) τ =
      ∑ ab ∈ _root_.ModularForm.monomialBasisFinset k,
        ((wCoeff ab.1 k : ℚ) : ℂ) *
          _root_.ModularForm.eisensteinG (by decide : 3 ≤ 4) τ ^ ab.1 *
          _root_.ModularForm.eisensteinG (by decide : 3 ≤ 6) τ ^ ab.2 := by
  let fE : ModularForm.ratModularForms k :=
    ⟨_root_.ModularForm.E (by omega), ModularForm.E_mem_ratModularForms (by omega) hk⟩
  have hE := _root_.ModularForm.eisensteinBasis_repr_sum_apply k fE.1 τ
  rw [_root_.ModularForm.coe_eisensteinG, ← coe_twoZetaDivPiPow_mul_pi_pow hk hk4, hE,
    Finset.mul_sum, ← Finset.sum_attach (_root_.ModularForm.monomialBasisFinset k)]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  have hab := _root_.ModularForm.mem_monomialBasisFinset_iff.mp ab.2
  have hab_sub :
      (⟨(ab.1.1, ab.1.2), _root_.ModularForm.mem_monomialBasisFinset_iff.mpr hab⟩ :
        _root_.ModularForm.monomialBasisFinset k) = ab :=
    Subtype.ext (Prod.ext rfl rfl)
  rw [mul_assoc (((wCoeff ab.1.1 k : ℚ) : ℂ)), eisensteinG_four_pow_mul_six_pow, hab,
    wCoeff_eq_of_four_mul_add_six_mul hk4 hab, hab_sub, ← ModularForm.ratCast_ratEisensteinRepr]
  dsimp only [fE]
  have h45 : ((45 : ℚ) : ℂ) ^ ab.1.1 ≠ 0 := pow_ne_zero _ (by norm_num)
  have h945 : ((945 : ℚ) : ℂ) ^ ab.1.2 ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : ((2 : ℚ) : ℂ) ^ ab.1.2 ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  field_simp [h45, h945, h2]

/-- **Uniqueness of the $w(a, k)$ coefficients**: any representation
$G_k(\tau) = \sum_{4a + 6b = k} c(a, b) G_4(\tau)^a G_6(\tau)^b$ on $\mathbb{H}$ has
$c(a, b) = w(a, k)$ for every $(a, b)$ with $4a + 6b = k$. -/
theorem eq_wCoeff_of_eisensteinG_eq_sum {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    (c : ℕ × ℕ → ℂ)
    (hc : ∀ τ : ℍ, _root_.ModularForm.eisensteinG (by omega : 3 ≤ k) τ =
      ∑ ab ∈ _root_.ModularForm.monomialBasisFinset k,
        c ab * _root_.ModularForm.eisensteinG (by decide : 3 ≤ 4) τ ^ ab.1 *
          _root_.ModularForm.eisensteinG (by decide : 3 ≤ 6) τ ^ ab.2)
    {a b : ℕ} (hab : 4 * a + 6 * b = k) :
    c (a, b) = ((wCoeff a k : ℚ) : ℂ) := by
  have hab_mem : (a, b) ∈ _root_.ModularForm.monomialBasisFinset k :=
    _root_.ModularForm.mem_monomialBasisFinset_iff.mpr hab
  let c' : _root_.ModularForm.monomialBasisFinset k → ℂ := fun u ↦
    (c u.1 - ((wCoeff u.1.1 k : ℚ) : ℂ)) *
      ((Real.pi : ℂ) ^ k *
        ((((2 : ℚ) ^ u.1.2 / ((45 : ℚ) ^ u.1.1 * (945 : ℚ) ^ u.1.2) : ℚ) : ℂ)))
  have hlin : ∑ u : _root_.ModularForm.monomialBasisFinset k,
      c' u • _root_.ModularForm.eisensteinBasis k u = 0 := by
    ext τ
    simp only [sum_apply, smul_apply, smul_eq_mul, _root_.ModularForm.coe_eisensteinBasis_apply,
      ModularForm.mcast_apply, _root_.ModularForm.coe_eisensteinMonomial, zero_apply]
    have hdiff : (∑ u ∈ (_root_.ModularForm.monomialBasisFinset k).attach,
        (c u.1 - ((wCoeff u.1.1 k : ℚ) : ℂ)) *
          (_root_.ModularForm.eisensteinG (by decide : 3 ≤ 4) τ ^ u.1.1 *
            _root_.ModularForm.eisensteinG (by decide : 3 ≤ 6) τ ^ u.1.2)) = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← mul_assoc]
      rw [Finset.sum_attach (_root_.ModularForm.monomialBasisFinset k)
          (fun ab ↦ c ab * _root_.ModularForm.eisensteinG (by decide : 3 ≤ 4) τ ^ ab.1 *
            _root_.ModularForm.eisensteinG (by decide : 3 ≤ 6) τ ^ ab.2),
        Finset.sum_attach (_root_.ModularForm.monomialBasisFinset k)
          (fun ab ↦ ((wCoeff ab.1 k : ℚ) : ℂ) *
            _root_.ModularForm.eisensteinG (by decide : 3 ≤ 4) τ ^ ab.1 *
            _root_.ModularForm.eisensteinG (by decide : 3 ≤ 6) τ ^ ab.2),
        ← hc τ, ← eisensteinG_eq_sum_wCoeff hk hk4 τ, sub_self]
    rw [← hdiff]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hu := _root_.ModularForm.mem_monomialBasisFinset_iff.mp u.2
    rw [eisensteinG_four_pow_mul_six_pow, hu]
    dsimp only [c']
    ring
  have h0 := Fintype.linearIndependent_iff.mp
    (_root_.ModularForm.eisensteinBasis k).linearIndependent c' hlin ⟨(a, b), hab_mem⟩
  dsimp only [c'] at h0
  have hpi : (Real.pi : ℂ) ^ k ≠ 0 :=
    pow_ne_zero k (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hrat_q : ((2 : ℚ) ^ b / ((45 : ℚ) ^ a * (945 : ℚ) ^ b)) ≠ 0 :=
    div_ne_zero (pow_ne_zero b two_ne_zero)
      (mul_ne_zero (pow_ne_zero a (by norm_num)) (pow_ne_zero b (by norm_num)))
  have hrat : ((((2 : ℚ) ^ b / ((45 : ℚ) ^ a * (945 : ℚ) ^ b) : ℚ) : ℂ)) ≠ 0 :=
    Rat.cast_ne_zero.mpr hrat_q
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (mul_ne_zero hpi hrat))

/-- **Quadratic recurrence convolution formula for $w(a, k)$**: whenever $G_k$ ($k \ge 4$ even) is a
$\mathbb{Q}$-linear combination $\sum_{i \in s} d_i G_{A_i} G_{B_i}$ with $A_i + B_i = k$ and
$A_i, B_i \ge 4$ even, every $w(a, k)$ ($4a + 6b = k$) expands as the convolution sum over
$a_1 + a_2 = a$, $b_1 + b_2 = b$. -/
theorem wCoeff_of_eisensteinG_eq_sum_mul {ι : Type*} (s : Finset ι) {k : ℕ}
    (hk : Even k) (hk4 : 4 ≤ k)
    (d : ι → ℚ) (A B : ι → ℕ)
    (hA_even : ∀ i ∈ s, Even (A i)) (hA_four : ∀ i ∈ s, 4 ≤ A i)
    (hB_even : ∀ i ∈ s, Even (B i)) (hB_four : ∀ i ∈ s, 4 ≤ B i)
    (hAB : ∀ i ∈ s, A i + B i = k)
    (hrec : ∀ τ : ℍ, _root_.ModularForm.eisensteinG (by omega : 3 ≤ k) τ =
      ∑ i ∈ s.attach, ((d i.1 : ℚ) : ℂ) *
        _root_.ModularForm.eisensteinG (by have := hA_four i.1 i.2; omega : 3 ≤ A i.1) τ *
        _root_.ModularForm.eisensteinG (by have := hB_four i.1 i.2; omega : 3 ≤ B i.1) τ)
    {a b : ℕ} (hab : 4 * a + 6 * b = k) :
    wCoeff a k = ∑ i ∈ s, d i *
      ∑ uv ∈ _root_.ModularForm.monomialBasisFinset (A i) ×ˢ
          _root_.ModularForm.monomialBasisFinset (B i),
        if uv.1.1 + uv.2.1 = a ∧ uv.1.2 + uv.2.2 = b then
          wCoeff uv.1.1 (A i) * wCoeff uv.2.1 (B i)
        else 0 := by
  classical
  let c : ℕ × ℕ → ℂ := fun ab ↦
    ((∑ i ∈ s, d i *
      ∑ uv ∈ _root_.ModularForm.monomialBasisFinset (A i) ×ˢ
          _root_.ModularForm.monomialBasisFinset (B i),
        if uv.1.1 + uv.2.1 = ab.1 ∧ uv.1.2 + uv.2.2 = ab.2 then
          wCoeff uv.1.1 (A i) * wCoeff uv.2.1 (B i)
        else 0 : ℚ) : ℂ)
  have hc : ∀ τ : ℍ, _root_.ModularForm.eisensteinG (by omega : 3 ≤ k) τ =
      ∑ ab ∈ _root_.ModularForm.monomialBasisFinset k,
        c ab * _root_.ModularForm.eisensteinG (by decide : 3 ≤ 4) τ ^ ab.1 *
          _root_.ModularForm.eisensteinG (by decide : 3 ≤ 6) τ ^ ab.2 := by
    intro τ
    rw [hrec τ]
    let G4 := _root_.ModularForm.eisensteinG (by decide : 3 ≤ 4) τ
    let G6 := _root_.ModularForm.eisensteinG (by decide : 3 ≤ 6) τ
    have hterm : ∀ i : {x // x ∈ s},
        ((d i.1 : ℚ) : ℂ) *
          _root_.ModularForm.eisensteinG (by have := hA_four i.1 i.2; omega : 3 ≤ A i.1) τ *
          _root_.ModularForm.eisensteinG (by have := hB_four i.1 i.2; omega : 3 ≤ B i.1) τ =
        ∑ ab ∈ _root_.ModularForm.monomialBasisFinset k,
          (((d i.1 *
            ∑ uv ∈ _root_.ModularForm.monomialBasisFinset (A i.1) ×ˢ
                _root_.ModularForm.monomialBasisFinset (B i.1),
              if uv.1.1 + uv.2.1 = ab.1 ∧ uv.1.2 + uv.2.2 = ab.2 then
                wCoeff uv.1.1 (A i.1) * wCoeff uv.2.1 (B i.1)
              else 0 : ℚ) : ℚ) : ℂ) * G4 ^ ab.1 * G6 ^ ab.2 := by
      intro i
      rw [eisensteinG_eq_sum_wCoeff (hA_even i.1 i.2) (hA_four i.1 i.2) τ,
        eisensteinG_eq_sum_wCoeff (hB_even i.1 i.2) (hB_four i.1 i.2) τ,
        mul_assoc, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have hfib : (∑ uv ∈ _root_.ModularForm.monomialBasisFinset (A i.1) ×ˢ
            _root_.ModularForm.monomialBasisFinset (B i.1),
          ((d i.1 : ℚ) : ℂ) *
            (((wCoeff uv.1.1 (A i.1) : ℚ) : ℂ) * G4 ^ uv.1.1 * G6 ^ uv.1.2 *
              (((wCoeff uv.2.1 (B i.1) : ℚ) : ℂ) * G4 ^ uv.2.1 * G6 ^ uv.2.2))) =
        ∑ ab ∈ _root_.ModularForm.monomialBasisFinset k,
          ∑ uv ∈ (_root_.ModularForm.monomialBasisFinset (A i.1) ×ˢ
              _root_.ModularForm.monomialBasisFinset (B i.1)).filter
            (fun uv ↦ (uv.1.1 + uv.2.1, uv.1.2 + uv.2.2) = ab),
          ((d i.1 : ℚ) : ℂ) *
            (((wCoeff uv.1.1 (A i.1) : ℚ) : ℂ) * G4 ^ uv.1.1 * G6 ^ uv.1.2 *
              (((wCoeff uv.2.1 (B i.1) : ℚ) : ℂ) * G4 ^ uv.2.1 * G6 ^ uv.2.2)) := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun uv huv ↦ ?_) _
        rw [Finset.mem_product] at huv
        have h1 := _root_.ModularForm.mem_monomialBasisFinset_iff.mp huv.1
        have h2 := _root_.ModularForm.mem_monomialBasisFinset_iff.mp huv.2
        have h3 := hAB i.1 i.2
        exact _root_.ModularForm.mem_monomialBasisFinset_iff.mpr (by dsimp only; omega)
      rw [hfib]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [Finset.sum_filter]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun uv _ ↦ ?_
      simp only [Prod.ext_iff]
      split_ifs with huv_eq
      · obtain ⟨ha_eq, hb_eq⟩ := huv_eq
        rw [← ha_eq, ← hb_eq, pow_add, pow_add]
        push_cast; ring
      · simp
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [Finset.sum_attach s (fun i ↦
      (((d i * ∑ uv ∈ _root_.ModularForm.monomialBasisFinset (A i) ×ˢ
          _root_.ModularForm.monomialBasisFinset (B i),
        if uv.1.1 + uv.2.1 = ab.1 ∧ uv.1.2 + uv.2.2 = ab.2 then
          wCoeff uv.1.1 (A i) * wCoeff uv.2.1 (B i)
        else 0 : ℚ) : ℚ) : ℂ) * G4 ^ ab.1 * G6 ^ ab.2)]
    dsimp only [c, G4, G6]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
  have heq := eq_wCoeff_of_eisensteinG_eq_sum hk hk4 c hc hab
  exact Rat.cast_injective heq.symm

/-! ### 3. Low-Weight Values and Weight-$12 D$ Bridge -/

/-- At weight $4$, $w(1, 4) = 1$. -/
theorem wCoeff_four : wCoeff 1 4 = 1 := by
  have hc : ∀ τ : ℍ, _root_.ModularForm.eisensteinG (by decide : 3 ≤ 4) τ =
      ∑ ab ∈ _root_.ModularForm.monomialBasisFinset 4,
        ((if ab = (1, 0) then 1 else 0 : ℚ) : ℂ) *
          _root_.ModularForm.eisensteinG (by decide : 3 ≤ 4) τ ^ ab.1 *
          _root_.ModularForm.eisensteinG (by decide : 3 ≤ 6) τ ^ ab.2 := by
    intro τ
    have h4 : _root_.ModularForm.monomialBasisFinset 4 = {(1, 0)} := by
      ext ⟨a, b⟩; simp only [_root_.ModularForm.mem_monomialBasisFinset_iff, Finset.mem_singleton,
        Prod.mk.injEq]; omega
    rw [h4, Finset.sum_singleton]; simp
  have hu :=
    eq_wCoeff_of_eisensteinG_eq_sum ⟨2, rfl⟩ (by decide) _ hc (a := 1) (b := 0) (by decide)
  exact Rat.cast_injective (hu.symm.trans (by simp))

/-- At weight $6$, $w(0, 6) = 1$. -/
theorem wCoeff_six : wCoeff 0 6 = 1 := by
  have hc : ∀ τ : ℍ, _root_.ModularForm.eisensteinG (by decide : 3 ≤ 6) τ =
      ∑ ab ∈ _root_.ModularForm.monomialBasisFinset 6,
        ((if ab = (0, 1) then 1 else 0 : ℚ) : ℂ) *
          _root_.ModularForm.eisensteinG (by decide : 3 ≤ 4) τ ^ ab.1 *
          _root_.ModularForm.eisensteinG (by decide : 3 ≤ 6) τ ^ ab.2 := by
    intro τ
    have h6 : _root_.ModularForm.monomialBasisFinset 6 = {(0, 1)} := by
      ext ⟨a, b⟩; simp only [_root_.ModularForm.mem_monomialBasisFinset_iff, Finset.mem_singleton,
        Prod.mk.injEq]; omega
    rw [h6, Finset.sum_singleton]; simp
  have hu :=
    eq_wCoeff_of_eisensteinG_eq_sum ⟨3, rfl⟩ (by decide) _ hc (a := 0) (b := 1) (by decide)
  exact Rat.cast_injective (hu.symm.trans (by simp))

/-- At weight $8$, $w(2, 8) = 3 / 7$. -/
theorem wCoeff_eight : wCoeff 2 8 = 3 / 7 := by
  have hc : ∀ τ : ℍ, _root_.ModularForm.eisensteinG (by decide : 3 ≤ 8) τ =
      ∑ ab ∈ _root_.ModularForm.monomialBasisFinset 8,
        ((if ab = (2, 0) then 3 / 7 else 0 : ℚ) : ℂ) *
          _root_.ModularForm.eisensteinG (by decide : 3 ≤ 4) τ ^ ab.1 *
          _root_.ModularForm.eisensteinG (by decide : 3 ≤ 6) τ ^ ab.2 := by
    intro τ
    have h8 : _root_.ModularForm.monomialBasisFinset 8 = {(2, 0)} := by
      ext ⟨a, b⟩; simp only [_root_.ModularForm.mem_monomialBasisFinset_iff, Finset.mem_singleton,
        Prod.mk.injEq]; omega
    rw [h8, Finset.sum_singleton, _root_.ModularForm.eisensteinG_eight_apply]; simp
  have hu :=
    eq_wCoeff_of_eisensteinG_eq_sum ⟨4, rfl⟩ (by decide) _ hc (a := 2) (b := 0) (by decide)
  exact Rat.cast_injective (hu.symm.trans (by norm_num))

/-- At weight $10$, $w(1, 10) = 5 / 11$. -/
theorem wCoeff_ten : wCoeff 1 10 = 5 / 11 := by
  have hc : ∀ τ : ℍ, _root_.ModularForm.eisensteinG (by decide : 3 ≤ 10) τ =
      ∑ ab ∈ _root_.ModularForm.monomialBasisFinset 10,
        ((if ab = (1, 1) then 5 / 11 else 0 : ℚ) : ℂ) *
          _root_.ModularForm.eisensteinG (by decide : 3 ≤ 4) τ ^ ab.1 *
          _root_.ModularForm.eisensteinG (by decide : 3 ≤ 6) τ ^ ab.2 := by
    intro τ
    have h10 : _root_.ModularForm.monomialBasisFinset 10 = {(1, 1)} := by
      ext ⟨a, b⟩; simp only [_root_.ModularForm.mem_monomialBasisFinset_iff, Finset.mem_singleton,
        Prod.mk.injEq]; omega
    rw [h10, Finset.sum_singleton, _root_.ModularForm.eisensteinG_ten_apply]; simp
  have hu :=
    eq_wCoeff_of_eisensteinG_eq_sum ⟨5, rfl⟩ (by decide) _ hc (a := 1) (b := 1) (by decide)
  exact Rat.cast_injective (hu.symm.trans (by norm_num))

/-- At weight $12$, $w(0, 12) = 25 / 143$ and $w(3, 12) = 18 / 143$. -/
theorem wCoeff_twelve : wCoeff 0 12 = 25 / 143 ∧ wCoeff 3 12 = 18 / 143 := by
  let c : ℕ × ℕ → ℂ := fun ab ↦
    if ab = (3, 0) then ((18 / 143 : ℚ) : ℂ)
    else if ab = (0, 2) then ((25 / 143 : ℚ) : ℂ)
    else 0
  have hc : ∀ τ : ℍ, _root_.ModularForm.eisensteinG (by decide : 3 ≤ 12) τ =
      ∑ ab ∈ _root_.ModularForm.monomialBasisFinset 12,
        c ab * _root_.ModularForm.eisensteinG (by decide : 3 ≤ 4) τ ^ ab.1 *
          _root_.ModularForm.eisensteinG (by decide : 3 ≤ 6) τ ^ ab.2 := by
    intro τ
    have h12 : _root_.ModularForm.monomialBasisFinset 12 =
        ({(3, 0), (0, 2)} : Finset (ℕ × ℕ)) := by
      ext ⟨a, b⟩; simp only [_root_.ModularForm.mem_monomialBasisFinset_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]; omega
    rw [h12, Finset.sum_pair (by decide), _root_.ModularForm.eisensteinG_twelve_apply]
    simp [c]
  have hu0 :=
    eq_wCoeff_of_eisensteinG_eq_sum ⟨6, rfl⟩ (by decide) c hc (a := 0) (b := 2) (by decide)
  have hu3 :=
    eq_wCoeff_of_eisensteinG_eq_sum ⟨6, rfl⟩ (by decide) c hc (a := 3) (b := 0) (by decide)
  refine ⟨Rat.cast_injective (hu0.symm.trans (by norm_num [c])),
    Rat.cast_injective (hu3.symm.trans (by norm_num [c]))⟩

/-- Bridge at weight $k = 12 D$ ($D \ge 1$, $a \le D$): the $(3a, 2(D - a))$-th coordinate of
$E_{12 D}$ in `ModularForm.eisensteinBasis (12 * D)` equals
$\frac{1}{2}\,\mathrm{piPowDivZetaTwelve}(D) \cdot
\frac{2^{2(D - a)}}{45^{3a} 945^{2(D - a)}}\,w(3a, 12D)$. -/
theorem ratEisensteinRepr_E_twelve_mul {D a : ℕ} (hD : 1 ≤ D) (ha : a ≤ D) :
    ModularForm.ratEisensteinRepr (12 * D)
        ⟨(3 * a, 2 * (D - a)),
          _root_.ModularForm.mem_monomialBasisFinset_iff.mpr (by omega)⟩
        ⟨_root_.ModularForm.E (by omega : 3 ≤ 12 * D),
          ModularForm.E_mem_ratModularForms (by omega) ⟨6 * D, by omega⟩⟩ =
      (ModularForm.piPowDivZetaTwelve D / 2) *
        ((2 : ℚ) ^ (2 * (D - a)) / ((45 : ℚ) ^ (3 * a) * (945 : ℚ) ^ (2 * (D - a)))) *
        wCoeff (3 * a) (12 * D) := by
  have hw := wCoeff_eq_of_four_mul_add_six_mul (a := 3 * a) (b := 2 * (D - a)) (k := 12 * D)
    (by omega) (by omega)
  have hinv := twoZetaDivPiPow_twelve_mul_mul_piPowDivZetaTwelve hD
  have h45 : (45 : ℚ) ^ (3 * a) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h945 : (945 : ℚ) ^ (2 * (D - a)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (2 : ℚ) ^ (2 * (D - a)) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h1 : ((2 : ℚ) ^ (2 * (D - a)) / ((45 : ℚ) ^ (3 * a) * (945 : ℚ) ^ (2 * (D - a)))) *
      ((45 : ℚ) ^ (3 * a) * (945 : ℚ) ^ (2 * (D - a)) / (2 : ℚ) ^ (2 * (D - a))) = 1 := by
    field_simp [h45, h945, h2]
  conv_lhs =>
    calc ModularForm.ratEisensteinRepr (12 * D)
            ⟨(3 * a, 2 * (D - a)),
              _root_.ModularForm.mem_monomialBasisFinset_iff.mpr (by omega)⟩
            ⟨_root_.ModularForm.E (by omega : 3 ≤ 12 * D),
              ModularForm.E_mem_ratModularForms (by omega) ⟨6 * D, by omega⟩⟩
      _ = ((twoZetaDivPiPow (12 * D) * ModularForm.piPowDivZetaTwelve D) / 2) *
            (((2 : ℚ) ^ (2 * (D - a)) / ((45 : ℚ) ^ (3 * a) * (945 : ℚ) ^ (2 * (D - a)))) *
              ((45 : ℚ) ^ (3 * a) * (945 : ℚ) ^ (2 * (D - a)) / (2 : ℚ) ^ (2 * (D - a)))) *
            ModularForm.ratEisensteinRepr (12 * D)
              ⟨(3 * a, 2 * (D - a)),
                _root_.ModularForm.mem_monomialBasisFinset_iff.mpr (by omega)⟩
              ⟨_root_.ModularForm.E (by omega : 3 ≤ 12 * D),
                ModularForm.E_mem_ratModularForms (by omega) ⟨6 * D, by omega⟩⟩ := by
          rw [hinv, h1]; norm_num
      _ = (ModularForm.piPowDivZetaTwelve D / 2) *
            ((2 : ℚ) ^ (2 * (D - a)) / ((45 : ℚ) ^ (3 * a) * (945 : ℚ) ^ (2 * (D - a)))) *
            (twoZetaDivPiPow (12 * D) *
              ((45 : ℚ) ^ (3 * a) * (945 : ℚ) ^ (2 * (D - a)) / (2 : ℚ) ^ (2 * (D - a))) *
              ModularForm.ratEisensteinRepr (12 * D)
                ⟨(3 * a, 2 * (D - a)),
                  _root_.ModularForm.mem_monomialBasisFinset_iff.mpr (by omega)⟩
                ⟨_root_.ModularForm.E (by omega : 3 ≤ 12 * D),
                  ModularForm.E_mem_ratModularForms (by omega) ⟨6 * D, by omega⟩⟩) := by
          ring
  rw [← hw]

/-! ### 4. Target Valuation $\lambda(k)$, Exponent $\mu(k)$, and $W_{k, b}$ -/

/-- Minimal $2$-adic valuation target $\lambda(k)$: $0$ if $k$ is a power of $2$, and $s(k) - 2$
otherwise. -/
def lambda (k : ℕ) : ℕ := by
  classical
  exact if IsPowerOfTwo k then 0 else k.popcount - 2

theorem lambda_def (k : ℕ) :
    lambda k = by classical exact if IsPowerOfTwo k then 0 else k.popcount - 2 := by
  classical
  rw [lambda]

@[simp]
theorem lambda_of_isPowerOfTwo {k : ℕ} (hk : IsPowerOfTwo k) : lambda k = 0 := by
  classical
  rw [lambda]
  exact ite_eq_left hk

theorem lambda_of_not_isPowerOfTwo {k : ℕ} (hk : ¬ IsPowerOfTwo k) :
    lambda k = k.popcount - 2 := by
  classical
  rw [lambda]
  exact ite_eq_right hk

/-- Distinguished $G_6$-exponent $\mu(k)$: $0$ if $k$ is a power of $2$, and $2^{v_2(k) - 1}$
otherwise. -/
def mu (k : ℕ) : ℕ := by
  classical
  exact if IsPowerOfTwo k then 0 else 2 ^ (multiplicity 2 k - 1)

theorem mu_def (k : ℕ) :
    mu k = by classical exact if IsPowerOfTwo k then 0 else 2 ^ (multiplicity 2 k - 1) := by
  classical
  rw [mu]

@[simp]
theorem mu_of_isPowerOfTwo {k : ℕ} (hk : IsPowerOfTwo k) : mu k = 0 := by
  classical
  rw [mu]
  exact ite_eq_left hk

theorem mu_of_not_isPowerOfTwo {k : ℕ} (hk : ¬ IsPowerOfTwo k) :
    mu k = 2 ^ (multiplicity 2 k - 1) := by
  classical
  rw [mu]
  exact ite_eq_right hk

/-- The coefficient $W_{k, b} := w((k - 6b)/4, k)$ of $G_4^{(k - 6b)/4} G_6^b$ in $G_k$ whenever
$6b \le k$ and $4 \mid k - 6b$, and $0$ otherwise. -/
def WCoeff (k b : ℕ) : ℚ :=
  if 6 * b ≤ k ∧ 4 ∣ k - 6 * b then wCoeff ((k - 6 * b) / 4) k else 0

theorem WCoeff_def (k b : ℕ) :
    WCoeff k b = if 6 * b ≤ k ∧ 4 ∣ k - 6 * b then wCoeff ((k - 6 * b) / 4) k else 0 := by
  rw [WCoeff]

theorem WCoeff_eq_zero_of_not {k b : ℕ} (h : ¬ (6 * b ≤ k ∧ 4 ∣ k - 6 * b)) :
    WCoeff k b = 0 := by
  rw [WCoeff_def, ite_eq_right h]

theorem WCoeff_eq_wCoeff {a b k : ℕ} (hab : 4 * a + 6 * b = k) :
    WCoeff k b = wCoeff a k := by
  have hcond : 6 * b ≤ k ∧ 4 ∣ k - 6 * b := ⟨by omega, ⟨a, by omega⟩⟩
  rw [WCoeff_def, ite_eq_left hcond, show (k - 6 * b) / 4 = a by omega]

theorem wCoeff_eq_WCoeff {a b k : ℕ} (hab : 4 * a + 6 * b = k) :
    wCoeff a k = WCoeff k b :=
  (WCoeff_eq_wCoeff hab).symm

end Papers.arxiv_2605_09738

end

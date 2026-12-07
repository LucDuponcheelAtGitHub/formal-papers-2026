module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajesh P. Singh, Dinesh Kumar, Jitendra
   Prakash, "Inverses of six classes of permutation polynomials of the form
   $x+γ\mathrm{Tr}_q^{q^2}(h(x))$ over finite fields of even characteristic", arXiv:2601.02919,
   https://arxiv.org/abs/2601.02919. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2601_02919.QuadraticTrace

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Linearized Trace-Basis Permutations and Cubic Monomial Inverses for `arxiv-2601.02919`

This module formalizes Section 2 ("Auxiliary results") of Singh, Kumar, and Prakash
(`arXiv:2601.02919v2`) under standard Lean axioms, together with the $2 \times 2$ Frobenius matrix
row-elimination and coordinate reconstruction API used throughout Section 3:

1. **Scaled relative trace linearity** (`inverse.tex:133`): `isQLinearized_tracePoly_comp_mul`,
   `isQLinearized_tMap`, and `isQLinearized_tInvMap`.
2. **Cubic monomial permutation and inverse** (`inverse.tex:136-141`):
   `coprime_three_two_pow_sub_one_iff_odd`, `cubicInvExp`, `isCompositionalInverse_X_cube`,
   `isCompositionalInverse_X_cube_of_one_lt`, and fixed-subfield root inversion
   `pow_three_eq_iff_eq_pow_of_pow_two_pow_eq`.
3. **Nonvanishing Frobenius determinant** (`\label{lem1}`, `inverse.tex:144-150`):
   `mul_pow_two_pow_add_mul_pow_two_pow_ne_zero` (with $\beta \neq 0$, $\delta \neq 0$),
   `mul_pow_two_pow_add_mul_pow_two_pow_ne_zero_iff`, and `exists_nonproportional_pair`.
4. **Frobenius $2 \times 2$ matrix row elimination** (`inverse.tex:169-203`):
   `frobSystemMatrix`, `frobRowElimMatrix`, `frobRowElimMatrix_mul_frobSystemMatrix`, and
   `eq_of_eval_tracePoly_mul_system`.
5. **Linearized basis map $T(x)$, inverse $T^{-1}(x)$, and trace projections** (`\label{lem2}`,
   `inverse.tex:152-205`; `\label{lem3}`, `inverse.tex:208-229`):
   `eval_tracePoly_mul_inv_comb`, `eval_tracePoly_mul_tInvMap`, `trace_mul_tInvMap`, and
   `isCompositionalInverse_tMap_tInvMap`.

## Main declarations

* `Papers.arxiv_2601_02919.isCompositionalInverse_X_cube`: $x^3$ permutes $\mathbb{F}_{2^m}$ for
  odd $m$, with compositional inverse $x^t$ whenever $0 < t$ and $3t \equiv 1 \pmod{2^m - 1}$.
* `Papers.arxiv_2601_02919.mul_pow_two_pow_add_mul_pow_two_pow_ne_zero`:
  $\beta\delta^q + \delta\beta^q \neq 0$ for nonzero $\beta, \delta \in L$ not proportional over
  $K$.
* `Papers.arxiv_2601_02919.isCompositionalInverse_tMap_tInvMap`: $T(x)$ permutes $L$ with
  compositional inverse $T^{-1}(x)$.
* `Papers.arxiv_2601_02919.eval_tracePoly_mul_tInvMap` and
  `Papers.arxiv_2601_02919.trace_mul_tInvMap`:
  $\mathrm{Tr}(\beta T^{-1}(x)) = \mathrm{Tr}((1 + \alpha)x)$ and
  $\mathrm{Tr}(\delta T^{-1}(x)) = \mathrm{Tr}(x)$.

## Source correspondence

* `inverse.tex` (`arXiv:2601.02919v2`):
  * Section 2 opening (`inverse.tex:133`): `isQLinearized_tracePoly_comp_mul`,
    `surjective_eval_tracePoly_mul`, `eval_tracePoly_pow_two_pow_self`.
  * Section 2 first lemma (`inverse.tex:136-141`): `isCompositionalInverse_X_cube`,
    `isCompositionalInverse_X_cube_of_one_lt`.
  * Section 2 `\label{lem1}` (`inverse.tex:144-150`):
    `mul_pow_two_pow_add_mul_pow_two_pow_ne_zero`.
  * Section 2 `\label{lem2}` (`inverse.tex:152-205`): `isCompositionalInverse_tMap_tInvMap`.
  * Section 2 `\label{lem3}` (`inverse.tex:208-229`): `eval_tracePoly_mul_tInvMap`,
    `trace_mul_tInvMap`.

## Formalization Notes

* `inverse.tex:144-150`: the literal statement omits $\beta \neq 0$ and
  $\delta \neq 0$ (which are stated in `\label{lem2}` at `inverse.tex:153` and used in the proof at
  `inverse.tex:148-149` when forming $\beta\delta^{-1} \in \mathbb{F}_q^*$). Without $\beta \neq 0$
  and $\delta \neq 0$, $(\beta, \delta) = (0, 1)$ satisfies $\beta \neq c\delta$ for all
  $c \in \mathbb{F}_q^*$ while $\beta\delta^q + \delta\beta^q = 0$.
* `inverse.tex:136-138`: the displayed statement writes $3t \equiv 1 \pmod{2^m - 1}$ without
  specifying $t > 0$ (which is stated in the proofs at `inverse.tex:537` and `inverse.tex:701` and
  follows automatically for $m > 1$, whereas at $m = 1$, $2^1 - 1 = 1$ admits $t = 0$ where
  $X^0 = 1$ is constant); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_02919

open Polynomial

/-! ### 1. Linearized Polynomial Structure of Scaled Relative Trace -/

section Linearized

variable {L : Type*} [Field L]

/-- For any `α : L`, the scaled trace polynomial `(tracePoly L (2 ^ m)).comp (C α * X)` is
`2 ^ m`-linearized. -/
theorem isQLinearized_tracePoly_comp_mul (m : ℕ) (α : L) :
    ((tracePoly L (2 ^ m)).comp (C α * X)).IsQLinearized (2 ^ m) := by
  have heq :
      (tracePoly L (2 ^ m)).comp (C α * X) =
        C α * X + C (α ^ (2 ^ m)) * X ^ (2 ^ m) ^ 1 := by
    rw [tracePoly_def, add_comp, pow_comp, X_comp, mul_pow, ← C_pow, pow_one]
  rw [heq]
  exact (Polynomial.IsQLinearized.C_mul_X (2 ^ m) α).add
    (Polynomial.IsQLinearized.C_mul_X_pow (2 ^ m) 1 (α ^ (2 ^ m)))

/-- `tMap (2 ^ m) α β δ` is `2 ^ m`-linearized. -/
theorem isQLinearized_tMap (m : ℕ) (α β δ : L) :
    (tMap (2 ^ m) α β δ).IsQLinearized (2 ^ m) := by
  rw [tMap_def]
  exact (isQLinearized_tracePoly_comp_mul m β).add
    ((isQLinearized_tracePoly_comp_mul m δ).C_mul α)

/-- `tInvMap (2 ^ m) α β δ` is `2 ^ m`-linearized. -/
theorem isQLinearized_tInvMap (m : ℕ) (α β δ : L) :
    (tInvMap (2 ^ m) α β δ).IsQLinearized (2 ^ m) := by
  rw [tInvMap_def]
  refine Polynomial.IsQLinearized.C_mul ?_ _
  exact ((isQLinearized_tracePoly_comp_mul m (1 + α)).C_mul (δ ^ (2 ^ m))).add
    (isQLinearized_tracePoly.C_mul (β ^ (2 ^ m)))

end Linearized

/-! ### 2. Cubic Monomial Permutation and Modular Inverse Exponent -/

/-- Canonical positive modular inverse `(2 * 2 ^ m - 1) / 3` of `3` modulo `2 ^ m - 1` for odd
`m`. -/
def cubicInvExp (m : ℕ) : ℕ :=
  (2 * 2 ^ m - 1) / 3

theorem cubicInvExp_def (m : ℕ) : cubicInvExp m = (2 * 2 ^ m - 1) / 3 := by
  rfl

/-- For `0 < m`, `cubicInvExp m` is positive. -/
theorem cubicInvExp_pos {m : ℕ} (hm : 0 < m) : 0 < cubicInvExp m := by
  rw [cubicInvExp_def]
  have hge : 2 ≤ 2 ^ m := Nat.le_self_pow hm.ne' 2
  omega

/-- For odd `m`, `3 * cubicInvExp m = 2 * 2 ^ m - 1` and `3 * cubicInvExp m ≡ 1 [MOD 2 ^ m - 1]`.
-/
theorem three_mul_cubicInvExp_modEq_one {m : ℕ} (hm : Odd m) :
    3 * cubicInvExp m ≡ 1 [MOD 2 ^ m - 1] := by
  rcases hm with ⟨k, rfl⟩
  have hmod : 2 * 2 ^ (2 * k + 1) ≡ 1 [MOD 3] := by
    have h4 : (4 : ℕ) ^ (k + 1) ≡ 1 [MOD 3] := by
      simpa using (Nat.ModEq.pow (k + 1) (show 4 ≡ 1 [MOD 3] by decide))
    have hpow : 2 * 2 ^ (2 * k + 1) = 4 ^ (k + 1) := by
      rw [pow_add, pow_mul, pow_one, pow_succ]
      norm_num
      ring
    rwa [hpow]
  have hpow_ge : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
  have hge1 : 1 ≤ 2 * 2 ^ (2 * k + 1) := by omega
  have hdvd : 3 ∣ 2 * 2 ^ (2 * k + 1) - 1 := (Nat.modEq_iff_dvd' hge1).mp hmod.symm
  have hmul : 3 * cubicInvExp (2 * k + 1) = 2 * 2 ^ (2 * k + 1) - 1 := by
    rw [cubicInvExp_def]
    exact Nat.mul_div_cancel' hdvd
  have hrew : 2 * 2 ^ (2 * k + 1) - 1 = 1 + (2 ^ (2 * k + 1) - 1) * 2 := by omega
  rw [hmul, hrew]
  exact Nat.modEq_iff_dvd.mpr ⟨-2, by push_cast; ring⟩

/-- For `0 < m`, `Nat.Coprime 3 (2 ^ m - 1)` holds if and only if `Odd m`. -/
theorem coprime_three_two_pow_sub_one_iff_odd {m : ℕ} (hm0 : 0 < m) :
    Nat.Coprime 3 (2 ^ m - 1) ↔ Odd m := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hodd
  · constructor
    · intro hndvd
      exfalso
      apply hndvd
      have h4 : (4 : ℕ) ^ k ≡ 1 [MOD 3] := by
        simpa using (Nat.ModEq.pow k (show 4 ≡ 1 [MOD 3] by decide))
      have h2m : 2 ^ (k + k) = 4 ^ k := by
        rw [← two_mul, pow_mul]
        norm_num
      rw [h2m]
      have h1le : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
      exact (Nat.modEq_iff_dvd' h1le).mp h4.symm
    · rintro ⟨j, hj⟩
      omega
  · refine ⟨fun _ ↦ hodd, fun _ hdvd ↦ ?_⟩
    rcases hodd with ⟨k, rfl⟩
    have h4 : (4 : ℕ) ^ k ≡ 1 [MOD 3] := by
      simpa using (Nat.ModEq.pow k (show 4 ≡ 1 [MOD 3] by decide))
    have h2 : 2 ^ (2 * k + 1) ≡ 2 [MOD 3] := by
      rw [pow_add, pow_mul, pow_one]
      have h24 : (2 ^ 2) ^ k = 4 ^ k := by norm_num
      rw [h24]
      simpa using h4.mul_right 2
    have hmod2 : 2 ^ (2 * k + 1) % 3 = 2 := h2
    have hdiv := Nat.div_add_mod (2 ^ (2 * k + 1)) 3
    have hmod0 : (2 ^ (2 * k + 1) - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    obtain ⟨q0, hq0⟩ := hdvd
    omega

/-- When `1 < m`, any solution `t` to `3 * t ≡ 1 [MOD 2 ^ m - 1]` satisfies `0 < t`. -/
theorem pos_of_three_mul_modEq_one {m t : ℕ} (hm1 : 1 < m)
    (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1]) : 0 < t := by
  by_contra hle
  have ht0 : t = 0 := Nat.eq_zero_of_not_pos hle
  rw [ht0, mul_zero] at ht
  have hgt : 1 < 2 ^ m - 1 := by
    have h4 : 4 ≤ 2 ^ m := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
    omega
  have hmod : 0 % (2 ^ m - 1) = 1 % (2 ^ m - 1) := ht
  rw [Nat.zero_mod, Nat.mod_eq_of_lt hgt] at hmod
  exact zero_ne_one hmod

section CubicField

variable {K : Type*} [Field K]

/-- In a field `K` of cardinality `2 ^ m`, every `x : K` satisfies `x ^ (3 * t) = x` whenever
`0 < t` and `3 * t ≡ 1 [MOD 2 ^ m - 1]`. -/
theorem pow_three_mul_eq_self_of_modEq_one {m t : ℕ} (hK : Nat.card K = 2 ^ m)
    (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1]) (x : K) :
    x ^ (3 * t) = x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_pow (by omega)
  · have _ : Finite K := finite_of_natCard_eq_two_pow hK
    have _ : Fintype K := Fintype.ofFinite K
    have hcard : Fintype.card K = 2 ^ m := by rwa [← Nat.card_eq_fintype_card]
    have hge1 : 1 ≤ 3 * t := by omega
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hge1).mp ht.symm
    have h3t : 3 * t = (2 ^ m - 1) * k + 1 := by omega
    have hx1 : x ^ (2 ^ m - 1) = 1 := by
      simpa [hcard] using FiniteField.pow_card_sub_one_eq_one x hx0
    rw [h3t, pow_add, pow_mul, hx1, one_pow, pow_one, one_mul]

/-- Characterization of `(X ^ 3 : K[X]).IsPermutation` over a field `K` of cardinality `2 ^ m`:
`X ^ 3` permutes `K` if and only if `Odd m`. -/
theorem isPermutation_X_cube_iff_odd {m : ℕ} (hK : Nat.card K = 2 ^ m) :
    (X ^ 3 : K[X]).IsPermutation ↔ Odd m := by
  have _ : Finite K := finite_of_natCard_eq_two_pow hK
  rw [FiniteField.isPermutation_X_pow_iff (by norm_num), hK]
  exact coprime_three_two_pow_sub_one_iff_odd (pos_of_natCard_eq_two_pow hK)

/-- Over a field `K` of cardinality `2 ^ m` with `m` odd, `X ^ 3` is a permutation polynomial of
`K` and `X ^ t` is its compositional inverse for every positive `t` satisfying
`3 * t ≡ 1 [MOD 2 ^ m - 1]`. -/
theorem isCompositionalInverse_X_cube {m t : ℕ} (hK : Nat.card K = 2 ^ m)
    (hm : Odd m) (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1]) :
    (X ^ 3 : K[X]).IsPermutation ∧ IsCompositionalInverse (X ^ 3 : K[X]) (X ^ t) := by
  refine ⟨(isPermutation_X_cube_iff_odd hK).mpr hm, isCompositionalInverse_iff.mpr fun x ↦ ?_⟩
  simp only [eval_pow, eval_X, ← pow_mul, mul_comm t 3]
  exact ⟨pow_three_mul_eq_self_of_modEq_one hK ht_pos ht x,
    pow_three_mul_eq_self_of_modEq_one hK ht_pos ht x⟩

/-- Specialization of `isCompositionalInverse_X_cube` to `1 < m`, where `0 < t` is automatic from
`3 * t ≡ 1 [MOD 2 ^ m - 1]`. -/
theorem isCompositionalInverse_X_cube_of_one_lt {m t : ℕ} (hK : Nat.card K = 2 ^ m)
    (hm : Odd m) (hm1 : 1 < m) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1]) :
    (X ^ 3 : K[X]).IsPermutation ∧ IsCompositionalInverse (X ^ 3 : K[X]) (X ^ t) :=
  isCompositionalInverse_X_cube hK hm (pos_of_three_mul_modEq_one hm1 ht) ht

end CubicField

/-! ### 3. Fixed-Subfield Cubic Inversion, Frobenius Determinant & Linearized Basis Map -/

section QuadraticBasis

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Any `u : L` fixed by `x ↦ x ^ (2 ^ m)` satisfies `u ^ (3 * t) = u` when `0 < t` and
`3 * t ≡ 1 [MOD 2 ^ m - 1]`. -/
theorem pow_three_mul_eq_self_of_pow_two_pow_eq {m t : ℕ} (hK : Nat.card K = 2 ^ m)
    (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1]) {u : L} (hu : u ^ (2 ^ m) = u) :
    u ^ (3 * t) = u := by
  obtain ⟨c, rfl⟩ := (pow_two_pow_eq_self_iff_mem_range hK u).mp hu
  rw [← map_pow, pow_three_mul_eq_self_of_modEq_one hK ht_pos ht c]

/-- On elements `u, v : L` fixed by `x ↦ x ^ (2 ^ m)`, `u ^ 3 = v ↔ u = v ^ t` whenever `0 < t`
and `3 * t ≡ 1 [MOD 2 ^ m - 1]`. -/
theorem pow_three_eq_iff_eq_pow_of_pow_two_pow_eq {m t : ℕ} (hK : Nat.card K = 2 ^ m)
    (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1])
    {u v : L} (hu : u ^ (2 ^ m) = u) (hv : v ^ (2 ^ m) = v) :
    u ^ 3 = v ↔ u = v ^ t := by
  constructor
  · intro huv
    rw [← huv, ← pow_mul, pow_three_mul_eq_self_of_pow_two_pow_eq hK ht_pos ht hu]
  · intro huv
    rw [huv, ← pow_mul, mul_comm t 3, pow_three_mul_eq_self_of_pow_two_pow_eq hK ht_pos ht hv]

/-- Nonvanishing Frobenius determinant: for nonzero `β, δ : L` such that `β ≠ c * δ` for all
nonzero `c : K`, `β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0`. -/
theorem mul_pow_two_pow_add_mul_pow_two_pow_ne_zero {m : ℕ} (hK : Nat.card K = 2 ^ m)
    {β δ : L} (hβ : β ≠ 0) (hδ : δ ≠ 0)
    (hβδ : ∀ c : K, c ≠ 0 → β ≠ algebraMap K L c * δ) :
    β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0 := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  intro hzero
  have heq : β * δ ^ (2 ^ m) = δ * β ^ (2 ^ m) := CharTwo.add_eq_zero.mp hzero
  have hδq : δ ^ (2 ^ m) ≠ 0 := pow_ne_zero (2 ^ m) hδ
  have hquot : (β * δ⁻¹) ^ (2 ^ m) = β * δ⁻¹ := by
    rw [mul_pow, inv_pow, eq_comm]
    apply mul_right_cancel₀ hδq
    calc
      β * δ⁻¹ * δ ^ (2 ^ m) = β * δ ^ (2 ^ m) * δ⁻¹ := by ring
      _ = δ * β ^ (2 ^ m) * δ⁻¹ := by rw [heq]
      _ = β ^ (2 ^ m) * (δ * δ⁻¹) := by ring
      _ = β ^ (2 ^ m) := by rw [mul_inv_cancel₀ hδ, mul_one]
      _ = β ^ (2 ^ m) * ((δ ^ (2 ^ m))⁻¹ * δ ^ (2 ^ m)) := by
            rw [inv_mul_cancel₀ hδq, mul_one]
      _ = β ^ (2 ^ m) * (δ ^ (2 ^ m))⁻¹ * δ ^ (2 ^ m) := by ring
  obtain ⟨c, hc_eq⟩ := (pow_two_pow_eq_self_iff_mem_range hK (β * δ⁻¹)).mp hquot
  have hc0 : c ≠ 0 := by
    intro rfl
    rw [map_zero] at hc_eq
    exact mul_ne_zero hβ (inv_ne_zero hδ) hc_eq.symm
  have hβ_eq : β = algebraMap K L c * δ := by
    calc
      β = β * δ⁻¹ * δ := by rw [mul_assoc, inv_mul_cancel₀ hδ, mul_one]
      _ = algebraMap K L c * δ := by rw [hc_eq]
  exact hβδ c hc0 hβ_eq

/-- Equivalence form of `mul_pow_two_pow_add_mul_pow_two_pow_ne_zero` for nonzero `β, δ : L`. -/
theorem mul_pow_two_pow_add_mul_pow_two_pow_ne_zero_iff {m : ℕ} (hK : Nat.card K = 2 ^ m)
    {β δ : L} (hβ : β ≠ 0) (hδ : δ ≠ 0) :
    β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0 ↔
      ∀ c : K, c ≠ 0 → β ≠ algebraMap K L c * δ := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  refine ⟨fun hne c _ hβ_eq ↦ hne ?_, mul_pow_two_pow_add_mul_pow_two_pow_ne_zero hK hβ hδ⟩
  rw [hβ_eq, mul_pow, algebraMap_pow_two_pow hK c]
  have hcomm :
      algebraMap K L c * δ * δ ^ (2 ^ m) + δ * (algebraMap K L c * δ ^ (2 ^ m)) =
        algebraMap K L c * δ * δ ^ (2 ^ m) + algebraMap K L c * δ * δ ^ (2 ^ m) := by
    ring
  rw [hcomm, CharTwo.add_self_eq_zero]

/-- Existence of a pair `β, δ ∈ L` with `β ≠ 0`, `δ ≠ 0`, and `β ≠ c * δ` for all nonzero `c ∈ K`.
-/
theorem exists_nonproportional_pair {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) :
    ∃ β δ : L, β ≠ 0 ∧ δ ≠ 0 ∧ ∀ c : K, c ≠ 0 → β ≠ algebraMap K L c * δ := by
  obtain ⟨α, hα_not, hα_tr⟩ := exists_eval_tracePoly_eq_one hK hfin
  refine ⟨1, α, one_ne_zero, fun h0 ↦ ?_, fun c hc heq ↦ hα_not ?_⟩
  · rw [h0, eval_tracePoly_two_pow_zero] at hα_tr
    exact zero_ne_one hα_tr
  · refine ⟨c⁻¹, ?_⟩
    have hcL : algebraMap K L c ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hc
    rw [map_inv₀]
    apply mul_left_cancel₀ hcL
    rw [mul_inv_cancel₀ hcL, heq.symm]

/-- The $2 \times 2$ Frobenius system matrix
$\begin{bmatrix} \beta & \beta^q \\ \delta & \delta^q \end{bmatrix}$. -/
def frobSystemMatrix (q : ℕ) (β δ : L) : Matrix (Fin 2) (Fin 2) L :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then β else β ^ q) else (if j = 0 then δ else δ ^ q)

theorem frobSystemMatrix_def (q : ℕ) (β δ : L) :
    frobSystemMatrix q β δ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then β else β ^ q) else (if j = 0 then δ else δ ^ q) := by
  rfl

/-- The elementary row-elimination matrix
$\begin{bmatrix} \delta^q & \beta^q \\ 0 & \beta^q \end{bmatrix}$ encoding
$R_1 \mapsto \delta^q R_1 + \beta^q R_2$ and $R_2 \mapsto \beta^q R_2$. -/
def frobRowElimMatrix (q : ℕ) (β δ : L) : Matrix (Fin 2) (Fin 2) L :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then δ ^ q else β ^ q) else (if j = 0 then 0 else β ^ q)

theorem frobRowElimMatrix_def (q : ℕ) (β δ : L) :
    frobRowElimMatrix q β δ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then δ ^ q else β ^ q) else (if j = 0 then 0 else β ^ q) := by
  rfl

/-- Row elimination eliminates the $(0, 1)$-entry $\beta^q \delta^q + \beta^q \delta^q = 0$ in
characteristic $2$, yielding upper-left entry $\beta \delta^q + \delta \beta^q$. -/
theorem frobRowElimMatrix_mul_frobSystemMatrix {m : ℕ} (hK : Nat.card K = 2 ^ m) (β δ : L) :
    frobRowElimMatrix (2 ^ m) β δ * frobSystemMatrix (2 ^ m) β δ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          (if j = 0 then β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) else 0)
        else
          (if j = 0 then δ * β ^ (2 ^ m) else β ^ (2 ^ m) * δ ^ (2 ^ m)) := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  ext i j
  fin_cases i <;> fin_cases j
  · simp [frobRowElimMatrix, frobSystemMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [frobRowElimMatrix, frobSystemMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_comm,
      CharTwo.add_self_eq_zero]
  · simp [frobRowElimMatrix, frobSystemMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [frobRowElimMatrix, frobSystemMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Solving the $2 \times 2$ Frobenius trace system `Tr(β * x) = r₁`, `Tr(δ * x) = r₂` via
`frobRowElimMatrix` row elimination gives
`x = (β * δ ^ q + δ * β ^ q)⁻¹ * (δ ^ q * r₁ + β ^ q * r₂)`. -/
theorem eq_of_eval_tracePoly_mul_system {m : ℕ} (hK : Nat.card K = 2 ^ m)
    {β δ x r₁ r₂ : L} (hdet : β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0)
    (hr₁ : (tracePoly L (2 ^ m)).eval (β * x) = r₁)
    (hr₂ : (tracePoly L (2 ^ m)).eval (δ * x) = r₂) :
    x = (β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m))⁻¹ *
      (δ ^ (2 ^ m) * r₁ + β ^ (2 ^ m) * r₂) := by
  have hsys : (frobSystemMatrix (2 ^ m) β δ).mulVec ![x, x ^ (2 ^ m)] = ![r₁, r₂] := by
    ext i
    fin_cases i
    · simpa [frobSystemMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, eval_tracePoly,
        mul_pow] using hr₁
    · simpa [frobSystemMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, eval_tracePoly,
        mul_pow] using hr₂
  have helim := congrArg (fun v ↦ ((frobRowElimMatrix (2 ^ m) β δ).mulVec v) 0) hsys
  rw [Matrix.mulVec_mulVec, frobRowElimMatrix_mul_frobSystemMatrix hK] at helim
  have hmul :
      (β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m)) * x = δ ^ (2 ^ m) * r₁ + β ^ (2 ^ m) * r₂ := by
    simpa [frobRowElimMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using helim
  exact (eq_inv_mul_iff_mul_eq₀ hdet).mpr hmul

/-- Trace projection of any combination
`w = (β * δ ^ q + δ * β ^ q)⁻¹ * (δ ^ q * r₁ + β ^ q * r₂)` with `r₁, r₂` fixed by `q`-Frobenius:
`Tr(β * w) = r₁` and `Tr(δ * w) = r₂`. -/
theorem eval_tracePoly_mul_inv_comb {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) {β δ r₁ r₂ : L}
    (hdet : β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0)
    (hr₁ : r₁ ^ (2 ^ m) = r₁) (hr₂ : r₂ ^ (2 ^ m) = r₂) :
    let w := (β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m))⁻¹ * (δ ^ (2 ^ m) * r₁ + β ^ (2 ^ m) * r₂)
    (tracePoly L (2 ^ m)).eval (β * w) = r₁ ∧
      (tracePoly L (2 ^ m)).eval (δ * w) = r₂ := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  dsimp only
  set d := β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m)
  have hd_pow : d ^ (2 ^ m) = d := by
    dsimp [d]
    rw [add_pow_two_pow hK, mul_pow, mul_pow, pow_two_pow_pow_two_pow hK hfin,
      pow_two_pow_pow_two_pow hK hfin]
    ring
  have hdinv_pow : (d⁻¹) ^ (2 ^ m) = d⁻¹ := by rw [inv_pow, hd_pow]
  have hββ : (β * β ^ (2 ^ m)) ^ (2 ^ m) = β * β ^ (2 ^ m) := by
    rw [mul_pow, pow_two_pow_pow_two_pow hK hfin, mul_comm]
  have hδδ : (δ * δ ^ (2 ^ m)) ^ (2 ^ m) = δ * δ ^ (2 ^ m) := by
    rw [mul_pow, pow_two_pow_pow_two_pow hK hfin, mul_comm]
  have htr_βδ : (tracePoly L (2 ^ m)).eval (β * δ ^ (2 ^ m)) = d := by
    rw [eval_tracePoly, mul_pow, pow_two_pow_pow_two_pow hK hfin]
    dsimp [d]
    ring
  have htr_δβ : (tracePoly L (2 ^ m)).eval (δ * β ^ (2 ^ m)) = d := by
    rw [eval_tracePoly, mul_pow, pow_two_pow_pow_two_pow hK hfin]
    dsimp [d]
    ring
  constructor
  · have hsplit :
        β * (d⁻¹ * (δ ^ (2 ^ m) * r₁ + β ^ (2 ^ m) * r₂)) =
          d⁻¹ * r₁ * (β * δ ^ (2 ^ m)) + d⁻¹ * r₂ * (β * β ^ (2 ^ m)) := by ring
    rw [hsplit, eval_tracePoly_add hK,
      eval_tracePoly_mul_of_pow_eq (by rw [mul_pow, hdinv_pow, hr₁]),
      eval_tracePoly_of_pow_eq (c := d⁻¹ * r₂ * (β * β ^ (2 ^ m))) hK
        (by rw [mul_pow, mul_pow, hdinv_pow, hr₂, hββ]),
      htr_βδ, add_zero]
    calc
      d⁻¹ * r₁ * d = d⁻¹ * d * r₁ := by ring
      _ = 1 * r₁ := by rw [inv_mul_cancel₀ hdet]
      _ = r₁ := one_mul r₁
  · have hsplit :
        δ * (d⁻¹ * (δ ^ (2 ^ m) * r₁ + β ^ (2 ^ m) * r₂)) =
          d⁻¹ * r₁ * (δ * δ ^ (2 ^ m)) + d⁻¹ * r₂ * (δ * β ^ (2 ^ m)) := by ring
    rw [hsplit, eval_tracePoly_add hK,
      eval_tracePoly_of_pow_eq (c := d⁻¹ * r₁ * (δ * δ ^ (2 ^ m))) hK
        (by rw [mul_pow, mul_pow, hdinv_pow, hr₁, hδδ]),
      eval_tracePoly_mul_of_pow_eq (by rw [mul_pow, hdinv_pow, hr₂]),
      htr_δβ, zero_add]
    calc
      d⁻¹ * r₂ * d = d⁻¹ * d * r₂ := by ring
      _ = 1 * r₂ := by rw [inv_mul_cancel₀ hdet]
      _ = r₂ := one_mul r₂

/-- Reconstructing `tMap` on `w = (β * δ ^ q + δ * β ^ q)⁻¹ * (δ ^ q * r₁ + β ^ q * r₂)` gives
`r₁ + α * r₂` whenever `r₁, r₂` are fixed by `q`-Frobenius. -/
theorem eval_tMap_inv_comb {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (α : L) {β δ r₁ r₂ : L}
    (hdet : β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0)
    (hr₁ : r₁ ^ (2 ^ m) = r₁) (hr₂ : r₂ ^ (2 ^ m) = r₂) :
    (tMap (2 ^ m) α β δ).eval
      ((β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m))⁻¹ * (δ ^ (2 ^ m) * r₁ + β ^ (2 ^ m) * r₂)) =
      r₁ + α * r₂ := by
  obtain ⟨h1, h2⟩ := eval_tracePoly_mul_inv_comb hK hfin hdet hr₁ hr₂
  rw [eval_tMap, h1, h2]

/-- Trace identities for `tInvMap`: `Tr(β * T⁻¹(x)) = Tr((1 + α) * x)` and
`Tr(δ * T⁻¹(x)) = Tr(x)` for nonproportional nonzero `β, δ`. -/
theorem eval_tracePoly_mul_tInvMap {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (α : L) {β δ : L}
    (hβ : β ≠ 0) (hδ : δ ≠ 0)
    (hβδ : ∀ c : K, c ≠ 0 → β ≠ algebraMap K L c * δ) (x : L) :
    (tracePoly L (2 ^ m)).eval (β * (tInvMap (2 ^ m) α β δ).eval x) =
        (tracePoly L (2 ^ m)).eval ((1 + α) * x) ∧
      (tracePoly L (2 ^ m)).eval (δ * (tInvMap (2 ^ m) α β δ).eval x) =
        (tracePoly L (2 ^ m)).eval x := by
  rw [eval_tInvMap]
  exact eval_tracePoly_mul_inv_comb hK hfin
    (mul_pow_two_pow_add_mul_pow_two_pow_ne_zero hK hβ hδ hβδ)
    (eval_tracePoly_pow_two_pow_self hK hfin ((1 + α) * x))
    (eval_tracePoly_pow_two_pow_self hK hfin x)

/-- `Algebra.trace K L` form of `eval_tracePoly_mul_tInvMap`:
`Algebra.trace K L (β * T⁻¹(x)) = Algebra.trace K L ((1 + α) * x)` and
`Algebra.trace K L (δ * T⁻¹(x)) = Algebra.trace K L x`. -/
theorem trace_mul_tInvMap {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (α : L) {β δ : L}
    (hβ : β ≠ 0) (hδ : δ ≠ 0)
    (hβδ : ∀ c : K, c ≠ 0 → β ≠ algebraMap K L c * δ) (x : L) :
    Algebra.trace K L (β * (tInvMap (2 ^ m) α β δ).eval x) =
        Algebra.trace K L ((1 + α) * x) ∧
      Algebra.trace K L (δ * (tInvMap (2 ^ m) α β δ).eval x) =
        Algebra.trace K L x := by
  obtain ⟨h1, h2⟩ := eval_tracePoly_mul_tInvMap hK hfin α hβ hδ hβδ x
  refine ⟨(algebraMap K L).injective ?_, (algebraMap K L).injective ?_⟩
  · rwa [algebraMap_trace_eq_eval_tracePoly hK hfin, algebraMap_trace_eq_eval_tracePoly hK hfin]
  · rwa [algebraMap_trace_eq_eval_tracePoly hK hfin, algebraMap_trace_eq_eval_tracePoly hK hfin]

/-- When `(tracePoly L (2 ^ m)).eval α = 1` and `β, δ ∈ L` are nonzero and nonproportional over
`K`, `tMap (2 ^ m) α β δ` is a permutation polynomial of `L` with compositional inverse
`tInvMap (2 ^ m) α β δ`. -/
theorem isCompositionalInverse_tMap_tInvMap_of_eval_tracePoly {m : ℕ}
    (hK : Nat.card K = 2 ^ m) (hfin : Module.finrank K L = 2)
    {α β δ : L} (hα : (tracePoly L (2 ^ m)).eval α = 1)
    (hβ : β ≠ 0) (hδ : δ ≠ 0)
    (hβδ : ∀ c : K, c ≠ 0 → β ≠ algebraMap K L c * δ) :
    (tMap (2 ^ m) α β δ).IsPermutation ∧
      IsCompositionalInverse (tMap (2 ^ m) α β δ) (tInvMap (2 ^ m) α β δ) := by
  have hdet : β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0 :=
    mul_pow_two_pow_add_mul_pow_two_pow_ne_zero hK hβ hδ hβδ
  have hinv : IsCompositionalInverse (tMap (2 ^ m) α β δ) (tInvMap (2 ^ m) α β δ) := by
    rw [isCompositionalInverse_iff]
    intro y
    refine ⟨?_, ?_⟩
    · obtain ⟨h1, h2⟩ := eval_tracePoly_mul_tInvMap hK hfin α hβ hδ hβδ y
      rw [eval_tMap, h1, h2, eval_tracePoly_one_add_mul_add_mul hK hα y]
    · set z := (tMap (2 ^ m) α β δ).eval y
      have hz :
          (tracePoly L (2 ^ m)).eval (β * y) + α * (tracePoly L (2 ^ m)).eval (δ * y) =
            (tracePoly L (2 ^ m)).eval ((1 + α) * z) + α * (tracePoly L (2 ^ m)).eval z := by
        rw [← eval_tMap, eval_tracePoly_one_add_mul_add_mul hK hα z]
      obtain ⟨hβy, hδy⟩ := eq_of_add_mul_eq_add_mul hK hα
        (eval_tracePoly_pow_two_pow_self hK hfin (β * y))
        (eval_tracePoly_pow_two_pow_self hK hfin (δ * y))
        (eval_tracePoly_pow_two_pow_self hK hfin ((1 + α) * z))
        (eval_tracePoly_pow_two_pow_self hK hfin z) hz
      have hy := eq_of_eval_tracePoly_mul_system hK hdet hβy hδy
      rw [eval_tInvMap]
      exact hy.symm
  exact ⟨hinv.isPermutation_left, hinv⟩

/-- Canonical `Algebra.trace K L α = 1` statement of the linearized basis permutation and its
compositional inverse: `tMap (2 ^ m) α β δ` permutes `L` and has compositional inverse
`tInvMap (2 ^ m) α β δ`. -/
theorem isCompositionalInverse_tMap_tInvMap {m : ℕ}
    (hK : Nat.card K = 2 ^ m) (hfin : Module.finrank K L = 2)
    {α β δ : L} (hα : Algebra.trace K L α = 1)
    (hβ : β ≠ 0) (hδ : δ ≠ 0)
    (hβδ : ∀ c : K, c ≠ 0 → β ≠ algebraMap K L c * δ) :
    (tMap (2 ^ m) α β δ).IsPermutation ∧
      IsCompositionalInverse (tMap (2 ^ m) α β δ) (tInvMap (2 ^ m) α β δ) :=
  isCompositionalInverse_tMap_tInvMap_of_eval_tracePoly hK hfin
    ((trace_eq_one_iff_eval_tracePoly hK hfin α).mp hα) hβ hδ hβδ

end QuadraticBasis

end Papers.arxiv_2601_02919

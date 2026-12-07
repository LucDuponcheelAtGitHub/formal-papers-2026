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

public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2601_02919.LinearizedBasis

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Compositional Inverses of the Fifth and Sixth Families (`arxiv-2601.02919`)

This module formalizes the odd-degree $\mathbb{F}_{2^2} \setminus \mathbb{F}_2$ compositional
inverse results in Section 3 of Singh, Kumar, and Prakash (`arXiv:2601.02919v2`) under standard
Lean axioms:

1. **Fifth family (`permF5`, `invG5`)**: over a quadratic extension $L / K$ with $|K| = 2^m$, $m$
   odd, and $\gamma \in \mathbb{F}_{2^2} \setminus \mathbb{F}_2$, $\{1, \gamma\}$ forms a basis of
   $L / K$ with $\gamma^2 + \gamma + 1 = 0$, $\gamma^{2^m} = \gamma + 1$, and
   $\mathrm{Tr}_q^{q^2}(\gamma) = 1$. Conjugating `permF5` by the linearized basis map
   $U(x) = \mathrm{Tr}(\beta x) + \gamma \mathrm{Tr}(\delta x)$, inverting the induced cubic
   coordinate relation via $z = \mathrm{Tr}(\beta y) + \mathrm{Tr}(\delta x)$ and
   $(z + 1)^3 + 1 = z^3 + z^2 + z$, solving the $2 \times 2$ Frobenius trace system by row
   elimination, and substituting $y = U^{-1}(x)$ yields
   `IsCompositionalInverse (permF5 (2 ^ m) γ) (invG5 (2 ^ m) t γ)`.
2. **Sixth family (`permF6`, `invG6`)**: under the same hypotheses, conjugating `permF6` by $U(x)$
   yields $(f_6 \circ U)(x) = a + \gamma (a^2 b + a b^2 + b^3) = a + \gamma ((a + b)^3 + a^3)$ for
   $a = \mathrm{Tr}(\beta x)$ and $b = \mathrm{Tr}(\delta x)$. Inverting $(a + b)^3 = b_y + a_y^3$
   on $K$-rational coordinates, eliminating the $2 \times 2$ Frobenius system, and composing with
   $U$ and $U^{-1}$ yields `IsCompositionalInverse (permF6 (2 ^ m) γ) (invG6 (2 ^ m) t γ)`.

## Main declarations

* `Papers.arxiv_2601_02919.eval_permF5_tMap`: $\{1, \gamma\}$-coordinate expansion of
  $(f_5 \circ U)(x)$.
* `Papers.arxiv_2601_02919.permF5_coord_eq_iff`: cubic coordinate inversion equivalence for
  `permF5`.
* `Papers.arxiv_2601_02919.isCompositionalInverse_permF5_invG5`,
  `Papers.arxiv_2601_02919.isCompositionalInverse_permF5_invG5_of_one_lt`, and
  `Papers.arxiv_2601_02919.isCompositionalInverse_permF5_cubicInvExp`: compositional inverse
  theorems for `permF5` and `invG5`.
* `Papers.arxiv_2601_02919.eval_permF6_tMap`: $\{1, \gamma\}$-coordinate expansion of
  $(f_6 \circ U)(x)$.
* `Papers.arxiv_2601_02919.permF6_coord_eq_iff`: cubic coordinate inversion equivalence for
  `permF6`.
* `Papers.arxiv_2601_02919.isCompositionalInverse_permF6_invG6`,
  `Papers.arxiv_2601_02919.isCompositionalInverse_permF6_invG6_of_one_lt`, and
  `Papers.arxiv_2601_02919.isCompositionalInverse_permF6_cubicInvExp`: compositional inverse
  theorems for `permF6` and `invG6`.

## Source correspondence

* `inverse.tex` (`arXiv:2601.02919v2`):
  * Section 3, fifth family (`inverse.tex:765-814`):
    * `inverse.tex:770`: $\gamma^2 + \gamma + 1 = 0$, $\gamma^{2^m} = \gamma + 1$, and
      $\mathrm{Tr}(\gamma) = 1$ from `mem_subfieldFour_and_notMem_bot_iff` and
      `pow_two_pow_of_sq_add_self_add_one`.
    * `inverse.tex:773-776`: `eval_permF5_add_mul` and `eval_permF5_tMap`.
    * `inverse.tex:779-794` (`\label{5b}`–`\label{5d}`): `permF5_coord_eq_iff`.
    * `inverse.tex:796-813` (`\label{5e}` and final reconstruction): `permF5_eval_tMap_eq_iff`,
      `isCompositionalInverse_permF5_invG5`, `isCompositionalInverse_permF5_invG5_of_one_lt`, and
      `isCompositionalInverse_permF5_cubicInvExp`.
  * Section 3, sixth family (`inverse.tex:816-820`, including full coordinate-conjugation proof):
    `eval_permF6_add_mul`, `eval_permF6_tMap`, `permF6_coord_eq_iff`, `permF6_eval_tMap_eq_iff`,
    `isCompositionalInverse_permF6_invG6`, `isCompositionalInverse_permF6_invG6_of_one_lt`, and
    `isCompositionalInverse_permF6_cubicInvExp`.

## Formalization Notes

* `inverse.tex:767` and `inverse.tex:819`: the displayed statements write $3t \equiv 1 \pmod{2^m-1}$
  without repeating $t > 0$ (stated in `inverse.tex:537` and `inverse.tex:701`; automatic for
  $m > 1$, whereas at $m = 1$ the modulus $2^1 - 1 = 1$ admits $t = 0$); see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_02919

open Polynomial

/-! ### 1. Characteristic-Two $\{1, \gamma\}$ Coordinate Arithmetic -/

section CoordHelpers

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem two_eq_zero_ext {m : ℕ} (hK : Nat.card K = 2 ^ m) : (2 : L) = 0 := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  simpa using CharP.cast_eq_zero L 2

private theorem gamma_props {m : ℕ} (hK : Nat.card K = 2 ^ m) (hm : Odd m) {γ : L}
    (hγ4 : γ ∈ subfieldFour L hK) (hγ2 : γ ∉ (⊥ : Subfield L)) :
    γ ^ 2 = γ + 1 ∧ γ ^ (2 ^ m) = γ + 1 ∧ (tracePoly L (2 ^ m)).eval γ = 1 := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  have h0 : γ ^ 2 + γ + 1 = 0 := (mem_subfieldFour_and_notMem_bot_iff hK).mp ⟨hγ4, hγ2⟩
  have hsq : γ ^ 2 = γ + 1 := CharTwo.add_eq_zero.mp (by rwa [add_assoc] at h0)
  obtain ⟨hq, htr⟩ := pow_two_pow_of_sq_add_self_add_one hK hm h0
  exact ⟨hsq, hq, htr⟩

private theorem mul_add_mul_of_sq_eq {γ p₀ p₁ q₀ q₁ : L} (hγ_sq : γ ^ 2 = γ + 1) :
    (p₀ + γ * p₁) * (q₀ + γ * q₁) =
      (p₀ * q₀ + p₁ * q₁) + γ * (p₀ * q₁ + p₁ * q₀ + p₁ * q₁) := by
  linear_combination p₁ * q₁ * hγ_sq

private theorem sq_add_mul_of_sq_eq {m : ℕ} (hK : Nat.card K = 2 ^ m) {γ a b : L}
    (hγ_sq : γ ^ 2 = γ + 1) :
    (a + γ * b) ^ 2 = (a ^ 2 + b ^ 2) + γ * b ^ 2 := by
  have h2 : (2 : L) = 0 := two_eq_zero_ext hK
  linear_combination b ^ 2 * hγ_sq + a * b * γ * h2

private theorem pow_two_pow_add_mul_of_pow_eq {m : ℕ} (hK : Nat.card K = 2 ^ m) {γ a b : L}
    (hγq : γ ^ (2 ^ m) = γ + 1) (ha : a ^ (2 ^ m) = a) (hb : b ^ (2 ^ m) = b) :
    (a + γ * b) ^ (2 ^ m) = (a + b) + γ * b := by
  rw [add_pow_two_pow hK, mul_pow, ha, hb, hγq]
  ring

private theorem pow_two_pow_of_pow_eq {m : ℕ} {x : L} (hx : x ^ (2 ^ m) = x) (k : ℕ) :
    (x ^ k) ^ (2 ^ m) = x ^ k := by
  rw [pow_right_comm, hx]

private theorem eval_tracePoly_add_mul_of_pow_eq {m : ℕ} (hK : Nat.card K = 2 ^ m)
    {γ r₀ r₁ : L} (hγ_tr : (tracePoly L (2 ^ m)).eval γ = 1)
    (hr₀ : r₀ ^ (2 ^ m) = r₀) (hr₁ : r₁ ^ (2 ^ m) = r₁) :
    (tracePoly L (2 ^ m)).eval (r₀ + γ * r₁) = r₁ := by
  rw [eval_tracePoly_add hK, eval_tracePoly_of_pow_eq hK hr₀, zero_add,
    mul_comm γ r₁, eval_tracePoly_mul_of_pow_eq hr₁ γ, hγ_tr, mul_one]

private theorem isCompositionalInverse_of_tMap_conj {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) {γ : L} (hγ_tr : (tracePoly L (2 ^ m)).eval γ = 1)
    {f g : L[X]} {N : L → L → L}
    (hN_pow : ∀ {a_y b_y : L}, a_y ^ (2 ^ m) = a_y → b_y ^ (2 ^ m) = b_y →
      (N a_y b_y) ^ (2 ^ m) = N a_y b_y)
    (hg_eval : ∀ z : L,
      let a_z := (tracePoly L (2 ^ m)).eval ((1 + γ) * z)
      let b_z := (tracePoly L (2 ^ m)).eval z
      g.eval z = a_z + γ * N a_z b_z)
    (hconj : ∀ {β δ : L}, β ≠ 0 → δ ≠ 0 →
      (∀ c : K, c ≠ 0 → β ≠ algebraMap K L c * δ) → ∀ x y : L,
        f.eval ((tMap (2 ^ m) γ β δ).eval x) = (tMap (2 ^ m) γ β δ).eval y ↔
          x = (β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m))⁻¹ *
            (δ ^ (2 ^ m) * (tracePoly L (2 ^ m)).eval (β * y) +
              β ^ (2 ^ m) * N ((tracePoly L (2 ^ m)).eval (β * y))
                ((tracePoly L (2 ^ m)).eval (δ * y)))) :
    IsCompositionalInverse f g := by
  obtain ⟨β, δ, hβ, hδ, hβδ⟩ := exists_nonproportional_pair hK hfin
  have hdet : β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0 :=
    mul_pow_two_pow_add_mul_pow_two_pow_ne_zero hK hβ hδ hβδ
  obtain ⟨_, hUinv⟩ :=
    isCompositionalInverse_tMap_tInvMap_of_eval_tracePoly hK hfin hγ_tr hβ hδ hβδ
  have hw_eval : ∀ z : L,
      let y := (tInvMap (2 ^ m) γ β δ).eval z
      let a_y := (tracePoly L (2 ^ m)).eval (β * y)
      let b_y := (tracePoly L (2 ^ m)).eval (δ * y)
      (tMap (2 ^ m) γ β δ).eval
        ((β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m))⁻¹ *
          (δ ^ (2 ^ m) * a_y + β ^ (2 ^ m) * N a_y b_y)) = g.eval z := by
    intro z
    dsimp only
    set y := (tInvMap (2 ^ m) γ β δ).eval z
    have hay := eval_tracePoly_pow_two_pow_self hK hfin (β * y)
    have hby := eval_tracePoly_pow_two_pow_self hK hfin (δ * y)
    rw [eval_tMap_inv_comb hK hfin γ hdet hay (hN_pow hay hby), hg_eval z]
    obtain ⟨hβy, hδy⟩ := eval_tracePoly_mul_tInvMap hK hfin γ hβ hδ hβδ z
    dsimp only [y]
    rw [hβy, hδy]
  rw [isCompositionalInverse_iff]
  intro z
  refine ⟨?_, ?_⟩
  · set y := (tInvMap (2 ^ m) γ β δ).eval z
    set w := (β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m))⁻¹ *
      (δ ^ (2 ^ m) * (tracePoly L (2 ^ m)).eval (β * y) +
        β ^ (2 ^ m) * N ((tracePoly L (2 ^ m)).eval (β * y))
          ((tracePoly L (2 ^ m)).eval (δ * y)))
    have hfw := (hconj hβ hδ hβδ w y).mpr rfl
    rw [hw_eval z] at hfw
    exact hfw.trans (hUinv.eval_comp_right z)
  · set x := (tInvMap (2 ^ m) γ β δ).eval z
    set u := f.eval z
    set y := (tInvMap (2 ^ m) γ β δ).eval u
    have hfUx : f.eval ((tMap (2 ^ m) γ β δ).eval x) = (tMap (2 ^ m) γ β δ).eval y := by
      rw [hUinv.eval_comp_right z, hUinv.eval_comp_right u]
    have hUx := congrArg (tMap (2 ^ m) γ β δ).eval ((hconj hβ hδ hβδ x y).mp hfUx)
    rw [hUinv.eval_comp_right z, hw_eval u] at hUx
    exact hUx.symm

end CoordHelpers

/-! ### 2. Fifth Family (`permF5` and `invG5`, `inverse.tex:765-814`) -/

section FifthFamily

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Evaluation of `permF5 (2 ^ m) γ` on an element `a + γ * b` with `a, b` fixed by the
`2 ^ m`-power Frobenius when `m` is odd and `γ ∈ subfieldFour L hK \ ⊥`. -/
theorem eval_permF5_add_mul {m : ℕ} (hK : Nat.card K = 2 ^ m) (hm : Odd m)
    {γ : L} (hγ4 : γ ∈ subfieldFour L hK) (hγ2 : γ ∉ (⊥ : Subfield L))
    {a b : L} (ha : a ^ (2 ^ m) = a) (hb : b ^ (2 ^ m) = b) :
    (permF5 (2 ^ m) γ).eval (a + γ * b) =
      a + γ * (b + b * a ^ 2 + b ^ 2 + b ^ 2 * a + b ^ 3) := by
  obtain ⟨hγ_sq, hγq, hγ_tr⟩ := gamma_props hK hm hγ4 hγ2
  have h2 : (2 : L) = 0 := two_eq_zero_ext hK
  set u := a + γ * b
  have hu2 : u ^ 2 = (a ^ 2 + b ^ 2) + γ * b ^ 2 := sq_add_mul_of_sq_eq hK hγ_sq
  have huq1 : 1 + u ^ (2 ^ m) = (1 + a + b) + γ * b := by
    rw [pow_two_pow_add_mul_of_pow_eq hK hγq ha hb]
    ring
  have harg :
      u ^ 2 + u ^ (2 ^ m + 2) =
        ((a ^ 2 + b ^ 2) * (1 + a + b) + b ^ 2 * b) +
          γ * (b * a ^ 2 + b ^ 2 + b ^ 2 * a + b ^ 3) := by
    have hfac : u ^ 2 + u ^ (2 ^ m + 2) = u ^ 2 * (1 + u ^ (2 ^ m)) := by
      rw [pow_add]
      ring
    rw [hfac, hu2, huq1, mul_add_mul_of_sq_eq hγ_sq]
    linear_combination γ * b ^ 3 * h2
  have hr₀ :
      ((a ^ 2 + b ^ 2) * (1 + a + b) + b ^ 2 * b) ^ (2 ^ m) =
        (a ^ 2 + b ^ 2) * (1 + a + b) + b ^ 2 * b := by
    simp only [add_pow_two_pow hK, mul_pow, one_pow, pow_two_pow_of_pow_eq ha,
      pow_two_pow_of_pow_eq hb, ha, hb]
  have hr₁ :
      (b * a ^ 2 + b ^ 2 + b ^ 2 * a + b ^ 3) ^ (2 ^ m) =
        b * a ^ 2 + b ^ 2 + b ^ 2 * a + b ^ 3 := by
    simp only [add_pow_two_pow hK, mul_pow, pow_two_pow_of_pow_eq ha,
      pow_two_pow_of_pow_eq hb, ha, hb]
  rw [eval_permF5, harg, eval_tracePoly_add_mul_of_pow_eq hK hγ_tr hr₀ hr₁]
  dsimp [u]
  ring

/-- Coordinate expansion of `(permF5 (2 ^ m) γ).eval ((tMap (2 ^ m) γ β δ).eval x)` in the
`{1, γ}` basis over `K`. -/
theorem eval_permF5_tMap {m : ℕ} (hK : Nat.card K = 2 ^ m) (hfin : Module.finrank K L = 2)
    (hm : Odd m) {γ : L} (hγ4 : γ ∈ subfieldFour L hK) (hγ2 : γ ∉ (⊥ : Subfield L))
    (β δ x : L) :
    let a := (tracePoly L (2 ^ m)).eval (β * x)
    let b := (tracePoly L (2 ^ m)).eval (δ * x)
    (permF5 (2 ^ m) γ).eval ((tMap (2 ^ m) γ β δ).eval x) =
      a + γ * (b + b * a ^ 2 + b ^ 2 + b ^ 2 * a + b ^ 3) := by
  dsimp only
  rw [eval_tMap]
  exact eval_permF5_add_mul hK hm hγ4 hγ2
    (eval_tracePoly_pow_two_pow_self hK hfin (β * x))
    (eval_tracePoly_pow_two_pow_self hK hfin (δ * x))

/-- Cubic coordinate inversion for `permF5` on Frobenius-fixed elements: via `z = a_y + b` and
`(z + 1) ^ 3 + 1 = z ^ 3 + z ^ 2 + z`, the system `a = a_y` and
`b + b * a ^ 2 + b ^ 2 + b ^ 2 * a + b ^ 3 = b_y` is equivalent to `a = a_y` and
`b = (b_y + a_y ^ 3 + a_y ^ 2 + a_y + 1) ^ t + a_y + 1`. -/
theorem permF5_coord_eq_iff {m t : ℕ} (hK : Nat.card K = 2 ^ m)
    (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1])
    {a b a_y b_y : L} (hb : b ^ (2 ^ m) = b) (hay : a_y ^ (2 ^ m) = a_y)
    (hby : b_y ^ (2 ^ m) = b_y) :
    (a = a_y ∧ b + b * a ^ 2 + b ^ 2 + b ^ 2 * a + b ^ 3 = b_y) ↔
      (a = a_y ∧ b = (b_y + a_y ^ 3 + a_y ^ 2 + a_y + 1) ^ t + a_y + 1) := by
  have h2 : (2 : L) = 0 := two_eq_zero_ext hK
  have hpoly :
      (a_y + b + 1) ^ 3 + 1 =
        (a_y ^ 3 + a_y ^ 2 + a_y) +
          (b + b * a_y ^ 2 + b ^ 2 + b ^ 2 * a_y + b ^ 3) := by
    linear_combination
      (a_y ^ 2 * b + a_y * b ^ 2 + a_y ^ 2 + 3 * a_y * b + b ^ 2 + a_y + b + 1) * h2
  have hu_pow : (a_y + b + 1) ^ (2 ^ m) = a_y + b + 1 := by
    simp only [add_pow_two_pow hK, one_pow, hay, hb]
  have hv_pow :
      (b_y + a_y ^ 3 + a_y ^ 2 + a_y + 1) ^ (2 ^ m) =
        b_y + a_y ^ 3 + a_y ^ 2 + a_y + 1 := by
    simp only [add_pow_two_pow hK, one_pow, pow_two_pow_of_pow_eq hay, hay, hby]
  have hcube_iff :=
    pow_three_eq_iff_eq_pow_of_pow_two_pow_eq hK ht_pos ht hu_pow hv_pow
  constructor
  · rintro ⟨rfl, hb_eq⟩
    refine ⟨rfl, ?_⟩
    have hc : (a + b + 1) ^ 3 = b_y + a ^ 3 + a ^ 2 + a + 1 := by
      linear_combination hpoly + hb_eq - h2
    have hroot : a + b + 1 = (b_y + a ^ 3 + a ^ 2 + a + 1) ^ t := hcube_iff.mp hc
    linear_combination hroot - (a + 1) * h2
  · rintro ⟨rfl, hb_eq⟩
    refine ⟨rfl, ?_⟩
    have hroot : a + b + 1 = (b_y + a ^ 3 + a ^ 2 + a + 1) ^ t := by
      linear_combination hb_eq + (a + 1) * h2
    have hc : (a + b + 1) ^ 3 = b_y + a ^ 3 + a ^ 2 + a + 1 := hcube_iff.mpr hroot
    linear_combination hc - hpoly + h2

/-- Conjugated equation `(permF5 (2 ^ m) γ).eval (U.eval x) = U.eval y` solved for `x` by
`{1, γ}` coordinate inversion and $2 \times 2$ Frobenius row elimination. -/
theorem permF5_eval_tMap_eq_iff {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m)
    {γ : L} (hγ4 : γ ∈ subfieldFour L hK) (hγ2 : γ ∉ (⊥ : Subfield L))
    {t : ℕ} (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1])
    {β δ : L} (hβ : β ≠ 0) (hδ : δ ≠ 0)
    (hβδ : ∀ c : K, c ≠ 0 → β ≠ algebraMap K L c * δ) (x y : L) :
    (permF5 (2 ^ m) γ).eval ((tMap (2 ^ m) γ β δ).eval x) = (tMap (2 ^ m) γ β δ).eval y ↔
      x = (β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m))⁻¹ *
        (δ ^ (2 ^ m) * (tracePoly L (2 ^ m)).eval (β * y) +
          β ^ (2 ^ m) * (((tracePoly L (2 ^ m)).eval (δ * y) +
            ((tracePoly L (2 ^ m)).eval (β * y)) ^ 3 +
            ((tracePoly L (2 ^ m)).eval (β * y)) ^ 2 +
            (tracePoly L (2 ^ m)).eval (β * y) + 1) ^ t +
            (tracePoly L (2 ^ m)).eval (β * y) + 1)) := by
  obtain ⟨_, _, hγ_tr⟩ := gamma_props hK hm hγ4 hγ2
  have hdet : β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0 :=
    mul_pow_two_pow_add_mul_pow_two_pow_ne_zero hK hβ hδ hβδ
  set a := (tracePoly L (2 ^ m)).eval (β * x)
  set b := (tracePoly L (2 ^ m)).eval (δ * x)
  set a_y := (tracePoly L (2 ^ m)).eval (β * y)
  set b_y := (tracePoly L (2 ^ m)).eval (δ * y)
  set n_y := (b_y + a_y ^ 3 + a_y ^ 2 + a_y + 1) ^ t + a_y + 1
  have ha : a ^ (2 ^ m) = a := eval_tracePoly_pow_two_pow_self hK hfin (β * x)
  have hb : b ^ (2 ^ m) = b := eval_tracePoly_pow_two_pow_self hK hfin (δ * x)
  have hay : a_y ^ (2 ^ m) = a_y := eval_tracePoly_pow_two_pow_self hK hfin (β * y)
  have hby : b_y ^ (2 ^ m) = b_y := eval_tracePoly_pow_two_pow_self hK hfin (δ * y)
  have hb_poly :
      (b + b * a ^ 2 + b ^ 2 + b ^ 2 * a + b ^ 3) ^ (2 ^ m) =
        b + b * a ^ 2 + b ^ 2 + b ^ 2 * a + b ^ 3 := by
    simp only [add_pow_two_pow hK, mul_pow, pow_two_pow_of_pow_eq ha,
      pow_two_pow_of_pow_eq hb, ha, hb]
  have hny : n_y ^ (2 ^ m) = n_y := by
    dsimp [n_y]
    rw [add_pow_two_pow hK, add_pow_two_pow hK, pow_right_comm]
    simp only [add_pow_two_pow hK, one_pow, pow_two_pow_of_pow_eq hay, hay, hby]
  constructor
  · intro heq
    rw [eval_permF5_tMap hK hfin hm hγ4 hγ2 β δ x, eval_tMap] at heq
    obtain ⟨ha_eq, hb_eq⟩ := eq_of_add_mul_eq_add_mul hK hγ_tr ha hb_poly hay hby heq
    obtain ⟨ha_eq', hbx⟩ :=
      (permF5_coord_eq_iff hK ht_pos ht hb hay hby).mp ⟨ha_eq, hb_eq⟩
    exact eq_of_eval_tracePoly_mul_system hK hdet ha_eq' hbx
  · intro hx
    obtain ⟨h1, h2⟩ := eval_tracePoly_mul_inv_comb hK hfin hdet hay hny
    have ha_eq : a = a_y := by
      dsimp [a]
      rw [hx]
      exact h1
    have hbx : b = n_y := by
      dsimp [b]
      rw [hx]
      exact h2
    obtain ⟨ha_eq', hb_eq⟩ :=
      (permF5_coord_eq_iff hK ht_pos ht hb hay hby).mpr ⟨ha_eq, hbx⟩
    rw [eval_permF5_tMap hK hfin hm hγ4 hγ2 β δ x, eval_tMap]
    dsimp [a, b, a_y, b_y] at ha_eq' hb_eq ⊢
    rw [hb_eq, ha_eq']

/-- Over a quadratic extension `L / K` with `Nat.card K = 2 ^ m`, `Odd m`, and
`γ ∈ subfieldFour L hK \ ⊥`, `invG5 (2 ^ m) t γ` is the compositional inverse of
`permF5 (2 ^ m) γ` for every positive `t` satisfying `3 * t ≡ 1 [MOD 2 ^ m - 1]`. -/
theorem isCompositionalInverse_permF5_invG5 {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m)
    {γ : L} (hγ4 : γ ∈ subfieldFour L hK) (hγ2 : γ ∉ (⊥ : Subfield L))
    {t : ℕ} (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1]) :
    IsCompositionalInverse (permF5 (2 ^ m) γ) (invG5 (2 ^ m) t γ) := by
  obtain ⟨_, _, hγ_tr⟩ := gamma_props hK hm hγ4 hγ2
  refine isCompositionalInverse_of_tMap_conj hK hfin hγ_tr
    (N := fun a_y b_y ↦ (b_y + a_y ^ 3 + a_y ^ 2 + a_y + 1) ^ t + a_y + 1)
    (fun hay hby ↦ ?_) (fun z ↦ eval_invG5 (2 ^ m) t γ z)
    (fun hβ hδ hβδ x y ↦ permF5_eval_tMap_eq_iff hK hfin hm hγ4 hγ2 ht_pos ht hβ hδ hβδ x y)
  rw [add_pow_two_pow hK, add_pow_two_pow hK, pow_right_comm]
  simp only [add_pow_two_pow hK, one_pow, pow_two_pow_of_pow_eq hay, hay, hby]

/-- Specialization of `isCompositionalInverse_permF5_invG5` to `1 < m`, where `0 < t` follows
automatically from `3 * t ≡ 1 [MOD 2 ^ m - 1]`. -/
theorem isCompositionalInverse_permF5_invG5_of_one_lt {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m) (hm1 : 1 < m)
    {γ : L} (hγ4 : γ ∈ subfieldFour L hK) (hγ2 : γ ∉ (⊥ : Subfield L))
    {t : ℕ} (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1]) :
    IsCompositionalInverse (permF5 (2 ^ m) γ) (invG5 (2 ^ m) t γ) :=
  isCompositionalInverse_permF5_invG5 hK hfin hm hγ4 hγ2 (pos_of_three_mul_modEq_one hm1 ht) ht

/-- Canonical `cubicInvExp m` specialization of `isCompositionalInverse_permF5_invG5`, valid for
every odd `m` (including `m = 1`). -/
theorem isCompositionalInverse_permF5_cubicInvExp {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m)
    {γ : L} (hγ4 : γ ∈ subfieldFour L hK) (hγ2 : γ ∉ (⊥ : Subfield L)) :
    IsCompositionalInverse (permF5 (2 ^ m) γ) (invG5 (2 ^ m) (cubicInvExp m) γ) :=
  isCompositionalInverse_permF5_invG5 hK hfin hm hγ4 hγ2
    (cubicInvExp_pos (pos_of_natCard_eq_two_pow hK)) (three_mul_cubicInvExp_modEq_one hm)

/-- `permF5 (2 ^ m) γ` is a permutation polynomial of `L` for odd `m` and
`γ ∈ subfieldFour L hK \ ⊥`. -/
theorem isPermutation_permF5 {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m)
    {γ : L} (hγ4 : γ ∈ subfieldFour L hK) (hγ2 : γ ∉ (⊥ : Subfield L)) :
    (permF5 (2 ^ m) γ).IsPermutation :=
  (isCompositionalInverse_permF5_cubicInvExp hK hfin hm hγ4 hγ2).isPermutation_left

end FifthFamily

/-! ### 3. Sixth Family (`permF6` and `invG6`, `inverse.tex:816-820`) -/

section SixthFamily

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Evaluation of `permF6 (2 ^ m) γ` on an element `a + γ * b` with `a, b` fixed by the
`2 ^ m`-power Frobenius when `m` is odd and `γ ∈ subfieldFour L hK \ ⊥`. -/
theorem eval_permF6_add_mul {m : ℕ} (hK : Nat.card K = 2 ^ m) (hm : Odd m)
    {γ : L} (hγ4 : γ ∈ subfieldFour L hK) (hγ2 : γ ∉ (⊥ : Subfield L))
    {a b : L} (ha : a ^ (2 ^ m) = a) (hb : b ^ (2 ^ m) = b) :
    (permF6 (2 ^ m) γ).eval (a + γ * b) =
      a + γ * (a ^ 2 * b + a * b ^ 2 + b ^ 3) := by
  obtain ⟨hγ_sq, hγq, hγ_tr⟩ := gamma_props hK hm hγ4 hγ2
  have h2 : (2 : L) = 0 := two_eq_zero_ext hK
  set u := a + γ * b
  have hu2 : u ^ 2 = (a ^ 2 + b ^ 2) + γ * b ^ 2 := sq_add_mul_of_sq_eq hK hγ_sq
  have huq : u ^ (2 ^ m) = (a + b) + γ * b := pow_two_pow_add_mul_of_pow_eq hK hγq ha hb
  have harg :
      u + u ^ (2 ^ m + 2) =
        (a + (a ^ 2 + b ^ 2) * (a + b) + b ^ 2 * b) +
          γ * (b + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by
    have hfac : u ^ (2 ^ m + 2) = u ^ 2 * u ^ (2 ^ m) := by
      rw [pow_add, mul_comm]
    rw [hfac, hu2, huq, mul_add_mul_of_sq_eq hγ_sq]
    dsimp [u]
    linear_combination γ * b ^ 3 * h2
  have hr₀ :
      (a + (a ^ 2 + b ^ 2) * (a + b) + b ^ 2 * b) ^ (2 ^ m) =
        a + (a ^ 2 + b ^ 2) * (a + b) + b ^ 2 * b := by
    simp only [add_pow_two_pow hK, mul_pow, pow_two_pow_of_pow_eq ha,
      pow_two_pow_of_pow_eq hb, ha, hb]
  have hr₁ :
      (b + a ^ 2 * b + a * b ^ 2 + b ^ 3) ^ (2 ^ m) =
        b + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by
    simp only [add_pow_two_pow hK, mul_pow, pow_two_pow_of_pow_eq ha,
      pow_two_pow_of_pow_eq hb, ha, hb]
  rw [eval_permF6, harg, eval_tracePoly_add_mul_of_pow_eq hK hγ_tr hr₀ hr₁]
  dsimp [u]
  linear_combination γ * b * h2

/-- Coordinate expansion of `(permF6 (2 ^ m) γ).eval ((tMap (2 ^ m) γ β δ).eval x)` in the
`{1, γ}` basis over `K`. -/
theorem eval_permF6_tMap {m : ℕ} (hK : Nat.card K = 2 ^ m) (hfin : Module.finrank K L = 2)
    (hm : Odd m) {γ : L} (hγ4 : γ ∈ subfieldFour L hK) (hγ2 : γ ∉ (⊥ : Subfield L))
    (β δ x : L) :
    let a := (tracePoly L (2 ^ m)).eval (β * x)
    let b := (tracePoly L (2 ^ m)).eval (δ * x)
    (permF6 (2 ^ m) γ).eval ((tMap (2 ^ m) γ β δ).eval x) =
      a + γ * (a ^ 2 * b + a * b ^ 2 + b ^ 3) := by
  dsimp only
  rw [eval_tMap]
  exact eval_permF6_add_mul hK hm hγ4 hγ2
    (eval_tracePoly_pow_two_pow_self hK hfin (β * x))
    (eval_tracePoly_pow_two_pow_self hK hfin (δ * x))

/-- Cubic coordinate inversion for `permF6` on Frobenius-fixed elements: via
`a ^ 2 * b + a * b ^ 2 + b ^ 3 = (a + b) ^ 3 + a ^ 3`, the system `a = a_y` and
`a ^ 2 * b + a * b ^ 2 + b ^ 3 = b_y` is equivalent to `a = a_y` and
`b = a_y + (b_y + a_y ^ 3) ^ t`. -/
theorem permF6_coord_eq_iff {m t : ℕ} (hK : Nat.card K = 2 ^ m)
    (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1])
    {a b a_y b_y : L} (hb : b ^ (2 ^ m) = b) (hay : a_y ^ (2 ^ m) = a_y)
    (hby : b_y ^ (2 ^ m) = b_y) :
    (a = a_y ∧ a ^ 2 * b + a * b ^ 2 + b ^ 3 = b_y) ↔
      (a = a_y ∧ b = a_y + (b_y + a_y ^ 3) ^ t) := by
  have h2 : (2 : L) = 0 := two_eq_zero_ext hK
  have hpoly : (a_y + b) ^ 3 + a_y ^ 3 = a_y ^ 2 * b + a_y * b ^ 2 + b ^ 3 := by
    linear_combination (a_y ^ 3 + a_y ^ 2 * b + a_y * b ^ 2) * h2
  have hu_pow : (a_y + b) ^ (2 ^ m) = a_y + b := by
    simp only [add_pow_two_pow hK, hay, hb]
  have hv_pow : (b_y + a_y ^ 3) ^ (2 ^ m) = b_y + a_y ^ 3 := by
    simp only [add_pow_two_pow hK, pow_two_pow_of_pow_eq hay, hby]
  have hcube_iff :=
    pow_three_eq_iff_eq_pow_of_pow_two_pow_eq hK ht_pos ht hu_pow hv_pow
  constructor
  · rintro ⟨rfl, hb_eq⟩
    refine ⟨rfl, ?_⟩
    have hc : (a + b) ^ 3 = b_y + a ^ 3 := by
      linear_combination hpoly + hb_eq - a ^ 3 * h2
    have hroot : a + b = (b_y + a ^ 3) ^ t := hcube_iff.mp hc
    linear_combination hroot - a * h2
  · rintro ⟨rfl, hb_eq⟩
    refine ⟨rfl, ?_⟩
    have hroot : a + b = (b_y + a ^ 3) ^ t := by
      linear_combination hb_eq + a * h2
    have hc : (a + b) ^ 3 = b_y + a ^ 3 := hcube_iff.mpr hroot
    linear_combination hc - hpoly + a ^ 3 * h2

/-- Conjugated equation `(permF6 (2 ^ m) γ).eval (U.eval x) = U.eval y` solved for `x` by
`{1, γ}` coordinate inversion and $2 \times 2$ Frobenius row elimination. -/
theorem permF6_eval_tMap_eq_iff {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m)
    {γ : L} (hγ4 : γ ∈ subfieldFour L hK) (hγ2 : γ ∉ (⊥ : Subfield L))
    {t : ℕ} (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1])
    {β δ : L} (hβ : β ≠ 0) (hδ : δ ≠ 0)
    (hβδ : ∀ c : K, c ≠ 0 → β ≠ algebraMap K L c * δ) (x y : L) :
    (permF6 (2 ^ m) γ).eval ((tMap (2 ^ m) γ β δ).eval x) = (tMap (2 ^ m) γ β δ).eval y ↔
      x = (β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m))⁻¹ *
        (δ ^ (2 ^ m) * (tracePoly L (2 ^ m)).eval (β * y) +
          β ^ (2 ^ m) * ((tracePoly L (2 ^ m)).eval (β * y) +
            ((tracePoly L (2 ^ m)).eval (δ * y) +
              ((tracePoly L (2 ^ m)).eval (β * y)) ^ 3) ^ t)) := by
  obtain ⟨_, _, hγ_tr⟩ := gamma_props hK hm hγ4 hγ2
  have hdet : β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0 :=
    mul_pow_two_pow_add_mul_pow_two_pow_ne_zero hK hβ hδ hβδ
  set a := (tracePoly L (2 ^ m)).eval (β * x)
  set b := (tracePoly L (2 ^ m)).eval (δ * x)
  set a_y := (tracePoly L (2 ^ m)).eval (β * y)
  set b_y := (tracePoly L (2 ^ m)).eval (δ * y)
  set m_y := a_y + (b_y + a_y ^ 3) ^ t
  have ha : a ^ (2 ^ m) = a := eval_tracePoly_pow_two_pow_self hK hfin (β * x)
  have hb : b ^ (2 ^ m) = b := eval_tracePoly_pow_two_pow_self hK hfin (δ * x)
  have hay : a_y ^ (2 ^ m) = a_y := eval_tracePoly_pow_two_pow_self hK hfin (β * y)
  have hby : b_y ^ (2 ^ m) = b_y := eval_tracePoly_pow_two_pow_self hK hfin (δ * y)
  have hb_poly :
      (a ^ 2 * b + a * b ^ 2 + b ^ 3) ^ (2 ^ m) = a ^ 2 * b + a * b ^ 2 + b ^ 3 := by
    simp only [add_pow_two_pow hK, mul_pow, pow_two_pow_of_pow_eq ha,
      pow_two_pow_of_pow_eq hb, ha, hb]
  have hmy : m_y ^ (2 ^ m) = m_y := by
    dsimp [m_y]
    rw [add_pow_two_pow hK, pow_right_comm]
    simp only [add_pow_two_pow hK, pow_two_pow_of_pow_eq hay, hay, hby]
  constructor
  · intro heq
    rw [eval_permF6_tMap hK hfin hm hγ4 hγ2 β δ x, eval_tMap] at heq
    obtain ⟨ha_eq, hb_eq⟩ := eq_of_add_mul_eq_add_mul hK hγ_tr ha hb_poly hay hby heq
    obtain ⟨ha_eq', hbx⟩ :=
      (permF6_coord_eq_iff hK ht_pos ht hb hay hby).mp ⟨ha_eq, hb_eq⟩
    exact eq_of_eval_tracePoly_mul_system hK hdet ha_eq' hbx
  · intro hx
    obtain ⟨h1, h2⟩ := eval_tracePoly_mul_inv_comb hK hfin hdet hay hmy
    have ha_eq : a = a_y := by
      dsimp [a]
      rw [hx]
      exact h1
    have hbx : b = m_y := by
      dsimp [b]
      rw [hx]
      exact h2
    obtain ⟨ha_eq', hb_eq⟩ :=
      (permF6_coord_eq_iff hK ht_pos ht hb hay hby).mpr ⟨ha_eq, hbx⟩
    rw [eval_permF6_tMap hK hfin hm hγ4 hγ2 β δ x, eval_tMap]
    dsimp [a, b, a_y, b_y] at ha_eq' hb_eq ⊢
    rw [hb_eq, ha_eq']

/-- Over a quadratic extension `L / K` with `Nat.card K = 2 ^ m`, `Odd m`, and
`γ ∈ subfieldFour L hK \ ⊥`, `invG6 (2 ^ m) t γ` is the compositional inverse of
`permF6 (2 ^ m) γ` for every positive `t` satisfying `3 * t ≡ 1 [MOD 2 ^ m - 1]`. -/
theorem isCompositionalInverse_permF6_invG6 {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m)
    {γ : L} (hγ4 : γ ∈ subfieldFour L hK) (hγ2 : γ ∉ (⊥ : Subfield L))
    {t : ℕ} (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1]) :
    IsCompositionalInverse (permF6 (2 ^ m) γ) (invG6 (2 ^ m) t γ) := by
  obtain ⟨_, _, hγ_tr⟩ := gamma_props hK hm hγ4 hγ2
  refine isCompositionalInverse_of_tMap_conj hK hfin hγ_tr
    (N := fun a_y b_y ↦ a_y + (b_y + a_y ^ 3) ^ t)
    (fun hay hby ↦ ?_) (fun z ↦ eval_invG6 (2 ^ m) t γ z)
    (fun hβ hδ hβδ x y ↦ permF6_eval_tMap_eq_iff hK hfin hm hγ4 hγ2 ht_pos ht hβ hδ hβδ x y)
  rw [add_pow_two_pow hK, pow_right_comm]
  simp only [add_pow_two_pow hK, pow_two_pow_of_pow_eq hay, hay, hby]

/-- Specialization of `isCompositionalInverse_permF6_invG6` to `1 < m`, where `0 < t` follows
automatically from `3 * t ≡ 1 [MOD 2 ^ m - 1]`. -/
theorem isCompositionalInverse_permF6_invG6_of_one_lt {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m) (hm1 : 1 < m)
    {γ : L} (hγ4 : γ ∈ subfieldFour L hK) (hγ2 : γ ∉ (⊥ : Subfield L))
    {t : ℕ} (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1]) :
    IsCompositionalInverse (permF6 (2 ^ m) γ) (invG6 (2 ^ m) t γ) :=
  isCompositionalInverse_permF6_invG6 hK hfin hm hγ4 hγ2 (pos_of_three_mul_modEq_one hm1 ht) ht

/-- Canonical `cubicInvExp m` specialization of `isCompositionalInverse_permF6_invG6`, valid for
every odd `m` (including `m = 1`). -/
theorem isCompositionalInverse_permF6_cubicInvExp {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m)
    {γ : L} (hγ4 : γ ∈ subfieldFour L hK) (hγ2 : γ ∉ (⊥ : Subfield L)) :
    IsCompositionalInverse (permF6 (2 ^ m) γ) (invG6 (2 ^ m) (cubicInvExp m) γ) :=
  isCompositionalInverse_permF6_invG6 hK hfin hm hγ4 hγ2
    (cubicInvExp_pos (pos_of_natCard_eq_two_pow hK)) (three_mul_cubicInvExp_modEq_one hm)

/-- `permF6 (2 ^ m) γ` is a permutation polynomial of `L` for odd `m` and
`γ ∈ subfieldFour L hK \ ⊥`. -/
theorem isPermutation_permF6 {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m)
    {γ : L} (hγ4 : γ ∈ subfieldFour L hK) (hγ2 : γ ∉ (⊥ : Subfield L)) :
    (permF6 (2 ^ m) γ).IsPermutation :=
  (isCompositionalInverse_permF6_cubicInvExp hK hfin hm hγ4 hγ2).isPermutation_left

end SixthFamily

end Papers.arxiv_2601_02919

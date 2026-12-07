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
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2601_02919.Defs

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Finite.Four
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Characteristic-Two Quadratic Extension and Subfield API for `arxiv-2601.02919`

This module develops the characteristic-two quadratic finite-field identities, relative trace
bridges, and $\mathbb{F}_{2^2}$ subfield characterizations used across `arXiv:2601.02919v2` under
standard Lean axioms:

1. **Characteristic-two quadratic extension API**: consequences of `Nat.card K = 2 ^ m` and
   `Module.finrank K L = 2` (`finite_of_natCard_eq_two_pow`, `finite_of_finrank_eq_two`,
   `pos_of_natCard_eq_two_pow`, `charP_two_of_natCard_eq_two_pow`,
   `charP_extension_two_of_natCard_eq_two_pow`, `natCard_extension_eq_sq`, and
   `pow_sq_two_pow_eq_self`).
2. **Relative trace identities**: `algebraMap_trace_eq_eval_tracePoly`,
   `trace_eq_zero_iff_eval_tracePoly`, `trace_eq_one_iff_eval_tracePoly`,
   `trace_eq_zero_iff_mem_range`, `trace_add_sq_eq_zero_iff`,
   `eval_tracePoly_cube_add_pow_add_two`, `eval_tracePoly_one_add_mul_add_mul`, and `{1, α}`
   coordinate uniqueness `eq_of_add_mul_eq_add_mul`.
3. **Subfields $\mathbb{F}_2$ and $\mathbb{F}_{2^2}$ inside $L$**: `subfieldFour`,
   `natCard_subfieldFour`, `eq_subfieldFour_of_natCard_eq_four`,
   `mem_subfieldFour_and_notMem_bot_iff`, `mem_subfieldFour_and_ne_one_iff`, and
   `pow_two_pow_of_sq_add_self_add_one`.

## Main declarations

* `Papers.arxiv_2601_02919.algebraMap_trace_eq_eval_tracePoly`: identifies `Algebra.trace K L x`
  with `(tracePoly L (2 ^ m)).eval x`.
* `Papers.arxiv_2601_02919.eval_tracePoly_cube_add_pow_add_two`:
  $\mathrm{Tr}_q^{q^2}(x^3 + x^{q+2}) = (\mathrm{Tr}_q^{q^2}(x))^3$.
* `Papers.arxiv_2601_02919.subfieldFour`: the unique subfield $\mathbb{F}_{2^2} \subseteq L$ of
  cardinality $4$.

## Source correspondence

* `inverse.tex` (`arXiv:2601.02919v2`):
  * Section 2 (`inverse.tex:133`, `inverse.tex:159-167`): linearized relative trace properties and
    $\{1, \alpha\}$ basis coordinates.
  * Section 3 (`inverse.tex:434`, `inverse.tex:770`): $\mathrm{Tr}(\gamma + \gamma^2) = 0$ and
    $\gamma \in \mathbb{F}_{2^2} \setminus \mathbb{F}_2$ characterizations.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for paper-level items).
-/

public section

namespace Papers.arxiv_2601_02919

open Polynomial

/-! ### 1. Characteristic-Two Quadratic Finite-Field Identities -/

/-- Any type of cardinality `2 ^ m` is finite. -/
theorem finite_of_natCard_eq_two_pow {K : Type*} {m : ℕ} (hK : Nat.card K = 2 ^ m) : Finite K :=
  Nat.finite_of_card_ne_zero (hK.trans_ne (pow_ne_zero m two_ne_zero))

section BaseField

variable {K : Type*} [Field K]

/-- A field `K` of cardinality `2 ^ m` forces `0 < m`. -/
theorem pos_of_natCard_eq_two_pow {m : ℕ} (hK : Nat.card K = 2 ^ m) : 0 < m := by
  have _ : Finite K := finite_of_natCard_eq_two_pow hK
  have h1 : 1 < Nat.card K := Finite.one_lt_card
  rw [hK] at h1
  by_contra hle
  have hm0 : m = 0 := Nat.eq_zero_of_not_pos hle
  rw [hm0, pow_zero] at h1
  omega

/-- A field `K` of cardinality `2 ^ m` has characteristic `2`. -/
theorem charP_two_of_natCard_eq_two_pow {m : ℕ} (hK : Nat.card K = 2 ^ m) : CharP K 2 := by
  have _ : Finite K := finite_of_natCard_eq_two_pow hK
  have _ : Fintype K := Fintype.ofFinite K
  obtain ⟨k, hp, hcard⟩ := FiniteField.card K (ringChar K)
  have heq : ringChar K ^ (k : ℕ) = 2 ^ m := by
    rw [← hcard, ← Nat.card_eq_fintype_card, hK]
  have hm0 : 0 < m := pos_of_natCard_eq_two_pow hK
  have h2dvd : 2 ∣ ringChar K ^ (k : ℕ) := heq.symm ▸ dvd_pow_self 2 hm0.ne'
  have h2dvd' : 2 ∣ ringChar K := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
  have hr2 : ringChar K = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd').symm
  exact hr2 ▸ ringChar.charP K

end BaseField

section QuadraticSetup

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A degree-2 field extension `L` over `K` with `Nat.card K = 2 ^ m` is finite. -/
theorem finite_of_finrank_eq_two {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) : Finite L := by
  have _ : Finite K := finite_of_natCard_eq_two_pow hK
  have _ : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  exact Finite.of_equiv _ (Module.Free.chooseBasis K L).equivFun.toEquiv.symm

/-- In a quadratic extension `L / K` with `|K| = 2 ^ m`, `Nat.card L = (2 ^ m) ^ 2`. -/
theorem natCard_extension_eq_sq {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) : Nat.card L = (2 ^ m) ^ 2 := by
  have _ : Finite K := finite_of_natCard_eq_two_pow hK
  have _ : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hK, hfin]

/-- An algebra `L` over a field `K` of cardinality `2 ^ m` has characteristic `2`. -/
theorem charP_extension_two_of_natCard_eq_two_pow {m : ℕ} (hK : Nat.card K = 2 ^ m) :
    CharP L 2 := by
  have _ : CharP K 2 := charP_two_of_natCard_eq_two_pow hK
  exact charP_of_injective_algebraMap (algebraMap K L).injective 2

private theorem add_self_eq_zero_ext {m : ℕ} (hK : Nat.card K = 2 ^ m) (x : L) : x + x = 0 := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  exact CharTwo.add_self_eq_zero x

/-- Raising to the `2 ^ m`-th power in `L` is additive when `|K| = 2 ^ m`. -/
theorem add_pow_two_pow {m : ℕ} (hK : Nat.card K = 2 ^ m) (x y : L) :
    (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m) := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact add_pow_char_pow x y 2 m

/-- An element `x : L` lies in `Set.range (algebraMap K L)` iff `x ^ (2 ^ m) = x`. -/
theorem pow_two_pow_eq_self_iff_mem_range {m : ℕ} (hK : Nat.card K = 2 ^ m) (x : L) :
    x ^ (2 ^ m) = x ↔ x ∈ Set.range (algebraMap K L) := by
  have _ : Finite K := finite_of_natCard_eq_two_pow hK
  rw [← hK]
  exact TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap x

/-- Every element in the image of `K` satisfies `(algebraMap K L c) ^ (2 ^ m) = algebraMap K L c`.
-/
theorem algebraMap_pow_two_pow {m : ℕ} (hK : Nat.card K = 2 ^ m) (c : K) :
    (algebraMap K L c) ^ (2 ^ m) = algebraMap K L c :=
  (pow_two_pow_eq_self_iff_mem_range hK (algebraMap K L c)).mpr ⟨c, rfl⟩

/-- In a quadratic extension `L / K` with `|K| = 2 ^ m`, the `2 ^ m`-power Frobenius is an
involution: `(x ^ (2 ^ m)) ^ (2 ^ m) = x`. -/
theorem pow_two_pow_pow_two_pow {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (x : L) :
    (x ^ (2 ^ m)) ^ (2 ^ m) = x := by
  have _ : Finite K := finite_of_natCard_eq_two_pow hK
  have _ : Algebra.IsQuadraticExtension K L := by
    constructor
    exact hfin
  rw [← hK]
  exact TauCeti.FiniteField.pow_natCard_pow_natCard x

/-- Every `x : L` satisfies `x ^ ((2 ^ m) ^ 2) = x`. -/
theorem pow_sq_two_pow_eq_self {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (x : L) : x ^ ((2 ^ m) ^ 2) = x := by
  rw [sq, pow_mul, pow_two_pow_pow_two_pow hK hfin]

/-- In a quadratic extension `L / K` with `|K| = 2 ^ m`, `algebraMap K L (Algebra.trace K L x)`
equals `(tracePoly L (2 ^ m)).eval x = x + x ^ (2 ^ m)`. -/
theorem algebraMap_trace_eq_eval_tracePoly {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (x : L) :
    algebraMap K L (Algebra.trace K L x) = (tracePoly L (2 ^ m)).eval x := by
  have _ : Finite K := finite_of_natCard_eq_two_pow hK
  have _ : Finite L := finite_of_finrank_eq_two hK hfin
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hfin, hK]
  simp [Finset.sum_range_succ, eval_tracePoly]

/-- `tracePoly L (2 ^ m)` is `2 ^ m`-linearized. -/
theorem isQLinearized_tracePoly {m : ℕ} : (tracePoly L (2 ^ m)).IsQLinearized (2 ^ m) := by
  rw [tracePoly_def]
  simpa using (Polynomial.IsQLinearized.X (R := L) (2 ^ m)).add
    (Polynomial.IsQLinearized.X_pow (R := L) (2 ^ m) 1)

/-- `tracePoly L (2 ^ m)` is additive on `L`. -/
theorem eval_tracePoly_add {m : ℕ} (hK : Nat.card K = 2 ^ m) (x y : L) :
    (tracePoly L (2 ^ m)).eval (x + y) =
      (tracePoly L (2 ^ m)).eval x + (tracePoly L (2 ^ m)).eval y := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  simp only [eval_tracePoly, add_pow_two_pow hK]
  ring

/-- `tracePoly L (2 ^ m)` commutes with squaring: `Tr(x^2) = Tr(x)^2`. -/
theorem eval_tracePoly_sq {m : ℕ} (hK : Nat.card K = 2 ^ m) (x : L) :
    (tracePoly L (2 ^ m)).eval (x ^ 2) = ((tracePoly L (2 ^ m)).eval x) ^ 2 := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  rw [eval_tracePoly, eval_tracePoly, add_pow_char]
  rw [← pow_mul, ← pow_mul, mul_comm 2 (2 ^ m)]

/-- `tracePoly L (2 ^ m)` commutes with `x ↦ x ^ (2 ^ m)`: `Tr(x ^ q) = Tr(x)`. -/
theorem eval_tracePoly_pow_two_pow {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (x : L) :
    (tracePoly L (2 ^ m)).eval (x ^ (2 ^ m)) = (tracePoly L (2 ^ m)).eval x := by
  rw [eval_tracePoly, eval_tracePoly, pow_two_pow_pow_two_pow hK hfin, add_comm]

/-- Any value of `tracePoly L (2 ^ m)` is fixed by the `q`-power Frobenius (`Tr(x) ^ q = Tr(x)`). -/
theorem eval_tracePoly_pow_two_pow_self {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (x : L) :
    ((tracePoly L (2 ^ m)).eval x) ^ (2 ^ m) = (tracePoly L (2 ^ m)).eval x := by
  rw [eval_tracePoly, add_pow_two_pow hK, pow_two_pow_pow_two_pow hK hfin, add_comm]

/-- Values of `tracePoly L (2 ^ m)` lie in `Set.range (algebraMap K L)`. -/
theorem eval_tracePoly_mem_range {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (x : L) :
    (tracePoly L (2 ^ m)).eval x ∈ Set.range (algebraMap K L) :=
  (pow_two_pow_eq_self_iff_mem_range hK _).mp (eval_tracePoly_pow_two_pow_self hK hfin x)

/-- If `c ^ (2 ^ m) = c`, then `tracePoly` pulls `c` out: `Tr(c * x) = c * Tr(x)`. -/
theorem eval_tracePoly_mul_of_pow_eq {m : ℕ} {c : L} (hc : c ^ (2 ^ m) = c) (x : L) :
    (tracePoly L (2 ^ m)).eval (c * x) = c * (tracePoly L (2 ^ m)).eval x := by
  rw [eval_tracePoly, eval_tracePoly, mul_pow, hc, mul_add]

/-- If `c ^ (2 ^ m) = c`, then `Tr(c) = 0`. -/
theorem eval_tracePoly_of_pow_eq {m : ℕ} (hK : Nat.card K = 2 ^ m) {c : L}
    (hc : c ^ (2 ^ m) = c) : (tracePoly L (2 ^ m)).eval c = 0 := by
  rw [eval_tracePoly, hc]
  exact add_self_eq_zero_ext hK c

/-- An element `x : L` satisfies `Tr(x) = 0` iff `x ∈ Set.range (algebraMap K L)`. -/
theorem eval_tracePoly_eq_zero_iff_mem_range {m : ℕ} (hK : Nat.card K = 2 ^ m) (x : L) :
    (tracePoly L (2 ^ m)).eval x = 0 ↔ x ∈ Set.range (algebraMap K L) := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  rw [eval_tracePoly, add_comm, CharTwo.add_eq_zero, pow_two_pow_eq_self_iff_mem_range hK]

/-- In characteristic `2`, `Tr(1) = 0`. -/
theorem eval_tracePoly_one {m : ℕ} (hK : Nat.card K = 2 ^ m) :
    (tracePoly L (2 ^ m)).eval 1 = 0 :=
  eval_tracePoly_of_pow_eq hK (one_pow _)

/-- `Tr(Tr(x)) = 0`. -/
theorem eval_tracePoly_eval_tracePoly {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (x : L) :
    (tracePoly L (2 ^ m)).eval ((tracePoly L (2 ^ m)).eval x) = 0 :=
  eval_tracePoly_of_pow_eq hK (eval_tracePoly_pow_two_pow_self hK hfin x)

/-- If `c ∈ Set.range (algebraMap K L)`, then `Tr(c * x) = c * Tr(x)`. -/
theorem eval_tracePoly_mul_of_mem_range {m : ℕ} (hK : Nat.card K = 2 ^ m) {c : L}
    (hc : c ∈ Set.range (algebraMap K L)) (x : L) :
    (tracePoly L (2 ^ m)).eval (c * x) = c * (tracePoly L (2 ^ m)).eval x :=
  eval_tracePoly_mul_of_pow_eq ((pow_two_pow_eq_self_iff_mem_range hK c).mpr hc) x

/-- `Tr(Tr(y) * x) = Tr(y) * Tr(x)`. -/
theorem eval_tracePoly_mul_tracePoly {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (y x : L) :
    (tracePoly L (2 ^ m)).eval ((tracePoly L (2 ^ m)).eval y * x) =
      (tracePoly L (2 ^ m)).eval y * (tracePoly L (2 ^ m)).eval x :=
  eval_tracePoly_mul_of_pow_eq (eval_tracePoly_pow_two_pow_self hK hfin y) x

/-- Universal identity $\mathrm{Tr}_q^{q^2}(x^3 + x^{q+2}) = (\mathrm{Tr}_q^{q^2}(x))^3$ in a
characteristic-2 quadratic extension. -/
theorem eval_tracePoly_cube_add_pow_add_two {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (x : L) :
    (tracePoly L (2 ^ m)).eval (x ^ 3 + x ^ (2 ^ m + 2)) =
      ((tracePoly L (2 ^ m)).eval x) ^ 3 := by
  have hx : x ^ 3 + x ^ (2 ^ m + 2) = (tracePoly L (2 ^ m)).eval x * x ^ 2 := by
    rw [eval_tracePoly]
    ring
  rw [hx, eval_tracePoly_mul_tracePoly hK hfin, eval_tracePoly_sq hK]
  ring

/-- Characterization of $\mathrm{Tr}_q^{q^2}(\gamma + \gamma^2) = 0$ as
$\gamma \in \mathbb{F}_q$ or $\mathrm{Tr}_q^{q^2}(\gamma) = 1$. -/
theorem eval_tracePoly_add_sq_eq_zero_iff {m : ℕ} (hK : Nat.card K = 2 ^ m) (γ : L) :
    (tracePoly L (2 ^ m)).eval (γ + γ ^ 2) = 0 ↔
      γ ∈ Set.range (algebraMap K L) ∨ (tracePoly L (2 ^ m)).eval γ = 1 := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  rw [eval_tracePoly_add hK, eval_tracePoly_sq hK, ← eval_tracePoly_eq_zero_iff_mem_range hK]
  set u := (tracePoly L (2 ^ m)).eval γ
  have hfac : u + u ^ 2 = u * (u + 1) := by ring
  rw [hfac, mul_eq_zero, CharTwo.add_eq_zero]

/-- `Algebra.trace K L x = 0` iff `(tracePoly L (2 ^ m)).eval x = 0`. -/
theorem trace_eq_zero_iff_eval_tracePoly {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (x : L) :
    Algebra.trace K L x = 0 ↔ (tracePoly L (2 ^ m)).eval x = 0 := by
  rw [← algebraMap_trace_eq_eval_tracePoly hK hfin, map_eq_zero_iff _ (algebraMap K L).injective]

/-- `Algebra.trace K L x = 1` iff `(tracePoly L (2 ^ m)).eval x = 1`. -/
theorem trace_eq_one_iff_eval_tracePoly {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (x : L) :
    Algebra.trace K L x = 1 ↔ (tracePoly L (2 ^ m)).eval x = 1 := by
  rw [← algebraMap_trace_eq_eval_tracePoly hK hfin, ← map_one (algebraMap K L),
    (algebraMap K L).injective.eq_iff]

/-- `Algebra.trace K L x = 0` iff `x ∈ Set.range (algebraMap K L)`. -/
theorem trace_eq_zero_iff_mem_range {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (x : L) :
    Algebra.trace K L x = 0 ↔ x ∈ Set.range (algebraMap K L) := by
  rw [trace_eq_zero_iff_eval_tracePoly hK hfin, eval_tracePoly_eq_zero_iff_mem_range hK]

/-- `Algebra.trace K L (γ + γ ^ 2) = 0` iff `γ ∈ Set.range (algebraMap K L)` or
`Algebra.trace K L γ = 1`. -/
theorem trace_add_sq_eq_zero_iff {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (γ : L) :
    Algebra.trace K L (γ + γ ^ 2) = 0 ↔
      γ ∈ Set.range (algebraMap K L) ∨ Algebra.trace K L γ = 1 := by
  rw [trace_eq_zero_iff_eval_tracePoly hK hfin, eval_tracePoly_add_sq_eq_zero_iff hK,
    trace_eq_one_iff_eval_tracePoly hK hfin]

/-- Basis decomposition identity: when `Tr(α) = 1`, `Tr((1 + α) * y) + α * Tr(y) = y`. -/
theorem eval_tracePoly_one_add_mul_add_mul {m : ℕ} (hK : Nat.card K = 2 ^ m)
    {α : L} (hα : (tracePoly L (2 ^ m)).eval α = 1) (y : L) :
    (tracePoly L (2 ^ m)).eval ((1 + α) * y) + α * (tracePoly L (2 ^ m)).eval y = y := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  have hαq : α ^ (2 ^ m) = α + 1 := by
    have h1 : α + α ^ (2 ^ m) = 1 := by simpa [eval_tracePoly] using hα
    exact (CharTwo.add_eq_iff_eq_add.mp (add_comm α (α ^ (2 ^ m)) ▸ h1)).trans (add_comm 1 α)
  have h1αq : (1 + α) ^ (2 ^ m) = α := by
    rw [add_pow_two_pow hK, one_pow, hαq, add_comm α 1, ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]
  simp only [eval_tracePoly, mul_pow, h1αq]
  have h2a : α * y + α * y = 0 := CharTwo.add_self_eq_zero (α * y)
  have h2ayq : α * y ^ (2 ^ m) + α * y ^ (2 ^ m) = 0 :=
    CharTwo.add_self_eq_zero (α * y ^ (2 ^ m))
  linear_combination h2a + h2ayq

/-- Any `α : L` with `Tr(α) = 1` does not lie in `Set.range (algebraMap K L)`. -/
theorem notMem_range_of_eval_tracePoly_eq_one {m : ℕ} (hK : Nat.card K = 2 ^ m)
    {α : L} (hα : (tracePoly L (2 ^ m)).eval α = 1) :
    α ∉ Set.range (algebraMap K L) := by
  rintro ⟨k, rfl⟩
  rw [eval_tracePoly_of_pow_eq hK (algebraMap_pow_two_pow hK k)] at hα
  exact zero_ne_one hα

/-- Existence of `α ∈ L` with `Tr(α) = 1` (hence `α ∉ K`). -/
theorem exists_eval_tracePoly_eq_one {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) :
    ∃ α : L, α ∉ Set.range (algebraMap K L) ∧ (tracePoly L (2 ^ m)).eval α = 1 := by
  have _ : Finite K := finite_of_natCard_eq_two_pow hK
  have _ : Finite L := finite_of_finrank_eq_two hK hfin
  obtain ⟨α, hα⟩ := FiniteField.trace_surjective (K := K) (L := L) 1
  have htr : (tracePoly L (2 ^ m)).eval α = 1 := by
    rw [← algebraMap_trace_eq_eval_tracePoly hK hfin, hα, map_one]
  exact ⟨α, notMem_range_of_eval_tracePoly_eq_one hK htr, htr⟩

/-- Surjectivity of `x ↦ Tr(α * x)` onto `Set.range (algebraMap K L)` for `α ≠ 0`. -/
theorem surjective_eval_tracePoly_mul {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) {α : L} (hα : α ≠ 0) (c : K) :
    ∃ x : L, (tracePoly L (2 ^ m)).eval (α * x) = algebraMap K L c := by
  have _ : Finite K := finite_of_natCard_eq_two_pow hK
  have _ : Finite L := finite_of_finrank_eq_two hK hfin
  obtain ⟨y, hy⟩ := FiniteField.trace_surjective (K := K) (L := L) c
  refine ⟨α⁻¹ * y, ?_⟩
  rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul, ← algebraMap_trace_eq_eval_tracePoly hK hfin, hy]

/-- Uniqueness of coordinates in the `{1, α}` basis over `K` when `Tr(α) = 1`:
`a₁ + α * b₁ = a₂ + α * b₂` with `aᵢ, bᵢ` fixed by `q`-Frobenius implies `a₁ = a₂` and `b₁ = b₂`. -/
theorem eq_of_add_mul_eq_add_mul {m : ℕ} (hK : Nat.card K = 2 ^ m)
    {α : L} (hα : (tracePoly L (2 ^ m)).eval α = 1)
    {a₁ b₁ a₂ b₂ : L} (ha₁ : a₁ ^ (2 ^ m) = a₁) (hb₁ : b₁ ^ (2 ^ m) = b₁)
    (ha₂ : a₂ ^ (2 ^ m) = a₂) (hb₂ : b₂ ^ (2 ^ m) = b₂)
    (heq : a₁ + α * b₁ = a₂ + α * b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by
    have htr := congrArg (tracePoly L (2 ^ m)).eval heq
    rw [eval_tracePoly_add hK, eval_tracePoly_add hK, eval_tracePoly_of_pow_eq hK ha₁,
      eval_tracePoly_of_pow_eq hK ha₂, zero_add, zero_add,
      mul_comm α b₁, eval_tracePoly_mul_of_pow_eq hb₁ α,
      mul_comm α b₂, eval_tracePoly_mul_of_pow_eq hb₂ α, hα, mul_one, mul_one] at htr
    exact htr
  subst hb
  exact ⟨add_right_cancel heq, rfl⟩

end QuadraticSetup

/-! ### 2. The Subfields $\mathbb{F}_2$ and $\mathbb{F}_{2^2}$ Inside $L$ -/

/-- The subfield $\mathbb{F}_{2^2} = \{x \in L \mid x^4 = x\}$ of `L` when `|K| = 2 ^ m`. -/
def subfieldFour (L : Type*) [Field L] {K : Type*} [Field K] [Algebra K L]
    {m : ℕ} (hK : Nat.card K = 2 ^ m) : Subfield L :=
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  { carrier := {x : L | x ^ 4 = x}
    mul_mem' := fun {a b} ha hb ↦ by dsimp at ha hb ⊢; rw [mul_pow, ha, hb]
    one_mem' := by dsimp; norm_num
    add_mem' := fun {a b} ha hb ↦ by
      dsimp at ha hb ⊢
      have h4 : (a + b) ^ (2 ^ 2) = a ^ (2 ^ 2) + b ^ (2 ^ 2) := add_pow_char_pow a b 2 2
      norm_num at h4
      rw [h4, ha, hb]
    zero_mem' := by dsimp; norm_num
    neg_mem' := fun {a} ha ↦ by dsimp at ha ⊢; rwa [CharTwo.neg_eq]
    inv_mem' := fun {a} ha ↦ by dsimp at ha ⊢; rw [inv_pow, ha] }

section SubfieldFour

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

@[simp, grind =]
theorem mem_subfieldFour {m : ℕ} (hK : Nat.card K = 2 ^ m) {x : L} :
    x ∈ subfieldFour L hK ↔ x ^ 4 = x :=
  Iff.rfl

/-- An element `x : L` lies in the prime subfield `(⊥ : Subfield L) = \mathbb{F}_2` iff
`x ^ 2 = x` (equivalently `x = 0 ∨ x = 1`). -/
theorem mem_bot_subfield_iff {m : ℕ} (hK : Nat.card K = 2 ^ m) {x : L} :
    x ∈ (⊥ : Subfield L) ↔ x ^ 2 = x := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  let F2 : Subfield L :=
    { carrier := {y : L | y = 0 ∨ y = 1}
      mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
      one_mem' := Or.inr rfl
      add_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl)
        · exact Or.inl (add_zero 0)
        · exact Or.inr (zero_add 1)
        · exact Or.inr (add_zero 1)
        · exact Or.inl (CharTwo.add_self_eq_zero 1)
      zero_mem' := Or.inl rfl
      neg_mem' := by
        rintro a (rfl | rfl)
        · exact Or.inl neg_zero
        · exact Or.inr (CharTwo.neg_eq 1)
      inv_mem' := by rintro a (rfl | rfl) <;> simp }
  have hsq_iff : x ^ 2 = x ↔ x = 0 ∨ x = 1 := by
    constructor
    · intro h
      have hmul : x * (x - 1) = 0 := by linear_combination h
      exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp
    · rintro (rfl | rfl) <;> norm_num
  rw [hsq_iff]
  constructor
  · intro hx
    exact (bot_le : (⊥ : Subfield L) ≤ F2) hx
  · rintro (rfl | rfl)
    · exact (⊥ : Subfield L).zero_mem
    · exact (⊥ : Subfield L).one_mem

/-- `subfieldFour L hK` has cardinality `4` inside any quadratic extension `L / K` with
`|K| = 2 ^ m`. -/
theorem natCard_subfieldFour {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) : Nat.card (subfieldFour L hK) = 4 := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  have _ : Finite L := finite_of_finrank_eq_two hK hfin
  let _ : Algebra (ZMod 2) L := ZMod.algebra L 2
  have hLcard : Nat.card L = 2 ^ (2 * m) := by
    rw [natCard_extension_eq_sq hK hfin, ← pow_mul, mul_comm]
  have hfin2 : Module.finrank (ZMod 2) L = 2 * m := by
    have hpow := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := L)
    rw [Nat.card_zmod, hLcard] at hpow
    exact Nat.pow_right_injective le_rfl hpow.symm
  let F4 := IntermediateField.frobeniusPow (ZMod 2) L 2
  have hF4card : Nat.card F4 = 4 := by
    have hdvd : 2 ∣ Module.finrank (ZMod 2) L := ⟨m, hfin2⟩
    rw [IntermediateField.natCard_frobeniusPow_of_dvd hdvd, Nat.card_zmod]
    norm_num
  have hiff : ∀ x : L, x ∈ F4 ↔ x ∈ subfieldFour L hK := fun x ↦ by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod, mem_subfieldFour]
    norm_num
  exact (Nat.card_congr (Equiv.subtypeEquivRight hiff)).symm.trans hF4card

/-- `subfieldFour L hK` is the unique subfield of `L` of cardinality `4`. -/
theorem eq_subfieldFour_of_natCard_eq_four {E : Subfield L} {m : ℕ}
    (hK : Nat.card K = 2 ^ m) (hfin : Module.finrank K L = 2) (hE : Nat.card E = 4) :
    E = subfieldFour L hK := by
  have _ : Finite L := finite_of_finrank_eq_two hK hfin
  have _ : Fintype L := Fintype.ofFinite L
  have _ : Fintype E := Fintype.ofFinite E
  have _ : Fintype (subfieldFour L hK) := Fintype.ofFinite (subfieldFour L hK)
  have hle : E ≤ subfieldFour L hK := by
    intro x hx
    rw [mem_subfieldFour]
    rcases eq_or_ne x 0 with rfl | hx0
    · norm_num
    · have hcardE : Fintype.card E = 4 := by rwa [← Nat.card_eq_fintype_card]
      have hxE0 : (⟨x, hx⟩ : E) ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
      have hpow3 : (⟨x, hx⟩ : E) ^ 3 = 1 := by
        simpa [hcardE] using FiniteField.pow_card_sub_one_eq_one (⟨x, hx⟩ : E) hxE0
      have hval3 : x ^ 3 = 1 := by simpa using congrArg E.subtype hpow3
      calc
        x ^ 4 = x ^ 3 * x := by ring
        _ = 1 * x := by rw [hval3]
        _ = x := one_mul x
  have hbij : Function.Bijective (Subfield.inclusion hle) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨(Subfield.inclusion hle).injective, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hE, natCard_subfieldFour hK hfin]
  ext x
  refine ⟨fun hx ↦ hle hx, fun hx ↦ ?_⟩
  obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 ⟨x, hx⟩
  have heq : y = x := congrArg Subtype.val hyx
  exact heq ▸ hy

/-- Characterization of $\gamma \in \mathbb{F}_{2^2} \setminus \mathbb{F}_2$ as
$\gamma^2 + \gamma + 1 = 0$. -/
theorem mem_subfieldFour_and_notMem_bot_iff {m : ℕ} (hK : Nat.card K = 2 ^ m) {γ : L} :
    (γ ∈ subfieldFour L hK ∧ γ ∉ (⊥ : Subfield L)) ↔ γ ^ 2 + γ + 1 = 0 := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  rw [mem_subfieldFour, mem_bot_subfield_iff hK]
  constructor
  · rintro ⟨h4, h2⟩
    have hmul : (γ ^ 2 + γ) * (γ ^ 2 + γ + 1) = 0 := by
      have hfac : (γ ^ 2 + γ) * (γ ^ 2 + γ + 1) = (γ ^ 2 + γ) ^ 2 + (γ ^ 2 + γ) := by ring
      have hsq : (γ ^ 2 + γ) ^ 2 = γ ^ 4 + γ ^ 2 := by
        rw [add_pow_char, ← pow_mul]
      rw [hfac, hsq, h4, add_comm γ (γ ^ 2), CharTwo.add_self_eq_zero]
    refine (mul_eq_zero.mp hmul).resolve_left fun h0 ↦ h2 ?_
    exact CharTwo.add_eq_zero.mp h0
  · intro h0
    have h2 : γ ^ 2 ≠ γ := by
      intro heq
      rw [heq, CharTwo.add_self_eq_zero, zero_add] at h0
      exact one_ne_zero h0
    have h3 : γ ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero h0
    refine ⟨?_, h2⟩
    calc
      γ ^ 4 = γ ^ 3 * γ := by ring
      _ = 1 * γ := by rw [h3]
      _ = γ := one_mul γ

/-- Characterization of $\gamma \in \mathbb{F}_{2^2} \setminus \{1\}$ as
$\gamma = 0 \vee \gamma^2 + \gamma + 1 = 0$. -/
theorem mem_subfieldFour_and_ne_one_iff {m : ℕ} (hK : Nat.card K = 2 ^ m) {γ : L} :
    (γ ∈ subfieldFour L hK ∧ γ ≠ 1) ↔ γ = 0 ∨ γ ^ 2 + γ + 1 = 0 := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  constructor
  · rintro ⟨h4, hne1⟩
    rcases eq_or_ne γ 0 with rfl | hne0
    · exact Or.inl rfl
    · right
      refine (mem_subfieldFour_and_notMem_bot_iff hK).mp ⟨h4, ?_⟩
      rw [mem_bot_subfield_iff hK]
      intro h2
      have hmul : γ * (γ + 1) = 0 := by
        rw [mul_add, mul_one, ← sq, h2, CharTwo.add_self_eq_zero]
      exact hne1 (CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne0))
  · rintro (rfl | h0)
    · exact ⟨(subfieldFour L hK).zero_mem, zero_ne_one⟩
    · obtain ⟨h4, hnot⟩ := (mem_subfieldFour_and_notMem_bot_iff hK).mpr h0
      exact ⟨h4, fun h1 ↦ hnot (h1 ▸ (⊥ : Subfield L).one_mem)⟩

/-- In odd degree `m`, any root `ω` of `ω ^ 2 + ω + 1 = 0` in `L` satisfies
`ω ^ (2 ^ m) = ω + 1` and `Tr(ω) = 1`. -/
theorem pow_two_pow_of_sq_add_self_add_one {m : ℕ} (hK : Nat.card K = 2 ^ m) (hm : Odd m)
    {ω : L} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ (2 ^ m) = ω + 1 ∧ (tracePoly L (2 ^ m)).eval ω = 1 := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have h2m_mod : 2 ^ m ≡ 2 [MOD 3] := by
    rcases hm with ⟨k, rfl⟩
    rw [pow_add, pow_one]
    have h4k : (4 : ℕ) ^ k ≡ 1 [MOD 3] := by
      simpa using (Nat.ModEq.pow k (show 4 ≡ 1 [MOD 3] by decide))
    simpa [pow_mul] using h4k.mul_right 2
  have hpow : ω ^ (2 ^ m) = ω ^ 2 := by
    obtain ⟨j, hj⟩ : ∃ j, 2 ^ m = 3 * j + 2 := by
      have hmpos : 0 < m := pos_of_natCard_eq_two_pow hK
      have hge2 : 2 ≤ 2 ^ m := Nat.le_self_pow hmpos.ne' 2
      rcases (Nat.modEq_iff_dvd' hge2).mp h2m_mod.symm with ⟨j, hj⟩
      exact ⟨j, by omega⟩
    rw [hj, pow_add, pow_mul, hω3, one_pow, one_mul]
  have hω2 : ω ^ 2 = ω + 1 := CharTwo.add_eq_zero.mp (by rwa [add_assoc] at hω)
  refine ⟨hpow.trans hω2, ?_⟩
  rw [eval_tracePoly, hpow, hω2, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Every quadratic extension `L / K` with `|K| = 2 ^ m` contains `ω ∈ subfieldFour L hK \ ⊥`
(satisfying `ω ^ 2 + ω + 1 = 0`). -/
theorem exists_mem_subfieldFour_notMem_bot {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) :
    ∃ ω : L, ω ∈ subfieldFour L hK ∧ ω ∉ (⊥ : Subfield L) := by
  obtain ⟨ωSub, hω0⟩ :=
    TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four
      (natCard_subfieldFour (L := L) hK hfin)
  have hval : (ωSub : L) ^ 2 + (ωSub : L) + 1 = 0 := by
    simpa using congrArg (subfieldFour L hK).subtype hω0
  exact ⟨ωSub, (mem_subfieldFour_and_notMem_bot_iff hK).mpr hval⟩

end SubfieldFour

end Papers.arxiv_2601_02919

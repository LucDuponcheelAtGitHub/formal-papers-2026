module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Shiu, "Admissible sets of integers
   in imaginary quadratic fields of class number 1", arXiv:2610.34556v2,
   https://arxiv.org/abs/2610.34556v2. Original paper copyright (c) 2026 Daniel Shiu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers
public import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
import Mathlib.Algebra.QuadraticAlgebra.Int
import TauCeti.Algebra.QuadraticAlgebra.AlgEquiv
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Canonical Quadratic Models, Norm Primality, and Prime-Counting Discs

This module develops the algebraic number field infrastructure for Daniel Shiu's
*Admissible sets of integers in imaginary quadratic fields of class number 1*
(`arXiv:2610.34556v2`).
It establishes the canonical rational quadratic models $\mathbb{Q}(\sqrt{-\Delta})$ for the nine
Heegner discriminants $\Delta \in \{3, 4, 7, 8, 11, 19, 43, 67, 163\}$, constructs explicit
integral coordinate rings matching the generators $i$, $\sqrt{-2}$, and
$\alpha_\Delta = (-1 + \sqrt{-\Delta})/2$ used in the paper, proves a decidable norm criterion
for prime elements in imaginary quadratic rings of integers of class number one, defines the
norm-disc sets and prime-counting function $\pi(\xi, A)$ together with explicit coordinate-box
`Finset` formulas, and proves the unit-group cardinalities $w \in \{2, 4, 6\}$ and the $w$-to-$1$
prime-element-to-prime-ideal multiplicity identity at the origin.

## Main declarations

* `Papers.arxiv_2610_34556.heegnerField`: the canonical rational quadratic algebra model
  `QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0` representing $\mathbb{Q}(\sqrt{-\Delta})$, with degree
  `finrank_heegnerField`, field discriminant `discr_heegnerField`, class number one
  `classNumber_heegnerField`, PID structure `isPrincipalIdealRing_ringOfIntegers_heegnerField`,
  and UFD structure `uniqueFactorizationMonoid_ringOfIntegers_heegnerField`.
* `Papers.arxiv_2610_34556.ringOfIntegersFourEquivGaussianInt`,
  `Papers.arxiv_2610_34556.ringOfIntegersEightEquiv`, and
  `Papers.arxiv_2610_34556.ringOfIntegersShiuOrderEquiv`: explicit ring and `ℤ`-algebra
  equivalences from $\mathcal{O}_{\mathbb{Q}(\sqrt{-\Delta})}$ to `GaussianInt`, `orderEight`
  ($\mathbb{Z}[\sqrt{-2}]$), and `shiuOrder Δ` ($\mathbb{Z}[(-1 + \sqrt{-\Delta})/2]$), together
  with exact norm and trace formulas and comparison with `QuadraticAlgebra.ringOfIntegersEquivHalf`
  ($\mathbb{Z}[(1 + \sqrt{-\Delta})/2]$).
* `Papers.arxiv_2610_34556.norm_int_nonneg_of_discr_neg`,
  `Papers.arxiv_2610_34556.isUnit_iff_norm_int_eq_one_of_discr_neg`, and
  `Papers.arxiv_2610_34556.prime_iff_norm_prime_or_sq_of_classNumber_eq_one`: nonnegativity of
  the integer norm, norm-one characterization of units, and norm characterization of prime
  elements in imaginary quadratic fields of class number one, formalized in Lean with standard
  axioms.
* `Papers.arxiv_2610_34556.normDiscSet` and `Papers.arxiv_2610_34556.discPrimeCount`: the
  closed norm disc $\{\eta \in \mathcal{O}_K : |\mathcal{N}(\eta - \xi)| \le A\}$ and its count of
  prime elements $\pi(\xi, A)$, with finiteness and explicit `Finset` coordinate-box formulas on
  `GaussianInt`, `orderEight`, and `shiuOrder Δ`.
* `Papers.arxiv_2610_34556.card_units_heegnerField_three`,
  `Papers.arxiv_2610_34556.card_units_heegnerField_four`,
  `Papers.arxiv_2610_34556.card_units_heegnerField_of_gt_four`, and
  `Papers.arxiv_2610_34556.discPrimeCount_zero_eq_card_units_mul_card_primeIdeals`: unit counts
  and the $w$-to-$1$ prime-ideal multiplicity identity $\pi(0, A) = w \cdot \#\{\mathfrak{p} :
  \mathcal{N}\mathfrak{p} \le A\}$.

## Source correspondence

* Section 1 (`admissible_gauss.tex`, lines 68--124): Heegner fields $\mathbb{Q}(\sqrt{-\Delta})$,
  binary quadratic norm forms $a^2 + b^2$, $a^2 + 2b^2$, $a^2 - ab + db^2$ ($d = (1 + \Delta)/4$),
  norm discs, and $\pi(\xi, A)$.
* Section 4 (`admissible_gauss.tex`, lines 288--306) & Appendix A (lines 375--717): integral basis
  generators $i$, $\sqrt{-2}$, $\omega$, and $\alpha_\Delta$.
* Section 5 (`admissible_gauss.tex`, lines 310--316): unit counts $w \in \{6, 4, 2\}$ and the
  identity $\pi(0, A) = w \sum_{\mathfrak{p} : \mathcal{N}\mathfrak{p} \le A} 1$ (in Equation `(7)`
  on line 315 the heuristic asymptotic display writes $<$ in the subscript while Section 1 defines
  $\pi(\xi, A)$ with $\le A$; both the exact $\le A$ identity for `discPrimeCount` and the strict
  $< A$ variant are provided).
-/

public section

open Polynomial NumberField
open scoped NumberField

namespace Papers.arxiv_2610_34556

/-! ### 1. Canonical Heegner Number Fields -/

/-- The canonical rational quadratic algebra model `QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0` for the
quadratic algebra $\mathbb{Q}(\sqrt{-\Delta})$ associated to a natural number $\Delta$. When
$\Delta \neq 0$, $-\Delta$ has no rational square root, so `heegnerField Δ` carries canonical
`Field` and `NumberField` instances from `TauCeti.NumberTheory.NumberField.QuadraticAlgebra`. -/
abbrev heegnerField (Δ : ℕ) : Type :=
  QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0

/-- Every discriminant absolute value in `TauCeti.heegnerDiscriminants`
(`{3, 4, 7, 8, 11, 19, 43, 67, 163}`) is nonzero. -/
theorem neZero_of_mem_heegnerDiscriminants {Δ : ℕ} (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) :
    NeZero Δ := by
  rw [TauCeti.mem_heegnerDiscriminants] at hΔ
  refine ⟨?_⟩
  omega

/-- The rational degree `[heegnerField Δ : ℚ]` is `2` for every `Δ`. -/
theorem finrank_heegnerField (Δ : ℕ) :
    Module.finrank ℚ (heegnerField Δ) = 2 :=
  QuadraticAlgebra.finrank_eq_two ((-Δ : ℤ) : ℚ) 0

/-- Explicit `ℚ`-algebra equivalence `heegnerField 4 ≃ₐ[ℚ] heegnerField 1`
rescaling the generator $\sqrt{-4} \mapsto 2 i$, i.e., $\langle x, y \rangle \mapsto
\langle x, 2 y \rangle$. -/
def heegnerFieldFourAlgEquiv :
    heegnerField 4 ≃ₐ[ℚ] heegnerField 1 :=
  QuadraticAlgebra.smulOmegaEquiv (Units.mk0 (2 : ℚ) two_ne_zero) (by norm_num)

/-- Real coordinate under `heegnerFieldFourAlgEquiv`. -/
@[simp]
theorem heegnerFieldFourAlgEquiv_apply_re (z : heegnerField 4) :
    (heegnerFieldFourAlgEquiv z).re = z.re :=
  QuadraticAlgebra.smulOmegaEquiv_apply_re _ _ z

/-- Imaginary coordinate under `heegnerFieldFourAlgEquiv`. -/
@[simp]
theorem heegnerFieldFourAlgEquiv_apply_im (z : heegnerField 4) :
    (heegnerFieldFourAlgEquiv z).im = 2 * z.im :=
  QuadraticAlgebra.smulOmegaEquiv_apply_im _ _ z

/-- Explicit `ℚ`-algebra equivalence `heegnerField 8 ≃ₐ[ℚ] heegnerField 2`
rescaling the generator $\sqrt{-8} \mapsto 2 \sqrt{-2}$, i.e., $\langle x, y \rangle \mapsto
\langle x, 2 y \rangle$. -/
def heegnerFieldEightAlgEquiv :
    heegnerField 8 ≃ₐ[ℚ] heegnerField 2 :=
  QuadraticAlgebra.smulOmegaEquiv (Units.mk0 (2 : ℚ) two_ne_zero) (by norm_num)

/-- Real coordinate under `heegnerFieldEightAlgEquiv`. -/
@[simp]
theorem heegnerFieldEightAlgEquiv_apply_re (z : heegnerField 8) :
    (heegnerFieldEightAlgEquiv z).re = z.re :=
  QuadraticAlgebra.smulOmegaEquiv_apply_re _ _ z

/-- Imaginary coordinate under `heegnerFieldEightAlgEquiv`. -/
@[simp]
theorem heegnerFieldEightAlgEquiv_apply_im (z : heegnerField 8) :
    (heegnerFieldEightAlgEquiv z).im = 2 * z.im :=
  QuadraticAlgebra.smulOmegaEquiv_apply_im _ _ z

private theorem squarefree_neg_of_mem_heegnerNumbers {d : ℕ} (hd : d ∈ TauCeti.heegnerNumbers) :
    Squarefree (-(d : ℤ)) := by
  rw [← Int.squarefree_natAbs, Int.natAbs_neg, Int.natAbs_natCast]
  exact TauCeti.squarefree_of_mem_heegnerNumbers hd

private theorem squarefree_neg_one : Squarefree (-(1 : ℕ) : ℤ) :=
  squarefree_neg_of_mem_heegnerNumbers (by simp)

private theorem squarefree_neg_two : Squarefree (-(2 : ℕ) : ℤ) :=
  squarefree_neg_of_mem_heegnerNumbers (by simp)

/-- For every `Δ ∈ TauCeti.heegnerDiscriminants`, the field discriminant of `heegnerField Δ`
is `-(Δ : ℤ)`. -/
theorem discr_heegnerField {Δ : ℕ} [NeZero Δ] (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) :
    NumberField.discr (heegnerField Δ) = -(Δ : ℤ) := by
  rw [TauCeti.mem_heegnerDiscriminants] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -(3 : ℕ))
      (squarefree_neg_of_mem_heegnerNumbers (by simp)) (by decide)
  · have hd : NumberField.discr (heegnerField 1) = 4 * (-(1 : ℕ) : ℤ) :=
      QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one (d := -(1 : ℕ)) squarefree_neg_one
        (by decide)
    have heq := NumberField.discr_eq_discr_of_ringEquiv (heegnerField 4)
      heegnerFieldFourAlgEquiv.toRingEquiv
    exact heq.trans (by omega)
  · exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -(7 : ℕ))
      (squarefree_neg_of_mem_heegnerNumbers (by simp)) (by decide)
  · have hd : NumberField.discr (heegnerField 2) = 4 * (-(2 : ℕ) : ℤ) :=
      QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one (d := -(2 : ℕ)) squarefree_neg_two
        (by decide)
    have heq := NumberField.discr_eq_discr_of_ringEquiv (heegnerField 8)
      heegnerFieldEightAlgEquiv.toRingEquiv
    exact heq.trans (by omega)
  · exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -(11 : ℕ))
      (squarefree_neg_of_mem_heegnerNumbers (by simp)) (by decide)
  · exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -(19 : ℕ))
      (squarefree_neg_of_mem_heegnerNumbers (by simp)) (by decide)
  · exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -(43 : ℕ))
      (squarefree_neg_of_mem_heegnerNumbers (by simp)) (by decide)
  · exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -(67 : ℕ))
      (squarefree_neg_of_mem_heegnerNumbers (by simp)) (by decide)
  · exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -(163 : ℕ))
      (squarefree_neg_of_mem_heegnerNumbers (by simp)) (by decide)

/-- For every `Δ ∈ TauCeti.heegnerDiscriminants`, the field discriminant of `heegnerField Δ`
is strictly negative. -/
theorem discr_heegnerField_neg {Δ : ℕ} [NeZero Δ] (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) :
    NumberField.discr (heegnerField Δ) < 0 := by
  rw [discr_heegnerField hΔ]
  have hpos : (0 : ℤ) < Δ := by exact_mod_cast NeZero.pos Δ
  omega

/-- Every `heegnerField Δ` when `Δ ≥ 1` is totally complex. -/
theorem isTotallyComplex_heegnerField (Δ : ℕ) [NeZero Δ] :
    IsTotallyComplex (heegnerField Δ) :=
  QuadraticAlgebra.isTotallyComplex_iff.mpr (by simpa using NeZero.pos Δ)

/-- Every `heegnerField Δ` with `Δ ∈ TauCeti.heegnerDiscriminants` has class number `1`. -/
theorem classNumber_heegnerField {Δ : ℕ} [NeZero Δ] (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) :
    NumberField.classNumber (heegnerField Δ) = 1 :=
  TauCeti.classNumber_neg_eq_one_of_mem_heegnerDiscriminants hΔ

/-- For every `Δ ∈ TauCeti.heegnerDiscriminants`, the ring of integers `𝓞 (heegnerField Δ)` is a
principal ideal ring. -/
theorem isPrincipalIdealRing_ringOfIntegers_heegnerField {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) :
    IsPrincipalIdealRing (𝓞 (heegnerField Δ)) :=
  NumberField.classNumber_eq_one_iff.mp (classNumber_heegnerField hΔ)

/-- For every `Δ ∈ TauCeti.heegnerDiscriminants`, the ring of integers `𝓞 (heegnerField Δ)` is a
unique factorization monoid. -/
theorem uniqueFactorizationMonoid_ringOfIntegers_heegnerField {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) :
    UniqueFactorizationMonoid (𝓞 (heegnerField Δ)) :=
  NumberField.classNumber_eq_one_iff_uniqueFactorizationMonoid.mp (classNumber_heegnerField hΔ)

/-! ### 2. Explicit Integral Coordinate Rings -/

/-- Ring isomorphism between `QuadraticAlgebra ℤ (-1) 0` and `GaussianInt` (`ℤ[i]`), preserving
both integer coordinates. -/
def quadraticAlgebraNegOneEquivGaussianInt :
    QuadraticAlgebra ℤ (-1) 0 ≃+* GaussianInt where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
  map_mul' z w := by ext <;> simp
  map_add' z w := by ext <;> rfl

/-- Real coordinate of `quadraticAlgebraNegOneEquivGaussianInt`. -/
@[simp]
theorem quadraticAlgebraNegOneEquivGaussianInt_re (z : QuadraticAlgebra ℤ (-1) 0) :
    (quadraticAlgebraNegOneEquivGaussianInt z).re = z.re := by
  rfl

/-- Imaginary coordinate of `quadraticAlgebraNegOneEquivGaussianInt`. -/
@[simp]
theorem quadraticAlgebraNegOneEquivGaussianInt_im (z : QuadraticAlgebra ℤ (-1) 0) :
    (quadraticAlgebraNegOneEquivGaussianInt z).im = z.im := by
  rfl

/-- Real coordinate of `quadraticAlgebraNegOneEquivGaussianInt.symm`. -/
@[simp]
theorem quadraticAlgebraNegOneEquivGaussianInt_symm_re (z : GaussianInt) :
    (quadraticAlgebraNegOneEquivGaussianInt.symm z).re = z.re := by
  rfl

/-- Imaginary coordinate of `quadraticAlgebraNegOneEquivGaussianInt.symm`. -/
@[simp]
theorem quadraticAlgebraNegOneEquivGaussianInt_symm_im (z : GaussianInt) :
    (quadraticAlgebraNegOneEquivGaussianInt.symm z).im = z.im := by
  rfl

/-- Explicit ring equivalence between the ring of integers `𝓞 (heegnerField 4)` and `GaussianInt`,
identifying the generator $\sqrt{-4}/2$ with $i \in \mathbb{Z}[i]$. -/
noncomputable def ringOfIntegersFourEquivGaussianInt :
    𝓞 (heegnerField 4) ≃+* GaussianInt :=
  (RingOfIntegers.mapRingEquiv heegnerFieldFourAlgEquiv.toRingEquiv).trans <|
    (QuadraticAlgebra.ringOfIntegersEquiv (d := -(1 : ℕ)) squarefree_neg_one
      (by decide)).toRingEquiv.trans quadraticAlgebraNegOneEquivGaussianInt

/-- `ringOfIntegersFourEquivGaussianInt` preserves integer casts. -/
theorem ringOfIntegersFourEquivGaussianInt_intCast (n : ℤ) :
    ringOfIntegersFourEquivGaussianInt (n : 𝓞 (heegnerField 4)) = (n : GaussianInt) :=
  map_intCast ringOfIntegersFourEquivGaussianInt n

/-- `ringOfIntegersFourEquivGaussianInt.symm` preserves integer casts. -/
theorem ringOfIntegersFourEquivGaussianInt_symm_intCast (n : ℤ) :
    ringOfIntegersFourEquivGaussianInt.symm (n : GaussianInt) = (n : 𝓞 (heegnerField 4)) :=
  map_intCast ringOfIntegersFourEquivGaussianInt.symm n

/-- For any Gaussian integer `z = a + b i`, the algebraic integer norm in `𝓞 (heegnerField 4)`
equals `a^2 + b^2`. -/
theorem norm_ringOfIntegersFourEquivGaussianInt_symm (z : GaussianInt) :
    Algebra.norm ℤ (ringOfIntegersFourEquivGaussianInt.symm z) = z.re ^ 2 + z.im ^ 2 := by
  let e1 : 𝓞 (heegnerField 4) ≃ₐ[ℤ] 𝓞 (heegnerField 1) :=
    (RingOfIntegers.mapRingEquiv heegnerFieldFourAlgEquiv.toRingEquiv).toIntAlgEquiv
  let e2 : 𝓞 (heegnerField 1) ≃ₐ[ℤ] QuadraticAlgebra ℤ (-(1 : ℕ)) 0 :=
    QuadraticAlgebra.ringOfIntegersEquiv (d := -(1 : ℕ)) squarefree_neg_one (by decide)
  have hsymm : ringOfIntegersFourEquivGaussianInt.symm z =
      e1.symm (e2.symm (quadraticAlgebraNegOneEquivGaussianInt.symm z)) := rfl
  rw [hsymm, Algebra.norm_eq_of_algEquiv e1.symm, Algebra.norm_eq_of_algEquiv e2.symm,
    Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
  simp only [quadraticAlgebraNegOneEquivGaussianInt_symm_re,
    quadraticAlgebraNegOneEquivGaussianInt_symm_im]
  ring

/-- The algebraic integer norm on `𝓞 (heegnerField 4)` agrees with `Zsqrtd.norm` on
`GaussianInt`. -/
theorem norm_ringOfIntegersFourEquivGaussianInt_symm_eq_zsqrtd_norm (z : GaussianInt) :
    Algebra.norm ℤ (ringOfIntegersFourEquivGaussianInt.symm z) = z.norm := by
  rw [norm_ringOfIntegersFourEquivGaussianInt_symm, Zsqrtd.norm_def]
  ring

/-- For any Gaussian integer `z = a + b i`, the algebraic integer trace in `𝓞 (heegnerField 4)`
equals `2 * a`. -/
theorem trace_ringOfIntegersFourEquivGaussianInt_symm (z : GaussianInt) :
    Algebra.trace ℤ (𝓞 (heegnerField 4)) (ringOfIntegersFourEquivGaussianInt.symm z) =
      2 * z.re := by
  let e1 : 𝓞 (heegnerField 4) ≃ₐ[ℤ] 𝓞 (heegnerField 1) :=
    (RingOfIntegers.mapRingEquiv heegnerFieldFourAlgEquiv.toRingEquiv).toIntAlgEquiv
  let e2 : 𝓞 (heegnerField 1) ≃ₐ[ℤ] QuadraticAlgebra ℤ (-(1 : ℕ)) 0 :=
    QuadraticAlgebra.ringOfIntegersEquiv (d := -(1 : ℕ)) squarefree_neg_one (by decide)
  have hsymm : ringOfIntegersFourEquivGaussianInt.symm z =
      e1.symm (e2.symm (quadraticAlgebraNegOneEquivGaussianInt.symm z)) := rfl
  rw [hsymm, Algebra.trace_eq_of_algEquiv e1.symm, Algebra.trace_eq_of_algEquiv e2.symm,
    Algebra.trace_quadraticAlgebra_apply, QuadraticAlgebra.trace_def]
  simp only [quadraticAlgebraNegOneEquivGaussianInt_symm_re,
    quadraticAlgebraNegOneEquivGaussianInt_symm_im]
  ring

/-- The explicit integral quadratic algebra `ℤ[√-2]` modeling the ring of integers for discriminant
`-8`. -/
abbrev orderEight : Type :=
  QuadraticAlgebra ℤ (-(2 : ℕ)) 0

/-- Explicit `ℤ`-algebra equivalence between `𝓞 (heegnerField 8)` and `orderEight` (`ℤ[√-2]`),
identifying $\sqrt{-8}/2$ with $\sqrt{-2}$. -/
noncomputable def ringOfIntegersEightEquiv :
    𝓞 (heegnerField 8) ≃ₐ[ℤ] orderEight :=
  (RingOfIntegers.mapRingEquiv heegnerFieldEightAlgEquiv.toRingEquiv).toIntAlgEquiv.trans
    (QuadraticAlgebra.ringOfIntegersEquiv (d := -(2 : ℕ)) squarefree_neg_two (by decide))

/-- `ringOfIntegersEightEquiv` preserves integer casts. -/
theorem ringOfIntegersEightEquiv_intCast (n : ℤ) :
    ringOfIntegersEightEquiv (n : 𝓞 (heegnerField 8)) = (n : orderEight) :=
  map_intCast ringOfIntegersEightEquiv n

/-- `ringOfIntegersEightEquiv.symm` preserves integer casts. -/
theorem ringOfIntegersEightEquiv_symm_intCast (n : ℤ) :
    ringOfIntegersEightEquiv.symm (n : orderEight) = (n : 𝓞 (heegnerField 8)) :=
  map_intCast ringOfIntegersEightEquiv.symm n

/-- For `z = a + b √-2` in `orderEight`, the algebraic integer norm in `𝓞 (heegnerField 8)`
equals `a^2 + 2 * b^2`. -/
theorem norm_ringOfIntegersEightEquiv_symm (z : orderEight) :
    Algebra.norm ℤ (ringOfIntegersEightEquiv.symm z) = z.re ^ 2 + 2 * z.im ^ 2 := by
  rw [Algebra.norm_eq_of_algEquiv ringOfIntegersEightEquiv.symm,
    Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
  push_cast
  ring

/-- For `z = a + b √-2` in `orderEight`, the algebraic integer trace in `𝓞 (heegnerField 8)`
equals `2 * a`. -/
theorem trace_ringOfIntegersEightEquiv_symm (z : orderEight) :
    Algebra.trace ℤ (𝓞 (heegnerField 8)) (ringOfIntegersEightEquiv.symm z) = 2 * z.re := by
  rw [Algebra.trace_eq_of_algEquiv ringOfIntegersEightEquiv.symm,
    Algebra.trace_quadraticAlgebra_apply, QuadraticAlgebra.trace_def]
  push_cast
  ring

/-- The norm-form coefficient $d = (1 + \Delta) / 4 \in \mathbb{Z}$ for odd discriminants
$\Delta \equiv 3 \pmod{4}$. For $\Delta \in \{3, 7, 11, 19, 43, 67, 163\}$ this takes the values
$1, 2, 3, 5, 11, 17, 41$. -/
abbrev shiuParam (Δ : ℕ) : ℤ :=
  ((1 + Δ) / 4 : ℕ)

/-- The integral quadratic algebra `QuadraticAlgebra ℤ (-shiuParam Δ) (-1)` generated by a root
$\alpha_\Delta$ of $X^2 + X + \mathrm{shiuParam}(\Delta) = 0$, i.e.,
$\alpha_\Delta = (-1 + \sqrt{-\Delta}) / 2$, whose norm form is $a^2 - a b + d b^2$. -/
abbrev shiuOrder (Δ : ℕ) : Type :=
  QuadraticAlgebra ℤ (-shiuParam Δ) (-1)

private theorem neg_sub_one_div_four_eq_neg_shiuParam {Δ : ℕ} (hΔ4 : Δ % 4 = 3) :
    ((-(Δ : ℤ)) - 1) / 4 = -shiuParam Δ := by
  simp only [shiuParam]
  omega

/-- Explicit `ℤ`-algebra isomorphism between `QuadraticAlgebra ℤ (((-(Δ : ℤ)) - 1) / 4) 1`
(generated by $\beta_\Delta = (1 + \sqrt{-\Delta})/2$) and `shiuOrder Δ`
(generated by $\alpha_\Delta = (-1 + \sqrt{-\Delta})/2 = \beta_\Delta - 1$), sending
$a + b \beta_\Delta \mapsto (a + b) + b \alpha_\Delta$. -/
def halfModelEquivShiuOrder {Δ : ℕ} (hΔ4 : Δ % 4 = 3) :
    QuadraticAlgebra ℤ (((-(Δ : ℤ)) - 1) / 4) 1 ≃ₐ[ℤ] shiuOrder Δ :=
  QuadraticAlgebra.changeGeneratorEquiv (-shiuParam Δ) (-1) (1 : ℤˣ) 1
    (by
      rw [neg_sub_one_div_four_eq_neg_shiuParam hΔ4]
      simp)
    (by simp)

/-- Real coordinate of `halfModelEquivShiuOrder`: `a + b β_Δ` has real part `a + b` in the basis
`(1, α_Δ)`. -/
@[simp]
theorem halfModelEquivShiuOrder_apply_re {Δ : ℕ} (hΔ4 : Δ % 4 = 3)
    (z : QuadraticAlgebra ℤ (((-(Δ : ℤ)) - 1) / 4) 1) :
    (halfModelEquivShiuOrder hΔ4 z).re = z.re + z.im := by
  simp [halfModelEquivShiuOrder]

/-- Imaginary coordinate of `halfModelEquivShiuOrder`: `a + b β_Δ` has `α_Δ`-coordinate `b`. -/
@[simp]
theorem halfModelEquivShiuOrder_apply_im {Δ : ℕ} (hΔ4 : Δ % 4 = 3)
    (z : QuadraticAlgebra ℤ (((-(Δ : ℤ)) - 1) / 4) 1) :
    (halfModelEquivShiuOrder hΔ4 z).im = z.im := by
  simp [halfModelEquivShiuOrder]

/-- Real coordinate of `halfModelEquivShiuOrder.symm`: `x + y α_Δ = (x - y) + y β_Δ`. -/
@[simp]
theorem halfModelEquivShiuOrder_symm_apply_re {Δ : ℕ} (hΔ4 : Δ % 4 = 3) (z : shiuOrder Δ) :
    ((halfModelEquivShiuOrder hΔ4).symm z).re = z.re - z.im := by
  simp [halfModelEquivShiuOrder]
  ring

/-- Imaginary coordinate of `halfModelEquivShiuOrder.symm`: `x + y α_Δ` has `β_Δ`-coordinate `y`. -/
@[simp]
theorem halfModelEquivShiuOrder_symm_apply_im {Δ : ℕ} (hΔ4 : Δ % 4 = 3) (z : shiuOrder Δ) :
    ((halfModelEquivShiuOrder hΔ4).symm z).im = z.im := by
  simp [halfModelEquivShiuOrder]

/-- Explicit `ℤ`-algebra equivalence between `𝓞 (heegnerField Δ)` and `shiuOrder Δ` for any
`Δ : ℕ` with `Squarefree (-(Δ : ℤ))` and `Δ % 4 = 3`, identifying the basis generator with
$(-1 + \sqrt{-\Delta})/2$. -/
noncomputable def ringOfIntegersShiuOrderEquiv {Δ : ℕ} [NeZero Δ]
    (hsf : Squarefree (-(Δ : ℤ))) (hΔ4 : Δ % 4 = 3) :
    𝓞 (heegnerField Δ) ≃ₐ[ℤ] shiuOrder Δ :=
  (QuadraticAlgebra.ringOfIntegersEquivHalf (d := -(Δ : ℤ)) hsf (by omega)).trans
    (halfModelEquivShiuOrder hΔ4)

/-- Every odd discriminant in `{3, 7, 11, 19, 43, 67, 163}` satisfies `Squarefree (-(Δ : ℤ))` and
`Δ % 4 = 3`. -/
theorem squarefree_neg_and_mod_four_eq_three_of_odd_heegner {Δ : ℕ}
    (hΔ : Δ = 3 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 19 ∨ Δ = 43 ∨ Δ = 67 ∨ Δ = 163) :
    Squarefree (-(Δ : ℤ)) ∧ Δ % 4 = 3 := by
  refine ⟨squarefree_neg_of_mem_heegnerNumbers ?_, ?_⟩
  · rw [TauCeti.mem_heegnerNumbers]
    rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `ringOfIntegersShiuOrderEquiv` preserves integer casts. -/
theorem ringOfIntegersShiuOrderEquiv_intCast {Δ : ℕ} [NeZero Δ]
    (hsf : Squarefree (-(Δ : ℤ))) (hΔ4 : Δ % 4 = 3) (n : ℤ) :
    ringOfIntegersShiuOrderEquiv hsf hΔ4 (n : 𝓞 (heegnerField Δ)) = (n : shiuOrder Δ) :=
  map_intCast (ringOfIntegersShiuOrderEquiv hsf hΔ4) n

/-- `ringOfIntegersShiuOrderEquiv.symm` preserves integer casts. -/
theorem ringOfIntegersShiuOrderEquiv_symm_intCast {Δ : ℕ} [NeZero Δ]
    (hsf : Squarefree (-(Δ : ℤ))) (hΔ4 : Δ % 4 = 3) (n : ℤ) :
    (ringOfIntegersShiuOrderEquiv hsf hΔ4).symm (n : shiuOrder Δ) = (n : 𝓞 (heegnerField Δ)) :=
  map_intCast (ringOfIntegersShiuOrderEquiv hsf hΔ4).symm n

/-- The rational embedding of `(ringOfIntegersShiuOrderEquiv hsf hΔ4).symm z` into `heegnerField Δ`
sends `a + b α_Δ` to `(a - b / 2) + (b / 2) √(-Δ)`. -/
@[simp]
theorem ringOfIntegersShiuOrderEquiv_symm_apply_coe {Δ : ℕ} [NeZero Δ]
    (hsf : Squarefree (-(Δ : ℤ))) (hΔ4 : Δ % 4 = 3) (z : shiuOrder Δ) :
    ((ringOfIntegersShiuOrderEquiv hsf hΔ4).symm z : heegnerField Δ) =
      ⟨z.re - z.im / 2, z.im / 2⟩ := by
  have hsymm : (ringOfIntegersShiuOrderEquiv hsf hΔ4).symm z =
      (QuadraticAlgebra.ringOfIntegersEquivHalf (d := -(Δ : ℤ)) hsf (by omega)).symm
        ((halfModelEquivShiuOrder hΔ4).symm z) := rfl
  rw [hsymm, QuadraticAlgebra.ringOfIntegersEquivHalf_symm_apply_coe]
  ext
  · simp
    ring
  · simp

/-- For `z = a + b α_Δ` in `shiuOrder Δ` ($\alpha_\Delta = (-1 + \sqrt{-\Delta})/2$), the algebraic
integer norm in `𝓞 (heegnerField Δ)` is $a^2 - a b + \mathrm{shiuParam}(\Delta)\, b^2$. -/
theorem norm_ringOfIntegersShiuOrderEquiv_symm {Δ : ℕ} [NeZero Δ]
    (hsf : Squarefree (-(Δ : ℤ))) (hΔ4 : Δ % 4 = 3) (z : shiuOrder Δ) :
    Algebra.norm ℤ ((ringOfIntegersShiuOrderEquiv hsf hΔ4).symm z) =
      z.re ^ 2 - z.re * z.im + shiuParam Δ * z.im ^ 2 := by
  rw [Algebra.norm_eq_of_algEquiv (ringOfIntegersShiuOrderEquiv hsf hΔ4).symm,
    Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
  ring

/-- For `z = a + b α_Δ` in `shiuOrder Δ`, the algebraic integer trace in `𝓞 (heegnerField Δ)` is
`2 * a - b`. -/
theorem trace_ringOfIntegersShiuOrderEquiv_symm {Δ : ℕ} [NeZero Δ]
    (hsf : Squarefree (-(Δ : ℤ))) (hΔ4 : Δ % 4 = 3) (z : shiuOrder Δ) :
    Algebra.trace ℤ (𝓞 (heegnerField Δ)) ((ringOfIntegersShiuOrderEquiv hsf hΔ4).symm z) =
      2 * z.re - z.im := by
  rw [Algebra.trace_eq_of_algEquiv (ringOfIntegersShiuOrderEquiv hsf hΔ4).symm,
    Algebra.trace_quadraticAlgebra_apply, QuadraticAlgebra.trace_def]
  ring

/-- Norm formula in the `(+)`-generator model `QuadraticAlgebra.ringOfIntegersEquivHalf`
($\beta_\Delta = (1 + \sqrt{-\Delta})/2$): the algebraic integer norm of $a + b \beta_\Delta$ in
`𝓞 (heegnerField Δ)` is $a^2 + a b + \mathrm{shiuParam}(\Delta)\, b^2$. -/
theorem norm_ringOfIntegersEquivHalf_heegnerField_symm {Δ : ℕ} [NeZero Δ]
    (hsf : Squarefree (-(Δ : ℤ))) (hΔ4 : Δ % 4 = 3)
    (z : QuadraticAlgebra ℤ (((-(Δ : ℤ)) - 1) / 4) 1) :
    Algebra.norm ℤ
        ((QuadraticAlgebra.ringOfIntegersEquivHalf (d := -(Δ : ℤ)) hsf (by omega)).symm z) =
      z.re ^ 2 + z.re * z.im + shiuParam Δ * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_ringOfIntegersEquivHalf_symm]
  have hc := neg_sub_one_div_four_eq_neg_shiuParam hΔ4
  linear_combination -z.im ^ 2 * hc

/-! ### 3. Norm Positivity, Units, and Decidable Element Primality in Imaginary Quadratic PIDs -/

/-- Any quadratic number field with negative discriminant is totally complex. -/
theorem isTotallyComplex_of_finrank_eq_two_of_discr_neg {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD : NumberField.discr K < 0) :
    IsTotallyComplex K := by
  have h1 := NumberField.InfinitePlace.nrComplexPlaces_eq_one_of_discr_lt_zero hD (by omega)
  have h2 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  exact NumberField.nrRealPlaces_eq_zero_iff.mp (by omega)

/-- In an imaginary quadratic field (`[K : ℚ] = 2`, `discr K < 0`), the rational norm of every
nonzero element is strictly positive. -/
theorem norm_rat_pos_of_discr_neg {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD : NumberField.discr K < 0) {x : K} (hx : x ≠ 0) :
    0 < Algebra.norm ℚ x := by
  have : IsTotallyComplex K := isTotallyComplex_of_finrank_eq_two_of_discr_neg hK hD
  obtain ⟨θ, d, hmin, hgen, -, hd⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_of_isTotallyComplex hK
  exact NumberField.norm_pos_of_radicand_neg hmin hgen hd hx

/-- In an imaginary quadratic field (`[K : ℚ] = 2`, `discr K < 0`), the integer norm on `𝓞 K` is
nonnegative for every algebraic integer. -/
theorem norm_int_nonneg_of_discr_neg {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD : NumberField.discr K < 0) (x : 𝓞 K) :
    0 ≤ Algebra.norm ℤ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hxK : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hx
    have hpos : (0 : ℚ) < (Algebra.norm ℤ x : ℚ) := by
      rw [Algebra.coe_norm_int]
      exact norm_rat_pos_of_discr_neg hK hD hxK
    exact_mod_cast hpos.le

/-- In any number field `K`, an algebraic integer `x : 𝓞 K` has integer norm `0` if and only if
`x = 0`. -/
theorem norm_int_eq_zero_iff {K : Type*} [Field K] [NumberField K] (x : 𝓞 K) :
    Algebra.norm ℤ x = 0 ↔ x = 0 := by
  rw [← Rat.intCast_inj, Int.cast_zero, Algebra.coe_norm_int, Algebra.norm_eq_zero_iff,
    RingOfIntegers.coe_eq_zero_iff]

/-- In an imaginary quadratic field (`[K : ℚ] = 2`, `discr K < 0`), an algebraic integer `x : 𝓞 K`
is a unit if and only if `Algebra.norm ℤ x = 1`. -/
theorem isUnit_iff_norm_int_eq_one_of_discr_neg {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD : NumberField.discr K < 0) (x : 𝓞 K) :
    IsUnit x ↔ Algebra.norm ℤ x = 1 := by
  have hnn := norm_int_nonneg_of_discr_neg hK hD x
  rw [NumberField.isUnit_iff_norm, NumberField.RingOfIntegers.coe_norm, ← Algebra.coe_norm_int,
    abs_of_nonneg (by exact_mod_cast hnn)]
  exact_mod_cast Iff.rfl

/-- In an imaginary quadratic field, `IsUnit x` is equivalent to `(Algebra.norm ℤ x).natAbs = 1`. -/
theorem isUnit_iff_natAbs_norm_eq_one_of_discr_neg {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD : NumberField.discr K < 0) (x : 𝓞 K) :
    IsUnit x ↔ (Algebra.norm ℤ x).natAbs = 1 := by
  have hnn := norm_int_nonneg_of_discr_neg hK hD x
  rw [isUnit_iff_norm_int_eq_one_of_discr_neg hK hD x]
  omega

/-- Cayley–Hamilton identity in `𝓞 K` for a quadratic number field `K`: every `y : 𝓞 K` satisfies
`y * (trace y - y) = norm y`. -/
theorem mul_trace_sub_self_eq_norm_of_finrank_eq_two {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (y : 𝓞 K) :
    y * ((Algebra.trace ℤ (𝓞 K) y : 𝓞 K) - y) = (Algebra.norm ℤ y : 𝓞 K) := by
  have hquad : Algebra.IsQuadraticExtension ℤ (𝓞 K) :=
    { toFree := inferInstance
      finrank_eq_two' := (RingOfIntegers.rank K).trans hK }
  have hsq := Algebra.IsQuadraticExtension.sq_eq_trace_smul_sub_norm ℤ y
  rw [zsmul_eq_mul, eq_intCast] at hsq
  linear_combination -hsq

private theorem norm_trace_sub_self_eq_norm_of_finrank_eq_two {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (y : 𝓞 K) :
    Algebra.norm ℤ ((Algebra.trace ℤ (𝓞 K) y : 𝓞 K) - y) = Algebra.norm ℤ y := by
  have hquad : Algebra.IsQuadraticExtension ℤ (𝓞 K) :=
    { toFree := inferInstance
      finrank_eq_two' := (RingOfIntegers.rank K).trans hK }
  have h : ((Algebra.trace ℤ (𝓞 K) y : 𝓞 K) - y) =
      algebraMap ℤ (𝓞 K) (Algebra.trace ℤ (𝓞 K) y) + algebraMap ℤ (𝓞 K) (-1) * y := by
    simp [eq_intCast]
    ring
  rw [h, Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul]
  ring

/-- In an imaginary quadratic field `K`, any algebraic integer whose norm has prime `natAbs` is
irreducible in `𝓞 K`. -/
theorem irreducible_of_natAbs_norm_prime {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD : NumberField.discr K < 0) {x : 𝓞 K}
    (hp : Nat.Prime (Algebra.norm ℤ x).natAbs) : Irreducible x := by
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · rw [isUnit_iff_natAbs_norm_eq_one_of_discr_neg hK hD]
    exact hp.ne_one
  · rintro a b rfl
    rw [map_mul, Int.natAbs_mul] at hp
    rcases hp.isUnit_or_isUnit rfl with ha | hb
    · left
      rw [isUnit_iff_natAbs_norm_eq_one_of_discr_neg hK hD]
      exact Nat.isUnit_iff.mp ha
    · right
      rw [isUnit_iff_natAbs_norm_eq_one_of_discr_neg hK hD]
      exact Nat.isUnit_iff.mp hb

/-- In an imaginary quadratic field `K` of class number one, a rational prime `p : ℕ` remains prime
in `𝓞 K` if and only if no element of `𝓞 K` has norm `p`. -/
theorem prime_natCast_iff_forall_natAbs_norm_ne {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD : NumberField.discr K < 0)
    (hcls : NumberField.classNumber K = 1) {p : ℕ} (hp : p.Prime) :
    Prime (p : 𝓞 K) ↔ ∀ y : 𝓞 K, (Algebra.norm ℤ y).natAbs ≠ p := by
  have hufd : UniqueFactorizationMonoid (𝓞 K) :=
    NumberField.classNumber_eq_one_iff_uniqueFactorizationMonoid.mp hcls
  have hnorm_p : (Algebra.norm ℤ (p : 𝓞 K)).natAbs = p ^ 2 := by
    rw [Algebra.norm_natCast, RingOfIntegers.rank, hK, Int.natAbs_pow, Int.natAbs_natCast]
  constructor
  · intro hpK y hy
    have hnn := norm_int_nonneg_of_discr_neg hK hD y
    have hy_norm : Algebra.norm ℤ y = (p : ℤ) := by omega
    have hch := mul_trace_sub_self_eq_norm_of_finrank_eq_two hK y
    rw [hy_norm, Int.cast_natCast] at hch
    have hdvd : (p : 𝓞 K) ∣ y * ((Algebra.trace ℤ (𝓞 K) y : 𝓞 K) - y) := ⟨1, by rw [hch, mul_one]⟩
    have hp1 := hp.one_lt
    rcases hpK.dvd_or_dvd hdvd with ⟨z, hz⟩ | ⟨z, hz⟩
    · have hnz := congrArg (fun w : 𝓞 K => (Algebra.norm ℤ w).natAbs) hz
      rw [map_mul, Int.natAbs_mul, hnorm_p, hy] at hnz
      have hz_pos : 1 ≤ (Algebra.norm ℤ z).natAbs := by
        rcases Nat.eq_zero_or_pos (Algebra.norm ℤ z).natAbs with h0 | hpos
        · rw [h0, mul_zero] at hnz
          omega
        · exact hpos
      nlinarith
    · have hnz := congrArg (fun w : 𝓞 K => (Algebra.norm ℤ w).natAbs) hz
      rw [norm_trace_sub_self_eq_norm_of_finrank_eq_two hK y, map_mul, Int.natAbs_mul,
        hnorm_p, hy] at hnz
      have hz_pos : 1 ≤ (Algebra.norm ℤ z).natAbs := by
        rcases Nat.eq_zero_or_pos (Algebra.norm ℤ z).natAbs with h0 | hpos
        · rw [h0, mul_zero] at hnz
          omega
        · exact hpos
      nlinarith
  · intro hno
    rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
    refine irreducible_iff.mpr ⟨?_, ?_⟩
    · rw [isUnit_iff_natAbs_norm_eq_one_of_discr_neg hK hD, hnorm_p]
      have hp1 := hp.one_lt
      nlinarith
    · intro a b hab
      have hnab := congrArg (fun w : 𝓞 K => (Algebra.norm ℤ w).natAbs) hab
      rw [hnorm_p, map_mul, Int.natAbs_mul] at hnab
      have ha_dvd : (Algebra.norm ℤ a).natAbs ∣ p ^ 2 := ⟨(Algebra.norm ℤ b).natAbs, hnab⟩
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp ha_dvd
      interval_cases k
      · left
        rw [isUnit_iff_natAbs_norm_eq_one_of_discr_neg hK hD]
        simpa using hk_eq
      · exfalso
        exact hno a (by simpa using hk_eq)
      · right
        rw [isUnit_iff_natAbs_norm_eq_one_of_discr_neg hK hD]
        rw [hk_eq] at hnab
        have hp_pos : 0 < p ^ 2 := pow_pos hp.pos 2
        nlinarith

/-- Characterization of prime elements in the ring of integers `𝓞 K` of an imaginary quadratic
field `K` (`[K : ℚ] = 2`, `discr K < 0`) of class number `1`: an algebraic integer `x : 𝓞 K` is
prime if and only if either `|N(x)|` is a rational prime, or `|N(x)| = p^2` for a rational prime
`p` such that no algebraic integer in `𝓞 K` has norm `p`. -/
theorem prime_iff_norm_prime_or_sq_of_classNumber_eq_one {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD : NumberField.discr K < 0)
    (hcls : NumberField.classNumber K = 1) (x : 𝓞 K) :
    Prime x ↔ Nat.Prime (Algebra.norm ℤ x).natAbs ∨
      ∃ p : ℕ, p.Prime ∧ (Algebra.norm ℤ x).natAbs = p ^ 2 ∧
        ∀ y : 𝓞 K, (Algebra.norm ℤ y).natAbs ≠ p := by
  have hufd : UniqueFactorizationMonoid (𝓞 K) :=
    NumberField.classNumber_eq_one_iff_uniqueFactorizationMonoid.mp hcls
  constructor
  · intro hx
    have hx0 : x ≠ 0 := hx.ne_zero
    have hprime_span : (Ideal.span ({x} : Set (𝓞 K))).IsPrime :=
      (Ideal.span_singleton_prime hx0).mpr hx
    have hmax : (Ideal.span ({x} : Set (𝓞 K))).IsMaximal :=
      hprime_span.isMaximal (Ideal.span_singleton_eq_bot.not.mpr hx0)
    obtain ⟨p, n, hn_pos, hp_mem, hp, habs⟩ :=
      Ideal.exists_prime_and_absNorm_eq_pow (Ideal.span ({x} : Set (𝓞 K)))
    rw [Ideal.absNorm_span_singleton] at habs
    have hxdvd : x ∣ (p : 𝓞 K) := Ideal.mem_span_singleton.mp hp_mem
    have hnorm_p : (Algebra.norm ℤ (p : 𝓞 K)).natAbs = p ^ 2 := by
      rw [Algebra.norm_natCast, RingOfIntegers.rank, hK, Int.natAbs_pow, Int.natAbs_natCast]
    obtain ⟨c, hc⟩ := hxdvd
    have hmul := congrArg (fun w : 𝓞 K => (Algebra.norm ℤ w).natAbs) hc
    rw [hnorm_p, map_mul, Int.natAbs_mul, habs] at hmul
    have hpow_dvd : p ^ n ∣ p ^ 2 := ⟨(Algebra.norm ℤ c).natAbs, hmul⟩
    have hn_le : n ≤ 2 :=
      (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpow_dvd
    interval_cases n
    · left
      rw [pow_one] at habs
      exact habs ▸ hp
    · right
      have hc_unit : IsUnit c := by
        rw [isUnit_iff_natAbs_norm_eq_one_of_discr_neg hK hD]
        have hp_pos : 0 < p ^ 2 := pow_pos hp.pos 2
        nlinarith
      have hassoc : Associated x (p : 𝓞 K) := ⟨hc_unit.unit, by rw [IsUnit.unit_spec, hc.symm]⟩
      have hp_prime : Prime (p : 𝓞 K) := hassoc.prime_iff.mp hx
      exact ⟨p, hp, habs,
        (prime_natCast_iff_forall_natAbs_norm_ne hK hD hcls hp).mp hp_prime⟩
  · rintro (hp | ⟨p, hp, hx_sq, hno⟩)
    · exact UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (irreducible_of_natAbs_norm_prime hK hD hp)
    · rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
      refine irreducible_iff.mpr ⟨?_, ?_⟩
      · rw [isUnit_iff_natAbs_norm_eq_one_of_discr_neg hK hD, hx_sq]
        have hp1 := hp.one_lt
        nlinarith
      · rintro a b rfl
        rw [map_mul, Int.natAbs_mul] at hx_sq
        have ha_dvd : (Algebra.norm ℤ a).natAbs ∣ p ^ 2 := ⟨(Algebra.norm ℤ b).natAbs, hx_sq.symm⟩
        obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp ha_dvd
        interval_cases k
        · left
          rw [isUnit_iff_natAbs_norm_eq_one_of_discr_neg hK hD]
          simpa using hk_eq
        · exfalso
          exact hno a (by simpa using hk_eq)
        · right
          rw [isUnit_iff_natAbs_norm_eq_one_of_discr_neg hK hD]
          rw [hk_eq] at hx_sq
          have hp_pos : 0 < p ^ 2 := pow_pos hp.pos 2
          nlinarith

/-! ### 4. Norm Discs, Coordinate Boxes, and Computable `discPrimeCount` (`π(ξ, A)`) -/

/-- The closed norm disc $\{\eta \in \mathcal{O}_K : |\mathcal{N}(\eta - \xi)| \le A\}$ of norm
radius `A` centred at an algebraic integer `ξ : 𝓞 K`. -/
def normDiscSet (K : Type*) [Field K] (ξ : 𝓞 K) (A : ℕ) : Set (𝓞 K) :=
  {η : 𝓞 K | (Algebra.norm ℤ (η - ξ)).natAbs ≤ A}

/-- Unfolding definition of `normDiscSet`. -/
theorem normDiscSet_def (K : Type*) [Field K] (ξ : 𝓞 K) (A : ℕ) :
    normDiscSet K ξ A = {η : 𝓞 K | (Algebra.norm ℤ (η - ξ)).natAbs ≤ A} := by
  rfl

/-- Membership in `normDiscSet K ξ A`. -/
@[simp, grind =]
theorem mem_normDiscSet_iff {K : Type*} [Field K] {ξ η : 𝓞 K} {A : ℕ} :
    η ∈ normDiscSet K ξ A ↔ (Algebra.norm ℤ (η - ξ)).natAbs ≤ A := by
  rfl

/-- The norm-disc prime-counting function $\pi(\xi, A)$, counting prime elements (including
associates with multiplicity) in the closed norm disc `normDiscSet K ξ A`. -/
noncomputable def discPrimeCount (K : Type*) [Field K] (ξ : 𝓞 K) (A : ℕ) : ℕ :=
  Nat.card {η : 𝓞 K // (Algebra.norm ℤ (η - ξ)).natAbs ≤ A ∧ Prime η}

/-- Unfolding definition of `discPrimeCount`. -/
theorem discPrimeCount_def (K : Type*) [Field K] (ξ : 𝓞 K) (A : ℕ) :
    discPrimeCount K ξ A =
      Nat.card {η : 𝓞 K // (Algebra.norm ℤ (η - ξ)).natAbs ≤ A ∧ Prime η} := by
  rfl

private theorem int_abs_le_sq (x : ℤ) : |x| ≤ x ^ 2 := by
  rw [← sq_abs x]
  rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
  · rw [← h0]; norm_num
  · have hge1 : 1 ≤ |x| := by omega
    nlinarith

/-- Coordinate bound for `GaussianInt`: if `a^2 + b^2 ≤ A`, then `|a| ≤ A` and `|b| ≤ A`. -/
theorem abs_re_and_abs_im_le_of_gaussianInt_norm_le {z : GaussianInt} {A : ℕ}
    (h : z.re ^ 2 + z.im ^ 2 ≤ (A : ℤ)) : |z.re| ≤ (A : ℤ) ∧ |z.im| ≤ (A : ℤ) :=
  ⟨by linarith [int_abs_le_sq z.re, sq_nonneg z.im],
    by linarith [int_abs_le_sq z.im, sq_nonneg z.re]⟩

/-- Coordinate bound for `orderEight` (`ℤ[√-2]`): if `a^2 + 2 * b^2 ≤ A`, then `|a| ≤ A` and
`|b| ≤ A`. -/
theorem abs_re_and_abs_im_le_of_orderEight_norm_le {z : orderEight} {A : ℕ}
    (h : z.re ^ 2 + 2 * z.im ^ 2 ≤ (A : ℤ)) : |z.re| ≤ (A : ℤ) ∧ |z.im| ≤ (A : ℤ) :=
  ⟨by linarith [int_abs_le_sq z.re, sq_nonneg z.im],
    by linarith [int_abs_le_sq z.im, sq_nonneg z.re]⟩

/-- Completing-the-square identity for the norm form of `shiuOrder Δ` when `Δ % 4 = 3`:
$4 (a^2 - a b + d b^2) = (2 a - b)^2 + \Delta b^2$. -/
theorem four_mul_shiuOrder_norm_eq {Δ : ℕ} (hΔ4 : Δ % 4 = 3) (z : shiuOrder Δ) :
    4 * (z.re ^ 2 - z.re * z.im + shiuParam Δ * z.im ^ 2) =
      (2 * z.re - z.im) ^ 2 + (Δ : ℤ) * z.im ^ 2 := by
  have hd : 4 * shiuParam Δ = 1 + (Δ : ℤ) := by
    simp only [shiuParam]
    omega
  linear_combination z.im ^ 2 * hd

/-- Coordinate box bound for `shiuOrder Δ` when `Δ ≥ 3` and `Δ % 4 = 3`: if
`a^2 - a*b + shiuParam Δ * b^2 ≤ A`, then `|b| ≤ A + 1` and `|a| ≤ 2 * A + 1`. -/
theorem abs_re_and_abs_im_le_of_shiuOrder_norm_le {Δ : ℕ} (hΔ3 : 3 ≤ Δ) (hΔ4 : Δ % 4 = 3)
    {z : shiuOrder Δ} {A : ℕ}
    (h : z.re ^ 2 - z.re * z.im + shiuParam Δ * z.im ^ 2 ≤ (A : ℤ)) :
    |z.re| ≤ 2 * (A : ℤ) + 1 ∧ |z.im| ≤ (A : ℤ) + 1 := by
  have h4 := four_mul_shiuOrder_norm_eq hΔ4 z
  have hΔz : (3 : ℤ) ≤ (Δ : ℤ) := by exact_mod_cast hΔ3
  have hb2 : 3 * z.im ^ 2 ≤ 4 * (A : ℤ) := by
    nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]
  have hb_bound : |z.im| ≤ (A : ℤ) + 1 := by
    by_contra hlt
    push Not at hlt
    have habs : (A : ℤ) + 2 ≤ |z.im| := by omega
    have hsq : ((A : ℤ) + 2) ^ 2 ≤ z.im ^ 2 := by
      rw [← sq_abs z.im]
      nlinarith
    have hA0 : (0 : ℤ) ≤ A := Nat.cast_nonneg A
    nlinarith
  have h2ab : (2 * z.re - z.im) ^ 2 ≤ 4 * (A : ℤ) := by
    nlinarith [sq_nonneg z.im]
  have h2ab_abs : |2 * z.re - z.im| ≤ 2 * (A : ℤ) + 1 := by
    by_contra hlt
    push Not at hlt
    have habs : 2 * (A : ℤ) + 2 ≤ |2 * z.re - z.im| := by omega
    have hsq : (2 * (A : ℤ) + 2) ^ 2 ≤ (2 * z.re - z.im) ^ 2 := by
      rw [← sq_abs (2 * z.re - z.im)]
      nlinarith
    have hA0 : (0 : ℤ) ≤ A := Nat.cast_nonneg A
    nlinarith
  have ha_bound : |z.re| ≤ 2 * (A : ℤ) + 1 := by
    have htri : 2 * |z.re| ≤ |2 * z.re - z.im| + |z.im| := by
      calc 2 * |z.re| = |2 * z.re| := by rw [abs_mul]; simp
        _ = |(2 * z.re - z.im) + z.im| := by ring_nf
        _ ≤ |2 * z.re - z.im| + |z.im| := abs_add_le _ _
    have hA0 : (0 : ℤ) ≤ A := Nat.cast_nonneg A
    omega
  exact ⟨ha_bound, hb_bound⟩

/-- Explicit finite box of `GaussianInt` elements containing the norm disc of radius `A` around
`c : GaussianInt`. -/
def gaussianIntDiscFinset (c : GaussianInt) (A : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (c.re - (A : ℤ)) (c.re + (A : ℤ))) ×ˢ
    (Finset.Icc (c.im - (A : ℤ)) (c.im + (A : ℤ)))).map
    ⟨fun p => ⟨p.1, p.2⟩, fun _ _ h => Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)⟩

/-- Membership in `gaussianIntDiscFinset` characterizes the coordinate box around `c`, and contains
every `z` with `(z - c).re ^ 2 + (z - c).im ^ 2 ≤ A`. -/
theorem mem_gaussianIntDiscFinset_of_norm_sub_le {c z : GaussianInt} {A : ℕ}
    (h : (z - c).re ^ 2 + (z - c).im ^ 2 ≤ (A : ℤ)) :
    z ∈ gaussianIntDiscFinset c A := by
  obtain ⟨hre, him⟩ := abs_re_and_abs_im_le_of_gaussianInt_norm_le h
  simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, abs_le] at hre him
  simp only [gaussianIntDiscFinset, Finset.mem_map, Finset.mem_product, Finset.mem_Icc]
  exact ⟨(z.re, z.im), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by ext <;> rfl⟩

/-- Explicit finite box of `orderEight` elements containing the norm disc of radius `A` around
`c : orderEight`. -/
def orderEightDiscFinset (c : orderEight) (A : ℕ) : Finset orderEight :=
  ((Finset.Icc (c.re - (A : ℤ)) (c.re + (A : ℤ))) ×ˢ
    (Finset.Icc (c.im - (A : ℤ)) (c.im + (A : ℤ)))).map
    ⟨fun p => ⟨p.1, p.2⟩,
      fun _ _ h => Prod.ext (congrArg QuadraticAlgebra.re h) (congrArg QuadraticAlgebra.im h)⟩

/-- Every `z : orderEight` with `(z - c).re ^ 2 + 2 * (z - c).im ^ 2 ≤ A` belongs to
`orderEightDiscFinset c A`. -/
theorem mem_orderEightDiscFinset_of_norm_sub_le {c z : orderEight} {A : ℕ}
    (h : (z - c).re ^ 2 + 2 * (z - c).im ^ 2 ≤ (A : ℤ)) :
    z ∈ orderEightDiscFinset c A := by
  obtain ⟨hre, him⟩ := abs_re_and_abs_im_le_of_orderEight_norm_le h
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, abs_le] at hre him
  simp only [orderEightDiscFinset, Finset.mem_map, Finset.mem_product, Finset.mem_Icc]
  exact ⟨(z.re, z.im), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by ext <;> rfl⟩

/-- Explicit finite box of `shiuOrder Δ` elements containing the norm disc of radius `A` around
`c : shiuOrder Δ`. -/
def shiuOrderDiscFinset (Δ : ℕ) (c : shiuOrder Δ) (A : ℕ) : Finset (shiuOrder Δ) :=
  ((Finset.Icc (c.re - (2 * (A : ℤ) + 1)) (c.re + (2 * (A : ℤ) + 1))) ×ˢ
    (Finset.Icc (c.im - ((A : ℤ) + 1)) (c.im + ((A : ℤ) + 1)))).map
    ⟨fun p => ⟨p.1, p.2⟩,
      fun _ _ h => Prod.ext (congrArg QuadraticAlgebra.re h) (congrArg QuadraticAlgebra.im h)⟩

/-- Every `z : shiuOrder Δ` (`Δ ≥ 3`, `Δ % 4 = 3`) with norm distance at most `A` from `c` belongs
to `shiuOrderDiscFinset Δ c A`. -/
theorem mem_shiuOrderDiscFinset_of_norm_sub_le {Δ : ℕ} (hΔ3 : 3 ≤ Δ) (hΔ4 : Δ % 4 = 3)
    {c z : shiuOrder Δ} {A : ℕ}
    (h : (z - c).re ^ 2 - (z - c).re * (z - c).im + shiuParam Δ * (z - c).im ^ 2 ≤ (A : ℤ)) :
    z ∈ shiuOrderDiscFinset Δ c A := by
  obtain ⟨hre, him⟩ := abs_re_and_abs_im_le_of_shiuOrder_norm_le hΔ3 hΔ4 h
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, abs_le] at hre him
  simp only [shiuOrderDiscFinset, Finset.mem_map, Finset.mem_product, Finset.mem_Icc]
  exact ⟨(z.re, z.im), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by ext <;> rfl⟩

private theorem finite_normDiscSet_of_ringEquiv {K R : Type*} [Field K]
    [CommRing R] (e : 𝓞 K ≃+* R) (q : R → ℤ)
    (hq_norm : ∀ z : R, Algebra.norm ℤ (e.symm z) = q z)
    (hnn : ∀ x : 𝓞 K, 0 ≤ Algebra.norm ℤ x)
    (box : R → ℕ → Finset R)
    (hbox : ∀ {c z : R} {A : ℕ}, q (z - c) ≤ (A : ℤ) → z ∈ box c A)
    (ξ : 𝓞 K) (A : ℕ) :
    (normDiscSet K ξ A).Finite := by
  refine ((box (e ξ) A).finite_toSet.image e.symm).subset fun η hη => ?_
  refine ⟨e η, hbox ?_, e.symm_apply_apply η⟩
  have hn := hq_norm (e η - e ξ)
  rw [map_sub, e.symm_apply_apply, e.symm_apply_apply] at hn
  have h0 := hnn (η - ξ)
  have hle : (Algebra.norm ℤ (η - ξ)).natAbs ≤ A := hη
  omega

private theorem isPrimeNorm_iff_of_ringEquiv {K R : Type*} [Field K] [NumberField K]
    [CommRing R] (hK : Module.finrank ℚ K = 2) (hD : NumberField.discr K < 0)
    (hcls : NumberField.classNumber K = 1) (e : 𝓞 K ≃+* R) (q : R → ℤ)
    (hq_norm : ∀ z : R, Algebra.norm ℤ (e.symm z) = q z)
    (hq_nonneg : ∀ z : R, 0 ≤ q z)
    (box0 : ℕ → Finset R) (hbox0 : ∀ {z : R} {p : ℕ}, q z ≤ (p : ℤ) → z ∈ box0 p)
    (z : R) :
    (Nat.Prime (q z).natAbs ∨
      (Nat.Prime (q z).natAbs.sqrt ∧ (q z).natAbs = (q z).natAbs.sqrt ^ 2 ∧
        ∀ w ∈ box0 (q z).natAbs.sqrt, (q w).natAbs ≠ (q z).natAbs.sqrt)) ↔ Prime z := by
  rw [(MulEquiv.prime_iff e.symm).symm,
    prime_iff_norm_prime_or_sq_of_classNumber_eq_one hK hD hcls, hq_norm]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨hp, hn, hall⟩
    refine ⟨(q z).natAbs.sqrt, hp, hn, fun y hy => ?_⟩
    have hw : (q (e y)).natAbs = (q z).natAbs.sqrt := by
      have := hq_norm (e y)
      rwa [e.symm_apply_apply] at this ▸ hy
    have hnn := hq_nonneg (e y)
    exact hall (e y) (hbox0 (by omega)) hw
  · rintro ⟨p, hp, hn, hno⟩
    have hsqrt : (q z).natAbs.sqrt = p := by rw [hn, sq, Nat.sqrt_eq]
    rw [hsqrt]
    exact ⟨hp, hn, fun w _ hw => hno (e.symm w) (by rwa [hq_norm])⟩

private theorem discPrimeCount_eq_card_filter_of_ringEquiv {K R : Type*} [Field K]
    [CommRing R] (e : 𝓞 K ≃+* R) (q : R → ℤ)
    (hq_norm : ∀ z : R, Algebra.norm ℤ (e.symm z) = q z)
    (hq_nonneg : ∀ z : R, 0 ≤ q z)
    (box : R → ℕ → Finset R)
    (hbox : ∀ {c z : R} {A : ℕ}, q (z - c) ≤ (A : ℤ) → z ∈ box c A)
    (isPr : R → Bool) (hisPr : ∀ z : R, isPr z = true ↔ Prime z)
    (ξ : 𝓞 K) (A : ℕ) :
    discPrimeCount K ξ A =
      ((box (e ξ) A).filter fun z => decide (q (z - e ξ) ≤ (A : ℤ)) && isPr z).card := by
  let S := (box (e ξ) A).filter fun z => decide (q (z - e ξ) ≤ (A : ℤ)) && isPr z
  rw [discPrimeCount_def, ← Nat.card_eq_finsetCard S]
  refine Nat.card_congr
    { toFun := fun η => ⟨e η.1, ?_⟩
      invFun := fun z => ⟨e.symm z.1, ?_⟩
      left_inv := fun η => Subtype.ext (e.symm_apply_apply η.1)
      right_inv := fun z => Subtype.ext (e.apply_symm_apply z.1) }
  · obtain ⟨hnorm, hpr⟩ := η.2
    have hn := hq_norm (e η.1 - e ξ)
    rw [map_sub, e.symm_apply_apply, e.symm_apply_apply] at hn
    have hnn := hq_nonneg (e η.1 - e ξ)
    have hle : q (e η.1 - e ξ) ≤ (A : ℤ) := by omega
    refine Finset.mem_filter.mpr ⟨hbox hle, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, hisPr]
    exact ⟨hle, (MulEquiv.prime_iff e).mpr hpr⟩
  · obtain ⟨_, hcond⟩ := Finset.mem_filter.mp z.2
    simp only [Bool.and_eq_true, decide_eq_true_eq, hisPr] at hcond
    have hn := hq_norm (z.1 - e ξ)
    rw [map_sub, e.symm_apply_apply] at hn
    have hnn := hq_nonneg (z.1 - e ξ)
    refine ⟨?_, (MulEquiv.prime_iff e.symm).mpr hcond.2⟩
    rw [hn]
    omega

private theorem shiuOrder_norm_nonneg {Δ : ℕ} (hΔ4 : Δ % 4 = 3) (z : shiuOrder Δ) :
    0 ≤ z.re ^ 2 - z.re * z.im + shiuParam Δ * z.im ^ 2 := by
  have h4w := four_mul_shiuOrder_norm_eq hΔ4 z
  have hΔz : (0 : ℤ) ≤ Δ := Nat.cast_nonneg Δ
  nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]

/-- For every `Δ ∈ TauCeti.heegnerDiscriminants`, `ξ : 𝓞 (heegnerField Δ)`, and `A : ℕ`, the
closed norm disc `normDiscSet (heegnerField Δ) ξ A` is finite. -/
theorem finite_normDiscSet_heegnerField {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) (ξ : 𝓞 (heegnerField Δ)) (A : ℕ) :
    (normDiscSet (heegnerField Δ) ξ A).Finite := by
  have hnn := norm_int_nonneg_of_discr_neg (finrank_heegnerField Δ) (discr_heegnerField_neg hΔ)
  rw [TauCeti.mem_heegnerDiscriminants] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | hodd11
  · obtain ⟨hsf, h4⟩ := squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inl rfl)
    exact finite_normDiscSet_of_ringEquiv (ringOfIntegersShiuOrderEquiv hsf h4).toRingEquiv _
      (norm_ringOfIntegersShiuOrderEquiv_symm hsf h4) hnn (shiuOrderDiscFinset 3)
      (mem_shiuOrderDiscFinset_of_norm_sub_le (by decide) h4) ξ A
  · exact finite_normDiscSet_of_ringEquiv ringOfIntegersFourEquivGaussianInt _
      norm_ringOfIntegersFourEquivGaussianInt_symm hnn gaussianIntDiscFinset
      mem_gaussianIntDiscFinset_of_norm_sub_le ξ A
  · obtain ⟨hsf, h4⟩ := squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inr (.inl rfl))
    exact finite_normDiscSet_of_ringEquiv (ringOfIntegersShiuOrderEquiv hsf h4).toRingEquiv _
      (norm_ringOfIntegersShiuOrderEquiv_symm hsf h4) hnn (shiuOrderDiscFinset 7)
      (mem_shiuOrderDiscFinset_of_norm_sub_le (by decide) h4) ξ A
  · exact finite_normDiscSet_of_ringEquiv ringOfIntegersEightEquiv.toRingEquiv _
      norm_ringOfIntegersEightEquiv_symm hnn orderEightDiscFinset
      mem_orderEightDiscFinset_of_norm_sub_le ξ A
  · have h3 : 3 ≤ Δ := by rcases hodd11 with rfl | rfl | rfl | rfl | rfl <;> omega
    obtain ⟨hsf, h4⟩ := squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inr (.inr hodd11))
    exact finite_normDiscSet_of_ringEquiv (ringOfIntegersShiuOrderEquiv hsf h4).toRingEquiv _
      (norm_ringOfIntegersShiuOrderEquiv_symm hsf h4) hnn (shiuOrderDiscFinset Δ)
      (mem_shiuOrderDiscFinset_of_norm_sub_le h3 h4) ξ A

/-- Decidable norm-based primality predicate on `GaussianInt`: `a^2 + b^2` is either a rational
prime or `p^2` for a rational prime `p` with no representation `x^2 + y^2 = p` in `[-p, p]^2`. -/
def isGaussianPrimeNorm (z : GaussianInt) : Bool :=
  let n := (z.re ^ 2 + z.im ^ 2).natAbs
  decide (Nat.Prime n) ||
    (let p := Nat.sqrt n
     decide (Nat.Prime p ∧ n = p ^ 2 ∧
       ∀ w ∈ gaussianIntDiscFinset 0 p, (w.re ^ 2 + w.im ^ 2).natAbs ≠ p))

/-- `isGaussianPrimeNorm z = true` if and only if `Prime z` in `GaussianInt`. -/
theorem isGaussianPrimeNorm_eq_true_iff (z : GaussianInt) :
    isGaussianPrimeNorm z = true ↔ Prime z := by
  have h4 : (4 : ℕ) ∈ TauCeti.heegnerDiscriminants := by simp
  simp only [isGaussianPrimeNorm, Bool.or_eq_true, decide_eq_true_eq]
  exact isPrimeNorm_iff_of_ringEquiv (finrank_heegnerField 4) (discr_heegnerField_neg h4)
    (classNumber_heegnerField h4) ringOfIntegersFourEquivGaussianInt
    (fun w => w.re ^ 2 + w.im ^ 2) norm_ringOfIntegersFourEquivGaussianInt_symm
    (fun w => by positivity) (gaussianIntDiscFinset 0)
    (fun h => mem_gaussianIntDiscFinset_of_norm_sub_le (by simpa using h)) z

/-- Explicit `Finset` formula for `discPrimeCount (heegnerField 4) ξ A` in `GaussianInt`
coordinates. -/
theorem discPrimeCount_four_eq_card_filter (ξ : 𝓞 (heegnerField 4)) (A : ℕ) :
    discPrimeCount (heegnerField 4) ξ A =
      ((gaussianIntDiscFinset (ringOfIntegersFourEquivGaussianInt ξ) A).filter fun z =>
        decide ((z - ringOfIntegersFourEquivGaussianInt ξ).re ^ 2 +
          (z - ringOfIntegersFourEquivGaussianInt ξ).im ^ 2 ≤ (A : ℤ)) &&
          isGaussianPrimeNorm z).card :=
  discPrimeCount_eq_card_filter_of_ringEquiv ringOfIntegersFourEquivGaussianInt
    (fun w => w.re ^ 2 + w.im ^ 2) norm_ringOfIntegersFourEquivGaussianInt_symm
    (fun w => by positivity) gaussianIntDiscFinset mem_gaussianIntDiscFinset_of_norm_sub_le
    isGaussianPrimeNorm isGaussianPrimeNorm_eq_true_iff ξ A

/-- Decidable norm-based primality predicate on `orderEight` (`ℤ[√-2]`). -/
def isOrderEightPrimeNorm (z : orderEight) : Bool :=
  let n := (z.re ^ 2 + 2 * z.im ^ 2).natAbs
  decide (Nat.Prime n) ||
    (let p := Nat.sqrt n
     decide (Nat.Prime p ∧ n = p ^ 2 ∧
       ∀ w ∈ orderEightDiscFinset 0 p, (w.re ^ 2 + 2 * w.im ^ 2).natAbs ≠ p))

/-- `isOrderEightPrimeNorm z = true` if and only if `Prime z` in `orderEight`. -/
theorem isOrderEightPrimeNorm_eq_true_iff (z : orderEight) :
    isOrderEightPrimeNorm z = true ↔ Prime z := by
  have h8 : (8 : ℕ) ∈ TauCeti.heegnerDiscriminants := by simp
  simp only [isOrderEightPrimeNorm, Bool.or_eq_true, decide_eq_true_eq]
  exact isPrimeNorm_iff_of_ringEquiv (finrank_heegnerField 8) (discr_heegnerField_neg h8)
    (classNumber_heegnerField h8) ringOfIntegersEightEquiv.toRingEquiv
    (fun w => w.re ^ 2 + 2 * w.im ^ 2) norm_ringOfIntegersEightEquiv_symm
    (fun w => by positivity) (orderEightDiscFinset 0)
    (fun h => mem_orderEightDiscFinset_of_norm_sub_le (by simpa using h)) z

/-- Explicit `Finset` formula for `discPrimeCount (heegnerField 8) ξ A` in `orderEight`
coordinates. -/
theorem discPrimeCount_eight_eq_card_filter (ξ : 𝓞 (heegnerField 8)) (A : ℕ) :
    discPrimeCount (heegnerField 8) ξ A =
      ((orderEightDiscFinset (ringOfIntegersEightEquiv ξ) A).filter fun z =>
        decide ((z - ringOfIntegersEightEquiv ξ).re ^ 2 +
          2 * (z - ringOfIntegersEightEquiv ξ).im ^ 2 ≤ (A : ℤ)) &&
          isOrderEightPrimeNorm z).card :=
  discPrimeCount_eq_card_filter_of_ringEquiv ringOfIntegersEightEquiv.toRingEquiv
    (fun w => w.re ^ 2 + 2 * w.im ^ 2) norm_ringOfIntegersEightEquiv_symm
    (fun w => by positivity) orderEightDiscFinset mem_orderEightDiscFinset_of_norm_sub_le
    isOrderEightPrimeNorm isOrderEightPrimeNorm_eq_true_iff ξ A

/-- Decidable norm-based primality predicate on `shiuOrder Δ` for odd Heegner discriminants
`Δ ∈ {3, 7, 11, 19, 43, 67, 163}`. -/
def isShiuOrderPrimeNorm (Δ : ℕ) (z : shiuOrder Δ) : Bool :=
  let n := (z.re ^ 2 - z.re * z.im + shiuParam Δ * z.im ^ 2).natAbs
  decide (Nat.Prime n) ||
    (let p := Nat.sqrt n
     decide (Nat.Prime p ∧ n = p ^ 2 ∧
       ∀ w ∈ shiuOrderDiscFinset Δ 0 p,
         (w.re ^ 2 - w.re * w.im + shiuParam Δ * w.im ^ 2).natAbs ≠ p))

/-- For any odd Heegner discriminant `Δ ∈ {3, 7, 11, 19, 43, 67, 163}`, `isShiuOrderPrimeNorm Δ z`
is `true` if and only if `Prime z` in `shiuOrder Δ`. -/
theorem isShiuOrderPrimeNorm_eq_true_iff {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ = 3 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 19 ∨ Δ = 43 ∨ Δ = 67 ∨ Δ = 163) (z : shiuOrder Δ) :
    isShiuOrderPrimeNorm Δ z = true ↔ Prime z := by
  obtain ⟨hsf, h4⟩ := squarefree_neg_and_mod_four_eq_three_of_odd_heegner hΔ
  have hmem : Δ ∈ TauCeti.heegnerDiscriminants := by
    rw [TauCeti.mem_heegnerDiscriminants]
    rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have h3 : 3 ≤ Δ := by rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  simp only [isShiuOrderPrimeNorm, Bool.or_eq_true, decide_eq_true_eq]
  exact isPrimeNorm_iff_of_ringEquiv (finrank_heegnerField Δ) (discr_heegnerField_neg hmem)
    (classNumber_heegnerField hmem) (ringOfIntegersShiuOrderEquiv hsf h4).toRingEquiv
    (fun w => w.re ^ 2 - w.re * w.im + shiuParam Δ * w.im ^ 2)
    (norm_ringOfIntegersShiuOrderEquiv_symm hsf h4) (shiuOrder_norm_nonneg h4)
    (shiuOrderDiscFinset Δ 0)
    (fun h => mem_shiuOrderDiscFinset_of_norm_sub_le h3 h4 (by simpa using h)) z

/-- Explicit `Finset` formula for `discPrimeCount (heegnerField Δ) ξ A` in `shiuOrder Δ`
coordinates for all odd Heegner discriminants `Δ ∈ {3, 7, 11, 19, 43, 67, 163}`. -/
theorem discPrimeCount_odd_eq_card_filter {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ = 3 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 19 ∨ Δ = 43 ∨ Δ = 67 ∨ Δ = 163)
    (ξ : 𝓞 (heegnerField Δ)) (A : ℕ) :
    let h := squarefree_neg_and_mod_four_eq_three_of_odd_heegner hΔ
    let c := ringOfIntegersShiuOrderEquiv h.1 h.2 ξ
    discPrimeCount (heegnerField Δ) ξ A =
      ((shiuOrderDiscFinset Δ c A).filter fun z =>
        decide ((z - c).re ^ 2 - (z - c).re * (z - c).im +
          shiuParam Δ * (z - c).im ^ 2 ≤ (A : ℤ)) &&
          isShiuOrderPrimeNorm Δ z).card := by
  intro h c
  have h3 : 3 ≤ Δ := by rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact discPrimeCount_eq_card_filter_of_ringEquiv
    (ringOfIntegersShiuOrderEquiv h.1 h.2).toRingEquiv
    (fun w => w.re ^ 2 - w.re * w.im + shiuParam Δ * w.im ^ 2)
    (norm_ringOfIntegersShiuOrderEquiv_symm h.1 h.2) (shiuOrder_norm_nonneg h.2)
    (shiuOrderDiscFinset Δ) (mem_shiuOrderDiscFinset_of_norm_sub_le h3 h.2)
    (isShiuOrderPrimeNorm Δ) (isShiuOrderPrimeNorm_eq_true_iff hΔ) ξ A

/-! ### 5. Unit Counts and the `w`-to-`1` Prime-Ideal Identity at the Origin -/

/-- The unit group of the Eisenstein ring of integers `𝓞 (heegnerField 3)` has cardinality `6`. -/
theorem card_units_heegnerField_three :
    Nat.card (𝓞 (heegnerField 3))ˣ = 6 := by
  have htc : IsTotallyComplex (heegnerField 3) := isTotallyComplex_heegnerField 3
  rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr (finrank_heegnerField 3),
    discr_heegnerField (by simp)]
  decide

/-- The unit group of the Gaussian ring of integers `𝓞 (heegnerField 4)` has cardinality `4`. -/
theorem card_units_heegnerField_four :
    Nat.card (𝓞 (heegnerField 4))ˣ = 4 := by
  have htc : IsTotallyComplex (heegnerField 4) := isTotallyComplex_heegnerField 4
  rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr (finrank_heegnerField 4),
    discr_heegnerField (by simp)]
  decide

/-- For every `Δ ∈ {7, 8, 11, 19, 43, 67, 163}`, the unit group `𝓞 (heegnerField Δ)ˣ` has
cardinality `2`. -/
theorem card_units_heegnerField_of_gt_four {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) (hgt : 4 < Δ) :
    Nat.card (𝓞 (heegnerField Δ))ˣ = 2 := by
  have htc : IsTotallyComplex (heegnerField Δ) := isTotallyComplex_heegnerField Δ
  rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr (finrank_heegnerField Δ),
    discr_heegnerField hΔ]
  have h3 : -(Δ : ℤ) ≠ -3 := by omega
  have h4 : -(Δ : ℤ) ≠ -4 := by omega
  simp [h4, h3]

/-- For every `Δ ≥ 1`, the unit group `(𝓞 (heegnerField Δ))ˣ` is finite. -/
scoped instance instFiniteUnitsHeegnerField (Δ : ℕ) [NeZero Δ] :
    Finite (𝓞 (heegnerField Δ))ˣ := by
  have htc : IsTotallyComplex (heegnerField Δ) := isTotallyComplex_heegnerField Δ
  refine Nat.finite_of_card_ne_zero ?_
  rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr (finrank_heegnerField Δ)]
  split_ifs <;> decide

/-- In any number field `K` whose ring of integers `𝓞 K` is a principal ideal ring with finitely
many units `(𝓞 K)ˣ`, the prime-element count `discPrimeCount K 0 A` at the origin equals
`Nat.card (𝓞 K)ˣ` times the number of nonzero prime ideals of absolute norm at most `A`. -/
theorem discPrimeCount_zero_eq_card_units_mul_card_primeIdeals (K : Type*) [Field K]
    [NumberField K] [IsPrincipalIdealRing (𝓞 K)] [Finite (𝓞 K)ˣ] (A : ℕ) :
    discPrimeCount K 0 A =
      Nat.card (𝓞 K)ˣ *
        Nat.card {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime ∧ Ideal.absNorm P ≤ A} := by
  classical
  let Ideals := {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime ∧ Ideal.absNorm P ≤ A}
  have hfin_set : {P : Ideal (𝓞 K) | P ≠ ⊥ ∧ P.IsPrime ∧ Ideal.absNorm P ≤ A}.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) A).subset fun _ hP => hP.2.2
  have hfin_ideals : Finite Ideals := hfin_set.to_subtype
  let _ : Fintype Ideals := Fintype.ofFinite Ideals
  let _ : Fintype (𝓞 K)ˣ := Fintype.ofFinite (𝓞 K)ˣ
  have hgen : ∀ P : Ideals, ∃ π : 𝓞 K, Ideal.span ({π} : Set (𝓞 K)) = P.1 ∧
      (Algebra.norm ℤ π).natAbs ≤ A ∧ Prime π := by
    intro P
    obtain ⟨π, hπ⟩ := IsPrincipalIdealRing.principal P.1
    rw [Ideal.submodule_span_eq] at hπ
    have hπ0 : π ≠ 0 := by
      rintro rfl
      exact P.2.1 (by simpa using hπ)
    have hpr : Prime π := (Ideal.span_singleton_prime hπ0).mp (hπ ▸ P.2.2.1)
    have hn : (Algebra.norm ℤ π).natAbs ≤ A := by
      rw [← Ideal.absNorm_span_singleton, ← hπ]
      exact P.2.2.2
    exact ⟨π, hπ.symm, hn, hpr⟩
  choose π hπ_span hπ_norm hπ_prime using hgen
  let e : ((𝓞 K)ˣ × Ideals) ≃ {η : 𝓞 K // (Algebra.norm ℤ (η - 0)).natAbs ≤ A ∧ Prime η} :=
    Equiv.ofBijective
      (fun p => ⟨(p.1 : 𝓞 K) * π p.2, by
        have hspan : Ideal.span ({(p.1 : 𝓞 K) * π p.2} : Set (𝓞 K)) = (p.2 : Ideal (𝓞 K)) := by
          rw [Ideal.span_singleton_mul_left_unit p.1.isUnit, hπ_span p.2]
        have hassoc : Associated (π p.2) ((p.1 : 𝓞 K) * π p.2) :=
          ⟨p.1, by simp [mul_comm]⟩
        refine ⟨?_, hassoc.prime_iff.mp (hπ_prime p.2)⟩
        rw [sub_zero, ← Ideal.absNorm_span_singleton, hspan]
        exact p.2.2.2.2⟩)
      ⟨fun ⟨u1, P1⟩ ⟨u2, P2⟩ hpq => by
        simp only [Subtype.mk.injEq] at hpq
        have hP : P1 = P2 := by
          apply Subtype.ext
          rw [← hπ_span P1, ← Ideal.span_singleton_mul_left_unit u1.isUnit, hpq,
            Ideal.span_singleton_mul_left_unit u2.isUnit, hπ_span P2]
        subst hP
        have hu : (u1 : 𝓞 K) = (u2 : 𝓞 K) :=
          mul_right_cancel₀ (hπ_prime P1).ne_zero hpq
        exact Prod.ext (Units.ext hu) rfl,
      fun η => by
        obtain ⟨hnorm, hpr⟩ := η.2
        rw [sub_zero] at hnorm
        let P : Ideals := ⟨Ideal.span ({η.1} : Set (𝓞 K)),
          Ideal.span_singleton_eq_bot.not.mpr hpr.ne_zero,
          (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr,
          by rwa [Ideal.absNorm_span_singleton]⟩
        have hspan_eq : Ideal.span ({η.1} : Set (𝓞 K)) = Ideal.span ({π P} : Set (𝓞 K)) :=
          (hπ_span P).symm
        obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_eq.symm
        refine ⟨(u, P), Subtype.ext ?_⟩
        simpa [mul_comm] using hu⟩
  rw [discPrimeCount_def, ← Nat.card_prod, Nat.card_congr e]

/-- Strict-inequality companion to `discPrimeCount_zero_eq_card_units_mul_card_primeIdeals`:
in a PID `𝓞 K` with finitely many units, the count of prime elements with strict norm `< A` equals
`Nat.card (𝓞 K)ˣ` times the count of nonzero prime ideals of absolute norm `< A`. -/
theorem card_strictNormDiscPrimes_eq_card_units_mul_card_primeIdeals (K : Type*) [Field K]
    [NumberField K] [IsPrincipalIdealRing (𝓞 K)] [Finite (𝓞 K)ˣ] (A : ℕ) :
    Nat.card {η : 𝓞 K // (Algebra.norm ℤ η).natAbs < A ∧ Prime η} =
      Nat.card (𝓞 K)ˣ *
        Nat.card {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime ∧ Ideal.absNorm P < A} := by
  rcases A with _ | B
  · simp
  · have h1 : ({η : 𝓞 K // (Algebra.norm ℤ η).natAbs < B + 1 ∧ Prime η}) ≃
        {η : 𝓞 K // (Algebra.norm ℤ (η - 0)).natAbs ≤ B ∧ Prime η} :=
      { toFun := fun η => ⟨η.1, by rw [sub_zero]; exact ⟨Nat.lt_succ_iff.mp η.2.1, η.2.2⟩⟩
        invFun := fun η => ⟨η.1, ⟨Nat.lt_succ_iff.mpr (by simpa using η.2.1), η.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h2 : ({P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime ∧ Ideal.absNorm P < B + 1}) ≃
        {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime ∧ Ideal.absNorm P ≤ B} :=
      { toFun := fun P => ⟨P.1, P.2.1, P.2.2.1, Nat.lt_succ_iff.mp P.2.2.2⟩
        invFun := fun P => ⟨P.1, P.2.1, P.2.2.1, Nat.lt_succ_iff.mpr P.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr h1, Nat.card_congr h2, ← discPrimeCount_def,
      discPrimeCount_zero_eq_card_units_mul_card_primeIdeals]

/-- Specialization of the `w`-to-`1` prime-ideal identity at the origin to all nine Heegner number
fields `heegnerField Δ` (`Δ ∈ TauCeti.heegnerDiscriminants`). -/
theorem discPrimeCount_zero_heegnerField {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) (A : ℕ) :
    discPrimeCount (heegnerField Δ) 0 A =
      Nat.card (𝓞 (heegnerField Δ))ˣ *
        Nat.card {P : Ideal (𝓞 (heegnerField Δ)) //
          P ≠ ⊥ ∧ P.IsPrime ∧ Ideal.absNorm P ≤ A} := by
  let _ : IsPrincipalIdealRing (𝓞 (heegnerField Δ)) :=
    isPrincipalIdealRing_ringOfIntegers_heegnerField hΔ
  exact discPrimeCount_zero_eq_card_units_mul_card_primeIdeals (heegnerField Δ) A

/-- Benchmark verification in the Gaussian integers (`Δ = 4`): the closed norm disc of radius `2`
around `0` contains `4` prime elements (the `4` associates `±1 ± i` of norm `2`). -/
theorem discPrimeCount_four_zero_two :
    discPrimeCount (heegnerField 4) 0 2 = 4 := by
  rw [discPrimeCount_four_eq_card_filter, map_zero]
  decide

/-- Benchmark verification in the Eisenstein integers (`Δ = 3`): the closed norm disc of radius `3`
around `0` contains `6` prime elements (the `6` associates of `1 - α_3` of norm `3`). -/
theorem discPrimeCount_three_zero_three :
    discPrimeCount (heegnerField 3) 0 3 = 6 := by
  rw [discPrimeCount_odd_eq_card_filter (.inl rfl) 0 3]
  simp only [map_zero]
  decide

/-- Benchmark verification in `ℤ[√-2]` (`Δ = 8`): the closed norm disc of radius `3` around `0`
contains `6` prime elements (`2` associates of `√-2` of norm `2`, plus `4` associates of
`1 ± √-2` of norm `3`). -/
theorem discPrimeCount_eight_zero_three :
    discPrimeCount (heegnerField 8) 0 3 = 6 := by
  rw [discPrimeCount_eight_eq_card_filter, map_zero]
  decide

end Papers.arxiv_2610_34556

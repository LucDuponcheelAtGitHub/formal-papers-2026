module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Barquero-Sanchez, Jack Heimrath,
   Bernd Sing, Nicolás Sirolli, Caylee Spivey, Michael Wijaya, "The distribution of $k$-free
   ideals in ray class groups", arXiv:2608.13509v2, https://arxiv.org/abs/2608.13509v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.NumberTheory.NumberField.Index.Discriminant
public import TauCeti.NumberTheory.NumberField.Monogenic
public import TauCeti.NumberTheory.NumberField.Units.Elimination.Basic

import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.NumberTheory.NumberField.Index.DedekindCriterion
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic

/-!
# Arithmetic Invariants, Fundamental Unit, and Regulator of $\mathbb{Q}(\sqrt[3]{7})$

This module formalizes the arithmetic invariants, monogenicity, fundamental unit, regulator, and
analytic class number residue-per-class identity for the pure cubic number field
$K = \mathbb{Q}(\sqrt[3]{7})$ studied in `arXiv:2608.13509v2`, proved under standard Lean axioms.

## Main declarations

* `irreducible_X_pow_three_sub_seven_int`, `irreducible_X_pow_three_sub_seven_rat`:
  irreducibility of $X^3 - 7$ over $\mathbb{Z}$ and $\mathbb{Q}$.
* `RatAdjoinCbrt7`, `cbrt7Int`, `minpoly_cbrt7Int`, `adjoin_cbrt7Int`: concrete `AdjoinRoot`
  number field model of $\mathbb{Q}(\sqrt[3]{7})$ and its canonical integral generator.
* `cbrt7_finrank_eq_three`, `cbrt7_index_eq_one`, `cbrt7_adjoin_eq_top`, `cbrt7_isMonogenic`,
  `cbrt7_discr_eq_neg_1323`: degree $3$, monogenicity $\mathcal{O}_K = \mathbb{Z}[\sqrt[3]{7}]$
  via Dedekind's criterion at $p = 3, 7$, and field discriminant $d_K = -1323$.
* `cbrt7_nrRealPlaces_eq_one`, `cbrt7_nrComplexPlaces_eq_one`, `cbrt7_units_rank_eq_one`,
  `cbrt7_torsionOrder_eq_two`: signature $(r_1, r_2) = (1, 1)$, unit rank $r_K = 1$, and torsion
  order $w_K = 2$.
* `cbrt7FundUnit`, `cbrt7FundUnitInv`, `cbrt7_closure_fundUnit_sup_torsion_eq_top`: the
  fundamental unit $\varepsilon = 2 - \sqrt[3]{7}$ and its inverse
  $4 + 2\sqrt[3]{7} + \sqrt[3]{49}$, certified to generate $\mathcal{O}_K^\times$ modulo torsion.
* `cbrt7_regulator_eq`, `cbrt7_regulator_eq_neg_log`, `cbrt7_regulator_eq_log_inv`,
  `cbrt7_dedekindZeta_residue_div_classNumber`: explicit formulas for $\mathrm{Reg}_K$ and
  $\rho_K / h_K$.

## Source correspondence

* `ideals-in-ray-classes.tex` (`arXiv:2608.13509v2`), Section 1.3,
  Example 1.8 (lines 759--823): invariants $r_1 = 1$, $r_2 = 1$, $d_K = -1323$, $r_K = 1$,
  $w_K = 2$, fundamental unit $\varepsilon = 2 - \sqrt[3]{7}$, regulator
  $\mathrm{Reg}_K = -\log(2 - \sqrt[3]{7}) = \log(4 + 2\sqrt[3]{7} + \sqrt[3]{49})$, and
  $\rho_K / h_K = \frac{2\pi}{\sqrt{1323}} \log(4 + 2\sqrt[3]{7} + \sqrt[3]{49})$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_13509

open Polynomial NumberField NumberField.InfinitePlace NumberField.Units
open TauCeti.NumberField TauCeti.NumberField.Units
open scoped NumberField

/-! ### 1. Irreducibility of $X^3 - 7$ and Concrete Model `RatAdjoinCbrt7` -/

/-- The cubic polynomial $X^3 - 7$ is irreducible over $\mathbb{Z}$ by Eisenstein's criterion at
the prime $7$. -/
theorem irreducible_X_pow_three_sub_seven_int : Irreducible (X ^ 3 - C 7 : ℤ[X]) := by
  let f : ℤ[X] := X ^ 3 - C 7
  let P : Ideal ℤ := Ideal.span {(7 : ℤ)}
  have hf_monic : f.Monic := by dsimp [f]; monicity!
  have hf_deg : f.degree = 3 := by dsimp [f]; compute_degree!
  have hP : P.IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (7 : ℤ) ≠ 0), Int.prime_iff_natAbs_prime]
    norm_num
  refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hf_monic.isPrimitive
  · rw [hf_monic.leadingCoeff, Ideal.mem_span_singleton]; norm_num
  · intro n hn
    rw [hf_deg] at hn
    have hn3 : n < 3 := WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton]
    change 7 ∣ (X ^ 3 - C 7 : ℤ[X]).coeff n
    interval_cases n <;> simp [coeff_X_pow]
  · rw [hf_deg]; decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    change ¬ (7 : ℤ) ^ 2 ∣ (X ^ 3 - C 7 : ℤ[X]).coeff 0
    norm_num [coeff_X_pow]

/-- The cubic polynomial $X^3 - 7$ is irreducible over $\mathbb{Q}$ by Gauss's lemma. -/
theorem irreducible_X_pow_three_sub_seven_rat : Irreducible (X ^ 3 - C 7 : ℚ[X]) := by
  have hm : (X ^ 3 - C 7 : ℤ[X]).Monic := by monicity!
  have h := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    irreducible_X_pow_three_sub_seven_int
  rw [map_ofNat]; simpa using h

/-- Concrete model $\mathbb{Q}[X]/(X^3 - 7)$ of the pure cubic field $\mathbb{Q}(\sqrt[3]{7})$. -/
abbrev RatAdjoinCbrt7 : Type := AdjoinRoot (X ^ 3 - C 7 : ℚ[X])

/-- Scoped irreducibility witness equipping `RatAdjoinCbrt7` with its `AdjoinRoot` field
structure. -/
scoped instance instFactIrreducibleCbrt7Poly : Fact (Irreducible (X ^ 3 - C 7 : ℚ[X])) :=
  ⟨irreducible_X_pow_three_sub_seven_rat⟩

/-- `RatAdjoinCbrt7` is a number field of finite degree over $\mathbb{Q}$. -/
scoped instance instNumberFieldRatAdjoinCbrt7 : NumberField RatAdjoinCbrt7 where
  to_charZero := inferInstance
  to_finiteDimensional :=
    (AdjoinRoot.powerBasis irreducible_X_pow_three_sub_seven_rat.ne_zero).finite

private theorem adjoinRoot_cbrt7_pow_three :
    (AdjoinRoot.root (X ^ 3 - C 7 : ℚ[X])) ^ 3 = 7 := by
  have h := AdjoinRoot.eval₂_root (X ^ 3 - C 7 : ℚ[X])
  simp only [eval₂_sub, eval₂_X_pow, map_ofNat, eval₂_ofNat] at h
  exact sub_eq_zero.mp h

/-- The canonical cube root of $7$ inside $\mathcal{O}_{\mathrm{RatAdjoinCbrt7}}$. -/
noncomputable def cbrt7Int : 𝓞 RatAdjoinCbrt7 :=
  ⟨AdjoinRoot.root (X ^ 3 - C 7 : ℚ[X]),
    ⟨X ^ 3 - C 7, by monicity!, by
      simp [eval₂_sub, eval₂_X_pow, eval₂_ofNat, adjoinRoot_cbrt7_pow_three]⟩⟩

/-- Coercing `cbrt7Int` to `RatAdjoinCbrt7` recovers `AdjoinRoot.root (X ^ 3 - C 7)`. -/
@[simp]
theorem algebraMap_cbrt7Int :
    algebraMap (𝓞 RatAdjoinCbrt7) RatAdjoinCbrt7 cbrt7Int =
      AdjoinRoot.root (X ^ 3 - C 7 : ℚ[X]) :=
  NumberField.RingOfIntegers.map_mk _ _

/-- The canonical integral generator `cbrt7Int` satisfies $\theta^3 = 7$. -/
@[simp]
theorem cbrt7Int_pow_three : cbrt7Int ^ 3 = 7 := by
  apply FaithfulSMul.algebraMap_injective (𝓞 RatAdjoinCbrt7) RatAdjoinCbrt7
  rw [map_pow, algebraMap_cbrt7Int, map_ofNat (algebraMap (𝓞 RatAdjoinCbrt7) RatAdjoinCbrt7) 7]
  exact adjoinRoot_cbrt7_pow_three

/-- The minimal polynomial of `cbrt7Int` over $\mathbb{Z}$ is $X^3 - 7$. -/
theorem minpoly_cbrt7Int : minpoly ℤ cbrt7Int = X ^ 3 - C 7 := by
  have haeval : aeval (AdjoinRoot.root (X ^ 3 - C 7 : ℚ[X])) (X ^ 3 - C 7 : ℚ[X]) = 0 := by
    simp [adjoinRoot_cbrt7_pow_three]
  have hminQ : minpoly ℚ (algebraMap (𝓞 RatAdjoinCbrt7) RatAdjoinCbrt7 cbrt7Int) =
      X ^ 3 - C 7 := by
    rw [algebraMap_cbrt7Int]
    exact (minpoly.eq_of_irreducible_of_monic irreducible_X_pow_three_sub_seven_rat haeval
      (by monicity!)).symm
  have hfrac := minpoly.isIntegrallyClosed_eq_field_fractions ℚ RatAdjoinCbrt7
    (IsIntegralClosure.isIntegral ℤ RatAdjoinCbrt7 cbrt7Int)
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  rw [← hfrac, hminQ]; simp [map_ofNat]

/-- The element `cbrt7Int` generates `RatAdjoinCbrt7` over $\mathbb{Q}$. -/
theorem adjoin_cbrt7Int : Algebra.adjoin ℚ {(cbrt7Int : RatAdjoinCbrt7)} = ⊤ := by
  change Algebra.adjoin ℚ {algebraMap (𝓞 RatAdjoinCbrt7) RatAdjoinCbrt7 cbrt7Int} = ⊤
  rw [algebraMap_cbrt7Int]
  exact AdjoinRoot.adjoinRoot_eq_top

/-! ### 2. Fundamental Unit Algebra and Real-Place Evaluations -/

/-- The polynomial discriminant of $X^3 - 7 \in \mathbb{Z}[X]$ is $-1323 = -27 \cdot 49$. -/
theorem cbrt7_discr_polynomial : (X ^ 3 - C 7 : ℤ[X]).discr = -1323 := by
  rw [Polynomial.discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_sub, coeff_X_pow, coeff_C]

private theorem seven_rpow_inv_three_pow_three : ((7 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ 3 = 7 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 7)]; norm_num

private theorem forty_nine_rpow_inv_three_eq_sq :
    (49 : ℝ) ^ ((3 : ℝ)⁻¹) = ((7 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ 2 := by
  have h49 : (49 : ℝ) = (7 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h49, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 7),
    mul_comm, Real.rpow_mul (by positivity : (0 : ℝ) ≤ 7), Real.rpow_natCast]

private theorem seven_rpow_inv_three_mem_Ioo : (7 : ℝ) ^ ((3 : ℝ)⁻¹) ∈ Set.Ioo (1 : ℝ) 2 := by
  have hcube := seven_rpow_inv_three_pow_three
  have hmono := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  refine ⟨?_, ?_⟩ <;> by_contra h <;>
    have hpow := hmono.monotone (le_of_not_gt h) <;> rw [hcube] at hpow <;> norm_num at hpow

/-- The real value $2 - 7^{1/3}$ is strictly positive. -/
theorem cbrt7_two_sub_rpow_pos : 0 < 2 - (7 : ℝ) ^ ((3 : ℝ)⁻¹) :=
  sub_pos.mpr seven_rpow_inv_three_mem_Ioo.2

/-- Algebraic identity $(2 - 7^{1/3})^{-1} = 4 + 2 \cdot 7^{1/3} + 49^{1/3}$. -/
theorem cbrt7_inv_two_sub_eq :
    (2 - (7 : ℝ) ^ ((3 : ℝ)⁻¹))⁻¹ =
      4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [forty_nine_rpow_inv_three_eq_sq]
  linear_combination -seven_rpow_inv_three_pow_three

section AlgebraicAndPlace

variable {K : Type*} [Field K] {θ : 𝓞 K}

/-- Any algebraic integer $\theta \in \mathcal{O}_K$ with minimal polynomial $X^3 - 7$ satisfies
$\theta^3 = 7$. -/
theorem cbrt7_pow_three (hmin : minpoly ℤ θ = X ^ 3 - C 7) : θ ^ 3 = 7 := by
  have h := minpoly.aeval ℤ θ
  simp only [hmin, map_sub, map_pow, aeval_X, map_ofNat] at h
  exact sub_eq_zero.mp h

/-- In $\mathcal{O}_K$, $(2 - \theta)(4 + 2\theta + \theta^2) = 8 - \theta^3 = 1$. -/
theorem cbrt7_two_sub_mul_eq_one (hmin : minpoly ℤ θ = X ^ 3 - C 7) :
    (2 - θ) * (4 + 2 * θ + θ ^ 2) = 1 := by
  calc
    (2 - θ) * (4 + 2 * θ + θ ^ 2) = 8 - θ ^ 3 := by ring
    _ = 8 - 7 := by rw [cbrt7_pow_three hmin]
    _ = 1 := by norm_num

/-- The fundamental unit $\varepsilon = 2 - \theta$ of $\mathcal{O}_K^\times$. -/
noncomputable def cbrt7FundUnit (hmin : minpoly ℤ θ = X ^ 3 - C 7) : (𝓞 K)ˣ :=
  Units.mkOfMulEqOne (2 - θ) (4 + 2 * θ + θ ^ 2) (cbrt7_two_sub_mul_eq_one hmin)

/-- The inverse fundamental unit $\varepsilon^{-1} = 4 + 2\theta + \theta^2$ of
$\mathcal{O}_K^\times$. -/
noncomputable def cbrt7FundUnitInv (hmin : minpoly ℤ θ = X ^ 3 - C 7) : (𝓞 K)ˣ :=
  Units.mkOfMulEqOne (4 + 2 * θ + θ ^ 2) (2 - θ)
    (by rw [mul_comm]; exact cbrt7_two_sub_mul_eq_one hmin)

/-- Underlying algebraic integer of `cbrt7FundUnit`. -/
@[simp]
theorem coe_cbrt7FundUnit (hmin : minpoly ℤ θ = X ^ 3 - C 7) :
    (cbrt7FundUnit hmin : 𝓞 K) = 2 - θ :=
  Units.val_mkOfMulEqOne _

/-- Underlying algebraic integer of `cbrt7FundUnitInv`. -/
@[simp]
theorem coe_cbrt7FundUnitInv (hmin : minpoly ℤ θ = X ^ 3 - C 7) :
    (cbrt7FundUnitInv hmin : 𝓞 K) = 4 + 2 * θ + θ ^ 2 :=
  Units.val_mkOfMulEqOne _

/-- The product of `cbrt7FundUnit` and `cbrt7FundUnitInv` is $1$. -/
@[simp]
theorem cbrt7FundUnit_mul_inv (hmin : minpoly ℤ θ = X ^ 3 - C 7) :
    cbrt7FundUnit hmin * cbrt7FundUnitInv hmin = 1 :=
  Units.ext (cbrt7_two_sub_mul_eq_one hmin)

/-- The inverse of `cbrt7FundUnit` is `cbrt7FundUnitInv`. -/
@[simp]
theorem inv_cbrt7FundUnit (hmin : minpoly ℤ θ = X ^ 3 - C 7) :
    (cbrt7FundUnit hmin)⁻¹ = cbrt7FundUnitInv hmin :=
  inv_eq_of_mul_eq_one_right (cbrt7FundUnit_mul_inv hmin)

/-- The inverse of `cbrt7FundUnitInv` is `cbrt7FundUnit`. -/
@[simp]
theorem inv_cbrt7FundUnitInv (hmin : minpoly ℤ θ = X ^ 3 - C 7) :
    (cbrt7FundUnitInv hmin)⁻¹ = cbrt7FundUnit hmin := by
  rw [← inv_cbrt7FundUnit hmin, inv_inv]

/-- At any real infinite place of $K$, the generator $\theta$ embeds as $7^{1/3}$. -/
theorem cbrt7_embedding_of_isReal_eq (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    {w : InfinitePlace K} (hw : w.IsReal) :
    w.embedding_of_isReal hw (θ : K) = (7 : ℝ) ^ ((3 : ℝ)⁻¹) := by
  let φ := w.embedding_of_isReal hw
  have hφ : φ (θ : K) ^ 3 = 7 := by
    have h := congrArg (φ.comp (algebraMap (𝓞 K) K)) (cbrt7_pow_three hmin)
    simpa only [φ, RingHom.comp_apply, map_pow, map_ofNat] using h
  exact (Odd.pow_injective (by decide : Odd 3)) (hφ.trans seven_rpow_inv_three_pow_three.symm)

/-- At any real infinite place of $K$, `cbrt7FundUnit` embeds as $2 - 7^{1/3}$. -/
theorem cbrt7_embedding_fundUnit_eq (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    {w : InfinitePlace K} (hw : w.IsReal) :
    w.embedding_of_isReal hw (cbrt7FundUnit hmin : K) = 2 - (7 : ℝ) ^ ((3 : ℝ)⁻¹) := by
  rw [coe_cbrt7FundUnit hmin, map_sub, map_ofNat, map_sub, map_ofNat,
    cbrt7_embedding_of_isReal_eq hmin hw]

/-- At any real infinite place of $K$, the place valuation of `cbrt7FundUnit` equals
$2 - 7^{1/3}$. -/
theorem cbrt7_place_fundUnit_eq (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    {w : InfinitePlace K} (hw : w.IsReal) :
    w (cbrt7FundUnit hmin) = 2 - (7 : ℝ) ^ ((3 : ℝ)⁻¹) := by
  rw [← norm_embedding_of_isReal hw, Real.norm_eq_abs, cbrt7_embedding_fundUnit_eq hmin hw,
    abs_of_pos cbrt7_two_sub_rpow_pos]

/-- At any real infinite place of $K$, the place valuation of `cbrt7FundUnitInv` equals
$(2 - 7^{1/3})^{-1}$. -/
theorem cbrt7_place_fundUnitInv_eq_inv (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    {w : InfinitePlace K} (hw : w.IsReal) :
    w (cbrt7FundUnitInv hmin) = (2 - (7 : ℝ) ^ ((3 : ℝ)⁻¹))⁻¹ := by
  refine (inv_eq_of_mul_eq_one_right ?_).symm
  rw [← cbrt7_place_fundUnit_eq hmin hw, ← map_mul, ← map_mul (algebraMap (𝓞 K) K),
    ← Units.val_mul, cbrt7FundUnit_mul_inv hmin, Units.val_one, map_one, map_one]

/-- At any real infinite place of $K$, the place valuation of `cbrt7FundUnitInv` equals
$4 + 2 \cdot 7^{1/3} + 49^{1/3}$. -/
theorem cbrt7_place_fundUnitInv_eq (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    {w : InfinitePlace K} (hw : w.IsReal) :
    w (cbrt7FundUnitInv hmin) =
      4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹) := by
  rw [cbrt7_place_fundUnitInv_eq_inv hmin hw, cbrt7_inv_two_sub_eq]

/-- At any real infinite place of $K$, `w (cbrt7FundUnitInv hmin)` lies strictly between $1$ and
$12$. -/
theorem cbrt7_place_fundUnitInv_mem_Ioo (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    {w : InfinitePlace K} (hw : w.IsReal) :
    w (cbrt7FundUnitInv hmin) ∈ Set.Ioo (1 : ℝ) 12 := by
  rw [cbrt7_place_fundUnitInv_eq hmin hw, forty_nine_rpow_inv_three_eq_sq]
  obtain ⟨hlo, hhi⟩ := seven_rpow_inv_three_mem_Ioo
  refine ⟨?_, ?_⟩ <;> nlinarith

end AlgebraicAndPlace

/-! ### 3. Degree, Monogenicity, Discriminant, Signature, Torsion, and Unit Rank -/

section NumberFieldInvariants

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

/-- Any number field generated over $\mathbb{Q}$ by a root of $X^3 - 7$ has degree $3$. -/
theorem cbrt7_finrank_eq_three (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : Module.finrank ℚ K = 3 := by
  let t : IntegralPrimitiveElement K := ⟨θ, hgen⟩
  rw [← _root_.NumberField.RingOfIntegers.rank K, ← t.finrank_adjoin,
    IntegralPrimitiveElement.adjoin_def, (Algebra.adjoin.powerBasis' θ.isIntegral).finrank,
    Algebra.adjoin.powerBasis'_dim, hmin]
  compute_degree; norm_num

private theorem cbrt7_not_seven_dvd_index (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ¬ 7 ∣ IntegralPrimitiveElement.index (⟨θ, hgen⟩ : IntegralPrimitiveElement K) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let t : IntegralPrimitiveElement K := ⟨θ, hgen⟩
  let φ : Fin 1 → (ZMod 7)[X] := fun _ ↦ X
  let e : Fin 1 → ℕ := fun _ ↦ 3
  let Φ : Fin 1 → ℤ[X] := fun _ ↦ X
  let H : ℤ[X] := -1
  have hH : C (7 : ℤ) * H = minpoly ℤ t.1 - ∏ i, Φ i ^ e i := by
    change C (7 : ℤ) * H = minpoly ℤ θ - ∏ i, Φ i ^ e i
    rw [hmin]; simp [H, Φ, e]
  refine t.not_dvd_index_of_forall_eq_one_or_not_dvd_map
    (fun _ ↦ irreducible_X) (fun _ ↦ monic_X) (fun i j _ ↦ Subsingleton.elim i j)
    (by simp [e]) (by simp [Φ]) hH (fun _ ↦ Or.inr fun hdvd ↦ ?_)
  have h0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by simp [φ] : eval 0 (φ 0) = 0)
  simp [H] at h0

private theorem cbrt7_not_three_dvd_index (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ¬ 3 ∣ IntegralPrimitiveElement.index (⟨θ, hgen⟩ : IntegralPrimitiveElement K) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let t : IntegralPrimitiveElement K := ⟨θ, hgen⟩
  let φ : Fin 1 → (ZMod 3)[X] := fun _ ↦ X - 1
  let e : Fin 1 → ℕ := fun _ ↦ 3
  let Φ : Fin 1 → ℤ[X] := fun _ ↦ X - 1
  let H : ℤ[X] := X ^ 2 - X - C 2
  have hφ : ∀ i, Irreducible (φ i) := fun _ ↦ by
    simpa [φ] using Polynomial.irreducible_X_sub_C (1 : ZMod 3)
  have hφm : ∀ i, (φ i).Monic := fun _ ↦ by
    simpa [φ] using Polynomial.monic_X_sub_C (1 : ZMod 3)
  have hH : C (3 : ℤ) * H = minpoly ℤ t.1 - ∏ i, Φ i ^ e i := by
    change C (3 : ℤ) * H = minpoly ℤ θ - ∏ i, Φ i ^ e i
    rw [hmin]
    simp only [H, Φ, e, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, map_ofNat]
    ring
  refine t.not_dvd_index_of_forall_eq_one_or_not_dvd_map
    hφ hφm (fun i j _ ↦ Subsingleton.elim i j)
    (by simp [e]) (by simp [Φ, φ]) hH (fun _ ↦ Or.inr fun hdvd ↦ ?_)
  have h1 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd
    (by simp [φ] : eval (1 : ZMod 3) (φ 0) = 0)
  have heval : eval (1 : ZMod 3) (H.map (Int.castRingHom (ZMod 3))) = (1 : ZMod 3) := by
    have h3 : (3 : ZMod 3) = 0 := by simpa using ZMod.natCast_self 3
    rw [Polynomial.eval_map]
    simp only [H, eval₂_sub, eval₂_X_pow, eval₂_X, map_ofNat, eval₂_ofNat]
    linear_combination -h3
  exact one_ne_zero (heval ▸ h1)

/-- The index $[\mathcal{O}_K : \mathbb{Z}[\theta]]$ equals $1$ by Dedekind's criterion at $3$
and $7$. -/
theorem cbrt7_index_eq_one (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    IntegralPrimitiveElement.index (⟨θ, hgen⟩ : IntegralPrimitiveElement K) = 1 := by
  let t : IntegralPrimitiveElement K := ⟨θ, hgen⟩
  by_contra hne
  let p : ℕ := t.index.minFac
  have hp_prime : p.Prime := Nat.minFac_prime hne
  have hp_dvd_idx : p ∣ t.index := Nat.minFac_dvd t.index
  have hd := t.discr_minpoly_eq_index_sq_mul_discr
  change (minpoly ℤ θ).discr = (t.index : ℤ) ^ 2 * NumberField.discr K at hd
  rw [hmin, cbrt7_discr_polynomial] at hd
  have hp_dvd_int : (p : ℤ) ∣ -1323 :=
    dvd_trans (dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd_idx) (dvd_pow_self _ (by norm_num)))
      ⟨NumberField.discr K, hd⟩
  have hp_dvd_1323 : p ∣ 1323 := by simpa using Int.ofNat_dvd_left.mp hp_dvd_int
  have hp37 : p = 3 ∨ p = 7 := by
    rw [show (1323 : ℕ) = 3 ^ 3 * 7 ^ 2 by norm_num] at hp_dvd_1323
    rcases hp_prime.dvd_mul.mp hp_dvd_1323 with h3 | h7
    · exact Or.inl (((Nat.dvd_prime (by norm_num)).mp
        (hp_prime.dvd_of_dvd_pow h3)).resolve_left hp_prime.ne_one)
    · exact Or.inr (((Nat.dvd_prime (by norm_num)).mp
        (hp_prime.dvd_of_dvd_pow h7)).resolve_left hp_prime.ne_one)
  rcases hp37 with hp3 | hp7
  · exact cbrt7_not_three_dvd_index hmin hgen (hp3 ▸ hp_dvd_idx)
  · exact cbrt7_not_seven_dvd_index hmin hgen (hp7 ▸ hp_dvd_idx)

/-- The ring of integers $\mathcal{O}_K$ is generated over $\mathbb{Z}$ by $\theta$. -/
theorem cbrt7_adjoin_eq_top (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : Algebra.adjoin ℤ {θ} = ⊤ := by
  rw [← IntegralPrimitiveElement.adjoin_def ⟨θ, hgen⟩]
  exact (IntegralPrimitiveElement.index_eq_one_iff ⟨θ, hgen⟩).mp (cbrt7_index_eq_one hmin hgen)

/-- The pure cubic field $\mathbb{Q}(\sqrt[3]{7})$ is monogenic. -/
theorem cbrt7_isMonogenic (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : IsMonogenic K :=
  isMonogenic_def.mpr ⟨θ, cbrt7_adjoin_eq_top hmin hgen⟩

/-- The field discriminant of $\mathbb{Q}(\sqrt[3]{7})$ is $-1323$. -/
theorem cbrt7_discr_eq_neg_1323 (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : NumberField.discr K = -1323 := by
  have hd := IntegralPrimitiveElement.discr_minpoly_eq_index_sq_mul_discr ⟨θ, hgen⟩
  rw [hmin, cbrt7_discr_polynomial, cbrt7_index_eq_one hmin hgen] at hd
  simpa using hd.symm

/-- The field $\mathbb{Q}(\sqrt[3]{7})$ has $r_2 = 1$ complex infinite place. -/
theorem cbrt7_nrComplexPlaces_eq_one (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : nrComplexPlaces K = 1 :=
  InfinitePlace.nrComplexPlaces_eq_one_of_discr_lt_zero
    (by rw [cbrt7_discr_eq_neg_1323 hmin hgen]; decide)
    (by rw [cbrt7_finrank_eq_three hmin hgen]; decide)

/-- The field $\mathbb{Q}(\sqrt[3]{7})$ has $r_1 = 1$ real infinite place. -/
theorem cbrt7_nrRealPlaces_eq_one (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : nrRealPlaces K = 1 := by
  have h := card_add_two_mul_card_eq_rank K
  rw [cbrt7_finrank_eq_three hmin hgen, cbrt7_nrComplexPlaces_eq_one hmin hgen] at h
  omega

/-- Existence of a real infinite place of $\mathbb{Q}(\sqrt[3]{7})$. -/
theorem cbrt7_exists_isReal (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : ∃ w : InfinitePlace K, w.IsReal := by
  classical
  have hcard : 0 < Fintype.card {w : InfinitePlace K // w.IsReal} := by
    change 0 < nrRealPlaces K; rw [cbrt7_nrRealPlaces_eq_one hmin hgen]; exact zero_lt_one
  obtain ⟨⟨w, hw⟩⟩ := Fintype.card_pos_iff.mp hcard
  exact ⟨w, hw⟩

/-- The unit rank $r_K = r_1 + r_2 - 1$ of $\mathbb{Q}(\sqrt[3]{7})$ equals $1$. -/
theorem cbrt7_units_rank_eq_one (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : NumberField.Units.rank K = 1 := by
  rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces,
    cbrt7_nrRealPlaces_eq_one hmin hgen, cbrt7_nrComplexPlaces_eq_one hmin hgen]

/-- The torsion subgroup of $\mathcal{O}_K^\times$ has order $w_K = 2$. -/
theorem cbrt7_torsionOrder_eq_two (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : NumberField.Units.torsionOrder K = 2 :=
  NumberField.Units.torsionOrder_eq_two_of_odd_finrank
    (by rw [cbrt7_finrank_eq_three hmin hgen]; decide)

/-! ### 4. Candidate Elimination Certificate, Regulator, and Zeta Residue -/

private theorem cbrt7_box_survivor :
    ∀ a ∈ Finset.Icc (-13 : ℤ) 0, ∀ b ∈ Finset.Icc (-6 : ℤ) 7,
      a ^ 2 * b ^ 2 - 4 * b ^ 3 + 4 * a ^ 3 - 27 - 18 * a * b < 0 →
      (1323 : ℤ) ∣ (a ^ 2 * b ^ 2 - 4 * b ^ 3 + 4 * a ^ 3 - 27 - 18 * a * b) →
      a = -12 ∧ b = 6 := by
  decide

private theorem cbrt7_candidate_bounds_and_sign {a b c : ℤ} {x : ℝ}
    (hc : c = 1 ∨ c = -1) (hx1 : 1 < x) (hx12 : x < 12)
    (hroot : x ^ 3 + (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0)
    (hdiscr_neg : a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c < 0) :
    c = -1 ∧ a ∈ Finset.Icc (-13 : ℤ) 0 ∧ b ∈ Finset.Icc (-6 : ℤ) 7 := by
  have hx0 : 0 < x := zero_lt_one.trans hx1
  let p : ℝ := x + a
  let q : ℝ := x ^ 2 + a * x + b
  have hqx : q * x = -(c : ℝ) := by dsimp [q]; linarith
  have ha_eq : (a : ℝ) = p - x := by dsimp [p]; ring
  have hb_eq : (b : ℝ) = q - p * x := by dsimp [p, q]; ring
  have hc_eq : (c : ℝ) = -q * x := by linarith
  have hD_real :
      ((a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c : ℤ) : ℝ) =
        (x ^ 2 + p * x + q) ^ 2 * (p ^ 2 - 4 * q) := by
    push_cast; rw [ha_eq, hb_eq, hc_eq]; ring
  have hD_lt : (x ^ 2 + p * x + q) ^ 2 * (p ^ 2 - 4 * q) < 0 :=
    hD_real ▸ (by exact_mod_cast hdiscr_neg)
  have hpq_neg : p ^ 2 - 4 * q < 0 := by
    by_contra hge
    linarith [mul_nonneg (sq_nonneg (x ^ 2 + p * x + q)) (le_of_not_gt hge)]
  have hc_neg_one : c = -1 := by
    rcases hc with rfl | rfl
    · exfalso; push_cast at hqx
      have hq_neg : q < 0 := by
        by_contra hq0; linarith [mul_nonneg (le_of_not_gt hq0) hx0.le]
      nlinarith [sq_nonneg p]
    · rfl
  subst hc_neg_one; push_cast at hqx
  have hqx1 : q * x = 1 := by linarith
  have hq_pos : 0 < q := by
    by_contra hle; linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hle) hx0.le]
  have hq_lt_one : q < 1 := by nlinarith
  have hp_lo : -2 < p := by nlinarith [sq_nonneg (p + 2)]
  have hp_hi : p < 2 := by nlinarith [sq_nonneg (p - 2)]
  have hpx_sq : (p * x) ^ 2 < 49 := by
    have h1 : p ^ 2 * x ^ 2 < 4 * q * x ^ 2 := by nlinarith [mul_pos hx0 hx0]
    have h2 : 4 * q * x ^ 2 = 4 * x := by linear_combination 4 * x * hqx1
    nlinarith
  have hpx_lo : -7 < p * x := by nlinarith [sq_nonneg (p * x + 7)]
  have hpx_hi : p * x < 7 := by nlinarith [sq_nonneg (p * x - 7)]
  have ha_lo' : -14 < a := by exact_mod_cast (show (-14 : ℝ) < a by linarith)
  have ha_hi' : a < 1 := by exact_mod_cast (show (a : ℝ) < 1 by linarith)
  have hb_lo' : -7 < b := by exact_mod_cast (show (-7 : ℝ) < b by linarith)
  have hb_hi' : b < 8 := by exact_mod_cast (show (b : ℝ) < 8 by linarith)
  refine ⟨rfl, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- Proof-carrying candidate elimination certificate showing no unit of $\mathcal{O}_K^\times$
has value strictly between $1$ and $w(\varepsilon^{-1})$ at a real place $w$. -/
theorem cbrt7_unitCandidateEliminationCertificate (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {w : InfinitePlace K} (hw : w.IsReal) :
    UnitCandidateEliminationCertificate K (w (cbrt7FundUnitInv hmin)) := by
  let B : ℝ := w (cbrt7FundUnitInv hmin)
  have hdegK := cbrt7_finrank_eq_three hmin hgen
  have hdiscrK := cbrt7_discr_eq_neg_1323 hmin hgen
  have hBIoo : B ∈ Set.Ioo (1 : ℝ) 12 := cbrt7_place_fundUnitInv_mem_Ioo hmin hw
  have hB_pow : (2 * B - 1) ^ 3 = 7 * B ^ 3 := by
    have hB_inv : (2 - (7 : ℝ) ^ ((3 : ℝ)⁻¹)) * B = 1 := by
      dsimp [B]
      rw [cbrt7_place_fundUnitInv_eq_inv hmin hw,
        mul_inv_cancel₀ (ne_of_gt cbrt7_two_sub_rpow_pos)]
    have h2B : 2 * B - 1 = (7 : ℝ) ^ ((3 : ℝ)⁻¹) * B := by linear_combination hB_inv
    rw [h2B, mul_pow, seven_rpow_inv_three_pow_three]
  apply UnitCandidateEliminationCertificate.of_discr
  intro g hg
  rw [mem_unitCandidates_iff, hdegK] at hg
  obtain ⟨hmonic, hdeg, h0, -⟩ := hg
  have hpoly := Polynomial.Monic.eq_X_pow_three_add hmonic hdeg
  by_cases hroot : ∃ x ∈ Set.Ioo (1 : ℝ) B, aeval x g = 0
  · right
    intro n hn heq
    obtain ⟨x, ⟨hx1, hxB⟩, hxroot⟩ := hroot
    set a := g.coeff 2; set b := g.coeff 1; set c := g.coeff 0
    have heval : x ^ 3 + (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0 := by
      conv at hxroot => lhs; rw [hpoly]
      simpa [a, b, c] using hxroot
    have hdiscr_g : g.discr =
        a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c := by
      have hdeg3 : g.degree = 3 := (degree_eq_iff_natDegree_eq hmonic.ne_zero).mpr hdeg
      have h3 : g.coeff 3 = 1 := by simpa [hdeg] using hmonic.coeff_natDegree
      rw [Polynomial.discr_of_degree_eq_three hdeg3, h3]; ring
    rw [hdiscrK, hdiscr_g] at heq
    have hn_pos : (0 : ℤ) < (n : ℤ) ^ 2 := by positivity
    obtain ⟨hc_eq, ha_mem, hb_mem⟩ :=
      cbrt7_candidate_bounds_and_sign h0 hx1 (hxB.trans hBIoo.2) heval (by linarith)
    rw [hc_eq] at heq heval
    have hdvd : (1323 : ℤ) ∣ (a ^ 2 * b ^ 2 - 4 * b ^ 3 + 4 * a ^ 3 - 27 - 18 * a * b) :=
      ⟨-((n : ℤ) ^ 2), by linarith⟩
    obtain ⟨ha12, hb6⟩ := cbrt7_box_survivor a ha_mem b hb_mem (by linarith) hdvd
    rw [ha12, hb6] at heval; push_cast at heval
    have hx_pow : (2 * x - 1) ^ 3 = 7 * x ^ 3 := by linear_combination heval
    have hprod_pow : ((2 * x - 1) * B) ^ 3 = ((2 * B - 1) * x) ^ 3 := by
      calc
        ((2 * x - 1) * B) ^ 3 = (2 * x - 1) ^ 3 * B ^ 3 := by ring
        _ = 7 * x ^ 3 * B ^ 3 := by rw [hx_pow]
        _ = (2 * B - 1) ^ 3 * x ^ 3 := by rw [hB_pow]; ring
        _ = ((2 * B - 1) * x) ^ 3 := by ring
    have hprod_eq : (2 * x - 1) * B = (2 * B - 1) * x :=
      (Odd.pow_injective (by decide : Odd 3)) hprod_pow
    linarith
  · left; simpa only [not_exists, not_and] using hroot

/-- The unit $\varepsilon^{-1} = 4 + 2\theta + \theta^2$ generates $\mathcal{O}_K^\times$ modulo
torsion. -/
theorem cbrt7_closure_fundUnitInv_sup_torsion_eq_top (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Subgroup.closure {cbrt7FundUnitInv hmin} ⊔ NumberField.Units.torsion K = ⊤ := by
  obtain ⟨w, hw⟩ := cbrt7_exists_isReal hmin hgen
  exact UnitCandidateEliminationCertificate.sound
    (cbrt7_unitCandidateEliminationCertificate hmin hgen hw)
    (cbrt7_units_rank_eq_one hmin hgen)
    hw (cbrt7_place_fundUnitInv_mem_Ioo hmin hw).1

/-- The fundamental unit $\varepsilon = 2 - \theta$ generates $\mathcal{O}_K^\times$ modulo
torsion. -/
theorem cbrt7_closure_fundUnit_sup_torsion_eq_top (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Subgroup.closure {cbrt7FundUnit hmin} ⊔ NumberField.Units.torsion K = ⊤ := by
  have hle :
      Subgroup.closure {cbrt7FundUnitInv hmin} ≤ Subgroup.closure {cbrt7FundUnit hmin} := by
    rw [Subgroup.closure_le, Set.singleton_subset_iff, ← inv_cbrt7FundUnit hmin]
    exact inv_mem (Subgroup.subset_closure rfl)
  exact top_unique (by
    rw [← cbrt7_closure_fundUnitInv_sup_torsion_eq_top hmin hgen]
    exact sup_le_sup_right hle _)

/-- The regulator of $\mathbb{Q}(\sqrt[3]{7})$ equals $\log(4 + 2 \cdot 7^{1/3} + 49^{1/3})$. -/
theorem cbrt7_regulator_eq (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    NumberField.Units.regulator K =
      Real.log (4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹)) := by
  obtain ⟨w, hw⟩ := cbrt7_exists_isReal hmin hgen
  rw [regulator_eq_mult_log_of_rank_eq_one (cbrt7_units_rank_eq_one hmin hgen)
    (cbrt7FundUnitInv hmin) (cbrt7_closure_fundUnitInv_sup_torsion_eq_top hmin hgen) w
    (cbrt7_place_fundUnitInv_mem_Ioo hmin hw).1,
    hw.mult_eq_one, Nat.cast_one, one_mul, cbrt7_place_fundUnitInv_eq hmin hw]

/-- The regulator of $\mathbb{Q}(\sqrt[3]{7})$ equals $\log((2 - 7^{1/3})^{-1})$. -/
theorem cbrt7_regulator_eq_log_inv (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    NumberField.Units.regulator K = Real.log ((2 - (7 : ℝ) ^ ((3 : ℝ)⁻¹))⁻¹) := by
  rw [cbrt7_regulator_eq hmin hgen, ← cbrt7_inv_two_sub_eq]

/-- The regulator of $\mathbb{Q}(\sqrt[3]{7})$ equals $-\log(2 - 7^{1/3})$. -/
theorem cbrt7_regulator_eq_neg_log (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    NumberField.Units.regulator K = -Real.log (2 - (7 : ℝ) ^ ((3 : ℝ)⁻¹)) := by
  rw [cbrt7_regulator_eq_log_inv hmin hgen, Real.log_inv]

/-- Analytic class number formula specialization for $\mathbb{Q}(\sqrt[3]{7})$:
$\frac{\rho_K}{h_K} = \frac{2\pi}{\sqrt{1323}} \log(4 + 2 \cdot 7^{1/3} + 49^{1/3})$. -/
theorem cbrt7_dedekindZeta_residue_div_classNumber (hmin : minpoly ℤ θ = X ^ 3 - C 7)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    NumberField.dedekindZeta_residue K / (NumberField.classNumber K : ℝ) =
      2 * Real.pi / Real.sqrt 1323 *
        Real.log (4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹)) := by
  have hcl : (NumberField.classNumber K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (NumberField.classNumber_ne_zero K)
  have hsqrt : (Real.sqrt 1323 : ℝ) ≠ 0 := by positivity
  rw [NumberField.dedekindZeta_residue_def, cbrt7_nrRealPlaces_eq_one hmin hgen,
    cbrt7_nrComplexPlaces_eq_one hmin hgen, cbrt7_regulator_eq hmin hgen,
    cbrt7_torsionOrder_eq_two hmin hgen, cbrt7_discr_eq_neg_1323 hmin hgen]
  push_cast
  rw [show |(-1323 : ℝ)| = 1323 by norm_num]
  field_simp

end NumberFieldInvariants

/-! ### 5. Concrete Instantiations on `RatAdjoinCbrt7` -/

/-- The concrete field `RatAdjoinCbrt7` has degree $3$ over $\mathbb{Q}$. -/
theorem ratAdjoinCbrt7_finrank : Module.finrank ℚ RatAdjoinCbrt7 = 3 :=
  cbrt7_finrank_eq_three minpoly_cbrt7Int adjoin_cbrt7Int

/-- The ring of integers of `RatAdjoinCbrt7` is $\mathbb{Z}[\text{`cbrt7Int`}]$. -/
theorem ratAdjoinCbrt7_adjoin_eq_top : Algebra.adjoin ℤ {cbrt7Int} = ⊤ :=
  cbrt7_adjoin_eq_top minpoly_cbrt7Int adjoin_cbrt7Int

/-- The concrete field `RatAdjoinCbrt7` has discriminant $-1323$. -/
theorem ratAdjoinCbrt7_discr : NumberField.discr RatAdjoinCbrt7 = -1323 :=
  cbrt7_discr_eq_neg_1323 minpoly_cbrt7Int adjoin_cbrt7Int

/-- The concrete field `RatAdjoinCbrt7` has signature $(r_1, r_2) = (1, 1)$. -/
theorem ratAdjoinCbrt7_signature :
    nrRealPlaces RatAdjoinCbrt7 = 1 ∧ nrComplexPlaces RatAdjoinCbrt7 = 1 :=
  ⟨cbrt7_nrRealPlaces_eq_one minpoly_cbrt7Int adjoin_cbrt7Int,
    cbrt7_nrComplexPlaces_eq_one minpoly_cbrt7Int adjoin_cbrt7Int⟩

/-- The unit rank and torsion order of `RatAdjoinCbrt7` are $1$ and $2$. -/
theorem ratAdjoinCbrt7_units_invariants :
    NumberField.Units.rank RatAdjoinCbrt7 = 1 ∧
      NumberField.Units.torsionOrder RatAdjoinCbrt7 = 2 :=
  ⟨cbrt7_units_rank_eq_one minpoly_cbrt7Int adjoin_cbrt7Int,
    cbrt7_torsionOrder_eq_two minpoly_cbrt7Int adjoin_cbrt7Int⟩

/-- The unit $2 - \text{`cbrt7Int`}$ generates the units of `RatAdjoinCbrt7` modulo torsion. -/
theorem ratAdjoinCbrt7_closure_fundUnit_sup_torsion :
    Subgroup.closure {cbrt7FundUnit minpoly_cbrt7Int} ⊔
      NumberField.Units.torsion RatAdjoinCbrt7 = ⊤ :=
  cbrt7_closure_fundUnit_sup_torsion_eq_top minpoly_cbrt7Int adjoin_cbrt7Int

/-- The regulator of `RatAdjoinCbrt7` equals $\log(4 + 2 \cdot 7^{1/3} + 49^{1/3})$. -/
theorem ratAdjoinCbrt7_regulator :
    NumberField.Units.regulator RatAdjoinCbrt7 =
      Real.log (4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹)) :=
  cbrt7_regulator_eq minpoly_cbrt7Int adjoin_cbrt7Int

/-- Residue-per-class identity for the concrete field `RatAdjoinCbrt7`. -/
theorem ratAdjoinCbrt7_dedekindZeta_residue_div_classNumber :
    NumberField.dedekindZeta_residue RatAdjoinCbrt7 /
        (NumberField.classNumber RatAdjoinCbrt7 : ℝ) =
      2 * Real.pi / Real.sqrt 1323 *
        Real.log (4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹)) :=
  cbrt7_dedekindZeta_residue_div_classNumber minpoly_cbrt7Int adjoin_cbrt7Int

end Papers.arxiv_2608_13509

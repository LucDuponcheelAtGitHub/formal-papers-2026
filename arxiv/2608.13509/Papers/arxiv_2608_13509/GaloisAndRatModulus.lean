module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Barquero-Sanchez, Jack Heimrath,
   Bernd Sing, Nicolás Sirolli, Caylee Spivey, Michael Wijaya, "The distribution of $k$-free
   ideals in ray class groups", arXiv:2608.13509, https://arxiv.org/abs/2608.13509. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Papers.arxiv_2608_13509.Defs
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Rat

import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.NumberTheory.NumberField.Global.RayClass.MainTerm
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.DedekindDomain.Totient
import TauCeti.RingTheory.FractionalIdeal.Operations
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Ray Class Groups over $\mathbb{Q}$, Arithmetic Progressions, and Galois Symmetry

This module formalizes the explicit identification of ray class groups over $\mathbb{Q}$ with
reduced residue classes modulo $q$, the correspondence between $k$-free positive integers in
arithmetic progressions and $k$-free integral ideals in ray classes modulo $(q)\cdot\infty$, and
the Galois symmetry of ray class groups and $k$-free ideal counting functions
(`arXiv:2608.13509`), proved under standard Lean axioms.

## Main declarations

* `absNorm_span_natCast_rat`, `isKFreeNat_iff_isKFreeIdeal_span`,
  `kFreeIntCount_eq_kFreeIdealCount_rat`: correspondence between positive integers and nonzero
  integral ideals of $\mathcal{O}_{\mathbb{Q}}$, preserving norms and $k$-freeness.
* `span_natCast_mem_integralIdealsPrimeTo_ratModulus_iff`, `ratSpanPrimeTo`,
  `ratModulusEquivZMod_idealClass_ratSpanPrimeTo`,
  `toPrincipalIdeal_div_mem_idealsPrimeTo_ratModulus`, `ratModulusEquivZMod_rayClassMk_div`,
  `existsUnique_coprime_div_eq_of_mem_idealsPrimeTo_ratModulus`: explicit ray class group
  description over $\mathbb{Q}$ for integral ideals $(n)$ and reduced fractional ideals $(a/b)$.
* `arithProgToRayClassEquiv`, `isKFreeIdeal_arithProgToRayClassEquiv_iff`,
  `ratArithProgRayClass`, `kFreeArithProgCount_eq_kFreeRayClassCount`, `rayResidue_ratModulus`,
  `eulerFactorModulus_ratModulus`: bijection between bounded arithmetic progressions and bounded
  ideals in a ray class over $\mathbb{Q}$, equality of $k$-free counting functions for arbitrary
  coprime integer residues, and ray residue and Euler factor formulas for $(q)\cdot\infty$.
* `ModulusStabilizedBy`, `integralIdealsPrimeToAut`, `idealsPrimeToAut`, `rayClassGroupAut`,
  `kFreeRayClassCount_rayClassGroupAut`, `relKFreeRayClassTupleCount_rayClassGroupAut`: Galois
  action on moduli, fractional/integral ideals prime to $\mathfrak{m}$, and ray class groups,
  together with invariance of norm, $k$-freeness, and $k$-free ideal and tuple counting functions.

## Source correspondence

* `ideals-in-ray-classes.tex` (`arXiv:2608.13509`):
  * Section 1.2 (lines 566--570): `isKFreeNat_iff_isKFreeIdeal_span`,
    `kFreeIntCount_eq_kFreeIdealCount_rat`, `ratModulusEquivZMod_rayClassMk_div`.
  * Remark 1.10 (`\label{remark:same-counting-values}`, lines 1142--1154): `ModulusStabilizedBy`,
    `modulusStabilizedBy_of_span_natCast`,
    `modulusStabilizedBy_of_span_natCast_of_infinitePart_eq_univ`, `integralIdealsPrimeToAut`,
    `idealsPrimeToAut`, `rayClassGroupAut`, `absNorm_map_mapAlgEquiv`,
    `isKFreeIdeal_map_mapAlgEquiv_iff`, `idealsInRayClassBoundedAutEquiv`,
    `kFreeRayClassCount_rayClassGroupAut`, `relKFreeRayClassTupleCount_rayClassGroupAut`.
  * Example 2.2 (`\label{ex:ray-class-groups-over-Q}`, lines 1246--1287):
    `span_natCast_mem_integralIdealsPrimeTo_ratModulus_iff`,
    `ratModulusEquivZMod_idealClass_ratSpanPrimeTo`,
    `toPrincipalIdeal_div_mem_idealsPrimeTo_ratModulus`, `ratModulusEquivZMod_rayClassMk_div`,
    `coe_ratModulusEquivZMod_rayClassMk_div`,
    `existsUnique_coprime_div_eq_of_mem_idealsPrimeTo_ratModulus`.
  * Example 2.3 (`\label{ex:classQ}`, `\label{eqn:arith_progression}`, lines 1335--1350):
    `arithProgToRayClassEquiv`, `isKFreeIdeal_arithProgToRayClassEquiv_iff`,
    `ratArithProgRayClass`, `kFreeArithProgCount_eq_kFreeRayClassCount`, `rayResidue_ratModulus`,
    `eulerFactorModulus_ratModulus`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_13509

open Filter IsDedekindDomain NumberField
open TauCeti TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField Topology

/-! ### 1. Integral Ideals of `𝓞 ℚ` and $k$-Free Positive Integers -/

/-- Over `ℚ`, the absolute norm of the principal ideal generated by `n : ℕ` in `𝓞 ℚ` is `n`. -/
theorem absNorm_span_natCast_rat (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]

private theorem span_natCast_rat_ne_bot {n : ℕ} (hn : n ≠ 0) :
    Ideal.span {(n : 𝓞 ℚ)} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hn

private theorem span_natCast_dvd_span_natCast_rat_iff {m n : ℕ} :
    Ideal.span {(m : 𝓞 ℚ)} ∣ Ideal.span {(n : 𝓞 ℚ)} ↔ m ∣ n := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hnorm := map_dvd Ideal.absNorm h
    rwa [absNorm_span_natCast_rat, absNorm_span_natCast_rat] at hnorm
  · rintro ⟨c, rfl⟩
    exact ⟨Ideal.span {(c : 𝓞 ℚ)}, by rw [Ideal.span_singleton_mul_span_singleton, Nat.cast_mul]⟩

/-- A nonzero natural number `n` is $k$-free if and only if `(n)` in `𝓞 ℚ` is $k$-free. -/
theorem isKFreeNat_iff_isKFreeIdeal_span {k n : ℕ} (hn : n ≠ 0) :
    IsKFreeNat k n ↔ IsKFreeIdeal k (Ideal.span {(n : 𝓞 ℚ)}) := by
  rw [isKFreeNat_iff, isKFreeIdeal_iff, and_iff_right hn,
    and_iff_right (span_natCast_rat_ne_bot hn)]
  refine ⟨fun h 𝔭 hdvd ↦ ?_, fun h p hp hdvd ↦ ?_⟩
  · rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator, Ideal.span_singleton_pow,
      ← Nat.cast_pow, span_natCast_dvd_span_natCast_rat_iff] at hdvd
    exact h _ (Rat.HeightOneSpectrum.prime_natGenerator 𝔭) hdvd
  · obtain ⟨𝔭, h𝔭⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
    apply h 𝔭
    rwa [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator,
      ← Rat.HeightOneSpectrum.absNorm_asIdeal, h𝔭, Ideal.span_singleton_pow, ← Nat.cast_pow,
      span_natCast_dvd_span_natCast_rat_iff]

/-- The counting function of $k$-free positive integers at most `X` coincides with the counting
function of $k$-free integral ideals of `𝓞 ℚ` of norm at most `X`. -/
theorem kFreeIntCount_eq_kFreeIdealCount_rat (k : ℕ) (X : ℝ) :
    kFreeIntCount k X = kFreeIdealCount ℚ k X := by
  classical
  rw [kFreeIntCount_eq_card_filter, kFreeIdealCount_eq_card_filter]
  refine Finset.card_bij
    (fun n hn ↦ ⟨Ideal.span {(n : 𝓞 ℚ)}, mem_nonZeroDivisors_of_ne_zero (span_natCast_rat_ne_bot
      (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega))⟩)
    (fun n hn ↦ ?_) (fun n₁ _ n₂ _ h ↦ ?_) (fun I hI ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Icc, mem_idealsBounded_iff] at hn ⊢
    rw [absNorm_span_natCast_rat]
    have hX0 : 0 ≤ X := le_of_not_gt fun hneg ↦ by have := Nat.floor_of_nonpos hneg.le; omega
    exact ⟨(Nat.le_floor_iff hX0).mp hn.1.2,
      (isKFreeNat_iff_isKFreeIdeal_span (by omega)).mp hn.2⟩
  · have h' := congrArg (fun J : (Ideal (𝓞 ℚ))⁰ ↦ Ideal.absNorm (J : Ideal (𝓞 ℚ))) h
    dsimp only at h'; rwa [absNorm_span_natCast_rat, absNorm_span_natCast_rat] at h'
  · simp only [Finset.mem_filter, mem_idealsBounded_iff] at hI
    set n := Ideal.absNorm (I : Ideal (𝓞 ℚ))
    have hn0 : n ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
    have hspan : Ideal.span {(n : 𝓞 ℚ)} = (I : Ideal (𝓞 ℚ)) :=
      Rat.RingOfIntegers.ideal_span_absNorm_eq_self (I : Ideal (𝓞 ℚ))
    refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
      (Nat.le_floor_iff ((Nat.cast_nonneg n).trans hI.1)).mpr hI.1⟩,
      (isKFreeNat_iff_isKFreeIdeal_span hn0).mpr (hspan.symm ▸ hI.2)⟩, Subtype.ext hspan⟩

/-! ### 2. Ray Class Groups over `ℚ` and Fractional Ideals `(a / b)` -/

/-- A nonzero principal integral ideal `(n)` of `𝓞 ℚ` is coprime to `ratModulus q hq` if and only
if `n` and `q` are coprime. -/
theorem span_natCast_mem_integralIdealsPrimeTo_ratModulus_iff {q n : ℕ} (hq : q ≠ 0)
    (hn : n ≠ 0) :
    Ideal.span {(n : 𝓞 ℚ)} ∈ integralIdealsPrimeTo (ratModulus q hq) ↔ Nat.Coprime n q := by
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff,
    and_iff_right (span_natCast_rat_ne_bot hn)]
  refine ⟨fun h ↦ ?_, fun hcop v hv hdvd ↦ ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgcd
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
    have hvq : v ∈ (ratModulus q hq).support := by
      rw [mem_ratModulus_support_iff,
        Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, hv]
      exact dvd_trans hpdvd (Nat.gcd_dvd_right n q)
    apply h v hvq
    rw [Ideal.dvd_span_singleton, Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, hv]
    exact dvd_trans hpdvd (Nat.gcd_dvd_left n q)
  · rw [mem_ratModulus_support_iff,
      Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd] at hv
    rw [Ideal.dvd_span_singleton,
      Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd] at hdvd
    have h1 : Ideal.absNorm v.asIdeal ∣ 1 := hcop ▸ Nat.dvd_gcd hdvd hv
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at h1
    exact (Rat.HeightOneSpectrum.prime_natGenerator v).not_dvd_one h1

/-- The integral ideal `(n)` in `integralIdealsPrimeTo (ratModulus q hq)` for `1 ≤ n` coprime to
`q`. -/
noncomputable def ratSpanPrimeTo {q n : ℕ} (hq : q ≠ 0) (hn : 1 ≤ n) (hcop : Nat.Coprime n q) :
    integralIdealsPrimeTo (ratModulus q hq) :=
  ⟨Ideal.span {(n : 𝓞 ℚ)},
    (span_natCast_mem_integralIdealsPrimeTo_ratModulus_iff hq (by omega)).mpr hcop⟩

/-- Defining equation for `ratSpanPrimeTo`. -/
theorem ratSpanPrimeTo_def {q n : ℕ} (hq : q ≠ 0) (hn : 1 ≤ n) (hcop : Nat.Coprime n q) :
    ratSpanPrimeTo hq hn hcop = ⟨Ideal.span {(n : 𝓞 ℚ)},
      (span_natCast_mem_integralIdealsPrimeTo_ratModulus_iff hq (by omega)).mpr hcop⟩ := by
  rw [ratSpanPrimeTo]

/-- Underlying ideal of `ratSpanPrimeTo`. -/
@[simp]
theorem coe_ratSpanPrimeTo {q n : ℕ} (hq : q ≠ 0) (hn : 1 ≤ n) (hcop : Nat.Coprime n q) :
    (ratSpanPrimeTo hq hn hcop : Ideal (𝓞 ℚ)) = Ideal.span {(n : 𝓞 ℚ)} := by rfl

/-- Under `ratModulusEquivZMod q hq`, the ray class of `(n)` has residue `(n : ZMod q)`. -/
theorem coe_ratModulusEquivZMod_idealClass_ratSpanPrimeTo {q n : ℕ} (hq : q ≠ 0) (hn : 1 ≤ n)
    (hcop : Nat.Coprime n q) :
    ((ratModulusEquivZMod q hq
        (idealClass (ratModulus q hq) (ratSpanPrimeTo hq hn hcop)) : (ZMod q)ˣ) : ZMod q) =
      (n : ZMod q) := by
  rw [coe_ratModulusEquivZMod_idealClass, coe_ratSpanPrimeTo, absNorm_span_natCast_rat]

/-- Under `ratModulusEquivZMod q hq`, `idealClass _ (ratSpanPrimeTo ...)` maps to
`ZMod.unitOfCoprime n hcop`. -/
@[simp]
theorem ratModulusEquivZMod_idealClass_ratSpanPrimeTo {q n : ℕ} (hq : q ≠ 0) (hn : 1 ≤ n)
    (hcop : Nat.Coprime n q) :
    ratModulusEquivZMod q hq (idealClass (ratModulus q hq) (ratSpanPrimeTo hq hn hcop)) =
      ZMod.unitOfCoprime n hcop := by
  ext; rw [coe_ratModulusEquivZMod_idealClass_ratSpanPrimeTo, ZMod.coe_unitOfCoprime]

private theorem toPrincipalIdeal_natCast_eq_integralIdealsAwayHom {q n : ℕ} (hq : q ≠ 0)
    (hn : 1 ≤ n) (hcop : Nat.Coprime n q) :
    toPrincipalIdeal (𝓞 ℚ) ℚ (Units.mk0 (n : ℚ) (by positivity)) =
      (NumberFieldArithmetic.integralIdealsAwayHom ℚ (ratModulus q hq).support
        (ratSpanPrimeTo hq hn hcop) : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) := by
  ext1
  rw [coe_toPrincipalIdeal, Units.val_mk0, NumberFieldArithmetic.coe_integralIdealsAwayHom,
    coe_ratSpanPrimeTo, FractionalIdeal.coeIdeal_span_singleton, map_natCast (algebraMap (𝓞 ℚ) ℚ)]

private theorem toPrincipalIdeal_div_eq_div {q a b : ℕ} (hq : q ≠ 0) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (habq : Nat.Coprime (a * b) q) :
    toPrincipalIdeal (𝓞 ℚ) ℚ (Units.mk0 ((a : ℚ) / (b : ℚ)) (by positivity)) =
      ((NumberFieldArithmetic.integralIdealsAwayHom ℚ (ratModulus q hq).support
          (ratSpanPrimeTo hq ha (Nat.Coprime.coprime_mul_right habq)) *
        (NumberFieldArithmetic.integralIdealsAwayHom ℚ (ratModulus q hq).support
          (ratSpanPrimeTo hq hb (Nat.Coprime.coprime_mul_left habq)))⁻¹ :
          idealsPrimeTo (ratModulus q hq)) : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) := by
  have hu : Units.mk0 ((a : ℚ) / (b : ℚ)) (by positivity) =
      Units.mk0 (a : ℚ) (by positivity) * (Units.mk0 (b : ℚ) (by positivity))⁻¹ := by
    ext; simp [div_eq_mul_inv]
  rw [hu, map_mul, map_inv,
    toPrincipalIdeal_natCast_eq_integralIdealsAwayHom hq ha (Nat.Coprime.coprime_mul_right habq),
    toPrincipalIdeal_natCast_eq_integralIdealsAwayHom hq hb (Nat.Coprime.coprime_mul_left habq),
    Subgroup.coe_mul, Subgroup.coe_inv]

/-- For `1 ≤ a`, `1 ≤ b`, and `Nat.Coprime (a * b) q`, the principal fractional ideal `(a / b)`
lies in `idealsPrimeTo (ratModulus q hq)`. -/
theorem toPrincipalIdeal_div_mem_idealsPrimeTo_ratModulus {q a b : ℕ} (hq : q ≠ 0) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (habq : Nat.Coprime (a * b) q) :
    toPrincipalIdeal (𝓞 ℚ) ℚ (Units.mk0 ((a : ℚ) / (b : ℚ)) (by positivity)) ∈
      idealsPrimeTo (ratModulus q hq) := by
  rw [toPrincipalIdeal_div_eq_div hq ha hb habq]; exact Subtype.prop _

/-- Under `ratModulusEquivZMod q hq`, the ray class of `(a / b)` with `1 ≤ a`, `1 ≤ b`, and
`Nat.Coprime (a * b) q` maps to `a * b⁻¹` in `(ZMod q)ˣ`. -/
theorem ratModulusEquivZMod_rayClassMk_div {q a b : ℕ} (hq : q ≠ 0) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (habq : Nat.Coprime (a * b) q) :
    ratModulusEquivZMod q hq
        (rayClassMk (ratModulus q hq)
          ⟨toPrincipalIdeal (𝓞 ℚ) ℚ (Units.mk0 ((a : ℚ) / (b : ℚ)) (by positivity)),
            toPrincipalIdeal_div_mem_idealsPrimeTo_ratModulus hq ha hb habq⟩) =
      ZMod.unitOfCoprime a (Nat.Coprime.coprime_mul_right habq) *
        (ZMod.unitOfCoprime b (Nat.Coprime.coprime_mul_left habq))⁻¹ := by
  have heq : (⟨toPrincipalIdeal (𝓞 ℚ) ℚ (Units.mk0 ((a : ℚ) / (b : ℚ)) (by positivity)),
      toPrincipalIdeal_div_mem_idealsPrimeTo_ratModulus hq ha hb habq⟩ :
        idealsPrimeTo (ratModulus q hq)) =
      NumberFieldArithmetic.integralIdealsAwayHom ℚ (ratModulus q hq).support
        (ratSpanPrimeTo hq ha (Nat.Coprime.coprime_mul_right habq)) *
      (NumberFieldArithmetic.integralIdealsAwayHom ℚ (ratModulus q hq).support
        (ratSpanPrimeTo hq hb (Nat.Coprime.coprime_mul_left habq)))⁻¹ :=
    Subtype.ext (toPrincipalIdeal_div_eq_div hq ha hb habq)
  rw [heq, map_mul, map_inv, ← idealClass_apply, ← idealClass_apply, map_mul, map_inv,
    ratModulusEquivZMod_idealClass_ratSpanPrimeTo, ratModulusEquivZMod_idealClass_ratSpanPrimeTo]

/-- Coercion form of `ratModulusEquivZMod_rayClassMk_div`: the ray class of `(a / b)` maps to
`(a : ZMod q) * (b : ZMod q)⁻¹`. -/
theorem coe_ratModulusEquivZMod_rayClassMk_div {q a b : ℕ} (hq : q ≠ 0) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (habq : Nat.Coprime (a * b) q) :
    ((ratModulusEquivZMod q hq
        (rayClassMk (ratModulus q hq)
          ⟨toPrincipalIdeal (𝓞 ℚ) ℚ (Units.mk0 ((a : ℚ) / (b : ℚ)) (by positivity)),
            toPrincipalIdeal_div_mem_idealsPrimeTo_ratModulus hq ha hb habq⟩) :
          (ZMod q)ˣ) : ZMod q) = (a : ZMod q) * (b : ZMod q)⁻¹ := by
  have hbq : Nat.Coprime b q := Nat.Coprime.coprime_mul_left habq
  have hinv : (((ZMod.unitOfCoprime b hbq)⁻¹ : (ZMod q)ˣ) : ZMod q) = (b : ZMod q)⁻¹ :=
    (ZMod.unitOfCoprime b hbq).mul_right_inj.mp
      (by rw [Units.mul_inv, ZMod.coe_unitOfCoprime, ZMod.coe_mul_inv_eq_one b hbq])
  rw [ratModulusEquivZMod_rayClassMk_div hq ha hb habq, Units.val_mul, ZMod.coe_unitOfCoprime,
    hinv]

/-- Every fractional ideal in `idealsPrimeTo (ratModulus q hq)` can be written uniquely as
`(a / b)` with `1 ≤ a`, `1 ≤ b`, `Nat.Coprime a b`, and `Nat.Coprime (a * b) q`. -/
theorem existsUnique_coprime_div_eq_of_mem_idealsPrimeTo_ratModulus {q : ℕ} (hq : q ≠ 0)
    (I : idealsPrimeTo (ratModulus q hq)) :
    ∃! p : ℕ × ℕ, ∃ (ha : 1 ≤ p.1) (hb : 1 ≤ p.2),
      Nat.Coprime p.1 p.2 ∧ Nat.Coprime (p.1 * p.2) q ∧
        toPrincipalIdeal (𝓞 ℚ) ℚ (Units.mk0 ((p.1 : ℚ) / (p.2 : ℚ)) (by positivity)) =
          (I : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) := by
  obtain ⟨A, B, hAB⟩ :=
    NumberFieldArithmetic.exists_integralIdealsAway_div (ratModulus q hq).support I
  set a₀ := Ideal.absNorm (A : Ideal (𝓞 ℚ)); set b₀ := Ideal.absNorm (B : Ideal (𝓞 ℚ))
  have ha₀ : a₀ ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr
    (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp A.2)).1
  have hb₀ : b₀ ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr
    (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp B.2)).1
  have hspanA : Ideal.span {(a₀ : 𝓞 ℚ)} = (A : Ideal (𝓞 ℚ)) :=
    Rat.RingOfIntegers.ideal_span_absNorm_eq_self _
  have hspanB : Ideal.span {(b₀ : 𝓞 ℚ)} = (B : Ideal (𝓞 ℚ)) :=
    Rat.RingOfIntegers.ideal_span_absNorm_eq_self _
  have ha₀q : Nat.Coprime a₀ q :=
    (span_natCast_mem_integralIdealsPrimeTo_ratModulus_iff hq ha₀).mp (hspanA.symm ▸ A.2)
  have hb₀q : Nat.Coprime b₀ q :=
    (span_natCast_mem_integralIdealsPrimeTo_ratModulus_iff hq hb₀).mp (hspanB.symm ▸ B.2)
  set d := Nat.gcd a₀ b₀
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b₀ (Nat.pos_of_ne_zero ha₀)
  set a := a₀ / d; set b := b₀ / d
  have had : a * d = a₀ := Nat.div_mul_cancel (Nat.gcd_dvd_left a₀ b₀)
  have hbd : b * d = b₀ := Nat.div_mul_cancel (Nat.gcd_dvd_right a₀ b₀)
  have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ha₀ (by rw [← had, h0, zero_mul])
  have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hb₀ (by rw [← hbd, h0, zero_mul])
  have hab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd
  have habq : Nat.Coprime (a * b) q :=
    Nat.Coprime.mul_left (ha₀q.coprime_dvd_left ⟨d, had.symm⟩)
      (hb₀q.coprime_dvd_left ⟨d, hbd.symm⟩)
  have hI_eq : toPrincipalIdeal (𝓞 ℚ) ℚ (Units.mk0 ((a : ℚ) / (b : ℚ)) (by positivity)) =
      (I : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) := by
    have hu : Units.mk0 ((a : ℚ) / (b : ℚ)) (by positivity) =
        Units.mk0 ((a₀ : ℚ) / (b₀ : ℚ)) (by positivity) := by
      ext
      have hd0 : (d : ℚ) ≠ 0 := by positivity
      rw [Units.val_mk0, Units.val_mk0, ← mul_div_mul_right (a : ℚ) (b : ℚ) hd0]
      exact_mod_cast congrArg₂ (fun x y : ℕ ↦ (x : ℚ) / (y : ℚ)) had hbd
    rw [hu, toPrincipalIdeal_div_eq_div hq (by omega) (by omega) (Nat.Coprime.mul_left ha₀q hb₀q),
      show ratSpanPrimeTo hq (by omega) ha₀q = A from Subtype.ext hspanA,
      show ratSpanPrimeTo hq (by omega) hb₀q = B from Subtype.ext hspanB, hAB, div_eq_mul_inv]
  refine ⟨(a, b), ⟨ha, hb, hab, habq, hI_eq⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨ha', hb', hab', -, hI_eq'⟩
  dsimp only at ha' hb' hab' hI_eq'
  have hunit_eq := hI_eq'.trans hI_eq.symm
  rw [← div_eq_one, ← map_div, FractionalIdeal.toPrincipalIdeal_eq_one_iff] at hunit_eq
  obtain ⟨u, hu⟩ := hunit_eq
  have hval : ((a' : ℚ) / (b' : ℚ)) / ((a : ℚ) / (b : ℚ)) = algebraMap (𝓞 ℚ) ℚ (u : 𝓞 ℚ) := by
    have hval' := congrArg (fun x : ℚˣ ↦ (x : ℚ)) hu.symm
    rwa [Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0] at hval'
  have hpos : (0 : ℚ) < ((a' : ℚ) / (b' : ℚ)) / ((a : ℚ) / (b : ℚ)) := by positivity
  have hu1 : algebraMap (𝓞 ℚ) ℚ (u : 𝓞 ℚ) = 1 := by
    rcases Rat.RingOfIntegers.isUnit_iff.mp u.isUnit with h1 | hm1
    · rw [← RingOfIntegers.coe_eq_algebraMap, h1]
    · rw [← RingOfIntegers.coe_eq_algebraMap, hm1] at hval; linarith
  have hfrac : (a' : ℚ) / (b' : ℚ) = (a : ℚ) / (b : ℚ) :=
    (div_eq_one_iff_eq (by positivity)).mp (hu1 ▸ hval)
  have hmul : a' * b = a * b' := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at hfrac; exact_mod_cast hfrac
  have ha_eq : a' = a := Nat.dvd_antisymm
    (hab'.dvd_of_dvd_mul_right ⟨b, by rw [mul_comm a', ← hmul, mul_comm]⟩)
    (hab.dvd_of_dvd_mul_right ⟨b', by rw [mul_comm a, hmul, mul_comm]⟩)
  subst ha_eq
  exact Prod.ext rfl (Nat.mul_left_cancel (by omega) hmul.symm)

/-! ### 3. Arithmetic Progressions and `ratModulus` Invariants -/

private theorem coprime_of_modEq_of_coprime {q a n : ℕ} (hcop : Nat.Coprime a q)
    (hmod : (n : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)]) : Nat.Coprime n q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd ?_ (Nat.gcd_dvd_right n q))
  have hdvd_n : ((Nat.gcd n q : ℕ) : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left n q)
  have hdvd_sub : ((Nat.gcd n q : ℕ) : ℤ) ∣ (n : ℤ) - (a : ℤ) :=
    dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right n q)) hmod.symm.dvd
  exact Int.ofNat_dvd.mp ((Int.dvd_iff_dvd_of_dvd_sub hdvd_sub).mp hdvd_n)

private theorem intCast_modEq_iff_zmod_eq (q n a : ℕ) :
    (n : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)] ↔ (n : ZMod q) = (a : ZMod q) := by
  rw [Int.natCast_modEq_iff, ← ZMod.natCast_eq_natCast_iff]

/-- Explicit bijection between positive integers `n ≤ X` satisfying `n ≡ a [ZMOD q]` and integral
ideals of `𝓞 ℚ` prime to `(q) · ∞` of norm at most `X` in the ray class of `(a)`. -/
noncomputable def arithProgToRayClassEquiv {q a : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a)
    (hcop : Nat.Coprime a q) (X : ℝ) :
    {n : ℕ // 1 ≤ n ∧ (n : ℝ) ≤ X ∧ (n : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)]} ≃
      idealsInRayClassBounded (ratModulus q (by omega)) X
        (idealClass (ratModulus q (by omega)) (ratSpanPrimeTo (by omega) ha hcop)) where
  toFun x :=
    ⟨ratSpanPrimeTo (by omega) x.2.1 (coprime_of_modEq_of_coprime hcop x.2.2.2), by
      rw [mem_idealsInRayClassBounded_iff, coe_ratSpanPrimeTo, absNorm_span_natCast_rat]
      refine ⟨x.2.2.1, (ratModulusEquivZMod q (by omega)).injective ?_⟩
      ext
      rw [coe_ratModulusEquivZMod_idealClass_ratSpanPrimeTo,
        coe_ratModulusEquivZMod_idealClass_ratSpanPrimeTo, ← intCast_modEq_iff_zmod_eq]
      exact x.2.2.2⟩
  invFun I :=
    ⟨Ideal.absNorm I.1.1, by
      have hmem := mem_idealsInRayClassBounded_iff.mp (Finset.mem_coe.mp I.2)
      have hn0 : Ideal.absNorm I.1.1 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr
        (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp I.1.2)).1
      refine ⟨by omega, hmem.1, ?_⟩
      rw [intCast_modEq_iff_zmod_eq]
      have hcl := congrArg
        (fun c ↦ ((ratModulusEquivZMod q (by omega) c : (ZMod q)ˣ) : ZMod q)) hmem.2
      rwa [coe_ratModulusEquivZMod_idealClass,
        coe_ratModulusEquivZMod_idealClass_ratSpanPrimeTo] at hcl⟩
  left_inv x := by
    apply Subtype.ext; dsimp only; rw [coe_ratSpanPrimeTo, absNorm_span_natCast_rat]
  right_inv I := by
    apply Subtype.ext; apply Subtype.ext; dsimp only
    rw [coe_ratSpanPrimeTo]; exact Rat.RingOfIntegers.ideal_span_absNorm_eq_self I.1.1

/-- Underlying ideal of `arithProgToRayClassEquiv` at `x` is `Ideal.span {(x.1 : 𝓞 ℚ)}`. -/
@[simp]
theorem coe_arithProgToRayClassEquiv_apply {q a : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a)
    (hcop : Nat.Coprime a q) (X : ℝ)
    (x : {n : ℕ // 1 ≤ n ∧ (n : ℝ) ≤ X ∧ (n : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)]}) :
    (arithProgToRayClassEquiv hq ha hcop X x).1.1 = Ideal.span {(x.1 : 𝓞 ℚ)} := by rfl

/-- Inverse of `arithProgToRayClassEquiv` takes an ideal to its absolute norm. -/
@[simp]
theorem arithProgToRayClassEquiv_symm_apply_coe {q a : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a)
    (hcop : Nat.Coprime a q) (X : ℝ)
    (I : idealsInRayClassBounded (ratModulus q (by omega)) X
      (idealClass (ratModulus q (by omega)) (ratSpanPrimeTo (by omega) ha hcop))) :
    ((arithProgToRayClassEquiv hq ha hcop X).symm I).1 = Ideal.absNorm I.1.1 := by rfl

/-- `arithProgToRayClassEquiv` maps $k$-free integers to $k$-free ideals. -/
theorem isKFreeIdeal_arithProgToRayClassEquiv_iff {q a : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a)
    (hcop : Nat.Coprime a q) (X : ℝ) (k : ℕ)
    (x : {n : ℕ // 1 ≤ n ∧ (n : ℝ) ≤ X ∧ (n : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)]}) :
    IsKFreeIdeal k (arithProgToRayClassEquiv hq ha hcop X x).1.1 ↔ IsKFreeNat k x.1 := by
  have hx0 : x.1 ≠ 0 := Nat.one_le_iff_ne_zero.mp x.2.1
  rw [coe_arithProgToRayClassEquiv_apply, (isKFreeNat_iff_isKFreeIdeal_span hx0).symm]

private theorem isUnit_intCast_zmod_of_isCoprime (q : ℕ) (a : ℤ)
    (hcop : IsCoprime a (q : ℤ)) : IsUnit (a : ZMod q) := by
  rcases hcop with ⟨u, v, huv⟩
  have h := congrArg (Int.cast : ℤ → ZMod q) huv
  push_cast at h
  rw [ZMod.natCast_self, mul_zero, add_zero, mul_comm] at h
  exact ⟨⟨(a : ZMod q), (u : ZMod q), h, by rwa [mul_comm]⟩, rfl⟩

/-- Canonical ray class modulo `(q) · ∞` corresponding to an arbitrary integer residue `a : ℤ`
coprime to `q`. -/
noncomputable def ratArithProgRayClass (q : ℕ) (hq : 1 ≤ q) (a : ℤ)
    (hcop : IsCoprime a (q : ℤ)) : RayClassGroup (ratModulus q (by omega)) :=
  (ratModulusEquivZMod q (by omega)).symm (isUnit_intCast_zmod_of_isCoprime q a hcop).unit

/-- Characterization of `ratArithProgRayClass` via `ratModulusEquivZMod`. -/
@[simp]
theorem coe_ratModulusEquivZMod_ratArithProgRayClass (q : ℕ) (hq : 1 ≤ q) (a : ℤ)
    (hcop : IsCoprime a (q : ℤ)) :
    ((ratModulusEquivZMod q (by omega)
        (ratArithProgRayClass q hq a hcop) : (ZMod q)ˣ) : ZMod q) = (a : ZMod q) := by
  rw [ratArithProgRayClass, MulEquiv.apply_symm_apply, IsUnit.unit_spec]

/-- Defining equation for `ratArithProgRayClass` in terms of `ratModulusEquivZMod`. -/
theorem ratArithProgRayClass_def (q : ℕ) (hq : 1 ≤ q) (a : ℤ) (hcop : IsCoprime a (q : ℤ))
    {u : (ZMod q)ˣ} (hu : (u : ZMod q) = (a : ZMod q)) :
    ratArithProgRayClass q hq a hcop = (ratModulusEquivZMod q (by omega)).symm u := by
  apply (ratModulusEquivZMod q (by omega)).injective
  ext; rw [coe_ratModulusEquivZMod_ratArithProgRayClass, MulEquiv.apply_symm_apply, hu]

/-- For `1 ≤ a` coprime to `q`, `ratArithProgRayClass` agrees with the ray class of `(a)`. -/
theorem ratArithProgRayClass_natCast {q a : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a)
    (hcop : Nat.Coprime a q) :
    ratArithProgRayClass q hq (a : ℤ) (Nat.isCoprime_iff_coprime.mpr hcop) =
      idealClass (ratModulus q (by omega)) (ratSpanPrimeTo (by omega) ha hcop) := by
  apply (ratModulusEquivZMod q (by omega)).injective; ext
  rw [coe_ratModulusEquivZMod_ratArithProgRayClass,
    coe_ratModulusEquivZMod_idealClass_ratSpanPrimeTo, Int.cast_natCast]

private theorem kFreeArithProgCount_natCast_eq_kFreeRayClassCount {q a : ℕ} (hq : 1 ≤ q)
    (ha : 1 ≤ a) (hcop : Nat.Coprime a q) (k : ℕ) (X : ℝ) :
    kFreeArithProgCount k q (a : ℤ) X =
      kFreeRayClassCount (ratModulus q (by omega)) k X
        (idealClass (ratModulus q (by omega)) (ratSpanPrimeTo (by omega) ha hcop)) := by
  classical
  rw [kFreeArithProgCount_eq_card_filter, kFreeRayClassCount_eq_card_filter]
  let e := arithProgToRayClassEquiv hq ha hcop X
  have hmem_x (n : ℕ) (hn : n ∈ (Finset.Icc 1 ⌊X⌋₊).filter
      (fun n : ℕ ↦ (n : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)] ∧ IsKFreeNat k n)) :
      1 ≤ n ∧ (n : ℝ) ≤ X ∧ (n : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)] := by
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hX0 : 0 ≤ X := le_of_not_gt fun hneg ↦ by have := Nat.floor_of_nonpos hneg.le; omega
    exact ⟨hn.1.1, (Nat.le_floor_iff hX0).mp hn.1.2, hn.2.1⟩
  refine Finset.card_bij (fun n hn ↦ (e ⟨n, hmem_x n hn⟩).1)
    (fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (e ⟨n, hmem_x n hn⟩).2,
      (isKFreeIdeal_arithProgToRayClassEquiv_iff hq ha hcop X k _).mpr
        (Finset.mem_filter.mp hn).2.2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
    (fun I hI ↦ ?_)
  simp only [Finset.mem_filter] at hI
  set x := e.symm ⟨I, Finset.mem_coe.mpr hI.1⟩
  refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨x.2.1,
    (Nat.le_floor_iff ((Nat.cast_nonneg x.1).trans x.2.2.1)).mpr x.2.2.1⟩, x.2.2.2, ?_⟩,
    congrArg Subtype.val (e.apply_symm_apply ⟨I, Finset.mem_coe.mpr hI.1⟩)⟩
  have hex : (e x).1.1 = (I : Ideal (𝓞 ℚ)) :=
    congrArg (fun y ↦ y.1.1) (e.apply_symm_apply ⟨I, Finset.mem_coe.mpr hI.1⟩)
  exact (isKFreeIdeal_arithProgToRayClassEquiv_iff hq ha hcop X k x).mp (hex.symm ▸ hI.2)

/-- For every `1 ≤ q` and every integer `a : ℤ` coprime to `q`, `kFreeArithProgCount k q a X`
coincides with `kFreeRayClassCount` at `ratArithProgRayClass q hq a hcop`. -/
theorem kFreeArithProgCount_eq_kFreeRayClassCount (q : ℕ) (hq : 1 ≤ q) (a : ℤ)
    (hcop : IsCoprime a (q : ℤ)) (k : ℕ) (X : ℝ) :
    kFreeArithProgCount k q a X =
      kFreeRayClassCount (ratModulus q (by omega)) k X (ratArithProgRayClass q hq a hcop) := by
  set a' : ℕ := (a % (q : ℤ)).toNat + q
  have ha'1 : 1 ≤ a' := by omega
  have hmod : (a' : ℤ) ≡ a [ZMOD (q : ℤ)] := by
    have hq0 : (q : ℤ) ≠ 0 := by omega
    have hcast : (a' : ℤ) = a % (q : ℤ) + (q : ℤ) := by
      simp [a', Int.toNat_of_nonneg (Int.emod_nonneg a hq0)]
    have h1 : a % (q : ℤ) + (q : ℤ) ≡ a + 0 [ZMOD (q : ℤ)] :=
      (Int.mod_modEq a (q : ℤ)).add (Int.modEq_zero_iff_dvd.mpr (dvd_refl (q : ℤ)))
    rw [add_zero] at h1; rwa [hcast]
  have hcopa' : Nat.Coprime a' q := by
    rw [← Nat.isCoprime_iff_coprime]; rcases hcop with ⟨u, v, huv⟩
    obtain ⟨m, hm⟩ := hmod.symm.dvd
    exact ⟨u, v - u * m, by linear_combination huv + u * hm⟩
  have hcount : kFreeArithProgCount k q a X = kFreeArithProgCount k q (a' : ℤ) X := by
    rw [kFreeArithProgCount_def, kFreeArithProgCount_def]; congr 1; ext n
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
      ⟨fun h ↦ h.trans hmod.symm, fun h ↦ h.trans hmod⟩
  have hclass : ratArithProgRayClass q hq a hcop =
      idealClass (ratModulus q (by omega)) (ratSpanPrimeTo (by omega) ha'1 hcopa') := by
    rw [← ratArithProgRayClass_natCast hq ha'1 hcopa']
    apply (ratModulusEquivZMod q (by omega)).injective; ext
    rw [coe_ratModulusEquivZMod_ratArithProgRayClass,
      coe_ratModulusEquivZMod_ratArithProgRayClass]
    exact ((ZMod.intCast_eq_intCast_iff (a' : ℤ) a q).mpr hmod).symm
  rw [hcount, hclass, kFreeArithProgCount_natCast_eq_kFreeRayClassCount hq ha'1 hcopa' k X]

/-- The residue of the Dedekind zeta function of `ℚ` at `s = 1` equals `1`. -/
theorem dedekindZeta_residue_rat : NumberField.dedekindZeta_residue ℚ = 1 := by
  have h1 := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT (K := ℚ)
  have h2 : Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * riemannZeta (s : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    refine riemannZeta_residue_one.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hcont : Tendsto Complex.ofReal (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto
      rw [Complex.ofReal_one] at hcont; exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      exact Set.mem_compl_singleton_iff.mpr (by exact_mod_cast hs.ne')
  have h2' : Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * NumberField.dedekindZeta ℚ (s : ℂ))
      (𝓝[>] 1) (𝓝 1) := by
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    rw [dedekindZeta_rat_eq_riemannZeta (by simpa using hs)]
  exact_mod_cast (tendsto_nhds_unique h1 h2' : (NumberField.dedekindZeta_residue ℚ : ℂ) = 1)

/-- The ray residue of `ratModulus q hq` equals `q⁻¹`. -/
@[simp]
theorem rayResidue_ratModulus {q : ℕ} (hq : q ≠ 0) :
    rayResidue (ratModulus q hq) = (q : ℝ)⁻¹ := by
  set 𝔪 := ratModulus q hq
  have : Finite (𝓞 ℚ ⧸ 𝔪.finitePart) :=
    Ring.HasFiniteQuotients.finiteQuotient 𝔪.finitePart_ne_bot
  set P : ℝ := ∏ v ∈ 𝔪.support, (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹)
  have hcard : Nat.card (RayClassGroup 𝔪) = Nat.card (𝓞 ℚ ⧸ 𝔪.finitePart)ˣ :=
    (Nat.card_congr (ratModulusEquivZMod q hq).toEquiv).trans
      (Nat.card_congr (Units.mapEquiv (ratModulusResidueEquiv q hq).symm.toMulEquiv).toEquiv)
  have htot : (Nat.card (𝓞 ℚ ⧸ 𝔪.finitePart)ˣ : ℝ) = (q : ℝ) * P := by
    rw [Ideal.card_units_quotient_eq_absNorm_mul_prod 𝔪.finitePart 𝔪.mem_support_iff,
      ratModulus_finitePart, absNorm_span_natCast_rat]
  have hprod_pos : 0 < P := Finset.prod_pos fun v _ ↦ sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v))
  rw [rayResidue_def, rayClassIdealMainTerm_eq, dedekindZeta_residue_rat, hcard, htot,
    show (∏ v ∈ 𝔪.support, (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹)) = P from rfl,
    one_div, mul_inv_rev, mul_right_comm, inv_mul_cancel₀ hprod_pos.ne', one_mul]

/-- The finite Euler factor of `ratModulus q hq` at `s` equals the product over prime divisors of
`q` of `(1 - (p ^ s)⁻¹)⁻¹`. -/
@[simp]
theorem eulerFactorModulus_ratModulus {q : ℕ} (hq : q ≠ 0) (s : ℝ) :
    eulerFactorModulus (ratModulus q hq) s =
      ∏ p ∈ q.primeFactors, (1 - ((p : ℝ) ^ s)⁻¹)⁻¹ := by
  rw [eulerFactorModulus_def]
  refine Finset.prod_bij (fun v _ ↦ Ideal.absNorm v.asIdeal)
    (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_ratModulus_support_iff,
      Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd] at hv
    have hp : (Ideal.absNorm v.asIdeal).Prime :=
      (Rat.HeightOneSpectrum.absNorm_asIdeal v).symm ▸ Rat.HeightOneSpectrum.prime_natGenerator v
    exact Nat.mem_primeFactors.mpr ⟨hp, hv, hq⟩
  · apply HeightOneSpectrum.ext
    rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator,
      Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator,
      ← Rat.HeightOneSpectrum.absNorm_asIdeal, ← Rat.HeightOneSpectrum.absNorm_asIdeal, h]
  · obtain ⟨hp_prime, hp_dvd, -⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp_prime
    refine ⟨v, ?_, hv⟩
    rwa [mem_ratModulus_support_iff,
      Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, hv]

/-! ### 4. Galois Symmetry of Ray Classes and $k$-Free Counting Functions -/

section GaloisSymmetry

variable {K : Type*} [Field K] [NumberField K]

/-- A modulus `𝔪` of a number field `K` is stabilized by a field automorphism `σ : K ≃ₐ[ℚ] K` if
`σ` fixes `𝔪.finitePart` as an ideal of `𝓞 K` and stabilizes the real infinite places in
`𝔪.infinitePart`. -/
def ModulusStabilizedBy (σ : K ≃ₐ[ℚ] K) (𝔪 : Modulus K) : Prop :=
  Ideal.map (RingOfIntegers.mapAlgEquiv σ).toRingHom 𝔪.finitePart = 𝔪.finitePart ∧
    ∀ w : {w : InfinitePlace K // w.IsReal},
      (⟨w.1.comap (σ : K →+* K), w.2.comap (σ : K →+* K)⟩ :
        {w : InfinitePlace K // w.IsReal}) ∈ 𝔪.infinitePart ↔ w ∈ 𝔪.infinitePart

/-- Defining equivalence for `ModulusStabilizedBy`. -/
theorem modulusStabilizedBy_iff {σ : K ≃ₐ[ℚ] K} {𝔪 : Modulus K} :
    ModulusStabilizedBy σ 𝔪 ↔
      Ideal.map (RingOfIntegers.mapAlgEquiv σ).toRingHom 𝔪.finitePart = 𝔪.finitePart ∧
        ∀ w : {w : InfinitePlace K // w.IsReal},
          (⟨w.1.comap (σ : K →+* K), w.2.comap (σ : K →+* K)⟩ :
            {w : InfinitePlace K // w.IsReal}) ∈ 𝔪.infinitePart ↔ w ∈ 𝔪.infinitePart :=
  Iff.rfl

private theorem mapAlgEquiv_toRingHom_eq (σ : K ≃ₐ[ℚ] K) :
    (RingOfIntegers.mapAlgEquiv σ).toRingHom =
      (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom := by ext x; rfl

private theorem mapAlgEquiv_symm_comp (σ : K ≃ₐ[ℚ] K) :
    ((RingOfIntegers.mapAlgEquiv σ.symm).toRingHom).comp
      (RingOfIntegers.mapAlgEquiv σ).toRingHom = RingHom.id (𝓞 K) := by
  ext x; exact σ.symm_apply_apply _

/-- The identity automorphism stabilizes every modulus. -/
theorem ModulusStabilizedBy.refl (𝔪 : Modulus K) :
    ModulusStabilizedBy (1 : K ≃ₐ[ℚ] K) 𝔪 := by
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [show (RingOfIntegers.mapAlgEquiv (1 : K ≃ₐ[ℚ] K)).toRingHom = RingHom.id (𝓞 K) by
      ext x; rfl, Ideal.map_id]
  · rw [show (⟨w.1.comap ((1 : K ≃ₐ[ℚ] K) : K →+* K),
      w.2.comap ((1 : K ≃ₐ[ℚ] K) : K →+* K)⟩ : {w : InfinitePlace K // w.IsReal}) = w from
      Subtype.ext (InfinitePlace.comap_id w.1)]

/-- If `σ` stabilizes `𝔪`, then `σ.symm` also stabilizes `𝔪`. -/
theorem ModulusStabilizedBy.symm {σ : K ≃ₐ[ℚ] K} {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) : ModulusStabilizedBy σ.symm 𝔪 := by
  refine ⟨by nth_rw 1 [← hσ.1]; rw [Ideal.map_map, mapAlgEquiv_symm_comp, Ideal.map_id],
    fun w ↦ ?_⟩
  set w' : {w : InfinitePlace K // w.IsReal} :=
    ⟨w.1.comap (σ.symm : K →+* K), w.2.comap (σ.symm : K →+* K)⟩
  have hw' : (⟨w'.1.comap (σ : K →+* K), w'.2.comap (σ : K →+* K)⟩ :
      {w : InfinitePlace K // w.IsReal}) = w := by
    apply Subtype.ext; dsimp [w']
    rw [← InfinitePlace.comap_comp, show ((σ.symm : K →+* K).comp (σ : K →+* K)) =
      RingHom.id K by ext x; exact σ.symm_apply_apply x, InfinitePlace.comap_id]
  have h := (hσ.2 w').symm; rwa [hw'] at h

/-- Every field automorphism stabilizes the trivial modulus `Modulus.one K`. -/
theorem modulusStabilizedBy_one (σ : K ≃ₐ[ℚ] K) : ModulusStabilizedBy σ (Modulus.one K) := by
  rw [modulusStabilizedBy_iff, Modulus.one_finitePart, Modulus.one_infinitePart,
    mapAlgEquiv_toRingHom_eq]
  exact ⟨Ideal.map_top _, fun _ ↦ by simp⟩

/-- Every field automorphism stabilizes the narrow modulus `narrowModulus K`. -/
theorem modulusStabilizedBy_narrowModulus (σ : K ≃ₐ[ℚ] K) :
    ModulusStabilizedBy σ (narrowModulus K) := by
  rw [modulusStabilizedBy_iff, narrowModulus_finitePart, mapAlgEquiv_toRingHom_eq]
  exact ⟨Ideal.map_top _, fun _ ↦ ⟨fun _ ↦ mem_narrowModulus_infinitePart _,
    fun _ ↦ mem_narrowModulus_infinitePart _⟩⟩

/-- Any modulus whose finite part is generated by `(n : 𝓞 K)` and whose infinite part contains
every real place of `K` is stabilized by every `σ : K ≃ₐ[ℚ] K`. -/
theorem modulusStabilizedBy_of_span_natCast (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K} {n : ℕ}
    (hfin : 𝔪.finitePart = Ideal.span {(n : 𝓞 K)})
    (hinf : ∀ w : {w : InfinitePlace K // w.IsReal}, w ∈ 𝔪.infinitePart) :
    ModulusStabilizedBy σ 𝔪 := by
  rw [modulusStabilizedBy_iff, hfin, Ideal.map_span, Set.image_singleton, map_natCast]
  exact ⟨rfl, fun _ ↦ ⟨fun _ ↦ hinf _, fun _ ↦ hinf _⟩⟩

/-- Any modulus whose finite part is generated by `(n : 𝓞 K)` and whose infinite part equals
`Set.univ` is stabilized by every `σ : K ≃ₐ[ℚ] K`. -/
theorem modulusStabilizedBy_of_span_natCast_of_infinitePart_eq_univ
    (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K} {n : ℕ}
    (hfin : 𝔪.finitePart = Ideal.span {(n : 𝓞 K)})
    (hinf : (𝔪.infinitePart : Set {w : InfinitePlace K // w.IsReal}) = Set.univ) :
    ModulusStabilizedBy σ 𝔪 :=
  modulusStabilizedBy_of_span_natCast σ hfin fun w ↦
    Finset.mem_coe.mp (hinf ▸ Set.mem_univ w)

/-- Any modulus whose finite part is generated by `(z : 𝓞 K)` (`z : ℤ`) and whose infinite part
contains every real place of `K` is stabilized by every `σ : K ≃ₐ[ℚ] K`. -/
theorem modulusStabilizedBy_of_span_intCast (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K} {z : ℤ}
    (hfin : 𝔪.finitePart = Ideal.span {(z : 𝓞 K)})
    (hinf : ∀ w : {w : InfinitePlace K // w.IsReal}, w ∈ 𝔪.infinitePart) :
    ModulusStabilizedBy σ 𝔪 := by
  rw [modulusStabilizedBy_iff, hfin, Ideal.map_span, Set.image_singleton, map_intCast]
  exact ⟨rfl, fun _ ↦ ⟨fun _ ↦ hinf _, fun _ ↦ hinf _⟩⟩

private theorem map_mem_integralIdealsPrimeTo_of_stabilized {σ : K ≃ₐ[ℚ] K} {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) (I : integralIdealsPrimeTo 𝔪) :
    Ideal.map (RingOfIntegers.mapAlgEquiv σ).toRingHom (I : Ideal (𝓞 K)) ∈
      integralIdealsPrimeTo 𝔪 := by
  have hI := Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp I.2)
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
  refine ⟨fun hbot ↦ hI.1 ?_, ?_⟩
  · have hmap := congrArg (Ideal.map (RingOfIntegers.mapAlgEquiv σ.symm).toRingHom) hbot
    rwa [Ideal.map_map, mapAlgEquiv_symm_comp, Ideal.map_id, Ideal.map_bot] at hmap
  · rw [← hσ.1, ← Ideal.map_sup, hI.2, mapAlgEquiv_toRingHom_eq]; exact Ideal.map_top _

/-- The multiplicative automorphism of `integralIdealsPrimeTo 𝔪` induced by `σ : K ≃ₐ[ℚ] K`. -/
noncomputable def integralIdealsPrimeToAut (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) : integralIdealsPrimeTo 𝔪 ≃* integralIdealsPrimeTo 𝔪 where
  toFun I := ⟨Ideal.map (RingOfIntegers.mapAlgEquiv σ).toRingHom (I : Ideal (𝓞 K)),
    map_mem_integralIdealsPrimeTo_of_stabilized hσ I⟩
  invFun I := ⟨Ideal.map (RingOfIntegers.mapAlgEquiv σ.symm).toRingHom (I : Ideal (𝓞 K)),
    map_mem_integralIdealsPrimeTo_of_stabilized hσ.symm I⟩
  left_inv I := by ext1; dsimp only; rw [Ideal.map_map, mapAlgEquiv_symm_comp, Ideal.map_id]
  right_inv I := by
    ext1; dsimp only; have h := mapAlgEquiv_symm_comp σ.symm
    rw [AlgEquiv.symm_symm] at h; rw [Ideal.map_map, h, Ideal.map_id]
  map_mul' I J := Subtype.ext (Ideal.map_mul _ _ _)

/-- Underlying ideal of `integralIdealsPrimeToAut σ hσ I`. -/
@[simp]
theorem coe_integralIdealsPrimeToAut_apply (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) (I : integralIdealsPrimeTo 𝔪) :
    (integralIdealsPrimeToAut σ hσ I : Ideal (𝓞 K)) =
      Ideal.map (RingOfIntegers.mapAlgEquiv σ).toRingHom (I : Ideal (𝓞 K)) := by rfl

/-- Inverse of `integralIdealsPrimeToAut σ hσ` is `integralIdealsPrimeToAut σ.symm hσ.symm`. -/
@[simp]
theorem integralIdealsPrimeToAut_symm (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) :
    (integralIdealsPrimeToAut σ hσ).symm = integralIdealsPrimeToAut σ.symm hσ.symm := by rfl

private theorem unitsMap_ringEquivOfRingEquiv_integralIdealsAwayHom {σ : K ≃ₐ[ℚ] K}
    {𝔪 : Modulus K} (hσ : ModulusStabilizedBy σ 𝔪) (I : integralIdealsPrimeTo 𝔪) :
    Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K K
        (RingOfIntegers.mapRingEquiv σ.toRingEquiv)).toMulEquiv
        (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support I :
          (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support
        (integralIdealsPrimeToAut σ hσ I) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by
  ext1
  rw [Units.coe_mapEquiv, RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv,
    NumberFieldArithmetic.coe_integralIdealsAwayHom,
    NumberFieldArithmetic.coe_integralIdealsAwayHom,
    FractionalIdeal.ringEquivOfRingEquiv_coeIdeal, coe_integralIdealsPrimeToAut_apply,
    mapAlgEquiv_toRingHom_eq]; rfl

private theorem unitsMap_ringEquivOfRingEquiv_mem_idealsPrimeTo {σ : K ≃ₐ[ℚ] K}
    {𝔪 : Modulus K} (hσ : ModulusStabilizedBy σ 𝔪) (I : idealsPrimeTo 𝔪) :
    Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K K
        (RingOfIntegers.mapRingEquiv σ.toRingEquiv)).toMulEquiv
        (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) ∈ idealsPrimeTo 𝔪 := by
  obtain ⟨A, B, hAB⟩ := NumberFieldArithmetic.exists_integralIdealsAway_div 𝔪.support I
  rw [hAB, Subgroup.coe_div, map_div,
    unitsMap_ringEquivOfRingEquiv_integralIdealsAwayHom hσ A,
    unitsMap_ringEquivOfRingEquiv_integralIdealsAwayHom hσ B]
  exact div_mem (Subtype.prop _) (Subtype.prop _)

/-- The multiplicative automorphism of `idealsPrimeTo 𝔪` induced by `σ : K ≃ₐ[ℚ] K`. -/
noncomputable def idealsPrimeToAut (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) : idealsPrimeTo 𝔪 ≃* idealsPrimeTo 𝔪 where
  toFun I := ⟨Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K K
    (RingOfIntegers.mapRingEquiv σ.toRingEquiv)).toMulEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ),
    unitsMap_ringEquivOfRingEquiv_mem_idealsPrimeTo hσ I⟩
  invFun I := ⟨Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K K
    (RingOfIntegers.mapRingEquiv σ.symm.toRingEquiv)).toMulEquiv
      (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ),
    unitsMap_ringEquivOfRingEquiv_mem_idealsPrimeTo hσ.symm I⟩
  left_inv I := by
    ext1; ext1
    have hs : (RingOfIntegers.mapRingEquiv σ.toRingEquiv).symm =
        RingOfIntegers.mapRingEquiv σ.symm.toRingEquiv := by ext x; rfl
    simp only [Units.coe_mapEquiv, RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, ← hs,
      ← FractionalIdeal.ringEquivOfRingEquiv_symm_eq, RingEquiv.symm_apply_apply]
  right_inv I := by
    ext1; ext1
    have hs : (RingOfIntegers.mapRingEquiv σ.toRingEquiv).symm =
        RingOfIntegers.mapRingEquiv σ.symm.toRingEquiv := by ext x; rfl
    simp only [Units.coe_mapEquiv, RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, ← hs,
      ← FractionalIdeal.ringEquivOfRingEquiv_symm_eq, RingEquiv.apply_symm_apply]
  map_mul' I J := Subtype.ext (map_mul _ _ _)

/-- Underlying fractional ideal of `idealsPrimeToAut σ hσ I`. -/
@[simp]
theorem coe_idealsPrimeToAut_apply (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) (I : idealsPrimeTo 𝔪) :
    ((idealsPrimeToAut σ hσ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.ringEquivOfRingEquiv K K (RingOfIntegers.mapRingEquiv σ.toRingEquiv)
        ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by rfl

/-- Inverse of `idealsPrimeToAut σ hσ` is `idealsPrimeToAut σ.symm hσ.symm`. -/
@[simp]
theorem idealsPrimeToAut_symm (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) :
    (idealsPrimeToAut σ hσ).symm = idealsPrimeToAut σ.symm hσ.symm := by rfl

/-- Compatibility of `idealsPrimeToAut` and `integralIdealsPrimeToAut`. -/
theorem idealsPrimeToAut_integralIdealsAwayHom (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) (I : integralIdealsPrimeTo 𝔪) :
    idealsPrimeToAut σ hσ (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support I) =
      NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support
        (integralIdealsPrimeToAut σ hσ I) :=
  Subtype.ext (unitsMap_ringEquivOfRingEquiv_integralIdealsAwayHom hσ I)

private noncomputable def rayClassGroupAutHom (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) : RayClassGroup 𝔪 →* RayClassGroup 𝔪 :=
  idealClassLift ((idealClass 𝔪).comp (integralIdealsPrimeToAut σ hσ).toMonoidHom) fun J hJ ↦ by
    obtain ⟨α, hmem, hpos, hspan⟩ := (idealClass_eq_one_iff_exists_generator J).mp hJ
    rw [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      idealClass_eq_one_iff_exists_generator]
    refine ⟨RingOfIntegers.mapAlgEquiv σ α, ?_, fun w hw ↦ ?_, ?_⟩
    · have hsub : RingOfIntegers.mapAlgEquiv σ α - 1 =
          (RingOfIntegers.mapAlgEquiv σ).toRingHom (α - 1) := by simp [map_sub]
      rw [hsub, ← hσ.1]; exact Ideal.mem_map_of_mem _ hmem
    · have hp := hpos _ ((hσ.2 w).mpr hw)
      rw [InfinitePlace.embedding_of_isReal_comap (σ : K →+* K) w.2, RingHom.comp_apply] at hp
      exact hp
    · rw [coe_integralIdealsPrimeToAut_apply, hspan, Ideal.map_span, Set.image_singleton]; rfl

private theorem rayClassGroupAutHom_idealClass (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) (J : integralIdealsPrimeTo 𝔪) :
    rayClassGroupAutHom σ hσ (idealClass 𝔪 J) =
      idealClass 𝔪 (integralIdealsPrimeToAut σ hσ J) := by
  rw [rayClassGroupAutHom, idealClassLift_idealClass, MonoidHom.comp_apply,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

/-- The multiplicative automorphism of `RayClassGroup 𝔪` induced by `σ : K ≃ₐ[ℚ] K`. -/
noncomputable def rayClassGroupAut (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) : RayClassGroup 𝔪 ≃* RayClassGroup 𝔪 where
  toFun := rayClassGroupAutHom σ hσ
  invFun := rayClassGroupAutHom σ.symm hσ.symm
  left_inv 𝔄 := by
    obtain ⟨J, rfl⟩ := idealClass_surjective 𝔪 𝔄
    rw [rayClassGroupAutHom_idealClass, rayClassGroupAutHom_idealClass,
      ← integralIdealsPrimeToAut_symm σ hσ, MulEquiv.symm_apply_apply]
  right_inv 𝔄 := by
    obtain ⟨J, rfl⟩ := idealClass_surjective 𝔪 𝔄
    rw [rayClassGroupAutHom_idealClass, rayClassGroupAutHom_idealClass,
      ← integralIdealsPrimeToAut_symm σ hσ, MulEquiv.apply_symm_apply]
  map_mul' := (rayClassGroupAutHom σ hσ).map_mul

/-- Action of `rayClassGroupAut` on an integral ideal ray class `idealClass 𝔪 I`. -/
@[simp]
theorem rayClassGroupAut_idealClass (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) (I : integralIdealsPrimeTo 𝔪) :
    rayClassGroupAut σ hσ (idealClass 𝔪 I) = idealClass 𝔪 (integralIdealsPrimeToAut σ hσ I) :=
  rayClassGroupAutHom_idealClass σ hσ I

/-- Action of `rayClassGroupAut` on a fractional ideal ray class `rayClassMk 𝔪 I`. -/
@[simp]
theorem rayClassGroupAut_rayClassMk (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) (I : idealsPrimeTo 𝔪) :
    rayClassGroupAut σ hσ (rayClassMk 𝔪 I) = rayClassMk 𝔪 (idealsPrimeToAut σ hσ I) := by
  obtain ⟨A, B, rfl⟩ := NumberFieldArithmetic.exists_integralIdealsAway_div 𝔪.support I
  rw [map_div, map_div, ← idealClass_apply, ← idealClass_apply, rayClassGroupAut_idealClass,
    rayClassGroupAut_idealClass, idealClass_apply, idealClass_apply,
    ← idealsPrimeToAut_integralIdealsAwayHom, ← idealsPrimeToAut_integralIdealsAwayHom,
    ← map_div, ← map_div]

/-- Inverse of `rayClassGroupAut σ hσ` is `rayClassGroupAut σ.symm hσ.symm`. -/
@[simp]
theorem rayClassGroupAut_symm (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) :
    (rayClassGroupAut σ hσ).symm = rayClassGroupAut σ.symm hσ.symm := by rfl

/-- Mapping an integral ideal of `𝓞 K` along `RingOfIntegers.mapAlgEquiv σ` preserves norm. -/
theorem absNorm_map_mapAlgEquiv (σ : K ≃ₐ[ℚ] K) (I : Ideal (𝓞 K)) :
    Ideal.absNorm (Ideal.map (RingOfIntegers.mapAlgEquiv σ).toRingHom I) = Ideal.absNorm I :=
  Ideal.absNorm_map_of_ringEquiv (RingOfIntegers.mapAlgEquiv σ).toRingEquiv I

/-- `integralIdealsPrimeToAut` preserves the absolute norm of integral ideals. -/
theorem absNorm_integralIdealsPrimeToAut (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) (I : integralIdealsPrimeTo 𝔪) :
    Ideal.absNorm (integralIdealsPrimeToAut σ hσ I : Ideal (𝓞 K)) =
      Ideal.absNorm (I : Ideal (𝓞 K)) := by
  rw [coe_integralIdealsPrimeToAut_apply, absNorm_map_mapAlgEquiv]

/-- Mapping an $r$-tuple of integral ideals componentwise along `RingOfIntegers.mapAlgEquiv σ`
preserves relative $k$-freeness. -/
theorem isRelKFreeTuple_map_mapAlgEquiv_iff (σ : K ≃ₐ[ℚ] K) (k : ℕ) {r : ℕ}
    (I : Fin r → Ideal (𝓞 K)) :
    IsRelKFreeTuple k (fun i ↦ Ideal.map (RingOfIntegers.mapAlgEquiv σ).toRingHom (I i)) ↔
      IsRelKFreeTuple k I := by
  set eO : 𝓞 K ≃+* 𝓞 K := (RingOfIntegers.mapAlgEquiv σ).toRingEquiv
  rw [isRelKFreeTuple_iff, isRelKFreeTuple_iff]
  refine and_congr (forall_congr' fun i ↦ ?_) (not_congr ?_)
  · refine ⟨fun h hI ↦ h (by rw [hI, Ideal.map_bot]), fun h hmap ↦ h ?_⟩
    have h' := congrArg (Ideal.map (RingOfIntegers.mapAlgEquiv σ.symm).toRingHom) hmap
    rwa [Ideal.map_map, mapAlgEquiv_symm_comp, Ideal.map_id, Ideal.map_bot] at h'
  · refine ⟨fun ⟨𝔮, h𝔮⟩ ↦ ⟨(HeightOneSpectrum.equivOfRingEquiv eO).symm 𝔮, fun i ↦ ?_⟩,
      fun ⟨𝔭, h𝔭⟩ ↦ ⟨HeightOneSpectrum.equivOfRingEquiv eO 𝔭, fun i ↦ ?_⟩⟩
    · have h := h𝔮 i
      have hq : 𝔮.asIdeal =
          Ideal.map eO ((HeightOneSpectrum.equivOfRingEquiv eO).symm 𝔮).asIdeal := by
        rw [← HeightOneSpectrum.asIdeal_equivOfRingEquiv, Equiv.apply_symm_apply]
      change 𝔮.asIdeal ^ k ∣ Ideal.map eO (I i) at h
      rwa [hq, Ideal.map_pow_dvd_map_iff_of_ringEquiv] at h
    · change (HeightOneSpectrum.equivOfRingEquiv eO 𝔭).asIdeal ^ k ∣ Ideal.map eO (I i)
      rw [HeightOneSpectrum.asIdeal_equivOfRingEquiv, Ideal.map_pow_dvd_map_iff_of_ringEquiv]
      exact h𝔭 i

/-- Mapping an integral ideal along `RingOfIntegers.mapAlgEquiv σ` preserves $k$-freeness. -/
theorem isKFreeIdeal_map_mapAlgEquiv_iff (σ : K ≃ₐ[ℚ] K) (k : ℕ) (I : Ideal (𝓞 K)) :
    IsKFreeIdeal k (Ideal.map (RingOfIntegers.mapAlgEquiv σ).toRingHom I) ↔ IsKFreeIdeal k I := by
  rw [← isRelKFreeTuple_one_iff, ← isRelKFreeTuple_one_iff, isRelKFreeTuple_map_mapAlgEquiv_iff]

/-- `integralIdealsPrimeToAut` preserves $k$-freeness of integral ideals. -/
theorem isKFreeIdeal_integralIdealsPrimeToAut_iff (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) (k : ℕ) (I : integralIdealsPrimeTo 𝔪) :
    IsKFreeIdeal k (integralIdealsPrimeToAut σ hσ I : Ideal (𝓞 K)) ↔
      IsKFreeIdeal k (I : Ideal (𝓞 K)) := by
  rw [coe_integralIdealsPrimeToAut_apply, isKFreeIdeal_map_mapAlgEquiv_iff]

/-- Explicit bijection between `idealsInRayClassBounded 𝔪 X 𝔄` and
`idealsInRayClassBounded 𝔪 X (rayClassGroupAut σ hσ 𝔄)` induced by `σ : K ≃ₐ[ℚ] K`. -/
noncomputable def idealsInRayClassBoundedAutEquiv (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) (X : ℝ) (𝔄 : RayClassGroup 𝔪) :
    idealsInRayClassBounded 𝔪 X 𝔄 ≃
      idealsInRayClassBounded 𝔪 X (rayClassGroupAut σ hσ 𝔄) where
  toFun I := ⟨integralIdealsPrimeToAut σ hσ I.1, by
    have hI := mem_idealsInRayClassBounded_iff.mp I.2
    rw [mem_idealsInRayClassBounded_iff, absNorm_integralIdealsPrimeToAut,
      ← rayClassGroupAut_idealClass, hI.2]
    exact ⟨hI.1, rfl⟩⟩
  invFun J := ⟨integralIdealsPrimeToAut σ.symm hσ.symm J.1, by
    have hJ := mem_idealsInRayClassBounded_iff.mp J.2
    rw [mem_idealsInRayClassBounded_iff, absNorm_integralIdealsPrimeToAut,
      ← rayClassGroupAut_idealClass, hJ.2, ← rayClassGroupAut_symm σ hσ,
      MulEquiv.symm_apply_apply]
    exact ⟨hJ.1, rfl⟩⟩
  left_inv I := Subtype.ext ((integralIdealsPrimeToAut σ hσ).symm_apply_apply I.1)
  right_inv J := Subtype.ext ((integralIdealsPrimeToAut σ hσ).apply_symm_apply J.1)

/-- Underlying action of `idealsInRayClassBoundedAutEquiv`. -/
@[simp]
theorem coe_idealsInRayClassBoundedAutEquiv_apply (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) (X : ℝ) (𝔄 : RayClassGroup 𝔪)
    (I : idealsInRayClassBounded 𝔪 X 𝔄) :
    (idealsInRayClassBoundedAutEquiv σ hσ X 𝔄 I).1 = integralIdealsPrimeToAut σ hσ I.1 := by rfl

/-- `idealCountRayClass` is invariant under `rayClassGroupAut`. -/
theorem idealCountRayClass_rayClassGroupAut (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) (X : ℝ) (𝔄 : RayClassGroup 𝔪) :
    idealCountRayClass 𝔪 X (rayClassGroupAut σ hσ 𝔄) = idealCountRayClass 𝔪 X 𝔄 := by
  rw [idealCountRayClass_def, idealCountRayClass_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (idealsInRayClassBoundedAutEquiv σ hσ X 𝔄).symm

/-- For every field automorphism `σ : K ≃ₐ[ℚ] K` stabilizing `𝔪`, the relatively $k$-free tuple
counting function `relKFreeRayClassTupleCount` is invariant under componentwise application of
`rayClassGroupAut σ hσ`. -/
theorem relKFreeRayClassTupleCount_rayClassGroupAut (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) (k r : ℕ) (X : ℝ) (𝔄 : Fin r → RayClassGroup 𝔪) :
    relKFreeRayClassTupleCount 𝔪 k r X (fun i ↦ rayClassGroupAut σ hσ (𝔄 i)) =
      relKFreeRayClassTupleCount 𝔪 k r X 𝔄 := by
  classical
  rw [relKFreeRayClassTupleCount_eq_card_filter, relKFreeRayClassTupleCount_eq_card_filter]
  refine Finset.card_bij (fun I _ i ↦ (integralIdealsPrimeToAut σ hσ).symm (I i))
    (fun I hI ↦ ?_)
    (fun _ _ _ _ h ↦ funext fun i ↦
      (integralIdealsPrimeToAut σ hσ).symm.injective (congrFun h i))
    (fun J hJ ↦ ?_)
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_idealsInRayClassBounded_iff,
      integralIdealsPrimeToAut_symm, ← rayClassGroupAut_idealClass,
      coe_integralIdealsPrimeToAut_apply, absNorm_map_mapAlgEquiv,
      isRelKFreeTuple_map_mapAlgEquiv_iff] at hI ⊢
    refine ⟨fun i ↦ ⟨(hI.1 i).1, ?_⟩, hI.2⟩
    rw [(hI.1 i).2, ← rayClassGroupAut_symm σ hσ, MulEquiv.symm_apply_apply]
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_idealsInRayClassBounded_iff] at hJ
    refine ⟨fun i ↦ integralIdealsPrimeToAut σ hσ (J i), ?_,
      funext fun i ↦ (integralIdealsPrimeToAut σ hσ).symm_apply_apply (J i)⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_idealsInRayClassBounded_iff,
      ← rayClassGroupAut_idealClass, coe_integralIdealsPrimeToAut_apply, absNorm_map_mapAlgEquiv,
      isRelKFreeTuple_map_mapAlgEquiv_iff]
    exact ⟨fun i ↦ ⟨(hJ.1 i).1, congrArg (rayClassGroupAut σ hσ) (hJ.1 i).2⟩, hJ.2⟩

/-- For every field automorphism `σ : K ≃ₐ[ℚ] K` stabilizing `𝔪`, the $k$-free ray-class counting
function `kFreeRayClassCount` is invariant under `rayClassGroupAut σ hσ`. -/
theorem kFreeRayClassCount_rayClassGroupAut (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) (k : ℕ) (X : ℝ) (𝔄 : RayClassGroup 𝔪) :
    kFreeRayClassCount 𝔪 k X (rayClassGroupAut σ hσ 𝔄) = kFreeRayClassCount 𝔪 k X 𝔄 := by
  rw [← relKFreeRayClassTupleCount_one, ← relKFreeRayClassTupleCount_one,
    relKFreeRayClassTupleCount_rayClassGroupAut]

/-- Any two ray classes in the same orbit of a modulus-stabilizing field automorphism have
identical $k$-free counting functions for all `k` and `X`. -/
theorem kFreeRayClassCount_eq_of_rayClassGroupAut_eq (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) {𝔄₁ 𝔄₂ : RayClassGroup 𝔪}
    (h : rayClassGroupAut σ hσ 𝔄₁ = 𝔄₂) (k : ℕ) (X : ℝ) :
    kFreeRayClassCount 𝔪 k X 𝔄₁ = kFreeRayClassCount 𝔪 k X 𝔄₂ := by
  rw [← h, kFreeRayClassCount_rayClassGroupAut]

/-- Any two $r$-tuples of ray classes in the same diagonal orbit of a modulus-stabilizing field
automorphism have identical relatively $k$-free tuple counting functions for all `k` and `X`. -/
theorem relKFreeRayClassTupleCount_eq_of_rayClassGroupAut_eq (σ : K ≃ₐ[ℚ] K) {𝔪 : Modulus K}
    (hσ : ModulusStabilizedBy σ 𝔪) {r : ℕ} {𝔄₁ 𝔄₂ : Fin r → RayClassGroup 𝔪}
    (h : ∀ i, rayClassGroupAut σ hσ (𝔄₁ i) = 𝔄₂ i) (k : ℕ) (X : ℝ) :
    relKFreeRayClassTupleCount 𝔪 k r X 𝔄₁ = relKFreeRayClassTupleCount 𝔪 k r X 𝔄₂ := by
  rw [← funext h, relKFreeRayClassTupleCount_rayClassGroupAut]

end GaloisSymmetry

end Papers.arxiv_2608_13509

end

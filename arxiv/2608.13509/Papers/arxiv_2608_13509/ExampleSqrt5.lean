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

public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2608_13509.Defs
public import Papers.arxiv_2608_13509.GaloisAndRatModulus
public import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Basic
public import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.RealPlace

import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.NumberTheory.NumberField.Index.PowerBasis
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.DedekindZeta
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Invariants
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Units
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Worked Ray Class Example and Galois Symmetry over $\mathbb{Q}(\sqrt{5})$

Worked ray class computation and Galois counting symmetry over $K = \mathbb{Q}(\sqrt{5})$ for
$\mathfrak{m} = \langle 4 \rangle \infty_1 \infty_2$ (`arXiv:2608.13509v2`), proved under standard
Lean axioms.

## Main declarations

* `RatAdjoinGoldenRatio`, `goldenRatioInt`, `minpoly_goldenRatioInt`, `adjoin_goldenRatioInt`.
* `sqrt5ModulusFour`, `sqrt5PrimeTwo`, `sqrt5_eulerTotientIdeal_modulusFour`,
  `sqrt5_unitsCongruenceSubgroup_index`, `sqrt5_rayClassNumber_modulusFour`.
* `sqrt5_rayTorsionOrder_modulusFour`, `sqrt5_rayRegulator_modulusFour`,
  `sqrt5_rayResidue_modulusFour`, `sqrt5_eulerFactorModulus_modulusFour`,
  `sqrt5_tupleMainTermCoeff_one`, `sqrt5MainTermConst`, `sqrt5_tupleErrorRate_one`.
* `sqrt5RayClass1`, `sqrt5RayClass2`, `sqrt5RayClass3`, `sqrt5RayClass4`,
  `sqrt5_rayClasses_sq_eq_one`, `sqrt5_rayClasses_pairwise_distinct`, `sqrt5_rayClassGroup_univ`,
  `sqrt5Conj`, `sqrt5_rayClassGroupAut_A2`, `sqrt5_kFreeRayClassCount_A2_eq_A4`.

## Source correspondence

* `ideals-in-ray-classes.tex` (`arXiv:2608.13509v2`), Section 1.3,
  Example 1.9 (lines 866--1051) and Remark 1.10 (lines 1142--1154).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_13509

open IsDedekindDomain NumberField NumberField.InfinitePlace Polynomial
open TauCeti TauCeti.GlobalNumberFields TauCeti.NumberField
open scoped nonZeroDivisors NumberField

/-! ### 1. Concrete Inhabitant `RatAdjoinGoldenRatio` for $\mathbb{Q}(\sqrt{5})$ -/

/-- The polynomial $X^2 - X - 1 \in \mathbb{Q}[X]$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_goldenRatioPoly_rat : Irreducible (X ^ 2 - X - 1 : ℚ[X]) := by
  have hmonic : (X ^ 2 - X - 1 : ℚ[X]).Monic := by monicity!
  have hdeg : (X ^ 2 - X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  rw [Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hmonic (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]; intro q hq
  have heval : eval q (X ^ 2 - X - 1 : ℚ[X]) = 0 := (mem_roots hmonic.ne_zero).mp hq
  simp only [eval_sub, eval_pow, eval_X, eval_one] at heval
  obtain ⟨r, hr⟩ := (Rat.isSquare_intCast_iff (z := 5)).mp
    ⟨2 * q - 1, by push_cast; linear_combination -4 * heval⟩
  have h5 : r * r = 5 := by exact_mod_cast hr.symm
  have : -2 ≤ r := by nlinarith
  have : r ≤ 2 := by nlinarith
  interval_cases r <;> omega

/-- Scoped `Fact` instance recording irreducibility of $X^2 - X - 1$ over $\mathbb{Q}$. -/
scoped instance instFactIrreducibleGoldenRatioPoly :
    Fact (Irreducible (X ^ 2 - X - 1 : ℚ[X])) := ⟨irreducible_goldenRatioPoly_rat⟩

/-- Concrete model $\mathbb{Q}[X]/(X^2 - X - 1)$ of $\mathbb{Q}(\sqrt{5})$. -/
abbrev RatAdjoinGoldenRatio : Type := AdjoinRoot (X ^ 2 - X - 1 : ℚ[X])

/-- Scoped `NumberField` instance on `RatAdjoinGoldenRatio`. -/
scoped instance instNumberFieldRatAdjoinGoldenRatio : NumberField RatAdjoinGoldenRatio where
  to_charZero := ⟨fun _ _ h ↦ Nat.cast_injective (R := ℚ)
    ((algebraMap ℚ RatAdjoinGoldenRatio).injective (by simpa only [map_natCast] using h))⟩
  to_finiteDimensional := (AdjoinRoot.powerBasis irreducible_goldenRatioPoly_rat.ne_zero).finite

/-- Canonical golden-ratio algebraic integer $\theta \in \mathcal{O}_{\mathbb{Q}(\sqrt{5})}$. -/
noncomputable def goldenRatioInt : 𝓞 RatAdjoinGoldenRatio :=
  ⟨AdjoinRoot.root (X ^ 2 - X - 1 : ℚ[X]), ⟨X ^ 2 - X - 1, by monicity!, by
    rw [← aeval_def]
    exact (AdjoinRoot.aeval_eq_of_algebra (X ^ 2 - X - 1 : ℚ[X]) (X ^ 2 - X - 1 : ℤ[X])).trans
      (by simp [Polynomial.map_sub, Polynomial.map_pow])⟩⟩

/-- Coercion of `goldenRatioInt` to `RatAdjoinGoldenRatio` is `AdjoinRoot.root`. -/
@[simp] theorem coe_goldenRatioInt :
    (goldenRatioInt : RatAdjoinGoldenRatio) = AdjoinRoot.root (X ^ 2 - X - 1 : ℚ[X]) := by rfl

/-- `goldenRatioInt` has minimal polynomial $X^2 - X - 1$ over $\mathbb{Z}$. -/
theorem minpoly_goldenRatioInt : minpoly ℤ goldenRatioInt = X ^ 2 - X - 1 := by
  have hminQ : minpoly ℚ (goldenRatioInt : RatAdjoinGoldenRatio) = X ^ 2 - X - 1 := by
    rw [coe_goldenRatioInt]
    exact (minpoly.eq_of_irreducible_of_monic irreducible_goldenRatioPoly_rat
      (AdjoinRoot.aeval_eq (X ^ 2 - X - 1 : ℚ[X]) ▸ AdjoinRoot.mk_self) (by monicity!)).symm
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  rw [← RingOfIntegers.minpoly_rat_coe, hminQ]; simp [Polynomial.map_sub, Polynomial.map_pow]

/-- `goldenRatioInt` generates `RatAdjoinGoldenRatio` over $\mathbb{Q}$. -/
theorem adjoin_goldenRatioInt :
    Algebra.adjoin ℚ {(goldenRatioInt : RatAdjoinGoldenRatio)} = ⊤ := by
  rw [coe_goldenRatioInt]; exact AdjoinRoot.adjoinRoot_eq_top

/-! ### 2. Modulus $\mathfrak{m} = \langle 4 \rangle \infty_1 \infty_2$ and Ray Class Number -/

/-- The modulus $\mathfrak{m} = \langle 4 \rangle \infty_1 \infty_2$ of a number field $K$. -/
noncomputable def sqrt5ModulusFour {K : Type*} [Field K] [NumberField K] : Modulus K where
  finitePart := Ideal.span {(4 : 𝓞 K)}
  finitePart_ne_bot := Ideal.span_singleton_eq_bot.not.mpr (by norm_num)
  infinitePart := (Set.finite_univ (α := {w : InfinitePlace K // w.IsReal})).toFinset

/-- Finite part of `sqrt5ModulusFour`. -/
@[simp] theorem sqrt5ModulusFour_finitePart {K : Type*} [Field K] [NumberField K] :
    (sqrt5ModulusFour (K := K)).finitePart = Ideal.span {(4 : 𝓞 K)} := by rfl

/-- Every real place belongs to `(sqrt5ModulusFour (K := K)).infinitePart`. -/
@[simp] theorem mem_sqrt5ModulusFour_infinitePart {K : Type*} [Field K] [NumberField K]
    (w : {w : InfinitePlace K // w.IsReal}) : w ∈ (sqrt5ModulusFour (K := K)).infinitePart :=
  (Set.Finite.mem_toFinset _).mpr (Set.mem_univ w)

/-- Infinite part of `sqrt5ModulusFour` equals `Set.univ`. -/
@[simp] theorem sqrt5ModulusFour_infinitePart {K : Type*} [Field K] [NumberField K] :
    ((sqrt5ModulusFour (K := K)).infinitePart : Set {w : InfinitePlace K // w.IsReal}) =
      Set.univ := by
  ext w; simp

/-- The finite part $\langle 4 \rangle$ of `sqrt5ModulusFour` equals $\langle 2 \rangle^2$. -/
theorem sqrt5ModulusFour_finitePart_eq_span_two_sq {K : Type*} [Field K] [NumberField K] :
    (sqrt5ModulusFour (K := K)).finitePart = (Ideal.span {(2 : 𝓞 K)}) ^ 2 := by
  rw [sqrt5ModulusFour_finitePart, Ideal.span_singleton_pow]; norm_num

private theorem zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

section Sqrt5Arithmetic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

omit [NumberField K] in
private theorem theta_sq_eq (hmin : minpoly ℤ θ = X ^ 2 - X - 1) : θ ^ 2 = θ + 1 := by
  have h := minpoly.aeval ℤ θ
  simp only [hmin, map_sub, map_pow, aeval_X, map_one] at h; linear_combination h

omit [NumberField K] in
private theorem coe_theta_sq_eq (hmin : minpoly ℤ θ = X ^ 2 - X - 1) :
    (θ : K) ^ 2 = (θ : K) + 1 := by
  simpa only [map_pow, map_add, map_one] using congrArg (algebraMap (𝓞 K) K) (theta_sq_eq hmin)

private theorem exists_int_coords (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (x : 𝓞 K) :
    ∃ a b : ℤ, x = (a : 𝓞 K) + (b : 𝓞 K) * θ := by
  have hx : x ∈ Algebra.adjoin ℤ {θ} := by rw [Sqrt5.adjoin_eq_top hmin hgen]; trivial
  refine Algebra.adjoin_induction (fun y hy ↦ ⟨0, 1, by rw [Set.mem_singleton_iff.mp hy]; simp⟩)
    (fun n ↦ ⟨n, 0, by simp⟩) (fun _ _ _ _ ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ ↦
      ⟨a₁ + a₂, b₁ + b₂, by push_cast; linear_combination h₁ + h₂⟩)
    (fun _ _ _ _ ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ ↦ ⟨a₁ * a₂ + b₁ * b₂, a₁ * b₂ + b₁ * a₂ + b₁ * b₂, by
      rw [h₁, h₂]; push_cast
      linear_combination (b₁ : 𝓞 K) * (b₂ : 𝓞 K) * theta_sq_eq hmin⟩) hx

private theorem int_coords_eq_zero_iff (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {a b : ℤ} :
    (a : 𝓞 K) + (b : 𝓞 K) * θ = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
  obtain ⟨w₁, w₂, -, -, hw₁, hw₂⟩ := Sqrt5.exists_realPlaces_pos_neg hmin hgen
  have heval (w : {w : InfinitePlace K // w.IsReal}) :
      (a : ℝ) + (b : ℝ) * embedding_of_isReal w.2 (θ : K) = 0 := by
    simpa [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast] using
      congrArg (fun x : 𝓞 K ↦ embedding_of_isReal w.2 (x : K)) h
  rcases mul_eq_zero.mp (by linarith [heval w₁, heval w₂] :
      (b : ℝ) * (embedding_of_isReal w₁.2 (θ : K) - embedding_of_isReal w₂.2 (θ : K)) = 0) with
    hb0 | hsub
  · have ha0 := heval w₁; rw [hb0, zero_mul, add_zero] at ha0
    exact ⟨by exact_mod_cast ha0, by exact_mod_cast hb0⟩
  · linarith

private theorem mem_span_natCast_iff_dvd (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (n : ℕ) {a b : ℤ} :
    (a : 𝓞 K) + (b : 𝓞 K) * θ ∈ Ideal.span {(n : 𝓞 K)} ↔ (n : ℤ) ∣ a ∧ (n : ℤ) ∣ b := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ ↦
    ⟨(c : 𝓞 K) + (d : 𝓞 K) * θ, by subst hc; subst hd; push_cast; ring⟩⟩
  obtain ⟨c, d, rfl⟩ := exists_int_coords hmin hgen y
  obtain ⟨ha, hb⟩ := (int_coords_eq_zero_iff hmin hgen).mp
    (show ((a - (n : ℤ) * c : ℤ) : 𝓞 K) + ((b - (n : ℤ) * d : ℤ) : 𝓞 K) * θ = 0 by
      push_cast; linear_combination hy)
  exact ⟨⟨c, by omega⟩, ⟨d, by omega⟩⟩

omit [NumberField K] in
private noncomputable def goldenUnit (hmin : minpoly ℤ θ = X ^ 2 - X - 1) : (𝓞 K)ˣ :=
  Units.mkOfMulEqOne θ (θ - 1) (Sqrt5.mul_sub_one_eq_one hmin)

omit [NumberField K] in
@[simp] private theorem coe_goldenUnit (hmin : minpoly ℤ θ = X ^ 2 - X - 1) :
    (goldenUnit hmin : 𝓞 K) = θ := Units.val_mkOfMulEqOne _

private theorem mem_unitsCongruenceSubgroup_modulusFour_iff {v : (𝓞 K)ˣ} :
    v ∈ unitsCongruenceSubgroup (sqrt5ModulusFour (K := K)) ↔
      (v : 𝓞 K) - 1 ∈ Ideal.span {(4 : 𝓞 K)} ∧ ∀ w : {w : InfinitePlace K // w.IsReal},
        0 < embedding_of_isReal w.2 (((v : 𝓞 K) : K)) := by
  rw [mem_unitsCongruenceSubgroup]
  refine ⟨fun h ↦ ⟨by simpa [sqrt5ModulusFour_finitePart] using
      sub_one_mem_of_isCongrOne (a := (v : 𝓞 K)) rfl h,
    fun w ↦ h.pos (mem_sqrt5ModulusFour_infinitePart w)⟩,
    fun ⟨hmem, hpos⟩ ↦ isCongrOne_of_sub_one_mem (a := (v : 𝓞 K)) rfl
      (by rwa [sqrt5ModulusFour_finitePart]) fun w _ ↦ hpos w⟩

private theorem goldenUnit_pow_six_mem_unitsCongruenceSubgroup
    (hmin : minpoly ℤ θ = X ^ 2 - X - 1) :
    goldenUnit hmin ^ (6 : ℕ) ∈ unitsCongruenceSubgroup (sqrt5ModulusFour (K := K)) := by
  rw [mem_unitsCongruenceSubgroup_modulusFour_iff]; refine ⟨?_, fun w ↦ ?_⟩
  · rw [Units.val_pow_eq_pow_val, coe_goldenUnit, Ideal.mem_span_singleton]
    exact ⟨2 * θ + 1, by
      linear_combination (θ ^ 4 + θ ^ 3 + 2 * θ ^ 2 + 3 * θ + 5) * theta_sq_eq hmin⟩
  · have hne : embedding_of_isReal w.2 (((goldenUnit hmin : 𝓞 K) : K)) ≠ 0 :=
      (_root_.map_ne_zero (embedding_of_isReal w.2)).mpr (by
        rw [RingOfIntegers.coe_eq_algebraMap]
        exact (_root_.map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr
          (goldenUnit hmin).ne_zero)
    rw [Units.val_pow_eq_pow_val, RingOfIntegers.coe_eq_algebraMap, map_pow, map_pow,
      ← RingOfIntegers.coe_eq_algebraMap, show embedding_of_isReal w.2 _ ^ 6 =
        (embedding_of_isReal w.2 (((goldenUnit hmin : 𝓞 K) : K)) ^ 3) ^ 2 by ring]
    exact sq_pos_of_ne_zero (pow_ne_zero 3 hne)

omit [NumberField K] in
private noncomputable def unitParamHom (hmin : minpoly ℤ θ = X ^ 2 - X - 1) :
    Multiplicative (ZMod 2 × ℤ) →* (𝓞 K)ˣ where
  toFun p := (-1 : (𝓞 K)ˣ) ^ (Multiplicative.toAdd p).1.val *
    goldenUnit hmin ^ (Multiplicative.toAdd p).2
  map_one' := by simp
  map_mul' p q := by
    have h2 (a b : ZMod 2) : (-1 : (𝓞 K)ˣ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
      rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
        simp [show (1 + 1 : ZMod 2) = 0 from rfl, ZMod.val_zero, ZMod.val_one]
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, h2, zpow_add]; ac_rfl

private theorem unitParamHom_surjective (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : Function.Surjective (unitParamHom hmin) := by
  intro v
  have htop : v ∈ Subgroup.closure {goldenUnit hmin} ⊔ NumberField.Units.torsion K := by
    rw [Sqrt5.closure_sup_torsion_eq_top hmin hgen (coe_goldenUnit hmin)]; trivial
  rw [← Subgroup.zpowers_eq_closure, Subgroup.mem_sup] at htop
  obtain ⟨_, hy, z, hz, rfl⟩ := htop; obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  rcases NumberField.Units.torsion_eq_one_or_neg_one_of_torsionOrder_eq_two
    (Sqrt5.torsionOrder_eq_two hmin hgen) ⟨z, hz⟩ with hz1 | hzm1
  · exact ⟨Multiplicative.ofAdd (0, n), by dsimp [unitParamHom] at hz1 ⊢; rw [hz1]; simp⟩
  · exact ⟨Multiplicative.ofAdd (1, n), by
      dsimp [unitParamHom] at hzm1 ⊢; rw [hzm1, ZMod.val_one, pow_one, mul_comm]⟩

private theorem unitParamHom_sub_one_mem_span_four_iff (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (p : Multiplicative (ZMod 2 × ℤ)) :
    (unitParamHom hmin p : 𝓞 K) - 1 ∈ Ideal.span {(4 : 𝓞 K)} ↔
      (Multiplicative.toAdd p).1 = 0 ∧ 6 ∣ (Multiplicative.toAdd p).2 := by
  set e := (Multiplicative.toAdd p).1; set n := (Multiplicative.toAdd p).2
  refine ⟨fun hmem ↦ ?_, fun ⟨he, ⟨m, hm⟩⟩ ↦ ?_⟩
  · have hr0 : 0 ≤ n % 6 := Int.emod_nonneg n (by norm_num)
    have hr6 : n % 6 < 6 := Int.emod_lt_of_pos n (by norm_num)
    have hr : ((n % 6).toNat : ℤ) = n % 6 := Int.toNat_of_nonneg hr0
    have hsplit : goldenUnit hmin ^ n =
        (goldenUnit hmin ^ (6 : ℕ)) ^ (n / 6) * goldenUnit hmin ^ (n % 6).toNat := by
      rw [← zpow_natCast (goldenUnit hmin) 6, ← zpow_mul, ← zpow_natCast, ← zpow_add]
      congr 1; omega
    let f : (𝓞 K)ˣ →* (𝓞 K ⧸ Ideal.span {(4 : 𝓞 K)})ˣ :=
      Units.map (Ideal.Quotient.mk (Ideal.span {(4 : 𝓞 K)})).toMonoidHom
    have hf6 : f (goldenUnit hmin ^ (6 : ℕ)) = 1 := Units.ext (by
      dsimp [f]; rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
      exact (mem_unitsCongruenceSubgroup_modulusFour_iff.mp
        (goldenUnit_pow_six_mem_unitsCongruenceSubgroup hmin)).1)
    have hfq : Ideal.Quotient.mk (Ideal.span {(4 : 𝓞 K)})
        ((((goldenUnit hmin ^ (6 : ℕ)) ^ (n / 6) : (𝓞 K)ˣ) : 𝓞 K)) = 1 :=
      congrArg Units.val (show f ((goldenUnit hmin ^ (6 : ℕ)) ^ (n / 6)) = 1 by
        rw [map_zpow, hf6, one_zpow])
    have hrem : ((-1 : 𝓞 K) ^ e.val) * θ ^ (n % 6).toNat - 1 ∈ Ideal.span {(4 : 𝓞 K)} := by
      rw [← Ideal.Quotient.eq, map_one]; have hmk := (Ideal.Quotient.eq).mpr hmem
      change Ideal.Quotient.mk _
        ((((-1 : (𝓞 K)ˣ) ^ e.val * goldenUnit hmin ^ n : (𝓞 K)ˣ) : 𝓞 K)) = _ at hmk
      rw [hsplit, Units.val_mul, Units.val_mul, ← mul_assoc,
        mul_comm _ ((((goldenUnit hmin ^ (6 : ℕ)) ^ (n / 6) : (𝓞 K)ˣ) : 𝓞 K)), mul_assoc,
        map_mul, hfq, one_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_neg,
        Units.val_one, coe_goldenUnit, map_one] at hmk; exact hmk
    have hdvd (a b : ℤ)
        (heq : ((-1 : 𝓞 K) ^ e.val) * θ ^ (n % 6).toNat - 1 = (a : 𝓞 K) + (b : 𝓞 K) * θ) :
        4 ∣ a ∧ 4 ∣ b := (mem_span_natCast_iff_dvd hmin hgen 4).mp (heq ▸ hrem)
    have hr_lt : (n % 6).toNat < 6 := by omega
    rcases zmod_two_eq_zero_or_one e with he | he <;> rw [he] at hdvd ⊢ <;>
      simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul, neg_one_mul] at hdvd
    · interval_cases hrn : (n % 6).toNat
      · exact ⟨rfl, n / 6, by omega⟩
      · have := hdvd (-1) 1 (by push_cast; ring); omega
      · have := hdvd 0 1 (by push_cast; linear_combination theta_sq_eq hmin); omega
      · have := hdvd 0 2 (by push_cast; linear_combination (θ + 1) * theta_sq_eq hmin); omega
      · have := hdvd 1 3 (by push_cast; linear_combination (θ ^ 2 + θ + 2) * theta_sq_eq hmin)
        omega
      · have := hdvd 2 5
          (by push_cast; linear_combination (θ ^ 3 + θ ^ 2 + 2 * θ + 3) * theta_sq_eq hmin); omega
    · interval_cases hrn : (n % 6).toNat
      · have := hdvd (-2) 0 (by push_cast; ring); omega
      · have := hdvd (-1) (-1) (by push_cast; ring); omega
      · have := hdvd (-2) (-1) (by push_cast; linear_combination -theta_sq_eq hmin); omega
      · have := hdvd (-2) (-2) (by push_cast; linear_combination -(θ + 1) * theta_sq_eq hmin)
        omega
      · have := hdvd (-3) (-3)
          (by push_cast; linear_combination -(θ ^ 2 + θ + 2) * theta_sq_eq hmin); omega
      · have := hdvd (-4) (-5)
          (by push_cast; linear_combination -(θ ^ 3 + θ ^ 2 + 2 * θ + 3) * theta_sq_eq hmin)
        omega
  · have hmem : (-1 : (𝓞 K)ˣ) ^ e.val * goldenUnit hmin ^ n ∈
        unitsCongruenceSubgroup (sqrt5ModulusFour (K := K)) := by
      rw [he, hm, ZMod.val_zero, pow_zero, one_mul, zpow_mul]
      exact Subgroup.zpow_mem _
        (by simpa using goldenUnit_pow_six_mem_unitsCongruenceSubgroup hmin) m
    exact (mem_unitsCongruenceSubgroup_modulusFour_iff.mp hmem).1

private theorem mem_unitsCongruenceSubgroup_iff_sub_one_mem_span_four
    (hmin : minpoly ℤ θ = X ^ 2 - X - 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (v : (𝓞 K)ˣ) :
    v ∈ unitsCongruenceSubgroup (sqrt5ModulusFour (K := K)) ↔
      (v : 𝓞 K) - 1 ∈ Ideal.span {(4 : 𝓞 K)} := by
  obtain ⟨p, rfl⟩ := unitParamHom_surjective hmin hgen v
  refine ⟨fun h ↦ (mem_unitsCongruenceSubgroup_modulusFour_iff.mp h).1, fun h ↦ ?_⟩
  obtain ⟨he, m, hm⟩ := (unitParamHom_sub_one_mem_span_four_iff hmin hgen p).mp h
  change (-1 : (𝓞 K)ˣ) ^ (Multiplicative.toAdd p).1.val *
    goldenUnit hmin ^ (Multiplicative.toAdd p).2 ∈ _
  rw [he, hm, ZMod.val_zero, pow_zero, one_mul, zpow_mul]
  exact Subgroup.zpow_mem _ (by simpa using goldenUnit_pow_six_mem_unitsCongruenceSubgroup hmin) m

omit [NumberField K] in
/-- In $\mathcal{O}_K$, $(2\theta - 1)^2 = 5$, exhibiting $2\theta - 1$ as $\sqrt{5}$. -/
theorem sqrt5_two_mul_sub_one_sq (hmin : minpoly ℤ θ = X ^ 2 - X - 1) : (2 * θ - 1) ^ 2 = 5 := by
  linear_combination 4 * theta_sq_eq hmin

/-- In $\mathbb{Q}(\sqrt{5})$, the norm of $\langle 2 \rangle \subseteq \mathcal{O}_K$ is $4$. -/
theorem sqrt5_absNorm_span_two (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : Ideal.absNorm (Ideal.span {(2 : 𝓞 K)}) = 4 := by
  rw [show (2 : 𝓞 K) = ((2 : ℕ) : 𝓞 K) by norm_num, Ideal.absNorm_span_natCast,
    RingOfIntegers.rank, Sqrt5.finrank_eq_two hmin hgen]; norm_num

/-- In $\mathbb{Q}(\sqrt{5})$, the norm of `(sqrt5ModulusFour (K := K)).finitePart` is $16$. -/
theorem sqrt5_absNorm_modulusFour (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Ideal.absNorm (sqrt5ModulusFour (K := K)).finitePart = 16 := by
  rw [sqrt5ModulusFour_finitePart, show (4 : 𝓞 K) = ((4 : ℕ) : 𝓞 K) by norm_num,
    Ideal.absNorm_span_natCast, RingOfIntegers.rank, Sqrt5.finrank_eq_two hmin hgen]; norm_num

/-- The inert prime ideal $\mathfrak{p}_2 = \langle 2 \rangle$ in `HeightOneSpectrum (𝓞 K)`. -/
noncomputable def sqrt5PrimeTwo (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : HeightOneSpectrum (𝓞 K) where
  asIdeal := Ideal.span {(2 : 𝓞 K)}
  isPrime := by
    have hp := Sqrt5.isPrime_map_span_two hmin hgen
    rwa [Ideal.map_span, Set.image_singleton, map_ofNat] at hp
  ne_bot := Ideal.span_singleton_eq_bot.not.mpr (by norm_num)

/-- Underlying ideal of `sqrt5PrimeTwo` is `Ideal.span {(2 : 𝓞 K)}`. -/
@[simp] theorem sqrt5PrimeTwo_asIdeal (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (sqrt5PrimeTwo hmin hgen).asIdeal = Ideal.span {(2 : 𝓞 K)} := by rfl

/-- The support of `sqrt5ModulusFour` in $\mathbb{Q}(\sqrt{5})$ is `{sqrt5PrimeTwo hmin hgen}`. -/
theorem sqrt5_support_modulusFour (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (sqrt5ModulusFour (K := K)).support = {sqrt5PrimeTwo hmin hgen} := by
  ext v; rw [Modulus.mem_support_iff, Finset.mem_singleton,
    sqrt5ModulusFour_finitePart_eq_span_two_sq, ← sqrt5PrimeTwo_asIdeal hmin hgen]
  exact ⟨fun hdvd ↦ HeightOneSpectrum.ext (((sqrt5PrimeTwo hmin hgen).isMaximal.eq_of_le
    v.isPrime.ne_top (Ideal.le_of_dvd (v.prime.dvd_of_dvd_pow hdvd))).symm),
    fun hv ↦ hv ▸ dvd_pow_self _ (by norm_num)⟩

/-- Euler's totient of $\mathfrak{m}_0 = \langle 4 \rangle$ in $\mathbb{Q}(\sqrt{5})$ is $12$. -/
theorem sqrt5_eulerTotientIdeal_modulusFour (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    eulerTotientIdeal (sqrt5ModulusFour (K := K)).finitePart = 12 := by
  have hR := eulerTotientIdeal_finitePart_eq (sqrt5ModulusFour (K := K))
  rw [sqrt5_absNorm_modulusFour hmin hgen, sqrt5_support_modulusFour hmin hgen,
    Finset.prod_singleton, sqrt5PrimeTwo_asIdeal, sqrt5_absNorm_span_two hmin hgen] at hR
  norm_num at hR; exact_mod_cast hR

/-- The infinite part of `sqrt5ModulusFour` in $\mathbb{Q}(\sqrt{5})$ has cardinality $2$. -/
theorem sqrt5_card_infinitePart_modulusFour (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (sqrt5ModulusFour (K := K)).infinitePart.card = 2 := by
  classical
  have huniv : (sqrt5ModulusFour (K := K)).infinitePart = Finset.univ := by ext w; simp
  rw [huniv, Finset.card_univ]; exact Sqrt5.nrRealPlaces_eq_two hmin hgen

/-- The congruence unit index modulo $\mathfrak{m} = \langle 4 \rangle \infty_1 \infty_2$ is $12$.
-/
theorem sqrt5_unitsCongruenceSubgroup_index (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (unitsCongruenceSubgroup (sqrt5ModulusFour (K := K))).index = 12 := by
  let π : Multiplicative (ZMod 2 × ℤ) →* Multiplicative (ZMod 2 × ZMod 6) :=
    { toFun := fun p ↦ Multiplicative.ofAdd
        ((Multiplicative.toAdd p).1, ((Multiplicative.toAdd p).2 : ZMod 6))
      map_one' := by simp
      map_mul' := fun p q ↦ by simp [toAdd_mul, Int.cast_add, ← ofAdd_add] }
  have hπ_surj : Function.Surjective π := fun y ↦
    ⟨Multiplicative.ofAdd ((Multiplicative.toAdd y).1, (Multiplicative.toAdd y).2.val), by
      simp [π]⟩
  have hcomap : (unitsCongruenceSubgroup (sqrt5ModulusFour (K := K))).comap (unitParamHom hmin) =
      π.ker := by
    ext p; rw [Subgroup.mem_comap,
      mem_unitsCongruenceSubgroup_iff_sub_one_mem_span_four hmin hgen,
      unitParamHom_sub_one_mem_span_four_iff hmin hgen, MonoidHom.mem_ker]
    have h1 : π p = 1 ↔ (Multiplicative.toAdd p).1 = 0 ∧
        (((Multiplicative.toAdd p).2 : ZMod 6)) = 0 := by simp [π, ← ofAdd_zero, Prod.ext_iff]
    rw [h1, ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num
  rw [← Subgroup.index_comap_of_surjective (unitsCongruenceSubgroup (sqrt5ModulusFour (K := K)))
    (unitParamHom_surjective hmin hgen), hcomap, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr hπ_surj, Subgroup.card_top, Nat.card_eq_fintype_card]; decide

/-- The ray class number $h_K^{\mathfrak{m}}$ of $\mathbb{Q}(\sqrt{5})$ modulo
`sqrt5ModulusFour` is $4$. -/
theorem sqrt5_rayClassNumber_modulusFour (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    rayClassNumber (sqrt5ModulusFour (K := K)) = 4 := by
  have h := rayClassNumber_mul_index (sqrt5ModulusFour (K := K))
  rw [sqrt5_unitsCongruenceSubgroup_index hmin hgen,
    sqrt5_eulerTotientIdeal_modulusFour hmin hgen,
    sqrt5_card_infinitePart_modulusFour hmin hgen, Sqrt5.classNumber_eq_one hmin hgen] at h; omega

/-! ### 3. Ray Torsion, Ray Regulator, Ray Residue, Euler Factor, and Error Rate -/

/-- The ray torsion order $w_{\mathfrak{m}}$ of $\mathbb{Q}(\sqrt{5})$ modulo
`sqrt5ModulusFour` is $1$. -/
theorem sqrt5_rayTorsionOrder_modulusFour (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    rayTorsionOrder (sqrt5ModulusFour (K := K)) = 1 := by
  rw [rayTorsionOrder_def]
  have hbot : unitsCongruenceTorsion (sqrt5ModulusFour (K := K)) = ⊥ := by
    ext v; rw [mem_unitsCongruenceTorsion, Subgroup.mem_bot]
    refine ⟨fun ⟨hcong, htor⟩ ↦ ?_, fun hv ↦ hv ▸ ⟨one_mem _, one_mem _⟩⟩
    rcases NumberField.Units.torsion_eq_one_or_neg_one_of_torsionOrder_eq_two
      (Sqrt5.torsionOrder_eq_two hmin hgen) ⟨v, htor⟩ with hv1 | hvm1
    · exact hv1
    · obtain ⟨w₁, _, _, _, _, _⟩ := Sqrt5.exists_realPlaces_pos_neg hmin hgen
      have hpos := (mem_unitsCongruenceSubgroup_modulusFour_iff.mp hcong).2 w₁
      rw [show (v : 𝓞 K) = -1 from congrArg Units.val hvm1] at hpos; simp at hpos; linarith
  rw [hbot, Subgroup.card_bot]

/-- The ray regulator $\mathrm{Reg}_{\mathfrak{m}}$ modulo `sqrt5ModulusFour` is $6 \log \varphi$.
-/
theorem sqrt5_rayRegulator_eq_mul_log_goldenRatio (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    rayRegulator (sqrt5ModulusFour (K := K)) = 6 * Real.log Real.goldenRatio := by
  rw [rayRegulator_eq_torsion_div, sqrt5_rayTorsionOrder_modulusFour hmin hgen,
    Sqrt5.torsionOrder_eq_two hmin hgen, sqrt5_unitsCongruenceSubgroup_index hmin hgen,
    Sqrt5.regulator_eq_log_goldenRatio hmin hgen]; norm_num

/-- Explicit radical form $\mathrm{Reg}_{\mathfrak{m}} = 6 \log \frac{1 + \sqrt{5}}{2}$. -/
theorem sqrt5_rayRegulator_modulusFour (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    rayRegulator (sqrt5ModulusFour (K := K)) = 6 * Real.log ((1 + Real.sqrt 5) / 2) := by
  rw [sqrt5_rayRegulator_eq_mul_log_goldenRatio hmin hgen, Real.goldenRatio]

/-- Explicit residue $\rho_K^{\mathfrak{m}} = \frac{3}{8\sqrt{5}} \log \frac{1 + \sqrt{5}}{2}$. -/
theorem sqrt5_rayResidue_modulusFour (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    rayResidue (sqrt5ModulusFour (K := K)) =
      3 / (8 * Real.sqrt 5) * Real.log ((1 + Real.sqrt 5) / 2) := by
  rw [rayResidue_eq_regulator_formula, Sqrt5.nrRealPlaces_eq_two hmin hgen,
    Sqrt5.nrComplexPlaces_eq_zero hmin hgen, sqrt5_rayRegulator_modulusFour hmin hgen,
    sqrt5_rayTorsionOrder_modulusFour hmin hgen, Sqrt5.discr_eq_five hmin hgen,
    sqrt5_card_infinitePart_modulusFour hmin hgen, sqrt5_absNorm_modulusFour hmin hgen]
  have hs5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  norm_num; field_simp [hs5]; ring

/-- Finite Euler factor of `sqrt5ModulusFour` at `s : ℝ` in $\mathbb{Q}(\sqrt{5})$. -/
theorem sqrt5_eulerFactorModulus_modulusFour (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (s : ℝ) :
    eulerFactorModulus (sqrt5ModulusFour (K := K)) s = (1 - ((4 : ℝ) ^ s)⁻¹)⁻¹ := by
  rw [eulerFactorModulus_def, sqrt5_support_modulusFour hmin hgen, Finset.prod_singleton,
    sqrt5PrimeTwo_asIdeal, sqrt5_absNorm_span_two hmin hgen]; norm_num

/-- Finite Euler factor of `sqrt5ModulusFour` at a natural exponent `k : ℕ`. -/
theorem sqrt5_eulerFactorModulus_natCast (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (k : ℕ) :
    eulerFactorModulus (sqrt5ModulusFour (K := K)) (k : ℝ) = (1 - 1 / (4 : ℝ) ^ k)⁻¹ := by
  rw [sqrt5_eulerFactorModulus_modulusFour hmin hgen, Real.rpow_natCast, one_div]

/-- Main-term coefficient `tupleMainTermCoeff` for $r = 1$ in $\mathbb{Q}(\sqrt{5})$. -/
theorem sqrt5_tupleMainTermCoeff_one (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (k : ℕ) :
    tupleMainTermCoeff (sqrt5ModulusFour (K := K)) k 1 =
      3 / (8 * Real.sqrt 5) * Real.log ((1 + Real.sqrt 5) / 2) *
        (1 - ((4 : ℝ) ^ k)⁻¹)⁻¹ / dedekindZetaReal K k := by
  rw [tupleMainTermCoeff_def, pow_one, Nat.cast_one, one_mul,
    sqrt5_rayResidue_modulusFour hmin hgen, sqrt5_eulerFactorModulus_modulusFour hmin hgen,
    Real.rpow_natCast, div_mul_eq_mul_div]

/-- Convenience constant $C_K(\mathfrak{m}, k)$ multiplying $X / \zeta_K(k)$ in the main term. -/
noncomputable def sqrt5MainTermConst (k : ℕ) : ℝ :=
  3 / (8 * Real.sqrt 5) * Real.log ((1 + Real.sqrt 5) / 2) * (1 - 1 / (4 : ℝ) ^ k)⁻¹

/-- Defining equation for `sqrt5MainTermConst`. -/
theorem sqrt5MainTermConst_def (k : ℕ) :
    sqrt5MainTermConst k =
      3 / (8 * Real.sqrt 5) * Real.log ((1 + Real.sqrt 5) / 2) * (1 - 1 / (4 : ℝ) ^ k)⁻¹ := by rfl

/-- Compatibility between `tupleMainTermCoeff` for $r = 1$ and `sqrt5MainTermConst`. -/
theorem sqrt5_tupleMainTerm_eq_const_mul_div (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (k : ℕ) (X : ℝ) :
    tupleMainTermCoeff (sqrt5ModulusFour (K := K)) k 1 * X =
      sqrt5MainTermConst k * (X / dedekindZetaReal K k) := by
  rw [sqrt5_tupleMainTermCoeff_one hmin hgen, sqrt5MainTermConst_def, one_div]; ring

/-- Saving exponent $\delta_2(\mathfrak{m}) = 1 / 2$ for `sqrt5ModulusFour` in
$\mathbb{Q}(\sqrt{5})$. -/
theorem sqrt5_deltaModulus_modulusFour (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    deltaModulus (sqrt5ModulusFour (K := K)) = 1 / 2 := by
  have hfin : (sqrt5ModulusFour (K := K)).finitePart ≠ ⊤ := fun htop ↦ by
    have hnorm := congrArg Ideal.absNorm htop
    rw [sqrt5_absNorm_modulusFour hmin hgen, Ideal.absNorm_top] at hnorm; omega
  rw [deltaModulus_of_ne (fun h ↦ hfin (by rw [h, Modulus.one_finitePart]))
    (fun h ↦ hfin (by rw [h, narrowModulus_finitePart])), Sqrt5.finrank_eq_two hmin hgen]
  norm_num

/-- Explicit quadratic error-rate regimes for $r = 1$ and $k \geq 2$ in $\mathbb{Q}(\sqrt{5})$. -/
theorem sqrt5_tupleErrorRate_one (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {k : ℕ} (hk : 2 ≤ k) (X : ℝ) :
    tupleErrorRate (sqrt5ModulusFour (K := K)) k 1 X =
      if k = 2 then X ^ (1 / 2 : ℝ) * Real.log X else X ^ (1 / 2 : ℝ) := by
  rw [tupleErrorRate_def, sqrt5_deltaModulus_modulusFour hmin hgen, Nat.cast_one,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · split_ifs <;> norm_num at *
  · have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    split_ifs <;> first | rfl | linarith

/-! ### 4. Four Explicit Ray Classes and Galois Counting Symmetry -/

private theorem span_coords_mem_integralIdealsPrimeTo (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {a b : ℤ} (hnot2 : ¬ (2 ∣ a ∧ 2 ∣ b)) :
    Ideal.span {(a : 𝓞 K) + (b : 𝓞 K) * θ} ∈
      integralIdealsPrimeTo (sqrt5ModulusFour (K := K)) := by
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff,
    sqrt5_support_modulusFour hmin hgen]
  refine ⟨Ideal.span_singleton_eq_bot.not.mpr fun h0 ↦ ?_, fun v hv hdvd ↦ ?_⟩
  · obtain ⟨ha, hb⟩ := (int_coords_eq_zero_iff hmin hgen).mp h0
    exact hnot2 ⟨ha ▸ dvd_zero 2, hb ▸ dvd_zero 2⟩
  · rw [Finset.mem_singleton.mp hv, sqrt5PrimeTwo_asIdeal, Ideal.dvd_span_singleton] at hdvd
    exact hnot2 (by simpa using (mem_span_natCast_iff_dvd hmin hgen 2).mp hdvd)

private noncomputable def sqrt5Ideal2 (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : integralIdealsPrimeTo (sqrt5ModulusFour (K := K)) :=
  ⟨Ideal.span {3 * θ - 1}, by simpa [sub_eq_add_neg, add_comm, mul_comm] using
    span_coords_mem_integralIdealsPrimeTo hmin hgen (a := -1) (b := 3) (by omega)⟩

private noncomputable def sqrt5Ideal3 (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : integralIdealsPrimeTo (sqrt5ModulusFour (K := K)) :=
  ⟨Ideal.span {1 - 2 * θ}, by simpa [sub_eq_add_neg] using
    span_coords_mem_integralIdealsPrimeTo hmin hgen (a := 1) (b := -2) (by omega)⟩

private noncomputable def sqrt5Ideal4 (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : integralIdealsPrimeTo (sqrt5ModulusFour (K := K)) :=
  ⟨Ideal.span {3 * θ - 2}, by simpa [sub_eq_add_neg, add_comm] using
    span_coords_mem_integralIdealsPrimeTo hmin hgen (a := -2) (b := 3) (by omega)⟩

omit [NumberField K] in
/-- Radical form of the generators $3\theta - 1$, $1 - 2\theta$, $3\theta - 2$ with
$\sqrt{5} = 2\theta - 1$. -/
theorem sqrt5_generators_radical_form [CharZero K] :
    ((3 * θ - 1 : 𝓞 K) : K) = (1 + 3 * ((2 * θ - 1 : 𝓞 K) : K)) / 2 ∧
      ((1 - 2 * θ : 𝓞 K) : K) = -((2 * θ - 1 : 𝓞 K) : K) ∧
      ((3 * θ - 2 : 𝓞 K) : K) = (-1 + 3 * ((2 * θ - 1 : 𝓞 K) : K)) / 2 := by
  change algebraMap (𝓞 K) K (3 * θ - 1) = (1 + 3 * algebraMap (𝓞 K) K (2 * θ - 1)) / 2 ∧
    algebraMap (𝓞 K) K (1 - 2 * θ) = -algebraMap (𝓞 K) K (2 * θ - 1) ∧
    algebraMap (𝓞 K) K (3 * θ - 2) = (-1 + 3 * algebraMap (𝓞 K) K (2 * θ - 1)) / 2
  simp only [map_sub, map_mul, map_ofNat, map_one]; exact ⟨by ring, by ring, by ring⟩

/-- First ray class $\mathfrak{A}_1 = [\mathcal{O}_K]$ in `RayClassGroup sqrt5ModulusFour`. -/
noncomputable def sqrt5RayClass1 : RayClassGroup (sqrt5ModulusFour (K := K)) :=
  idealClass (sqrt5ModulusFour (K := K)) 1

/-- `sqrt5RayClass1` is the identity element of `RayClassGroup sqrt5ModulusFour`. -/
theorem sqrt5RayClass1_eq_one : sqrt5RayClass1 (K := K) = 1 := map_one _

/-- Second ray class $\mathfrak{A}_2 = [\langle \frac{1 + 3\sqrt{5}}{2} \rangle]$. -/
noncomputable def sqrt5RayClass2 (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : RayClassGroup (sqrt5ModulusFour (K := K)) :=
  idealClass (sqrt5ModulusFour (K := K)) (sqrt5Ideal2 hmin hgen)

/-- Characterization of `sqrt5RayClass2` as the ray class of $\langle 3\theta - 1 \rangle$. -/
theorem sqrt5RayClass2_eq_idealClass (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {J : integralIdealsPrimeTo (sqrt5ModulusFour (K := K))}
    (hJ : (J : Ideal (𝓞 K)) = Ideal.span {3 * θ - 1}) :
    sqrt5RayClass2 hmin hgen = idealClass (sqrt5ModulusFour (K := K)) J :=
  congrArg (idealClass _) (Subtype.ext hJ.symm)

/-- Third ray class $\mathfrak{A}_3 = [\langle -\sqrt{5} \rangle]$. -/
noncomputable def sqrt5RayClass3 (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : RayClassGroup (sqrt5ModulusFour (K := K)) :=
  idealClass (sqrt5ModulusFour (K := K)) (sqrt5Ideal3 hmin hgen)

/-- Characterization of `sqrt5RayClass3` as the ray class of $\langle 1 - 2\theta \rangle$. -/
theorem sqrt5RayClass3_eq_idealClass (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {J : integralIdealsPrimeTo (sqrt5ModulusFour (K := K))}
    (hJ : (J : Ideal (𝓞 K)) = Ideal.span {1 - 2 * θ}) :
    sqrt5RayClass3 hmin hgen = idealClass (sqrt5ModulusFour (K := K)) J :=
  congrArg (idealClass _) (Subtype.ext hJ.symm)

/-- Fourth ray class $\mathfrak{A}_4 = [\langle \frac{-1 + 3\sqrt{5}}{2} \rangle]$. -/
noncomputable def sqrt5RayClass4 (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : RayClassGroup (sqrt5ModulusFour (K := K)) :=
  idealClass (sqrt5ModulusFour (K := K)) (sqrt5Ideal4 hmin hgen)

/-- Characterization of `sqrt5RayClass4` as the ray class of $\langle 3\theta - 2 \rangle$. -/
theorem sqrt5RayClass4_eq_idealClass (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {J : integralIdealsPrimeTo (sqrt5ModulusFour (K := K))}
    (hJ : (J : Ideal (𝓞 K)) = Ideal.span {3 * θ - 2}) :
    sqrt5RayClass4 hmin hgen = idealClass (sqrt5ModulusFour (K := K)) J :=
  congrArg (idealClass _) (Subtype.ext hJ.symm)

private theorem idealClass_ne_one_of_congr_one_neg
    (hmin : minpoly ℤ θ = X ^ 2 - X - 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {J : integralIdealsPrimeTo (sqrt5ModulusFour (K := K))} {β : 𝓞 K}
    (hJ : (J : Ideal (𝓞 K)) = Ideal.span {β}) (hβ_mem : β - 1 ∈ Ideal.span {(4 : 𝓞 K)})
    {w : {w : InfinitePlace K // w.IsReal}} (hw : embedding_of_isReal w.2 (β : K) < 0) :
    idealClass (sqrt5ModulusFour (K := K)) J ≠ 1 := by
  intro hcl
  obtain ⟨α, hα_mem, hα_pos, hα_span⟩ := (idealClass_eq_one_iff_exists_generator J).mp hcl
  rw [hJ, Ideal.span_singleton_eq_span_singleton] at hα_span; obtain ⟨v, rfl⟩ := hα_span
  rw [sqrt5ModulusFour_finitePart] at hα_mem
  have hv_mem : (v : 𝓞 K) - 1 ∈ Ideal.span {(4 : 𝓞 K)} := by
    convert Ideal.sub_mem _ hα_mem (Ideal.mul_mem_left _ (v : 𝓞 K) hβ_mem) using 1; ring
  have hv_pos := (mem_unitsCongruenceSubgroup_modulusFour_iff.mp
    ((mem_unitsCongruenceSubgroup_iff_sub_one_mem_span_four hmin hgen v).mpr hv_mem)).2 w
  have hαw := hα_pos w (mem_sqrt5ModulusFour_infinitePart w)
  rw [map_mul, map_mul, ← RingOfIntegers.coe_eq_algebraMap,
    ← RingOfIntegers.coe_eq_algebraMap] at hαw
  linarith [mul_neg_of_neg_of_pos hw hv_pos]

private theorem idealClass_sq_eq_one_of_congr_one
    {J : integralIdealsPrimeTo (sqrt5ModulusFour (K := K))} {β : 𝓞 K}
    (hJ : (J : Ideal (𝓞 K)) = Ideal.span {β}) (hβ_mem : β - 1 ∈ Ideal.span {(4 : 𝓞 K)}) :
    idealClass (sqrt5ModulusFour (K := K)) J ^ 2 = 1 := by
  rw [← map_pow, idealClass_eq_one_iff_exists_generator]
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hβ_mem
  have hβ_ne : β ≠ 0 := fun h0 ↦
    (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp J.2)).1
      (by rw [hJ, h0, Ideal.span_singleton_eq_bot])
  refine ⟨β ^ 2, ?_, fun w _ ↦ ?_, by rw [SubmonoidClass.coe_pow, hJ, Ideal.span_singleton_pow]⟩
  · rw [sqrt5ModulusFour_finitePart, Ideal.mem_span_singleton]
    exact ⟨q * (β + 1), by linear_combination (β + 1) * hq⟩
  · rw [map_pow, map_pow]
    exact sq_pos_of_ne_zero ((_root_.map_ne_zero (embedding_of_isReal w.2)).mpr
      ((_root_.map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr hβ_ne))

private theorem span_congr_one_generators (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (sqrt5Ideal2 hmin hgen : Ideal (𝓞 K)) = Ideal.span {5 - 4 * θ} ∧
      (sqrt5Ideal3 hmin hgen : Ideal (𝓞 K)) = Ideal.span {-4 * θ - 3} ∧
      (sqrt5Ideal4 hmin hgen : Ideal (𝓞 K)) = Ideal.span {4 * θ + 1} :=
  ⟨by change Ideal.span {3 * θ - 1} = _; rw [Ideal.span_singleton_eq_span_singleton]
      exact ⟨Units.mkOfMulEqOne (θ - 2) (-θ - 1) (by linear_combination -theta_sq_eq hmin), by
        rw [Units.val_mkOfMulEqOne]; linear_combination 3 * theta_sq_eq hmin⟩,
   by change Ideal.span {1 - 2 * θ} = _; rw [Ideal.span_singleton_eq_span_singleton]
      exact ⟨Units.mkOfMulEqOne (2 * θ + 1) (2 * θ - 3)
        (by linear_combination 4 * theta_sq_eq hmin), by
          rw [Units.val_mkOfMulEqOne]; linear_combination -4 * theta_sq_eq hmin⟩,
   by change Ideal.span {3 * θ - 2} = _; rw [Ideal.span_singleton_eq_span_singleton]
      exact ⟨Units.mkOfMulEqOne (θ + 1) (2 - θ) (by linear_combination -theta_sq_eq hmin), by
        rw [Units.val_mkOfMulEqOne]; linear_combination 3 * theta_sq_eq hmin⟩⟩

/-- Each ray class $\mathfrak{A}_1, \dots, \mathfrak{A}_4$ has exponent $2$ in
`RayClassGroup sqrt5ModulusFour`. -/
theorem sqrt5_rayClasses_sq_eq_one (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    sqrt5RayClass1 (K := K) ^ 2 = 1 ∧ sqrt5RayClass2 hmin hgen ^ 2 = 1 ∧
      sqrt5RayClass3 hmin hgen ^ 2 = 1 ∧ sqrt5RayClass4 hmin hgen ^ 2 = 1 := by
  obtain ⟨hs2, hs3, hs4⟩ := span_congr_one_generators hmin hgen
  exact ⟨by rw [sqrt5RayClass1_eq_one, one_pow],
    idealClass_sq_eq_one_of_congr_one hs2 (Ideal.mem_span_singleton.mpr ⟨1 - θ, by ring⟩),
    idealClass_sq_eq_one_of_congr_one hs3 (Ideal.mem_span_singleton.mpr ⟨-θ - 1, by ring⟩),
    idealClass_sq_eq_one_of_congr_one hs4 (Ideal.mem_span_singleton.mpr ⟨θ, by ring⟩)⟩

/-- The four explicit ray classes $\mathfrak{A}_1, \mathfrak{A}_2, \mathfrak{A}_3, \mathfrak{A}_4$
are pairwise distinct. -/
theorem sqrt5_rayClasses_pairwise_distinct (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    sqrt5RayClass1 (K := K) ≠ sqrt5RayClass2 hmin hgen ∧
      sqrt5RayClass1 (K := K) ≠ sqrt5RayClass3 hmin hgen ∧
      sqrt5RayClass1 (K := K) ≠ sqrt5RayClass4 hmin hgen ∧
      sqrt5RayClass2 hmin hgen ≠ sqrt5RayClass3 hmin hgen ∧
      sqrt5RayClass2 hmin hgen ≠ sqrt5RayClass4 hmin hgen ∧
      sqrt5RayClass3 hmin hgen ≠ sqrt5RayClass4 hmin hgen := by
  obtain ⟨hs2, hs3, hs4⟩ := span_congr_one_generators hmin hgen
  obtain ⟨_, hsq2, hsq3, hsq4⟩ := sqrt5_rayClasses_sq_eq_one hmin hgen
  obtain ⟨w₁, w₂, -, -, hw₁, hw₂⟩ := Sqrt5.exists_realPlaces_pos_neg hmin hgen
  have hsq (w : {w : InfinitePlace K // w.IsReal}) :
      embedding_of_isReal w.2 (θ : K) ^ 2 = embedding_of_isReal w.2 (θ : K) + 1 := by
    simpa only [map_pow, map_add, map_one] using
      congrArg (embedding_of_isReal w.2) (coe_theta_sq_eq hmin)
  have hr₁_gt : 5 / 4 < embedding_of_isReal w₁.2 (θ : K) := by
    have : 0 < (4 * embedding_of_isReal w₁.2 (θ : K) - 5) *
      (4 * embedding_of_isReal w₁.2 (θ : K) + 3) := by nlinarith [hsq w₁]
    nlinarith
  have hr₂_gt : -3 / 4 < embedding_of_isReal w₂.2 (θ : K) := by
    nlinarith [hsq w₂, sq_nonneg (2 * embedding_of_isReal w₂.2 (θ : K) + 1)]
  have hr₂_lt : embedding_of_isReal w₂.2 (θ : K) < -1 / 4 := by
    have : 0 < (4 * embedding_of_isReal w₂.2 (θ : K) + 1) *
      (4 * embedding_of_isReal w₂.2 (θ : K) - 5) := by nlinarith [hsq w₂]
    nlinarith
  have hm2 : (5 - 4 * θ : 𝓞 K) - 1 ∈ Ideal.span {(4 : 𝓞 K)} :=
    Ideal.mem_span_singleton.mpr ⟨1 - θ, by ring⟩
  have hm3 : (-4 * θ - 3 : 𝓞 K) - 1 ∈ Ideal.span {(4 : 𝓞 K)} :=
    Ideal.mem_span_singleton.mpr ⟨-θ - 1, by ring⟩
  have hm4 : (4 * θ + 1 : 𝓞 K) - 1 ∈ Ideal.span {(4 : 𝓞 K)} :=
    Ideal.mem_span_singleton.mpr ⟨θ, by ring⟩
  have hmul_mem {x y : 𝓞 K} (hx : x - 1 ∈ Ideal.span {(4 : 𝓞 K)})
      (hy : y - 1 ∈ Ideal.span {(4 : 𝓞 K)}) : x * y - 1 ∈ Ideal.span {(4 : 𝓞 K)} := by
    convert Ideal.add_mem _ (Ideal.mul_mem_right y _ hx) hy using 1; ring
  have hmul_span {I J : integralIdealsPrimeTo (sqrt5ModulusFour (K := K))} {x y : 𝓞 K}
      (hI : (I : Ideal (𝓞 K)) = Ideal.span {x}) (hJ : (J : Ideal (𝓞 K)) = Ideal.span {y}) :
      ((I * J : integralIdealsPrimeTo (sqrt5ModulusFour (K := K))) : Ideal (𝓞 K)) =
        Ideal.span {x * y} := by
    rw [Submonoid.coe_mul, hI, hJ, Ideal.span_singleton_mul_span_singleton]
  exact ⟨fun h ↦ idealClass_ne_one_of_congr_one_neg hmin hgen hs2 hm2 (w := w₁)
      (by push_cast; simp only [map_sub, map_mul, map_ofNat]; linarith)
      (by change sqrt5RayClass2 hmin hgen = 1; rw [← h, sqrt5RayClass1_eq_one]),
    fun h ↦ idealClass_ne_one_of_congr_one_neg hmin hgen hs3 hm3 (w := w₁)
      (by push_cast; simp only [map_sub, map_neg, map_mul, map_ofNat]; linarith)
      (by change sqrt5RayClass3 hmin hgen = 1; rw [← h, sqrt5RayClass1_eq_one]),
    fun h ↦ idealClass_ne_one_of_congr_one_neg hmin hgen hs4 hm4 (w := w₂)
      (by push_cast; simp only [map_add, map_mul, map_ofNat, map_one]; linarith)
      (by change sqrt5RayClass4 hmin hgen = 1; rw [← h, sqrt5RayClass1_eq_one]),
    fun h ↦ idealClass_ne_one_of_congr_one_neg hmin hgen (hmul_span hs2 hs3) (hmul_mem hm2 hm3)
      (w := w₂) (by push_cast; simp only [map_mul, map_sub, map_neg, map_ofNat]; nlinarith)
      (by rw [map_mul]; change sqrt5RayClass2 hmin hgen * sqrt5RayClass3 hmin hgen = 1
          rw [h, ← sq, hsq3]),
    fun h ↦ idealClass_ne_one_of_congr_one_neg hmin hgen (hmul_span hs2 hs4) (hmul_mem hm2 hm4)
      (w := w₁)
      (by push_cast; simp only [map_mul, map_sub, map_add, map_ofNat, map_one]; nlinarith)
      (by rw [map_mul]; change sqrt5RayClass2 hmin hgen * sqrt5RayClass4 hmin hgen = 1
          rw [h, ← sq, hsq4]),
    fun h ↦ idealClass_ne_one_of_congr_one_neg hmin hgen (hmul_span hs3 hs4) (hmul_mem hm3 hm4)
      (w := w₁) (by
        push_cast; simp only [map_mul, map_sub, map_neg, map_add, map_ofNat, map_one]; nlinarith)
      (by rw [map_mul]; change sqrt5RayClass3 hmin hgen * sqrt5RayClass4 hmin hgen = 1
          rw [h, ← sq, hsq4])⟩

/-- The four ray classes $\mathfrak{A}_1, \dots, \mathfrak{A}_4$ exhaust
`RayClassGroup sqrt5ModulusFour`. -/
theorem sqrt5_rayClassGroup_univ (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (Set.univ : Set (RayClassGroup (sqrt5ModulusFour (K := K)))) =
      {sqrt5RayClass1 (K := K), sqrt5RayClass2 hmin hgen,
        sqrt5RayClass3 hmin hgen, sqrt5RayClass4 hmin hgen} := by
  classical
  let _ : Fintype (RayClassGroup (sqrt5ModulusFour (K := K))) := Fintype.ofFinite _
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := sqrt5_rayClasses_pairwise_distinct hmin hgen
  have hfin : (Finset.univ : Finset (RayClassGroup (sqrt5ModulusFour (K := K)))) =
      {sqrt5RayClass1 (K := K), sqrt5RayClass2 hmin hgen,
        sqrt5RayClass3 hmin hgen, sqrt5RayClass4 hmin hgen} := by
    symm; refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton,
      ← Nat.card_eq_fintype_card, ← rayClassNumber_def]
    exact (sqrt5_rayClassNumber_modulusFour hmin hgen).symm
  simpa using congrArg (fun s : Finset (RayClassGroup (sqrt5ModulusFour (K := K))) ↦
    (s : Set (RayClassGroup (sqrt5ModulusFour (K := K))))) hfin

/-- Every element of `RayClassGroup sqrt5ModulusFour` equals one of
$\mathfrak{A}_1, \dots, \mathfrak{A}_4$. -/
theorem sqrt5_rayClassGroup_eq_or (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (𝔄 : RayClassGroup (sqrt5ModulusFour (K := K))) :
    𝔄 = sqrt5RayClass1 (K := K) ∨ 𝔄 = sqrt5RayClass2 hmin hgen ∨
      𝔄 = sqrt5RayClass3 hmin hgen ∨ 𝔄 = sqrt5RayClass4 hmin hgen := by
  have hmem : 𝔄 ∈ (Set.univ : Set (RayClassGroup (sqrt5ModulusFour (K := K)))) :=
    Set.mem_univ 𝔄
  rw [sqrt5_rayClassGroup_univ hmin hgen] at hmem; simpa using hmem

private theorem adjoin_one_sub_theta_eq_top (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Algebra.adjoin ℚ {1 - (θ : K)} = ⊤ := by
  have hmem : (θ : K) ∈ Algebra.adjoin ℚ {1 - (θ : K)} := by
    simpa using sub_mem (one_mem (Algebra.adjoin ℚ {1 - (θ : K)}))
      (Algebra.self_mem_adjoin_singleton ℚ (1 - (θ : K)))
  exact le_antisymm le_top (hgen ▸ Algebra.adjoin_le (Set.singleton_subset_iff.mpr hmem))

/-- The nontrivial Galois automorphism $\sigma \in \mathrm{Gal}(K/\mathbb{Q})$ sending
$\theta \mapsto 1 - \theta$. -/
noncomputable def sqrt5Conj (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : K ≃ₐ[ℚ] K :=
  let ϑ : IntegralPrimitiveElement K := ⟨θ, hgen⟩
  let pb' : PowerBasis ℚ K := PowerBasis.ofAdjoinEqTop'
    (isIntegral_one.sub θ.isIntegral_coe.tower_top) (adjoin_one_sub_theta_eq_top hgen)
  ϑ.powerBasis.equivOfMinpoly pb' (by
    rw [IntegralPrimitiveElement.powerBasis_gen ϑ,
      PowerBasis.ofAdjoinEqTop'_gen _ (adjoin_one_sub_theta_eq_top hgen),
      RingOfIntegers.minpoly_rat_coe, hmin,
      show (X ^ 2 - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ) = (X ^ 2 - X - 1 : ℚ[X]) by
        simp [Polynomial.map_sub, Polynomial.map_pow]]
    refine minpoly.eq_of_irreducible_of_monic irreducible_goldenRatioPoly_rat ?_ (by monicity!)
    simp only [map_sub, map_pow, aeval_X, map_one]; linear_combination coe_theta_sq_eq hmin)

/-- `sqrt5Conj` sends `(θ : K)` to `1 - (θ : K)`. -/
@[simp] theorem sqrt5Conj_coe_gen (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : sqrt5Conj hmin hgen (θ : K) = 1 - (θ : K) := by
  let ϑ : IntegralPrimitiveElement K := ⟨θ, hgen⟩
  rw [sqrt5Conj]; nth_rw 1 [← IntegralPrimitiveElement.powerBasis_gen ϑ]
  rw [PowerBasis.equivOfMinpoly_gen, PowerBasis.ofAdjoinEqTop'_gen]

/-- `sqrt5Conj` is nontrivial (`sqrt5Conj ≠ 1`). -/
theorem sqrt5Conj_ne_one (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : sqrt5Conj hmin hgen ≠ 1 := by
  intro h; have hθ := DFunLike.congr_fun h (θ : K)
  rw [sqrt5Conj_coe_gen, AlgEquiv.one_apply] at hθ
  have h2 : (θ : K) = 1 / 2 := by linear_combination -hθ / 2
  have hsq := coe_theta_sq_eq hmin; rw [h2] at hsq; norm_num at hsq

/-- `RingOfIntegers.mapAlgEquiv (sqrt5Conj hmin hgen)` sends $\theta$ to $1 - \theta$. -/
@[simp] theorem mapAlgEquiv_sqrt5Conj_gen (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    RingOfIntegers.mapAlgEquiv (sqrt5Conj hmin hgen) θ = 1 - θ := by
  apply RingOfIntegers.coe_injective
  change sqrt5Conj hmin hgen (θ : K) = ((1 - θ : 𝓞 K) : K); rw [sqrt5Conj_coe_gen]; push_cast; rfl

/-- The modulus $\mathfrak{m} = \langle 4 \rangle \infty_1 \infty_2$ is stabilized by `sqrt5Conj`.
-/
theorem sqrt5_modulusStabilizedBy_modulusFour (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ModulusStabilizedBy (sqrt5Conj hmin hgen) (sqrt5ModulusFour (K := K)) :=
  modulusStabilizedBy_of_span_natCast (sqrt5Conj hmin hgen) sqrt5ModulusFour_finitePart
    mem_sqrt5ModulusFour_infinitePart

/-- The Galois action of `sqrt5Conj` on $\mathrm{Cl}_K^{\mathfrak{m}}$ maps $\mathfrak{A}_2$ to
$\mathfrak{A}_4$. -/
theorem sqrt5_rayClassGroupAut_A2 (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    rayClassGroupAut (sqrt5Conj hmin hgen) (sqrt5_modulusStabilizedBy_modulusFour hmin hgen)
        (sqrt5RayClass2 hmin hgen) = sqrt5RayClass4 hmin hgen := by
  rw [sqrt5RayClass2, rayClassGroupAut_idealClass]
  refine (sqrt5RayClass4_eq_idealClass hmin hgen ?_).symm
  rw [coe_integralIdealsPrimeToAut_apply, show (sqrt5Ideal2 hmin hgen : Ideal (𝓞 K)) =
    Ideal.span {3 * θ - 1} from rfl, Ideal.map_span, Set.image_singleton]
  have himg : (RingOfIntegers.mapAlgEquiv (sqrt5Conj hmin hgen)).toRingHom (3 * θ - 1) =
      -(3 * θ - 2) := by
    change RingOfIntegers.mapAlgEquiv (sqrt5Conj hmin hgen) (3 * θ - 1) = -(3 * θ - 2)
    simp only [map_sub, map_mul, map_ofNat, map_one, mapAlgEquiv_sqrt5Conj_gen]; ring
  rw [himg, Ideal.span_singleton_neg]

/-- Galois symmetry of $k$-free ideal counting in $\mathbb{Q}(\sqrt{5})$ modulo
`sqrt5ModulusFour`: for every $k \in \mathbb{N}$ and $X \in \mathbb{R}$,
$Q_K^k(X; \mathfrak{A}_2) = Q_K^k(X; \mathfrak{A}_4)$. -/
theorem sqrt5_kFreeRayClassCount_A2_eq_A4 (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (k : ℕ) (X : ℝ) :
    kFreeRayClassCount (sqrt5ModulusFour (K := K)) k X (sqrt5RayClass2 hmin hgen) =
      kFreeRayClassCount (sqrt5ModulusFour (K := K)) k X (sqrt5RayClass4 hmin hgen) :=
  kFreeRayClassCount_eq_of_rayClassGroupAut_eq (sqrt5Conj hmin hgen)
    (sqrt5_modulusStabilizedBy_modulusFour hmin hgen) (sqrt5_rayClassGroupAut_A2 hmin hgen) k X

end Sqrt5Arithmetic

/-! ### 5. Concrete Instantiation on `RatAdjoinGoldenRatio` -/

/-- Concrete instantiation on `RatAdjoinGoldenRatio`: $h_K^{\mathfrak{m}} = 4$ and
$Q_K^k(X; \mathfrak{A}_2) = Q_K^k(X; \mathfrak{A}_4)$ for all $k$ and $X$. -/
theorem ratAdjoinGoldenRatio_kFreeRayClassCount_A2_eq_A4 (k : ℕ) (X : ℝ) :
    rayClassNumber (sqrt5ModulusFour (K := RatAdjoinGoldenRatio)) = 4 ∧
      kFreeRayClassCount (sqrt5ModulusFour (K := RatAdjoinGoldenRatio)) k X
        (sqrt5RayClass2 minpoly_goldenRatioInt adjoin_goldenRatioInt) =
      kFreeRayClassCount (sqrt5ModulusFour (K := RatAdjoinGoldenRatio)) k X
        (sqrt5RayClass4 minpoly_goldenRatioInt adjoin_goldenRatioInt) :=
  ⟨sqrt5_rayClassNumber_modulusFour minpoly_goldenRatioInt adjoin_goldenRatioInt,
    sqrt5_kFreeRayClassCount_A2_eq_A4 minpoly_goldenRatioInt adjoin_goldenRatioInt k X⟩

end Papers.arxiv_2608_13509

end

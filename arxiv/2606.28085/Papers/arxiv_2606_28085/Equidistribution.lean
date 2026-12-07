module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwesh Ray, Mishty Ray, "Average
   divisibility in character tables of $\mathrm{GL}_2(\mathbb{F}_q)$", arXiv:2606.28085 (v1),
   https://arxiv.org/abs/2606.28085v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.GroupAction.Basic
public import Papers.arxiv_2606_28085.CharacterValues
public import Papers.arxiv_2606_28085.WeylCriterion
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Dual
import TauCeti.RepresentationTheory.CharacterTable.GL2.ClassFunction
import TauCeti.RepresentationTheory.CharacterTable.GL2.PrincipalSeries.Twist
import TauCeti.RepresentationTheory.Irreducible

/-!
# Angular Equidistribution of Nonzero Character Values of $\mathrm{GL}_2(\mathbb{F}_q)$

This file formalizes under standard Lean axioms the determinant-twisting action on irreducible
representations of $\mathrm{GL}_2(\mathbb{F}_q)$, the cuspidal parameter-twisting isomorphism, the
linear upper bound on the exceptional subset $\mathcal{B}_q$, the cubic upper bound on unit-phase
character sums via character orthogonality, and the equidistribution of arguments of nonzero
character values in $[0, 2\pi]$ as $q \to \infty$ over odd prime powers.

## Main declarations

* `weyl_criterion_oddPrimePow`, `weyl_criterion_oddPrimePow_Ico`: multiset Weyl equidistribution
  specialized to `OddPrimePow` along `Filter.atTop`.
* `conjClassDet`, `conjClassTrace`, `natCard_conjClasses_trace_det_eq_le`: determinant, trace, and
  fiber bound `#≤ 2` on `ConjClasses (GL (Fin 2) F)`.
* `simple_tensor_GL2Linear`, `detTwistSimpleClass`, `instMulActionDetTwist`,
  `simpleClassChar_smul`, `unitPhase_simpleClassChar_smul_zpow`: determinant-twisting action on
  `TauCeti.SimpleFDRepClasses ℂ (GL (Fin 2) F)`.
* `regular_mul_comp_normUnits`, `nonempty_iso_GL2Cuspidal_tensor_GL2Linear`,
  `nonempty_iso_GL2Cuspidal_tensor_GL2Linear_unitsMap_norm`, `smul_mk_GL2Cuspidal`: cuspidal
  twisting $\pi_\theta \otimes (\eta \circ \det) \simeq \pi_{\theta \cdot (\eta \circ N_{E/F})}$.
* `gl2CharacterParamEquivSimpleFDRepClasses`, `badIrrepSet`, `natCard_badIrrepSet_le`,
  `badIrrepSet_isUniformBigO`, `badIrrepSet_isBigO_atTop`: exceptional set $\mathcal{B}_q$ and
  $|\mathcal{B}_q| \le 4(q - 1) = O(q)$.
* `weylCharSum`, `sQ`, `norm_sum_compl_badIrrepSet_le`, `sQ_le_two_mul_abs_mul_cube`,
  `sQ_le_six_mul_abs_mul_cube`, `exists_pos_forall_sQ_le`: $S_q(n) \le C_0 |n| q^3$ for $n \neq 0$.
* `nonzeroCharArgMultiset`, `tendsto_weylCharSum_div_mZeroPrime`, `tendsto_pArg_Icc`,
  `tendsto_pArg_Ico`: equidistribution $\lim_{q \to \infty} P_q(I) = (b - a) / (2\pi)$.

## Source correspondence

* Section 1, Theorem 1.2 (`\label{thm:argument-equidistribution}`,
  `v3.tex`, lines 270–292, `arXiv:2606.28085v1`):
  `tendsto_pArg_Icc`, `tendsto_pArg_Ico`.
* Section 5, Proposition 5.1 (`\label{prop:weyl-criterion}`, lines 1309–1402):
  `weyl_criterion_oddPrimePow`, `weyl_criterion_oddPrimePow_Ico`.
* Section 5, Lemma 5.2 (`\label{lem:twisting-cuspidal-parameters}`, lines 1403–1520):
  `instMulActionDetTwist`, `nonempty_iso_GL2Cuspidal_tensor_GL2Linear`,
  `nonempty_iso_GL2Cuspidal_tensor_GL2Linear_unitsMap_norm`.
* Section 5, Lemma 5.3 (`\label{mainlemmalastsection}`, lines 1522–1602): `badIrrepSet`,
  `mem_badIrrepSet_gl2CharacterParam_iff`, `natCard_badIrrepSet_le`, `badIrrepSet_isUniformBigO`.
* Section 5, Proof of Theorem 1.2 (`\label{Weyllimit}`–`\label{orthrelns}`, lines 1604–1708):
  `unitPhase_simpleClassChar_smul_zpow`, `natCard_conjClasses_trace_det_eq_le`,
  `norm_sum_compl_badIrrepSet_le`, `sQ_le_six_mul_abs_mul_cube`,
  `tendsto_weylCharSum_div_mZeroPrime`, `tendsto_pArg_Icc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_28085

open scoped BigOperators Polynomial
open CategoryTheory CategoryTheory.MonoidalCategory Polynomial

/-! ### Multiset Weyl criterion specialized to odd prime powers -/

/-- Multiset Weyl equidistribution criterion on $[0, 2\pi]$ for closed intervals $[a, b]$. -/
theorem weyl_criterion_oddPrimePow {A : OddPrimePow → Multiset ℝ} (hne : ∀ q, A q ≠ 0)
    (hsupp : ∀ q θ, θ ∈ A q → θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (hweyl : ∀ n : ℤ, n ≠ 0 →
      Filter.Tendsto (fun q : OddPrimePow ↦ multisetExpAvg (A q) n) Filter.atTop (nhds 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Real.pi) :
    Filter.Tendsto (fun q : OddPrimePow ↦ multisetProportion (A q) (Set.Icc a b))
      Filter.atTop (nhds ((b - a) / (2 * Real.pi))) :=
  tendsto_multisetProportion_Icc_of_tendsto_multisetExpAvg hne hsupp hweyl ha hab hb

/-- Multiset Weyl equidistribution criterion on $[0, 2\pi]$ for half-open intervals $[a, b)$. -/
theorem weyl_criterion_oddPrimePow_Ico {A : OddPrimePow → Multiset ℝ} (hne : ∀ q, A q ≠ 0)
    (hsupp : ∀ q θ, θ ∈ A q → θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (hweyl : ∀ n : ℤ, n ≠ 0 →
      Filter.Tendsto (fun q : OddPrimePow ↦ multisetExpAvg (A q) n) Filter.atTop (nhds 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Real.pi) :
    Filter.Tendsto (fun q : OddPrimePow ↦ multisetProportion (A q) (Set.Ico a b))
      Filter.atTop (nhds ((b - a) / (2 * Real.pi))) :=
  tendsto_multisetProportion_Ico_of_tendsto_multisetExpAvg hne hsupp hweyl ha hab hb

/-! ### Conjugacy-class determinant, trace, and fiber cardinality in $\mathrm{GL}_2(F)$ -/

local notation "GL2" => Matrix.GeneralLinearGroup (Fin 2)

/-- The determinant $\det C \in F^\times$ of a conjugacy class $C$ in $\mathrm{GL}_2(F)$. -/
def conjClassDet {F : Type*} [CommRing F] (C : ConjClasses (GL2 F)) : Fˣ :=
  Quotient.lift Matrix.GeneralLinearGroup.det
    (fun _ _ h => isConj_iff_eq.mp (Matrix.GeneralLinearGroup.det.map_isConj h)) C

/-- Unfolding characterization of `conjClassDet`. -/
theorem conjClassDet_def {F : Type*} [CommRing F] (C : ConjClasses (GL2 F)) :
    conjClassDet C = Quotient.lift Matrix.GeneralLinearGroup.det
      (fun _ _ h => isConj_iff_eq.mp (Matrix.GeneralLinearGroup.det.map_isConj h)) C := (rfl)

/-- Evaluating `conjClassDet` on `ConjClasses.mk g` returns `Matrix.GeneralLinearGroup.det g`. -/
@[simp] theorem conjClassDet_mk {F : Type*} [CommRing F] (g : GL2 F) :
    conjClassDet (ConjClasses.mk g) = Matrix.GeneralLinearGroup.det g := (rfl)

/-- The matrix trace $\mathrm{tr}(C) \in F$ of a conjugacy class $C$ in $\mathrm{GL}_2(F)$. -/
def conjClassTrace {F : Type*} [CommRing F] (C : ConjClasses (GL2 F)) : F :=
  Quotient.lift (fun g : GL2 F => (g : Matrix (Fin 2) (Fin 2) F).trace)
    (fun _ _ h => TauCeti.trace_val_eq_of_isConj h) C

/-- Unfolding characterization of `conjClassTrace`. -/
theorem conjClassTrace_def {F : Type*} [CommRing F] (C : ConjClasses (GL2 F)) :
    conjClassTrace C = Quotient.lift (fun g : GL2 F => (g : Matrix (Fin 2) (Fin 2) F).trace)
      (fun _ _ h => TauCeti.trace_val_eq_of_isConj h) C := (rfl)

/-- Evaluating `conjClassTrace` on `ConjClasses.mk g` returns the matrix trace of `g`. -/
@[simp] theorem conjClassTrace_mk {F : Type*} [CommRing F] (g : GL2 F) :
    conjClassTrace (ConjClasses.mk g) = (g : Matrix (Fin 2) (Fin 2) F).trace := (rfl)

/-- Over any field $F$, at most two conjugacy classes in $\mathrm{GL}_2(F)$ share a given trace
$t \in F$ and determinant $d \in F^\times$. -/
theorem natCard_conjClasses_trace_det_eq_le {F : Type*} [Field F] (t : F) (d : Fˣ) :
    Nat.card {C : ConjClasses (GL2 F) // conjClassTrace C = t ∧ conjClassDet C = d} ≤ 2 := by
  let tag : {C : ConjClasses (GL2 F) // conjClassTrace C = t ∧ conjClassDet C = d} → Bool :=
    fun C => match TauCeti.conjClassesGLFinTwoEquiv.symm C.1 with
      | Sum.inl _ => false | Sum.inr _ => true
  have hscal {C : ConjClasses (GL2 F)} (hC : conjClassTrace C = t ∧ conjClassDet C = d)
      {a : Fˣ} (ha : C = TauCeti.conjClassesGLFinTwoEquiv (Sum.inl a)) :
      2 * (a : F) = t ∧ (a : F) ^ 2 = (d : F) := by
    have h1 := hC.1; have h2 := congrArg Units.val hC.2
    rw [ha, TauCeti.conjClassesGLFinTwoEquiv_apply, TauCeti.conjRepGLFinTwo_inl, conjClassTrace_mk,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace_fin_two, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← two_mul] at h1
    rw [ha, TauCeti.conjClassesGLFinTwoEquiv_apply, TauCeti.conjRepGLFinTwo_inl, conjClassDet_mk,
      Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, Units.val_pow_eq_pow_val] at h2
    exact ⟨h1, h2⟩
  have hcomp {C : ConjClasses (GL2 F)} (hC : conjClassTrace C = t ∧ conjClassDet C = d)
      {t' : F} {d' : Fˣ} (hc : C = TauCeti.conjClassesGLFinTwoEquiv (Sum.inr (t', d'))) :
      t' = t ∧ d' = d := by
    have h1 := hC.1; have h2 := hC.2
    rw [hc, TauCeti.conjClassesGLFinTwoEquiv_apply, TauCeti.conjRepGLFinTwo_inr, conjClassTrace_mk,
      TauCeti.coe_companionGL, TauCeti.trace_companionFinTwo] at h1
    rw [hc, TauCeti.conjClassesGLFinTwoEquiv_apply, TauCeti.conjRepGLFinTwo_inr, conjClassDet_mk,
      TauCeti.det_companionGL] at h2
    exact ⟨h1, h2⟩
  have htag : Function.Injective tag := fun C₁ C₂ hEq => by
    dsimp only [tag] at hEq
    apply Subtype.ext; apply TauCeti.conjClassesGLFinTwoEquiv.symm.injective
    generalize hx₁ : TauCeti.conjClassesGLFinTwoEquiv.symm C₁.1 = x₁ at *
    generalize hx₂ : TauCeti.conjClassesGLFinTwoEquiv.symm C₂.1 = x₂ at *
    have hC₁ := (TauCeti.conjClassesGLFinTwoEquiv.eq_symm_apply.mp hx₁.symm).symm
    have hC₂ := (TauCeti.conjClassesGLFinTwoEquiv.eq_symm_apply.mp hx₂.symm).symm
    rcases x₁ with a₁ | ⟨t₁, d₁⟩ <;> rcases x₂ with a₂ | ⟨t₂, d₂⟩
    · obtain ⟨htr₁, hdet₁⟩ := hscal C₁.2 hC₁; obtain ⟨htr₂, hdet₂⟩ := hscal C₂.2 hC₂
      have hsq : ((a₁ : F) - (a₂ : F)) ^ 2 = 0 := by
        linear_combination (hdet₁.trans hdet₂.symm) - (a₂ : F) * (htr₁.trans htr₂.symm)
      exact congrArg Sum.inl (Units.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
    · cases hEq
    · cases hEq
    · obtain ⟨rfl, rfl⟩ := hcomp C₁.2 hC₁; obtain ⟨rfl, rfl⟩ := hcomp C₂.2 hC₂; rfl
  exact (Nat.card_le_card_of_injective tag htag).trans_eq (by simp)

/-! ### Determinant-twisting action on $\mathrm{Irr}(\mathrm{GL}_2(F))$ -/

/-- Tensoring a simple complex representation of $\mathrm{GL}_2(F)$ by `TauCeti.GL2Linear F η`
preserves simplicity. -/
theorem simple_tensor_GL2Linear {F : Type} [Field F] [Finite F]
    (X : FDRep ℂ (GL2 F)) [Simple X] (η : Fˣ →* ℂˣ) : Simple (X ⊗ TauCeti.GL2Linear F η) := by
  classical
  let _ : Fintype (GL2 F) := Fintype.ofFinite _
  apply (FDRep.simple_iff_char_is_norm_one (X ⊗ TauCeti.GL2Linear F η)).mpr
  have hX := (FDRep.simple_iff_char_is_norm_one X).mp inferInstance
  refine (Finset.sum_congr rfl fun g _ => ?_).trans hX
  rw [congrFun (FDRep.char_tensor X (TauCeti.GL2Linear F η)) g,
    congrFun (FDRep.char_tensor X (TauCeti.GL2Linear F η)) g⁻¹,
    Pi.mul_apply, Pi.mul_apply, TauCeti.character_GL2Linear, TauCeti.character_GL2Linear,
    map_inv, map_inv, Units.val_inv_eq_inv_val]
  have hne : (η (Matrix.GeneralLinearGroup.det g) : ℂ) ≠ 0 := Units.ne_zero _
  calc
    (X.character g * (η (Matrix.GeneralLinearGroup.det g) : ℂ)) *
        (X.character g⁻¹ * (η (Matrix.GeneralLinearGroup.det g) : ℂ)⁻¹)
      = X.character g * X.character g⁻¹ * ((η (Matrix.GeneralLinearGroup.det g) : ℂ) *
          (η (Matrix.GeneralLinearGroup.det g) : ℂ)⁻¹) := by ring
    _ = X.character g * X.character g⁻¹ := by rw [mul_inv_cancel₀ hne, mul_one]

scoped instance instSimpleTensorGL2Linear {F : Type} [Field F] [Finite F]
    (X : FDRep ℂ (GL2 F)) [Simple X] (η : Fˣ →* ℂˣ) : Simple (X ⊗ TauCeti.GL2Linear F η) :=
  simple_tensor_GL2Linear X η

/-- Every one-dimensional determinant representation `TauCeti.GL2Linear F α` is simple. -/
theorem simple_GL2Linear {F : Type} [CommRing F] (α : Fˣ →* ℂˣ) : Simple (TauCeti.GL2Linear F α) :=
  (FDRep.simple_iff_isIrreducible _).mpr
    (Representation.isIrreducible_of_finrank_eq_one _ (TauCeti.finrank_GL2Linear α))

scoped instance instSimpleGL2Linear {F : Type} [CommRing F] (α : Fˣ →* ℂˣ) :
    Simple (TauCeti.GL2Linear F α) := simple_GL2Linear α

scoped instance instSimpleGL2SteinbergTwist {F : Type} [Field F] [Fintype F] (α : Fˣ →* ℂˣ) :
    Simple (TauCeti.GL2SteinbergTwist F α) := TauCeti.simple_GL2SteinbergTwist F α

scoped instance instSimpleGL2Cuspidal {F : Type} [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (θ : Eˣ →* ℂˣ)
    (hθ : θ.comp (powMonoidHom (Fintype.card F)) ≠ θ) : Simple (TauCeti.GL2Cuspidal θ hθ) :=
  TauCeti.simple_GL2Cuspidal θ hθ

/-- Twisting `π : TauCeti.SimpleFDRepClasses ℂ (GL (Fin 2) F)` by `η : Fˣ →* ℂˣ`. -/
noncomputable def detTwistSimpleClass {F : Type} [Field F] [Finite F] (η : Fˣ →* ℂˣ)
    (π : TauCeti.SimpleFDRepClasses ℂ (GL2 F)) : TauCeti.SimpleFDRepClasses ℂ (GL2 F) :=
  TauCeti.SimpleFDRepClasses.lift
    (fun X _ => TauCeti.SimpleFDRepClasses.mk (X ⊗ TauCeti.GL2Linear F η))
    (fun X Y _ _ ⟨e⟩ => (TauCeti.SimpleFDRepClasses.mk_eq_mk_iff _ _).mpr
      (FDRep.nonempty_iso_of_character_eq _ _ (by
        rw [FDRep.char_tensor, FDRep.char_tensor, FDRep.char_iso e]))) π

/-- Unfolding characterization of `detTwistSimpleClass`. -/
theorem detTwistSimpleClass_def {F : Type} [Field F] [Finite F] (η : Fˣ →* ℂˣ)
    (π : TauCeti.SimpleFDRepClasses ℂ (GL2 F)) :
    detTwistSimpleClass η π = TauCeti.SimpleFDRepClasses.lift
      (fun X _ => TauCeti.SimpleFDRepClasses.mk (X ⊗ TauCeti.GL2Linear F η))
      (fun X Y _ _ ⟨e⟩ => (TauCeti.SimpleFDRepClasses.mk_eq_mk_iff _ _).mpr
        (FDRep.nonempty_iso_of_character_eq _ _ (by
          rw [FDRep.char_tensor, FDRep.char_tensor, FDRep.char_iso e]))) π := (rfl)

/-- Evaluating `detTwistSimpleClass` on `SimpleFDRepClasses.mk X`. -/
@[simp] theorem detTwistSimpleClass_mk {F : Type} [Field F] [Finite F] (η : Fˣ →* ℂˣ)
    (X : FDRep ℂ (GL2 F)) [Simple X] :
    detTwistSimpleClass η (TauCeti.SimpleFDRepClasses.mk X) =
      TauCeti.SimpleFDRepClasses.mk (X ⊗ TauCeti.GL2Linear F η) := by
  rw [detTwistSimpleClass_def, TauCeti.SimpleFDRepClasses.lift_mk]

/-- Multiplicative group action of `Fˣ →* ℂˣ` on `SimpleFDRepClasses` by `π ↦ π ⊗ (η ∘ det)`. -/
noncomputable scoped instance instMulActionDetTwist (F : Type) [Field F] [Finite F] :
    MulAction (Fˣ →* ℂˣ) (TauCeti.SimpleFDRepClasses ℂ (GL2 F)) where
  smul := detTwistSimpleClass
  one_smul π := by
    induction π using TauCeti.SimpleFDRepClasses.ind with | h X hX =>
      change detTwistSimpleClass 1 (TauCeti.SimpleFDRepClasses.mk X) = _
      rw [detTwistSimpleClass_mk, TauCeti.SimpleFDRepClasses.mk_eq_mk_iff]
      refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun g => ?_)
      rw [congrFun (FDRep.char_tensor X (TauCeti.GL2Linear F 1)) g, Pi.mul_apply,
        TauCeti.character_GL2Linear, MonoidHom.one_apply, Units.val_one, mul_one]
  mul_smul η₁ η₂ π := by
    induction π using TauCeti.SimpleFDRepClasses.ind with | h X hX =>
      change detTwistSimpleClass (η₁ * η₂) (TauCeti.SimpleFDRepClasses.mk X) =
        detTwistSimpleClass η₁ (detTwistSimpleClass η₂ (TauCeti.SimpleFDRepClasses.mk X))
      rw [detTwistSimpleClass_mk, detTwistSimpleClass_mk, detTwistSimpleClass_mk,
        TauCeti.SimpleFDRepClasses.mk_eq_mk_iff]
      refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun g => ?_)
      simp only [FDRep.char_tensor, Pi.mul_apply, TauCeti.character_GL2Linear,
        MonoidHom.mul_apply, Units.val_mul]; ring

/-- Scalar multiplication `η • π` agrees with `detTwistSimpleClass η π`. -/
theorem smul_simpleFDRepClasses_eq_detTwistSimpleClass {F : Type} [Field F] [Finite F]
    (η : Fˣ →* ℂˣ) (π : TauCeti.SimpleFDRepClasses ℂ (GL2 F)) :
    η • π = detTwistSimpleClass η π := (rfl)

/-- Acting by `η : Fˣ →* ℂˣ` on `SimpleFDRepClasses.mk X` produces `[X ⊗ TauCeti.GL2Linear F η]`. -/
@[scoped simp] theorem smul_simpleFDRepClasses_mk {F : Type} [Field F] [Finite F] (η : Fˣ →* ℂˣ)
    (X : FDRep ℂ (GL2 F)) [Simple X] :
    η • TauCeti.SimpleFDRepClasses.mk X =
      TauCeti.SimpleFDRepClasses.mk (X ⊗ TauCeti.GL2Linear F η) := detTwistSimpleClass_mk η X

/-- Character-twisting identity: $\chi_{\eta(\pi)}(C) = \eta(\det C) \chi_\pi(C)$. -/
@[simp] theorem simpleClassChar_smul {F : Type} [Field F] [Finite F] (η : Fˣ →* ℂˣ)
    (π : TauCeti.SimpleFDRepClasses ℂ (GL2 F)) (C : ConjClasses (GL2 F)) :
    simpleClassChar (η • π) C = (η (conjClassDet C) : ℂ) * simpleClassChar π C := by
  induction π using TauCeti.SimpleFDRepClasses.ind with | h X hX =>
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    rw [smul_simpleFDRepClasses_mk, simpleClassChar_mk, simpleClassChar_mk, conjClassDet_mk,
      congrFun (FDRep.char_tensor X (TauCeti.GL2Linear F η)) g, Pi.mul_apply,
      TauCeti.character_GL2Linear, mul_comm]

/-- Unit-phase twisting identity: $u(\chi_{\eta(\pi)}(C))^n = \eta(\det C)^n u(\chi_\pi(C))^n$. -/
theorem unitPhase_simpleClassChar_smul_zpow {F : Type} [Field F] [Finite F] (η : Fˣ →* ℂˣ)
    (π : TauCeti.SimpleFDRepClasses ℂ (GL2 F)) (C : ConjClasses (GL2 F)) (n : ℤ) :
    unitPhase (simpleClassChar (η • π) C) ^ n =
      (η (conjClassDet C) : ℂ) ^ n * unitPhase (simpleClassChar π C) ^ n := by
  rw [simpleClassChar_smul, unitPhase_char_mul_zpow]

/-! ### Twisting cuspidal and principal-series parameters -/

/-- Pullback of `η : Fˣ →* ℂˣ` along `normUnits F` is invariant under the `|F|`-th power map. -/
theorem comp_normUnits_comp_powMonoidHom {F : Type*} [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (η : Fˣ →* ℂˣ) :
    (η.comp (TauCeti.Algebra.normUnits F : Eˣ →* Fˣ)).comp (powMonoidHom (Fintype.card F)) =
      η.comp (TauCeti.Algebra.normUnits F : Eˣ →* Fˣ) := by
  ext α; simp only [MonoidHom.comp_apply, powMonoidHom_apply, normUnits_pow_card]

/-- Multiplying a regular character `θ : Eˣ →* ℂˣ` by `η ∘ N_{E/F}` preserves regularity. -/
theorem regular_mul_comp_normUnits {F : Type*} [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {θ : Eˣ →* ℂˣ} (hθ : θ.comp (powMonoidHom (Fintype.card F)) ≠ θ) (η : Fˣ →* ℂˣ) :
    (θ * η.comp (TauCeti.Algebra.normUnits F)).comp (powMonoidHom (Fintype.card F)) ≠
      θ * η.comp (TauCeti.Algebra.normUnits F) := by
  intro heq
  have hmul : (θ * η.comp (TauCeti.Algebra.normUnits F)).comp (powMonoidHom (Fintype.card F)) =
      θ.comp (powMonoidHom (Fintype.card F)) * η.comp (TauCeti.Algebra.normUnits F) := by
    ext α; simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, powMonoidHom_apply,
      normUnits_pow_card]
  exact hθ (mul_right_cancel (hmul.symm.trans heq))

/-- Multiplying a regular character `θ : Eˣ →* ℂˣ` by `η ∘ Units.map (Algebra.norm F)` preserves
regularity. -/
theorem regular_mul_comp_unitsMap_norm {F : Type*} [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {θ : Eˣ →* ℂˣ} (hθ : θ.comp (powMonoidHom (Fintype.card F)) ≠ θ) (η : Fˣ →* ℂˣ) :
    (θ * η.comp (Units.map (Algebra.norm F))).comp (powMonoidHom (Fintype.card F)) ≠
      θ * η.comp (Units.map (Algebra.norm F)) := by
  have heq : Units.map (Algebra.norm F : E →* F) = (TauCeti.Algebra.normUnits F : Eˣ →* Fˣ) :=
    MonoidHom.ext fun x => Units.ext (by simp)
  rw [heq]; exact regular_mul_comp_normUnits hθ η

/-- On units coming from `F`, `TauCeti.Algebra.normUnits F` evaluates to `a ^ 2`. -/
private theorem normUnits_unitsMap_algebraMap {F : Type*} [Field F] {E : Type*} [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (a : Fˣ) :
    TauCeti.Algebra.normUnits F (Units.map (algebraMap F E : F →* E) a) = a ^ 2 :=
  Units.ext (by rw [TauCeti.Algebra.coe_normUnits, Units.coe_map, MonoidHom.coe_ofClass,
    Algebra.norm_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two F E,
    Units.val_pow_eq_pow_val])

/-- **Twisting cuspidal parameters**: $\pi_\theta \otimes (\eta \circ \det) \simeq
\pi_{\theta \cdot (\eta \circ N_{E/F})}$. -/
theorem nonempty_iso_GL2Cuspidal_tensor_GL2Linear {F : Type} [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (θ : Eˣ →* ℂˣ) (hθ : θ.comp (powMonoidHom (Fintype.card F)) ≠ θ) (η : Fˣ →* ℂˣ) :
    Nonempty (TauCeti.GL2Cuspidal θ hθ ⊗ TauCeti.GL2Linear F η ≅
      TauCeti.GL2Cuspidal (θ * η.comp (TauCeti.Algebra.normUnits F))
        (regular_mul_comp_normUnits hθ η)) := by
  set θ' := θ * η.comp (TauCeti.Algebra.normUnits F)
  set hθ' := regular_mul_comp_normUnits hθ η
  refine FDRep.nonempty_iso_of_character_eq _ _ ?_
  have hten (g : GL2 F) :
      (TauCeti.ClassFunction.ofFDRep (TauCeti.GL2Cuspidal θ hθ ⊗ TauCeti.GL2Linear F η)).1 g =
        (TauCeti.GL2Cuspidal θ hθ).character g * (TauCeti.GL2Linear F η).character g := by
    rw [TauCeti.ClassFunction.ofFDRep_apply, congrFun (FDRep.char_tensor _ _) g, Pi.mul_apply]
  have hcf : TauCeti.ClassFunction.ofFDRep (TauCeti.GL2Cuspidal θ hθ ⊗ TauCeti.GL2Linear F η) =
      TauCeti.ClassFunction.ofFDRep (TauCeti.GL2Cuspidal θ' hθ') := by
    refine TauCeti.ClassFunction.ext_gl2NormalForm E (fun a => ?_) (fun a b hab => ?_)
      (fun a => ?_) (fun x hx => ?_)
    · rw [hten, TauCeti.ClassFunction.ofFDRep_apply, character_GL2Cuspidal_scalar,
        character_GL2Cuspidal_scalar, character_GL2Linear_scalar_eq]
      simp only [θ', MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul,
        normUnits_unitsMap_algebraMap]; ring
    · rw [hten, TauCeti.ClassFunction.ofFDRep_apply, character_GL2Cuspidal_diagGL θ hθ hab,
        character_GL2Cuspidal_diagGL θ' hθ' hab, zero_mul]
    · rw [hten, TauCeti.ClassFunction.ofFDRep_apply, character_GL2Cuspidal_jordanGL_one,
        character_GL2Cuspidal_jordanGL_one, character_GL2Linear_jordanGL_one_eq]
      simp only [θ', MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul,
        normUnits_unitsMap_algebraMap]; ring
    · rw [hten, TauCeti.ClassFunction.ofFDRep_apply,
        character_GL2Cuspidal_gl2NonSplitTorusHom θ hθ hx,
        character_GL2Cuspidal_gl2NonSplitTorusHom θ' hθ' hx,
        TauCeti.character_GL2Linear_gl2NonSplitTorusHom]
      simp only [θ', MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul,
        normUnits_pow_card]; ring
  ext g
  simpa only [TauCeti.ClassFunction.ofFDRep_apply] using congrFun (congrArg Subtype.val hcf) g

/-- Cuspidal parameter-twisting isomorphism spelled directly with `Units.map (Algebra.norm F)`. -/
theorem nonempty_iso_GL2Cuspidal_tensor_GL2Linear_unitsMap_norm {F : Type} [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (θ : Eˣ →* ℂˣ) (hθ : θ.comp (powMonoidHom (Fintype.card F)) ≠ θ) (η : Fˣ →* ℂˣ) :
    Nonempty (TauCeti.GL2Cuspidal θ hθ ⊗ TauCeti.GL2Linear F η ≅
      TauCeti.GL2Cuspidal (θ * η.comp (Units.map (Algebra.norm F)))
        (regular_mul_comp_unitsMap_norm hθ η)) := by
  have heq : Units.map (Algebra.norm F : E →* F) = (TauCeti.Algebra.normUnits F : Eˣ →* Fˣ) :=
    MonoidHom.ext fun x => Units.ext (by simp)
  have hchar : (TauCeti.GL2Cuspidal (θ * η.comp (Units.map (Algebra.norm F)))
        (regular_mul_comp_unitsMap_norm hθ η)).character =
      (TauCeti.GL2Cuspidal (θ * η.comp (TauCeti.Algebra.normUnits F))
        (regular_mul_comp_normUnits hθ η)).character := by
    rw [TauCeti.character_GL2Cuspidal, TauCeti.character_GL2Cuspidal, heq]
  obtain ⟨e₁⟩ := nonempty_iso_GL2Cuspidal_tensor_GL2Linear θ hθ η
  obtain ⟨e₂⟩ := FDRep.nonempty_iso_of_character_eq _ _ hchar.symm
  exact ⟨e₁.trans e₂⟩

/-- Determinant-twisting action of `η : Fˣ →* ℂˣ` on `[TauCeti.GL2Cuspidal θ hθ]`. -/
theorem smul_mk_GL2Cuspidal {F : Type} [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (η : Fˣ →* ℂˣ) (θ : Eˣ →* ℂˣ) (hθ : θ.comp (powMonoidHom (Fintype.card F)) ≠ θ) :
    η • TauCeti.SimpleFDRepClasses.mk (TauCeti.GL2Cuspidal θ hθ) =
      TauCeti.SimpleFDRepClasses.mk (TauCeti.GL2Cuspidal
        (θ * η.comp (TauCeti.Algebra.normUnits F)) (regular_mul_comp_normUnits hθ η)) := by
  rw [smul_simpleFDRepClasses_mk, TauCeti.SimpleFDRepClasses.mk_eq_mk_iff]
  exact nonempty_iso_GL2Cuspidal_tensor_GL2Linear θ hθ η

/-- Determinant-twisting action of `η` on a one-dimensional representation `GL2Linear F α`. -/
theorem smul_mk_GL2Linear {F : Type} [Field F] [Finite F] (η α : Fˣ →* ℂˣ) :
    η • TauCeti.SimpleFDRepClasses.mk (TauCeti.GL2Linear F α) =
      TauCeti.SimpleFDRepClasses.mk (TauCeti.GL2Linear F (α * η)) := by
  rw [smul_simpleFDRepClasses_mk, TauCeti.SimpleFDRepClasses.mk_eq_mk_iff]
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun g => ?_)
  rw [congrFun (FDRep.char_tensor (TauCeti.GL2Linear F α) (TauCeti.GL2Linear F η)) g,
    Pi.mul_apply, TauCeti.character_GL2Linear, TauCeti.character_GL2Linear,
    TauCeti.character_GL2Linear, MonoidHom.mul_apply, Units.val_mul]

/-- Determinant-twisting action of `η` on a Steinberg twist `GL2SteinbergTwist F α`. -/
theorem smul_mk_GL2SteinbergTwist {F : Type} [Field F] [Fintype F] (η α : Fˣ →* ℂˣ) :
    η • TauCeti.SimpleFDRepClasses.mk (TauCeti.GL2SteinbergTwist F α) =
      TauCeti.SimpleFDRepClasses.mk (TauCeti.GL2SteinbergTwist F (α * η)) := by
  rw [smul_simpleFDRepClasses_mk, TauCeti.SimpleFDRepClasses.mk_eq_mk_iff]
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun g => ?_)
  rw [congrFun (FDRep.char_tensor (TauCeti.GL2SteinbergTwist F α) (TauCeti.GL2Linear F η)) g,
    Pi.mul_apply, TauCeti.character_GL2SteinbergTwist, TauCeti.character_GL2SteinbergTwist,
    TauCeti.character_GL2Linear, MonoidHom.mul_apply, Units.val_mul]; ring

/-- Twisting `Ind_B^G(χ₁ ⊗ χ₂)` by `η ∘ det` yields `Ind_B^G((χ₁ η) ⊗ (χ₂ η))`. -/
theorem nonempty_iso_GL2PrincipalSeries_tensor_GL2Linear {F : Type} [Field F] [Fintype F]
    (χ₁ χ₂ η : Fˣ →* ℂˣ) :
    Nonempty (TauCeti.GL2PrincipalSeries F χ₁ χ₂ ⊗ TauCeti.GL2Linear F η ≅
      TauCeti.GL2PrincipalSeries F (χ₁ * η) (χ₂ * η)) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ ?_
  have h1 : χ₁ * η = η * χ₁ := MonoidHom.ext fun a => mul_comm (χ₁ a) (η a)
  have h2 : χ₂ * η = η * χ₂ := MonoidHom.ext fun a => mul_comm (χ₂ a) (η a)
  rw [FDRep.char_tensor, h1, h2, TauCeti.character_GL2PrincipalSeries_mul_eq_mul, mul_comm]

/-! ### Exceptional subset $\mathcal{B}_q$ and linear $O(q)$ bound -/

/-- Canonical equivalence between `TauCeti.GL2CharacterParam F E` and
`TauCeti.SimpleFDRepClasses ℂ (GL (Fin 2) F)`. -/
noncomputable def gl2CharacterParamEquivSimpleFDRepClasses (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    TauCeti.GL2CharacterParam F E ≃ TauCeti.SimpleFDRepClasses ℂ (GL2 F) :=
  (TauCeti.GL2CharacterParam.equivIrreducibleCharacters F E).trans
    (simpleFDRepClassesEquivIrreducibleCharacters (GL2 F)).symm

/-- Unfolding characterization of `gl2CharacterParamEquivSimpleFDRepClasses`. -/
theorem gl2CharacterParamEquivSimpleFDRepClasses_def (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    gl2CharacterParamEquivSimpleFDRepClasses F E =
      (TauCeti.GL2CharacterParam.equivIrreducibleCharacters F E).trans
        (simpleFDRepClassesEquivIrreducibleCharacters (GL2 F)).symm := (rfl)

/-- `gl2CharacterParamEquivSimpleFDRepClasses` maps `.linear α` to `[GL2Linear F α]`. -/
@[simp] theorem gl2CharacterParamEquivSimpleFDRepClasses_linear {F : Type} [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (α : Fˣ →* ℂˣ) :
    gl2CharacterParamEquivSimpleFDRepClasses F E (.linear α) =
      TauCeti.SimpleFDRepClasses.mk (TauCeti.GL2Linear F α) := by
  rw [gl2CharacterParamEquivSimpleFDRepClasses_def, Equiv.trans_apply, Equiv.symm_apply_eq]
  exact Subtype.ext (by rw [coe_simpleFDRepClassesEquivIrreducibleCharacters_mk,
    TauCeti.GL2CharacterParam.coe_equivIrreducibleCharacters_apply,
    TauCeti.GL2CharacterParam.coe_classFunction_linear])

/-- `gl2CharacterParamEquivSimpleFDRepClasses` maps `.steinbergTwist α` to
`[GL2SteinbergTwist F α]`. -/
@[simp] theorem gl2CharacterParamEquivSimpleFDRepClasses_steinbergTwist {F : Type} [Field F]
    [Fintype F] {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (α : Fˣ →* ℂˣ) : gl2CharacterParamEquivSimpleFDRepClasses F E (.steinbergTwist α) =
      TauCeti.SimpleFDRepClasses.mk (TauCeti.GL2SteinbergTwist F α) := by
  rw [gl2CharacterParamEquivSimpleFDRepClasses_def, Equiv.trans_apply, Equiv.symm_apply_eq]
  exact Subtype.ext (by rw [coe_simpleFDRepClassesEquivIrreducibleCharacters_mk,
    TauCeti.GL2CharacterParam.coe_equivIrreducibleCharacters_apply,
    TauCeti.GL2CharacterParam.coe_classFunction_steinbergTwist])

/-- `gl2CharacterParamEquivSimpleFDRepClasses` maps `.principalSeries s(χ₁, χ₂) hs` to
`[GL2PrincipalSeries F χ₁ χ₂]`. -/
@[simp] theorem gl2CharacterParamEquivSimpleFDRepClasses_principalSeries_mk {F : Type} [Field F]
    [Fintype F] {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (χ₁ χ₂ : Fˣ →* ℂˣ) (hs : ¬ s(χ₁, χ₂).IsDiag) :
    gl2CharacterParamEquivSimpleFDRepClasses F E (.principalSeries s(χ₁, χ₂) hs) =
      @TauCeti.SimpleFDRepClasses.mk ℂ (GL2 F) _ _ (TauCeti.GL2PrincipalSeries F χ₁ χ₂)
        ((TauCeti.simple_GL2PrincipalSeries_iff F χ₁ χ₂).mpr (Sym2.mk_isDiag_iff.not.mp hs)) := by
  let _ : Simple (TauCeti.GL2PrincipalSeries F χ₁ χ₂) :=
    (TauCeti.simple_GL2PrincipalSeries_iff F χ₁ χ₂).mpr (Sym2.mk_isDiag_iff.not.mp hs)
  rw [gl2CharacterParamEquivSimpleFDRepClasses_def, Equiv.trans_apply, Equiv.symm_apply_eq]
  exact Subtype.ext (by rw [coe_simpleFDRepClassesEquivIrreducibleCharacters_mk,
    TauCeti.GL2CharacterParam.coe_equivIrreducibleCharacters_apply,
    TauCeti.GL2CharacterParam.coe_classFunction_principalSeries_mk])

/-- `gl2CharacterParamEquivSimpleFDRepClasses` maps `.cuspidal ⟦θ⟧` to `[GL2Cuspidal θ.1 θ.2]`. -/
@[simp] theorem gl2CharacterParamEquivSimpleFDRepClasses_cuspidal_mk {F : Type} [Field F]
    [Fintype F] {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (θ : {θ : Eˣ →* ℂˣ // θ.comp (powMonoidHom (Fintype.card F)) ≠ θ}) :
    gl2CharacterParamEquivSimpleFDRepClasses F E (.cuspidal ⟦θ⟧) =
      TauCeti.SimpleFDRepClasses.mk (TauCeti.GL2Cuspidal θ.1 θ.2) := by
  rw [gl2CharacterParamEquivSimpleFDRepClasses_def, Equiv.trans_apply, Equiv.symm_apply_eq]
  exact Subtype.ext (by rw [coe_simpleFDRepClassesEquivIrreducibleCharacters_mk,
    TauCeti.GL2CharacterParam.coe_equivIrreducibleCharacters_apply,
    TauCeti.GL2CharacterParam.coe_classFunction_cuspidal_mk])

/-- Exceptional subset $\mathcal{B}_q \subset \mathrm{Irr}(\mathrm{GL}_2(F))$: linear characters,
Steinberg twists, and representations with nontrivial twisting stabilizer. -/
def badIrrepSet (F : Type) [Field F] [Fintype F] : Set (TauCeti.SimpleFDRepClasses ℂ (GL2 F)) :=
  {π | (∃ α : Fˣ →* ℂˣ, π = TauCeti.SimpleFDRepClasses.mk (TauCeti.GL2Linear F α)) ∨
       (∃ α : Fˣ →* ℂˣ, π = TauCeti.SimpleFDRepClasses.mk (TauCeti.GL2SteinbergTwist F α)) ∨
       MulAction.stabilizer (Fˣ →* ℂˣ) π ≠ ⊥}

/-- Unfolding characterization of `badIrrepSet`. -/
theorem badIrrepSet_def (F : Type) [Field F] [Fintype F] : badIrrepSet F =
    {π | (∃ α : Fˣ →* ℂˣ, π = TauCeti.SimpleFDRepClasses.mk (TauCeti.GL2Linear F α)) ∨
         (∃ α : Fˣ →* ℂˣ, π = TauCeti.SimpleFDRepClasses.mk (TauCeti.GL2SteinbergTwist F α)) ∨
         MulAction.stabilizer (Fˣ →* ℂˣ) π ≠ ⊥} := (rfl)

/-- Membership in `badIrrepSet F`. -/
@[simp] theorem mem_badIrrepSet_iff {F : Type} [Field F] [Fintype F]
    {π : TauCeti.SimpleFDRepClasses ℂ (GL2 F)} : π ∈ badIrrepSet F ↔
      (∃ α : Fˣ →* ℂˣ, π = TauCeti.SimpleFDRepClasses.mk (TauCeti.GL2Linear F α)) ∨
      (∃ α : Fˣ →* ℂˣ, π = TauCeti.SimpleFDRepClasses.mk (TauCeti.GL2SteinbergTwist F α)) ∨
      MulAction.stabilizer (Fˣ →* ℂˣ) π ≠ ⊥ := Iff.rfl

/-- Every representation outside `badIrrepSet F` has trivial stabilizer under `Fˣ →* ℂˣ`. -/
theorem stabilizer_eq_bot_of_notMem_badIrrepSet {F : Type} [Field F] [Fintype F]
    {π : TauCeti.SimpleFDRepClasses ℂ (GL2 F)} (hπ : π ∉ badIrrepSet F) :
    MulAction.stabilizer (Fˣ →* ℂˣ) π = ⊥ := by
  rw [mem_badIrrepSet_iff] at hπ; push Not at hπ; exact hπ.2.2

/-- Exact four-family characterization of `badIrrepSet F` along
`gl2CharacterParamEquivSimpleFDRepClasses F E`. -/
theorem mem_badIrrepSet_gl2CharacterParam_iff {F : Type} [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (p : TauCeti.GL2CharacterParam F E) :
    gl2CharacterParamEquivSimpleFDRepClasses F E p ∈ badIrrepSet F ↔
      match p with
      | .linear _ => True
      | .steinbergTwist _ => True
      | .principalSeries _ _ =>
          MulAction.stabilizer (Fˣ →* ℂˣ) (gl2CharacterParamEquivSimpleFDRepClasses F E p) ≠ ⊥
      | .cuspidal _ =>
          MulAction.stabilizer (Fˣ →* ℂˣ) (gl2CharacterParamEquivSimpleFDRepClasses F E p) ≠ ⊥ := by
  have hnot {q : TauCeti.GL2CharacterParam F E} (hlin : ∀ α, q ≠ .linear α)
      (hst : ∀ α, q ≠ .steinbergTwist α) :
      gl2CharacterParamEquivSimpleFDRepClasses F E q ∈ badIrrepSet F ↔
        MulAction.stabilizer (Fˣ →* ℂˣ) (gl2CharacterParamEquivSimpleFDRepClasses F E q) ≠ ⊥ := by
    rw [mem_badIrrepSet_iff]; refine ⟨?_, fun h => Or.inr (Or.inr h)⟩
    rintro (⟨α, hα⟩ | ⟨α, hα⟩ | hstab)
    · rw [← gl2CharacterParamEquivSimpleFDRepClasses_linear (E := E) α] at hα
      exact absurd ((gl2CharacterParamEquivSimpleFDRepClasses F E).injective hα) (hlin α)
    · rw [← gl2CharacterParamEquivSimpleFDRepClasses_steinbergTwist (E := E) α] at hα
      exact absurd ((gl2CharacterParamEquivSimpleFDRepClasses F E).injective hα) (hst α)
    · exact hstab
  rcases p with α | α | ⟨s, hs⟩ | o
  · rw [gl2CharacterParamEquivSimpleFDRepClasses_linear, mem_badIrrepSet_iff]
    exact iff_true_intro (Or.inl ⟨α, rfl⟩)
  · rw [gl2CharacterParamEquivSimpleFDRepClasses_steinbergTwist, mem_badIrrepSet_iff]
    exact iff_true_intro (Or.inr (Or.inl ⟨α, rfl⟩))
  · exact hnot (by intro _ h; cases h) (by intro _ h; cases h)
  · exact hnot (by intro _ h; cases h) (by intro _ h; cases h)

/-- Invariance of `badIrrepSet F` under the determinant-twisting action of `Fˣ →* ℂˣ`. -/
theorem smul_mem_badIrrepSet_iff {F : Type} [Field F] [Fintype F] (η : Fˣ →* ℂˣ)
    (π : TauCeti.SimpleFDRepClasses ℂ (GL2 F)) : η • π ∈ badIrrepSet F ↔ π ∈ badIrrepSet F := by
  have hinv_smul (δ : Fˣ →* ℂˣ) (σ : TauCeti.SimpleFDRepClasses ℂ (GL2 F)) :
      δ⁻¹ • (δ • σ) = σ := by
    have h1 : δ⁻¹ * δ = 1 := MonoidHom.ext fun a => inv_mul_cancel (δ a)
    rw [← mul_smul, h1, one_smul]
  have hstab : MulAction.stabilizer (Fˣ →* ℂˣ) (η • π) = MulAction.stabilizer (Fˣ →* ℂˣ) π := by
    ext γ
    have hγη : γ * η = η * γ := MonoidHom.ext fun a => mul_comm (γ a) (η a)
    have hcomm : γ • (η • π) = η • (γ • π) := by rw [← mul_smul, hγη, mul_smul]
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, hcomm]
    exact ⟨fun h => by have := congrArg (η⁻¹ • ·) h; rwa [hinv_smul, hinv_smul] at this,
      fun h => congrArg (η • ·) h⟩
  have hfwd : ∀ (δ : Fˣ →* ℂˣ) (σ : TauCeti.SimpleFDRepClasses ℂ (GL2 F)),
      MulAction.stabilizer (Fˣ →* ℂˣ) (δ • σ) = MulAction.stabilizer (Fˣ →* ℂˣ) σ →
      σ ∈ badIrrepSet F → δ • σ ∈ badIrrepSet F := by
    rintro δ σ hst (⟨α, rfl⟩ | ⟨α, rfl⟩ | hne)
    · exact Or.inl ⟨α * δ, smul_mk_GL2Linear δ α⟩
    · exact Or.inr (Or.inl ⟨α * δ, smul_mk_GL2SteinbergTwist δ α⟩)
    · exact Or.inr (Or.inr (hst.symm ▸ hne))
  refine ⟨fun h => ?_, hfwd η π hstab⟩
  have hstab_inv : MulAction.stabilizer (Fˣ →* ℂˣ) (η⁻¹ • (η • π)) =
      MulAction.stabilizer (Fˣ →* ℂˣ) (η • π) := by rw [hinv_smul, hstab]
  have hres := hfwd η⁻¹ (η • π) hstab_inv h
  rwa [hinv_smul] at hres

/-- At most one nontrivial quadratic character `η : Fˣ →* ℂˣ` (`η ≠ 1 ∧ η ^ 2 = 1`) exists. -/
private theorem subsingleton_nontrivial_quadratic_char (F : Type*) [Field F] [Finite F] :
    Subsingleton {η : Fˣ →* ℂˣ // η ≠ 1 ∧ η ^ 2 = 1} := by
  obtain ⟨e⟩ := IsCyclic.monoidHom_equiv_self Fˣ ℂ
  refine ⟨fun ⟨η₁, h₁_ne, h₁_sq⟩ ⟨η₂, h₂_ne, h₂_sq⟩ => Subtype.ext (e.injective (Units.ext ?_))⟩
  have hval : ∀ {η : Fˣ →* ℂˣ}, η ≠ 1 → η ^ 2 = 1 → (e η : F) = -1 := fun {η} hne hsq => by
    have he_sq : ((e η : F)) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, hsq, map_one, Units.val_one]
    rcases sq_eq_one_iff.mp he_sq with h1 | hneg1
    · exact absurd ((map_eq_one_iff e e.injective).mp (Units.ext h1)) hne
    · exact hneg1
  rw [hval h₁_ne h₁_sq, hval h₂_ne h₂_sq]

/-- Extract a nontrivial element from a nontrivial subgroup. -/
private theorem exists_mem_ne_one_of_ne_bot {H : Type*} [Group H] {K : Subgroup H} (hK : K ≠ ⊥) :
    ∃ η : H, η ∈ K ∧ η ≠ 1 := by
  by_contra hall; push Not at hall; exact hK ((Subgroup.eq_bot_iff_forall K).mpr hall)

/-- Principal-series parameters with nontrivial twisting stabilizer have cardinality at most
`Fintype.card F - 1`. -/
private theorem natCard_bad_principalSeries_le (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Nat.card {p : {s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag} //
        MulAction.stabilizer (Fˣ →* ℂˣ)
          (gl2CharacterParamEquivSimpleFDRepClasses F E (.principalSeries p.1 p.2)) ≠ ⊥} ≤
      Fintype.card F - 1 := by
  let BadPS := {p : {s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag} //
    MulAction.stabilizer (Fˣ →* ℂˣ)
      (gl2CharacterParamEquivSimpleFDRepClasses F E (.principalSeries p.1 p.2)) ≠ ⊥}
  have hquad : ∀ x : BadPS, ∃ η : {η : Fˣ →* ℂˣ // η ≠ 1 ∧ η ^ 2 = 1},
      ∃ χ : Fˣ →* ℂˣ, x.1.1 = s(χ, χ * η.1) := by
    rintro ⟨⟨s, hs⟩, hstab⟩
    obtain ⟨η, hη_mem, hη_ne⟩ := exists_mem_ne_one_of_ne_bot hstab
    rw [MulAction.mem_stabilizer_iff] at hη_mem
    induction s using Sym2.ind with | _ χ₁ χ₂ =>
      have hne₁₂ : χ₁ ≠ χ₂ := Sym2.mk_isDiag_iff.not.mp hs
      have hne₁₂' : χ₁ * η ≠ χ₂ * η := fun h => hne₁₂ (mul_right_cancel h)
      let _ : Simple (TauCeti.GL2PrincipalSeries F χ₁ χ₂) :=
        (TauCeti.simple_GL2PrincipalSeries_iff F χ₁ χ₂).mpr hne₁₂
      let _ : Simple (TauCeti.GL2PrincipalSeries F (χ₁ * η) (χ₂ * η)) :=
        (TauCeti.simple_GL2PrincipalSeries_iff F (χ₁ * η) (χ₂ * η)).mpr hne₁₂'
      rw [gl2CharacterParamEquivSimpleFDRepClasses_principalSeries_mk,
        smul_simpleFDRepClasses_mk, TauCeti.SimpleFDRepClasses.mk_eq_mk_iff] at hη_mem
      obtain ⟨e_tw⟩ := nonempty_iso_GL2PrincipalSeries_tensor_GL2Linear χ₁ χ₂ η
      obtain ⟨e_fix⟩ := hη_mem
      rcases (TauCeti.nonempty_iso_GL2PrincipalSeries_iff F).mp ⟨e_tw.symm.trans e_fix⟩ with
        ⟨h₁, _⟩ | ⟨h₁, h₂⟩
      · exact absurd (mul_left_cancel (h₁.trans (mul_one χ₁).symm)) hη_ne
      · have hsq : η ^ 2 = 1 := MonoidHom.ext fun a => by
          have ha₁ := DFunLike.congr_fun h₁ a; have ha₂ := DFunLike.congr_fun h₂ a
          simp only [MonoidHom.mul_apply, sq, MonoidHom.one_apply] at ha₁ ha₂ ⊢
          exact mul_left_cancel (a := χ₁ a) (by rw [← mul_assoc, ha₁, ha₂, mul_one])
        exact ⟨⟨η, hη_ne, hsq⟩, χ₁, by dsimp only; rw [← h₁]⟩
  by_cases hne : Nonempty BadPS
  · obtain ⟨x₀⟩ := hne; obtain ⟨η₂, _⟩ := hquad x₀
    have : Subsingleton {η : Fˣ →* ℂˣ // η ≠ 1 ∧ η ^ 2 = 1} :=
      subsingleton_nontrivial_quadratic_char F
    have hall : ∀ x : BadPS, ∃ χ : Fˣ →* ℂˣ, x.1.1 = s(χ, χ * η₂.1) := fun x => by
      obtain ⟨η, χ, hx⟩ := hquad x; rw [Subsingleton.elim η η₂] at hx; exact ⟨χ, hx⟩
    let f : BadPS → (Fˣ →* ℂˣ) := fun x => (hall x).choose
    have hf : Function.Injective f := fun x y hxy => by
      apply Subtype.ext; apply Subtype.ext
      rw [(hall x).choose_spec, (hall y).choose_spec]
      change s(f x, f x * η₂.1) = s(f y, f y * η₂.1); rw [hxy]
    exact (Nat.card_le_card_of_injective f hf).trans_eq (natCard_monoidHom_units F)
  · exact (Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hne))).trans_le (Nat.zero_le _)

/-- Cuspidal parameters with nontrivial twisting stabilizer have cardinality at most
`Fintype.card F - 1`. -/
private theorem natCard_bad_cuspidal_le (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Nat.card {o : Quotient (TauCeti.gl2CuspidalSetoid F E) //
        MulAction.stabilizer (Fˣ →* ℂˣ)
          (gl2CharacterParamEquivSimpleFDRepClasses F E (.cuspidal o)) ≠ ⊥} ≤
      Fintype.card F - 1 := by
  have : Finite E := Module.finite_of_finite F
  let BadCusp := {o : Quotient (TauCeti.gl2CuspidalSetoid F E) //
    MulAction.stabilizer (Fˣ →* ℂˣ)
      (gl2CharacterParamEquivSimpleFDRepClasses F E (.cuspidal o)) ≠ ⊥}
  let rep : BadCusp → {θ : Eˣ →* ℂˣ // θ.comp (powMonoidHom (Fintype.card F)) ≠ θ} :=
    fun x => (Quotient.exists_rep x.1).choose
  have hrep : ∀ x : BadCusp, ⟦rep x⟧ = x.1 := fun x => (Quotient.exists_rep x.1).choose_spec
  have hquad : ∀ x : BadCusp, ∃ η : {η : Fˣ →* ℂˣ // η ≠ 1 ∧ η ^ 2 = 1},
      (rep x).1.comp (powMonoidHom (Fintype.card F)) =
        (rep x).1 * η.1.comp (TauCeti.Algebra.normUnits F) := by
    intro x
    obtain ⟨η, hη_mem, hη_ne⟩ := exists_mem_ne_one_of_ne_bot x.2
    rw [MulAction.mem_stabilizer_iff, ← hrep x,
      gl2CharacterParamEquivSimpleFDRepClasses_cuspidal_mk, smul_mk_GL2Cuspidal] at hη_mem
    let θ' : {θ : Eˣ →* ℂˣ // θ.comp (powMonoidHom (Fintype.card F)) ≠ θ} :=
      ⟨(rep x).1 * η.comp (TauCeti.Algebra.normUnits F),
        regular_mul_comp_normUnits (rep x).2 η⟩
    rw [← gl2CharacterParamEquivSimpleFDRepClasses_cuspidal_mk (E := E) θ',
      ← gl2CharacterParamEquivSimpleFDRepClasses_cuspidal_mk (E := E) (rep x)] at hη_mem
    have hq_eq : (⟦θ'⟧ : Quotient (TauCeti.gl2CuspidalSetoid F E)) = ⟦rep x⟧ := by
      injection (gl2CharacterParamEquivSimpleFDRepClasses F E).injective hη_mem
    rcases TauCeti.gl2CuspidalSetoid_apply.mp (Quotient.exact hq_eq.symm) with hsame | hfrob
    · exfalso
      have hcomp_one : η.comp (TauCeti.Algebra.normUnits F : Eˣ →* Fˣ) = 1 :=
        mul_left_cancel (hsame.trans (mul_one (rep x).1).symm)
      apply hη_ne; apply MonoidHom.ext; intro a
      obtain ⟨α, rfl⟩ := normUnits_surjective F E a
      exact DFunLike.congr_fun hcomp_one α
    · have hη_sq : η ^ 2 = 1 := by
        apply MonoidHom.ext; intro a
        have ha_frob : (Units.map (algebraMap F E : F →* E) a) ^ Fintype.card F =
            Units.map (algebraMap F E : F →* E) a :=
          Units.ext (by rw [Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_ofClass,
            ← map_pow, FiniteField.pow_card])
        have heval := DFunLike.congr_fun hfrob (Units.map (algebraMap F E : F →* E) a)
        simp only [θ', MonoidHom.comp_apply, powMonoidHom_apply, MonoidHom.mul_apply,
          ha_frob, normUnits_unitsMap_algebraMap] at heval
        have h1 : η (a ^ 2) = 1 := mul_left_cancel (heval.trans (mul_one _).symm)
        simpa only [sq, MonoidHom.mul_apply, map_mul, MonoidHom.one_apply] using h1
      exact ⟨⟨η, hη_ne, hη_sq⟩, hfrob.symm⟩
  by_cases hne : Nonempty BadCusp
  · obtain ⟨x₀⟩ := hne; obtain ⟨η₂, hx₀⟩ := hquad x₀
    have : Subsingleton {η : Fˣ →* ℂˣ // η ≠ 1 ∧ η ^ 2 = 1} :=
      subsingleton_nontrivial_quadratic_char F
    have hall : ∀ x : BadCusp, (rep x).1.comp (powMonoidHom (Fintype.card F)) =
        (rep x).1 * η₂.1.comp (TauCeti.Algebra.normUnits F) := fun x => by
      obtain ⟨η, hx⟩ := hquad x; rwa [Subsingleton.elim η η₂] at hx
    let f : BadCusp → {α : Eˣ →* ℂˣ // α.comp (powMonoidHom (Fintype.card F)) = α} := fun x =>
      ⟨(rep x).1 * (rep x₀).1⁻¹, MonoidHom.ext fun u => by
        have hu₁ := DFunLike.congr_fun (hall x) u
        have hu₀ := DFunLike.congr_fun hx₀ u
        simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
          powMonoidHom_apply] at hu₁ hu₀ ⊢
        rw [hu₁, hu₀, mul_inv_rev, mul_assoc, mul_inv_cancel_left]⟩
    have hf : Function.Injective f := fun x y hxy => by
      have hrep_eq : rep x = rep y := Subtype.ext (mul_right_cancel (congrArg Subtype.val hxy))
      exact Subtype.ext (by rw [← hrep x, ← hrep y, hrep_eq])
    exact (Nat.card_le_card_of_injective f hf).trans_eq (natCard_nonRegularChar F E)
  · exact (Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hne))).trans_le (Nat.zero_le _)

/-- Auxiliary bound on `badIrrepSet F` parameterized by an arbitrary quadratic extension `E / F`. -/
private theorem natCard_badIrrepSet_le_aux (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Nat.card (badIrrepSet F) ≤ 4 * (Fintype.card F - 1) := by
  have : Finite E := Module.finite_of_finite F
  have : Finite (Sym2 (Fˣ →* ℂˣ)) := Finite.of_surjective (Quot.mk _) Quot.exists_rep
  have : Finite {s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag} := Subtype.finite
  have : Finite (Quotient (TauCeti.gl2CuspidalSetoid F E)) :=
    Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective
  let BadPS := {p : {s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag} // MulAction.stabilizer (Fˣ →* ℂˣ)
    (gl2CharacterParamEquivSimpleFDRepClasses F E (.principalSeries p.1 p.2)) ≠ ⊥}
  let BadCusp := {o : Quotient (TauCeti.gl2CuspidalSetoid F E) // MulAction.stabilizer (Fˣ →* ℂˣ)
    (gl2CharacterParamEquivSimpleFDRepClasses F E (.cuspidal o)) ≠ ⊥}
  have : Finite BadPS := Subtype.finite; have : Finite BadCusp := Subtype.finite
  have heqv : Nat.card (badIrrepSet F) =
      Nat.card (((Fˣ →* ℂˣ) ⊕ (Fˣ →* ℂˣ)) ⊕ (BadPS ⊕ BadCusp)) := by
    refine (Nat.card_congr (Equiv.subtypeEquiv (gl2CharacterParamEquivSimpleFDRepClasses F E)
      fun _ => Iff.rfl)).symm.trans (Nat.card_congr
      { toFun := fun ⟨p, hp⟩ => match p, (mem_badIrrepSet_gl2CharacterParam_iff p).mp hp with
          | .linear α, _ => Sum.inl (Sum.inl α) | .steinbergTwist α, _ => Sum.inl (Sum.inr α)
          | .principalSeries s hs, h => Sum.inr (Sum.inl ⟨⟨s, hs⟩, h⟩)
          | .cuspidal o, h => Sum.inr (Sum.inr ⟨o, h⟩)
        invFun := fun
          | Sum.inl (Sum.inl α) =>
              ⟨.linear α, (mem_badIrrepSet_gl2CharacterParam_iff _).mpr trivial⟩
          | Sum.inl (Sum.inr α) =>
              ⟨.steinbergTwist α, (mem_badIrrepSet_gl2CharacterParam_iff _).mpr trivial⟩
          | Sum.inr (Sum.inl ⟨⟨s, hs⟩, h⟩) =>
              ⟨.principalSeries s hs, (mem_badIrrepSet_gl2CharacterParam_iff _).mpr h⟩
          | Sum.inr (Sum.inr ⟨o, h⟩) =>
              ⟨.cuspidal o, (mem_badIrrepSet_gl2CharacterParam_iff _).mpr h⟩
        left_inv := fun ⟨p, _⟩ => by rcases p with _ | _ | ⟨_, _⟩ | _ <;> rfl
        right_inv := fun x => by rcases x with (_ | _) | (⟨⟨_, _⟩, _⟩ | ⟨_, _⟩) <;> rfl })
  rw [heqv, Nat.card_sum, Nat.card_sum, Nat.card_sum, natCard_monoidHom_units F]
  exact (Nat.add_le_add_left (Nat.add_le_add (natCard_bad_principalSeries_le F E)
    (natCard_bad_cuspidal_le F E)) _).trans_eq (by ring)

/-- **Explicit linear bound on $\mathcal{B}_q$**: `Nat.card (badIrrepSet F) ≤ 4 * (|F| - 1)`. -/
theorem natCard_badIrrepSet_le (F : Type) [Field F] [Fintype F] :
    Nat.card (badIrrepSet F) ≤ 4 * (Fintype.card F - 1) :=
  natCard_badIrrepSet_le_aux F (QuadraticExt F)

/-- **Uniform $O(q)$ bound on $|\mathcal{B}_q|$**: $|\mathcal{B}_q| / q < 4$ for all odd $q$. -/
theorem badIrrepSet_isUniformBigO :
    IsUniformBigO (fun q : OddPrimePow ↦ (Nat.card (badIrrepSet (Fq q)) : ℝ))
      (fun q : OddPrimePow ↦ (q.1 : ℝ)) := by
  rw [isUniformBigO_def]; refine ⟨4, by norm_num, fun q => ?_⟩
  rw [abs_of_nonneg (Nat.cast_nonneg _), div_lt_iff₀ (Nat.cast_pos.mpr q.pos_val)]
  have hle : Nat.card (badIrrepSet (Fq q)) ≤ 4 * (q.1 - 1) := by
    simpa only [card_Fq] using natCard_badIrrepSet_le (Fq q)
  have hlt_nat : Nat.card (badIrrepSet (Fq q)) < 4 * q.1 := by have := q.three_le_val; omega
  exact_mod_cast hlt_nat

/-- Asymptotic $O(q)$ formulation $|\mathcal{B}_q| = O(q)$ along `Filter.atTop` on `OddPrimePow`. -/
theorem badIrrepSet_isBigO_atTop :
    (fun q : OddPrimePow ↦ (Nat.card (badIrrepSet (Fq q)) : ℝ)) =O[Filter.atTop]
      (fun q : OddPrimePow ↦ (q.1 : ℝ)) :=
  badIrrepSet_isUniformBigO.isBigO (fun q => Nat.cast_pos.mpr q.pos_val) Filter.atTop

/-! ### Exponential sum bound $S_q(n) \le C_0 |n| q^3$ via twisting & orthogonality -/

/-- Two-variable character-phase exponential sum $\sum_{\pi, C} u(\chi_\pi(C))^n$. -/
noncomputable def weylCharSum (G : Type*) [Group G] (n : ℤ) : ℂ :=
  ∑ᶠ p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G, unitPhase (simpleClassChar p.1 p.2) ^ n

/-- Unfolding characterization of `weylCharSum`. -/
theorem weylCharSum_def (G : Type*) [Group G] (n : ℤ) :
    weylCharSum G n = ∑ᶠ p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G,
      unitPhase (simpleClassChar p.1 p.2) ^ n := (rfl)

/-- Double-`Finset.sum` evaluation of `weylCharSum G n`. -/
theorem weylCharSum_eq_sum (G : Type*) [Group G]
    [Fintype (TauCeti.SimpleFDRepClasses ℂ G)] [Fintype (ConjClasses G)] (n : ℤ) :
    weylCharSum G n = ∑ π : TauCeti.SimpleFDRepClasses ℂ G, ∑ C : ConjClasses G,
      unitPhase (simpleClassChar π C) ^ n := by
  rw [weylCharSum_def, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]

/-- Magnitude $S_q(n) := \left|\sum_{\pi, C} u(\chi_\pi(C))^n\right|$ over $\mathbb{F}_q$. -/
noncomputable def sQ (q : OddPrimePow) (n : ℤ) : ℝ := ‖weylCharSum (GL2 (Fq q)) n‖

/-- Unfolding characterization of `sQ`. -/
theorem sQ_def (q : OddPrimePow) (n : ℤ) : sQ q n = ‖weylCharSum (GL2 (Fq q)) n‖ := (rfl)

/-- `sQ q n` is always nonnegative. -/
@[simp] theorem sQ_nonneg (q : OddPrimePow) (n : ℤ) : 0 ≤ sQ q n := sQ_def q n ▸ norm_nonneg _

/-- For $n \neq 0$, at most $|n|$ units $\xi \in F^\times$ satisfy $\xi^n = 1$ in a field $F$. -/
theorem natCard_units_zpow_eq_one_le {F : Type*} [Field F] {n : ℤ} (hn : n ≠ 0) :
    Nat.card {ξ : Fˣ // ξ ^ n = 1} ≤ n.natAbs := by
  classical
  let k := n.natAbs; have hk_pos : 0 < k := Int.natAbs_pos.mpr hn
  have hzpow_iff : ∀ ξ : Fˣ, ξ ^ n = 1 ↔ ξ ^ k = 1 := fun ξ => by
    rcases Int.natAbs_eq n with h | h
    · conv_lhs => rw [h, zpow_natCast]
    · conv_lhs => rw [h, zpow_neg, zpow_natCast, inv_eq_one]
  let P : F[X] := X ^ k - 1
  have hP_ne : P ≠ 0 := fun h0 => by
    have heval := congrArg (Polynomial.eval (0 : F)) h0
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, zero_pow hk_pos.ne', zero_sub, Polynomial.eval_zero] at heval
    exact one_ne_zero (neg_eq_zero.mp heval)
  let f : {ξ : Fˣ // ξ ^ n = 1} → {x : F // x ∈ P.roots.toFinset} := fun ⟨ξ, hξ⟩ =>
    ⟨(ξ : F), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (by
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, ← Units.val_pow_eq_pow_val, (hzpow_iff ξ).mp hξ, Units.val_one,
        sub_self]))⟩
  have hf : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h =>
    Subtype.ext (Units.ext (congrArg Subtype.val h))
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)).trans
    (by simpa [P] using Polynomial.natDegree_sub_le (X ^ k : F[X]) (1 : F[X]))

/-- For $n \neq 0$, at most $2 |n| |F|$ conjugacy classes $C$ satisfy $(\det C)^n = 1$. -/
theorem natCard_conjClasses_det_zpow_eq_one_le {F : Type*} [Field F] [Fintype F] {n : ℤ}
    (hn : n ≠ 0) :
    Nat.card {C : ConjClasses (GL2 F) // conjClassDet C ^ n = 1} ≤
      2 * n.natAbs * Fintype.card F := by
  classical
  let _ : Fintype (ConjClasses (GL2 F)) := Fintype.ofFinite _
  let S : Finset (ConjClasses (GL2 F)) := Finset.univ.filter (fun C => conjClassDet C ^ n = 1)
  let R : Finset Fˣ := Finset.univ.filter (fun ξ : Fˣ => ξ ^ n = 1)
  let T : Finset (F × Fˣ) := (Finset.univ : Finset F) ×ˢ R
  let φ : ConjClasses (GL2 F) → F × Fˣ := fun C => (conjClassTrace C, conjClassDet C)
  have hmaps : ∀ C ∈ S, φ C ∈ T := fun C hC =>
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hC).2⟩⟩
  have hfib : ∀ p ∈ T, (S.filter (fun C => φ C = p)).card ≤ 2 := fun ⟨t, d⟩ _ => by
    have hsub : S.filter (fun C => φ C = (t, d)) ⊆
        Finset.univ.filter (fun C => conjClassTrace C = t ∧ conjClassDet C = d) := fun C hC =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.mk.inj (Finset.mem_filter.mp hC).2⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact natCard_conjClasses_trace_det_eq_le t d
  have hR_le : R.card ≤ n.natAbs := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact natCard_units_zpow_eq_one_le hn
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_card_fiberwise hmaps]
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Finset.card_univ]
  exact (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left (Fintype.card F) hR_le)).trans_eq (by ring)

/-- Character-orthogonality evaluation of $\sum_{\eta \in \widehat{F^\times}} \eta(\det C)^n$. -/
theorem sum_char_conjClassDet_zpow_eq_ite {F : Type*} [Field F] [Fintype F]
    [DecidableEq Fˣ] (C : ConjClasses (GL2 F)) (n : ℤ) :
    (∑ η : Fˣ →* ℂˣ, (η (conjClassDet C) : ℂ) ^ n) =
      if conjClassDet C ^ n = 1 then ((Fintype.card F - 1 : ℕ) : ℂ) else 0 := by
  have hterm : ∀ η : Fˣ →* ℂˣ, (η (conjClassDet C) : ℂ) ^ n = (η (conjClassDet C ^ n) : ℂ) :=
    fun η => by rw [map_zpow, Units.val_zpow_eq_zpow_val]
  simp_rw [hterm, CommGroup.sum_monoidHom_apply_eq_ite, natCard_units_field]

/-- Averaging identity over any $(F^\times \to^* \mathbb{C}^\times)$-invariant subset $U$. -/
private theorem sum_invariantSet_unitPhase_eq_filter_det_zpow_eq_one
    {F : Type} [Field F] [Finite F]
    [Fintype (TauCeti.SimpleFDRepClasses ℂ (GL2 F))] [Fintype (ConjClasses (GL2 F))]
    {U : Set (TauCeti.SimpleFDRepClasses ℂ (GL2 F))} [DecidablePred (· ∈ U)] [DecidableEq Fˣ]
    (hU : ∀ (η : Fˣ →* ℂˣ) (π : TauCeti.SimpleFDRepClasses ℂ (GL2 F)),
      η • π ∈ U ↔ π ∈ U) (n : ℤ) :
    (∑ π ∈ Finset.univ.filter (· ∈ U), ∑ C : ConjClasses (GL2 F),
        unitPhase (simpleClassChar π C) ^ n) =
      ∑ π ∈ Finset.univ.filter (· ∈ U),
        ∑ C ∈ Finset.univ.filter (fun C : ConjClasses (GL2 F) => conjClassDet C ^ n = 1),
          unitPhase (simpleClassChar π C) ^ n := by
  let _ : Fintype F := Fintype.ofFinite F
  set S := ∑ π ∈ Finset.univ.filter (· ∈ U), ∑ C : ConjClasses (GL2 F),
    unitPhase (simpleClassChar π C) ^ n
  have hinv_smul (δ : Fˣ →* ℂˣ) (σ : TauCeti.SimpleFDRepClasses ℂ (GL2 F)) :
      δ⁻¹ • (δ • σ) = σ := by
    rw [← mul_smul, (MonoidHom.ext fun a => inv_mul_cancel (δ a) : δ⁻¹ * δ = 1), one_smul]
  have hsmul_inv (δ : Fˣ →* ℂˣ) (σ : TauCeti.SimpleFDRepClasses ℂ (GL2 F)) :
      δ • (δ⁻¹ • σ) = σ := by
    rw [← mul_smul, (MonoidHom.ext fun a => mul_inv_cancel (δ a) : δ * δ⁻¹ = 1), one_smul]
  have hperm : ∀ η : Fˣ →* ℂˣ,
      (∑ π ∈ Finset.univ.filter (· ∈ U), ∑ C : ConjClasses (GL2 F),
        unitPhase (simpleClassChar (η • π) C) ^ n) = S := fun η => by
    refine Finset.sum_bij (fun π _ => η • π) (fun π hπ => ?_) (fun _ _ _ _ h => ?_)
      (fun π hπ => ?_) (fun _ _ => rfl)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hU η π).mpr (Finset.mem_filter.mp hπ).2⟩
    · have := congrArg (η⁻¹ • ·) h; rwa [hinv_smul, hinv_smul] at this
    · exact ⟨η⁻¹ • π, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hU η⁻¹ π).mpr (Finset.mem_filter.mp hπ).2⟩, hsmul_inv η π⟩
  have havg : (((Fintype.card F - 1 : ℕ) : ℂ) * S) = ((Fintype.card F - 1 : ℕ) : ℂ) *
      (∑ π ∈ Finset.univ.filter (· ∈ U),
        ∑ C ∈ Finset.univ.filter (fun C : ConjClasses (GL2 F) => conjClassDet C ^ n = 1),
          unitPhase (simpleClassChar π C) ^ n) := by
    have hcard_dual : Fintype.card (Fˣ →* ℂˣ) = Fintype.card F - 1 := by
      rw [← Nat.card_eq_fintype_card, natCard_monoidHom_units]
    calc
      (((Fintype.card F - 1 : ℕ) : ℂ) * S)
        = ∑ η : Fˣ →* ℂˣ, S := by simp [hcard_dual]
      _ = ∑ η : Fˣ →* ℂˣ, ∑ π ∈ Finset.univ.filter (· ∈ U), ∑ C : ConjClasses (GL2 F),
            unitPhase (simpleClassChar (η • π) C) ^ n :=
          Finset.sum_congr rfl fun η _ => (hperm η).symm
      _ = ∑ π ∈ Finset.univ.filter (· ∈ U), ∑ C : ConjClasses (GL2 F),
            (∑ η : Fˣ →* ℂˣ, (η (conjClassDet C) : ℂ) ^ n) *
              unitPhase (simpleClassChar π C) ^ n := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          simp_rw [unitPhase_simpleClassChar_smul_zpow, ← Finset.sum_mul]
      _ = ((Fintype.card F - 1 : ℕ) : ℂ) * (∑ π ∈ Finset.univ.filter (· ∈ U),
            ∑ C ∈ Finset.univ.filter (fun C : ConjClasses (GL2 F) => conjClassDet C ^ n = 1),
              unitPhase (simpleClassChar π C) ^ n) := by
          simp_rw [sum_char_conjClassDet_zpow_eq_ite, ite_mul, zero_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
  have hF_gt1 : 1 < Fintype.card F := Fintype.one_lt_card
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) havg

/-- Bound on $\pi \in \mathcal{B}_q$:
$\left|\sum_{\pi \in \mathcal{B}_q, C} u(\chi_\pi(C))^n\right| \le 4 |F|^3$. -/
theorem norm_sum_badIrrepSet_le (F : Type) [Field F] [Fintype F]
    [Fintype (TauCeti.SimpleFDRepClasses ℂ (GL2 F))] [Fintype (ConjClasses (GL2 F))]
    [DecidablePred (· ∈ badIrrepSet F)] (n : ℤ) :
    ‖∑ π ∈ Finset.univ.filter (· ∈ badIrrepSet F), ∑ C : ConjClasses (GL2 F),
        unitPhase (simpleClassChar π C) ^ n‖ ≤ 4 * (Fintype.card F : ℝ) ^ 3 := by
  have hcard_B : (Finset.univ.filter (· ∈ badIrrepSet F)).card ≤ 4 * (Fintype.card F - 1) := by
    have heq : (Finset.univ.filter (· ∈ badIrrepSet F)).card = Nat.card (badIrrepSet F) := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    exact heq ▸ natCard_badIrrepSet_le F
  have hcard_C : Fintype.card (ConjClasses (GL2 F)) = Fintype.card F ^ 2 - 1 := by
    rw [← Nat.card_eq_fintype_card, TauCeti.card_conjClasses_GL2, Nat.card_eq_fintype_card]
  have hnat : (Finset.univ.filter (· ∈ badIrrepSet F)).card *
      Fintype.card (ConjClasses (GL2 F)) ≤ 4 * Fintype.card F ^ 3 :=
    (Nat.mul_le_mul hcard_B (le_of_eq hcard_C)).trans
      ((Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.sub_le _ _)) (Nat.sub_le _ _)).trans_eq
        (by ring))
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun _ _ => norm_unitPhase_zpow_le_one _ _))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.cast_mul]
  exact_mod_cast hnat

/-- Norm bound `2 * |n| * |F|^3` over any `(Fˣ →* ℂˣ)`-invariant subset `U`. -/
private theorem norm_sum_invariantSet_le {F : Type} [Field F] [Fintype F]
    [Fintype (TauCeti.SimpleFDRepClasses ℂ (GL2 F))] [Fintype (ConjClasses (GL2 F))]
    {U : Set (TauCeti.SimpleFDRepClasses ℂ (GL2 F))} [DecidablePred (· ∈ U)]
    (hU : ∀ (η : Fˣ →* ℂˣ) (π : TauCeti.SimpleFDRepClasses ℂ (GL2 F)),
      η • π ∈ U ↔ π ∈ U) {n : ℤ} (hn : n ≠ 0) :
    ‖∑ π ∈ Finset.univ.filter (· ∈ U), ∑ C : ConjClasses (GL2 F),
        unitPhase (simpleClassChar π C) ^ n‖ ≤ 2 * |(n : ℝ)| * (Fintype.card F : ℝ) ^ 3 := by
  classical
  have hconv : Finset.univ.filter (· ∈ U) = @Finset.filter _ (· ∈ U) _ Finset.univ := by
    ext π; simp
  rw [hconv, sum_invariantSet_unitPhase_eq_filter_det_zpow_eq_one hU n]
  let D : Finset (ConjClasses (GL2 F)) := Finset.univ.filter (fun C => conjClassDet C ^ n = 1)
  have hD : D.card ≤ 2 * n.natAbs * Fintype.card F := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact natCard_conjClasses_det_zpow_eq_one_le hn
  have hU_le : (@Finset.filter _ (· ∈ U) _ Finset.univ).card ≤ Fintype.card F ^ 2 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_simpleFDRepClasses,
      TauCeti.card_conjClasses_GL2, Nat.card_eq_fintype_card]
    exact Nat.sub_le _ _
  have hprod : (@Finset.filter _ (· ∈ U) _ Finset.univ).card * D.card ≤
      2 * n.natAbs * Fintype.card F ^ 3 := (Nat.mul_le_mul hU_le hD).trans_eq (by ring)
  have habs : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
    rcases Int.natAbs_eq n with h | h
    · conv_rhs => rw [h]
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.natAbs)]
    · conv_rhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.natAbs)]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun _ _ => norm_unitPhase_zpow_le_one _ _))).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_mul]
  refine (Nat.cast_le.mpr hprod).trans_eq ?_
  push_cast; rw [habs]

/-- **Complement exponential-sum bound outside $\mathcal{B}_q$**: for $n \neq 0$,
$\left|\sum_{\pi \notin \mathcal{B}_q, C} u(\chi_\pi(C))^n\right| \le 2 |n| |F|^3$. -/
theorem norm_sum_compl_badIrrepSet_le (F : Type) [Field F] [Fintype F]
    [Fintype (TauCeti.SimpleFDRepClasses ℂ (GL2 F))] [Fintype (ConjClasses (GL2 F))]
    [DecidablePred (· ∉ badIrrepSet F)] {n : ℤ} (hn : n ≠ 0) :
    ‖∑ π ∈ Finset.univ.filter (· ∉ badIrrepSet F), ∑ C : ConjClasses (GL2 F),
        unitPhase (simpleClassChar π C) ^ n‖ ≤ 2 * |(n : ℝ)| * (Fintype.card F : ℝ) ^ 3 := by
  classical
  have hfeq : Finset.univ.filter (· ∉ badIrrepSet F) =
      Finset.univ.filter (· ∈ (badIrrepSet F)ᶜ) := by ext π; simp
  rw [hfeq]; exact norm_sum_invariantSet_le (fun η π => not_congr (smul_mem_badIrrepSet_iff η π)) hn

/-- **Sharp cubic bound on `weylCharSum`**: `‖weylCharSum (GL (Fin 2) F) n‖ ≤ 2 * |n| * |F|^3`. -/
theorem norm_weylCharSum_GL2_le {F : Type} [Field F] [Fintype F] {n : ℤ} (hn : n ≠ 0) :
    ‖weylCharSum (GL2 F) n‖ ≤ 2 * |(n : ℝ)| * (Fintype.card F : ℝ) ^ 3 := by
  classical
  let _ : Fintype (TauCeti.SimpleFDRepClasses ℂ (GL2 F)) := Fintype.ofFinite _
  let _ : Fintype (ConjClasses (GL2 F)) := Fintype.ofFinite _
  rw [weylCharSum_eq_sum]
  have huniv : (Finset.univ : Finset (TauCeti.SimpleFDRepClasses ℂ (GL2 F))) =
      Finset.univ.filter (· ∈ (Set.univ : Set _)) := by simp
  rw [huniv]; exact norm_sum_invariantSet_le (fun _ _ => by simp) hn

/-- **Sharp cubic bound on $S_q(n)$**: $S_q(n) \le 2 |n| q^3$ for all odd $q$ and $n \neq 0$. -/
theorem sQ_le_two_mul_abs_mul_cube (q : OddPrimePow) {n : ℤ} (hn : n ≠ 0) :
    sQ q n ≤ 2 * |(n : ℝ)| * (q.1 : ℝ) ^ 3 := by
  rw [sQ_def]; simpa only [card_Fq] using norm_weylCharSum_GL2_le (F := Fq q) hn

/-- Cubic bound $S_q(n) \le 6 |n| q^3$ matching the $\mathcal{B}_q$ plus complement split. -/
theorem sQ_le_six_mul_abs_mul_cube (q : OddPrimePow) {n : ℤ} (hn : n ≠ 0) :
    sQ q n ≤ 6 * |(n : ℝ)| * (q.1 : ℝ) ^ 3 := by
  have h2 := sQ_le_two_mul_abs_mul_cube q hn
  have hnn : 0 ≤ |(n : ℝ)| * (q.1 : ℝ) ^ 3 := by positivity
  linarith

/-- Existential absolute-constant bound: $\exists C_0 > 0, \forall q, n \neq 0, S_q(n) \le C_0 |n|
q^3$. -/
theorem exists_pos_forall_sQ_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (q : OddPrimePow) (n : ℤ), n ≠ 0 →
      sQ q n ≤ C₀ * |(n : ℝ)| * (q.1 : ℝ) ^ 3 :=
  ⟨2, by norm_num, fun q _ hn => sQ_le_two_mul_abs_mul_cube q hn⟩

/-! ### Nonzero entry lower bound and angular equidistribution for $\mathrm{GL}_2(\mathbb{F}_q)$ -/

/-- Complementary `Finset.filter` counts sum to `Fintype.card`. -/
private theorem card_filter_add_card_filter_not {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter (fun x => ¬ p x)).card = Fintype.card α := by
  classical
  have hd : Disjoint (Finset.univ.filter p) (Finset.univ.filter (fun x => ¬ p x)) :=
    Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp
  have hu : Finset.univ.filter p ∪ Finset.univ.filter (fun x => ¬ p x) = Finset.univ := by
    ext x; simp [em (p x)]
  rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]

/-- Universal quartic lower bound on `nonzeroEntryCount (GL (Fin 2) F)` from the cuspidal-elliptic
block: for every finite field $F$, $8 \cdot M_0'(F) \ge |F| (|F| - 1)^3$. -/
theorem mul_sub_one_cube_le_eight_mul_nonzeroEntryCount_GL2 (F : Type) [Field F] [Fintype F] :
    Fintype.card F * (Fintype.card F - 1) ^ 3 ≤ 8 * nonzeroEntryCount (GL2 F) := by
  classical
  let E := QuadraticExt F
  let _ : Fintype E := Fintype.ofFinite E
  let Reg := {θ : Eˣ →* ℂˣ // θ.comp (powMonoidHom (Fintype.card F)) ≠ θ}
  let Ell := {x : Eˣ // (x : E) ∉ Set.range (algebraMap F E)}
  let _ : Fintype Reg := Fintype.ofFinite Reg
  let _ : Fintype Ell := Fintype.ofFinite Ell
  let _ : Fintype (Quotient (TauCeti.gl2CuspidalSetoid F E)) := Fintype.ofFinite _
  let _ : Fintype (Quotient (gl2EllipticSetoid F E)) := Fintype.ofFinite _
  have hcol : ∀ α : Ell, (Fintype.card F - 1) ^ 2 ≤ 2 * (Finset.univ.filter (fun θ : Reg =>
      -(θ.1 α.1 : ℂ) - (θ.1 (α.1 ^ Fintype.card F) : ℂ) ≠ 0)).card := fun α => by
    let u : Eˣ := α.1 ^ Fintype.card F * α.1⁻¹
    have hu_ne : u ≠ 1 := fun hu1 => α.2
      ((TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (α.1 : E)).mp
        (by simpa only [Units.ext_iff, Units.val_pow_eq_pow_val] using mul_inv_eq_one.mp hu1))
    have hex_char : ∃ θ₀ : Eˣ →* ℂˣ, θ₀ u ≠ 1 := by
      by_contra hall; push Not at hall
      have hsum0 := CommGroup.sum_monoidHom_apply_eq_zero_of_ne_one (M := ℂ) hu_ne
      simp only [hall, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, Nat.cast_eq_zero] at hsum0
      exact Fintype.card_ne_zero hsum0
    obtain ⟨θ₀, hθ₀⟩ := hex_char
    set Z : Finset (Eˣ →* ℂˣ) := Finset.univ.filter (fun χ => (χ u : ℂ) = -1)
    set Zc : Finset (Eˣ →* ℂˣ) := Finset.univ.filter (fun χ => (χ u : ℂ) ≠ -1)
    have hZ_le_Zc : Z.card ≤ Zc.card := by
      refine Finset.card_le_card_of_injOn (fun χ => χ * θ₀) (fun χ hχ => ?_)
        (fun _ _ _ _ h => mul_right_cancel h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [MonoidHom.mul_apply, Units.val_mul, (Finset.mem_filter.mp hχ).2]
      exact fun hmul => hθ₀ (Units.ext (by
        have h1 : (θ₀ u : ℂ) = 1 := by linear_combination -hmul
        simpa using h1))
    have hZZc : Z.card + Zc.card = Fintype.card F ^ 2 - 1 := by
      rw [card_filter_add_card_filter_not, ← Nat.card_eq_fintype_card,
        natCard_monoidHom_quadraticUnits F E]
    set ZR : Finset Reg := Finset.univ.filter (fun θ : Reg =>
      -(θ.1 α.1 : ℂ) - (θ.1 (α.1 ^ Fintype.card F) : ℂ) = 0)
    set NZR : Finset Reg := Finset.univ.filter (fun θ : Reg =>
      -(θ.1 α.1 : ℂ) - (θ.1 (α.1 ^ Fintype.card F) : ℂ) ≠ 0)
    have hZR_le_Z : ZR.card ≤ Z.card := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun θ hθ => ?_)
        (fun _ _ _ _ h => Subtype.ext h)
      have h0 := (Finset.mem_filter.mp hθ).2
      have hsum_eq : (θ.1 (α.1 ^ Fintype.card F) : ℂ) = -(θ.1 α.1 : ℂ) := by linear_combination -h0
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [u, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, hsum_eq,
        neg_mul, mul_inv_cancel₀ (Units.ne_zero (θ.1 α.1))]
    have hReg : ZR.card + NZR.card = Fintype.card F * (Fintype.card F - 1) := by
      rw [card_filter_add_card_filter_not, ← Nat.card_eq_fintype_card, natCard_regularChar F E]
    have hF1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have halg : (Fintype.card F - 1) ^ 2 + (Fintype.card F ^ 2 - 1) =
        2 * (Fintype.card F * (Fintype.card F - 1)) := by
      zify [hF1, Nat.one_le_pow 2 (Fintype.card F) hF1]; ring
    omega
  let RawGood : Finset (Reg × Ell) := Finset.univ.filter (fun p =>
    -(p.1.1 p.2.1 : ℂ) - (p.1.1 (p.2.1 ^ Fintype.card F) : ℂ) ≠ 0)
  let QuotGood : Finset (Quotient (TauCeti.gl2CuspidalSetoid F E) ×
      Quotient (gl2EllipticSetoid F E)) :=
    Finset.univ.filter (fun q => gl2BlockTable F E (.cuspidal q.1) (.elliptic q.2) ≠ 0)
  have hraw_ge : Fintype.card F * (Fintype.card F - 1) ^ 3 ≤ 2 * RawGood.card := by
    have hprod_sum : RawGood.card = ∑ α : Ell, (Finset.univ.filter (fun θ : Reg =>
        -(θ.1 α.1 : ℂ) - (θ.1 (α.1 ^ Fintype.card F) : ℂ) ≠ 0)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]; simp_rw [← Finset.card_filter]
    have hEll_card : Fintype.card Ell = Fintype.card F * (Fintype.card F - 1) := by
      rw [← Nat.card_eq_fintype_card, natCard_ellipticUnits F E]
    calc
      Fintype.card F * (Fintype.card F - 1) ^ 3
        = ∑ _α : Ell, (Fintype.card F - 1) ^ 2 := by simp [hEll_card]; ring
      _ ≤ ∑ α : Ell, 2 * (Finset.univ.filter (fun θ : Reg =>
            -(θ.1 α.1 : ℂ) - (θ.1 (α.1 ^ Fintype.card F) : ℂ) ≠ 0)).card :=
          Finset.sum_le_sum fun α _ => hcol α
      _ = 2 * RawGood.card := by rw [hprod_sum, Finset.mul_sum]
  have hraw_le_quot : RawGood.card ≤ 4 * QuotGood.card := by
    let π_prod : Reg × Ell → Quotient (TauCeti.gl2CuspidalSetoid F E) ×
        Quotient (gl2EllipticSetoid F E) := fun p => (⟦p.1⟧, ⟦p.2⟧)
    have hmaps : ∀ p ∈ RawGood, π_prod p ∈ QuotGood := fun ⟨θ, α⟩ hp => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [gl2BlockTable_cuspidal_mk_elliptic_mk]; exact (Finset.mem_filter.mp hp).2
    have hinv_θ (θ : Eˣ →* ℂˣ) :
        (θ.comp (powMonoidHom (Fintype.card F))).comp (powMonoidHom (Fintype.card F)) = θ := by
      rw [MonoidHom.comp_assoc, ← Nat.card_eq_fintype_card,
        TauCeti.FiniteField.units_powMonoidHom_comp_powMonoidHom (K := F), MonoidHom.comp_id]
    let σ : Reg → Reg := fun θ =>
      ⟨θ.1.comp (powMonoidHom (Fintype.card F)), by rw [hinv_θ]; exact θ.2.symm⟩
    let τ : Ell → Ell := fun α => ⟨α.1 ^ Fintype.card F, by
      rw [Units.val_pow_eq_pow_val, ← Nat.card_eq_fintype_card]
      exact TauCeti.FiniteField.pow_natCard_notMem_range_algebraMap α.2⟩
    have hfib : ∀ q ∈ QuotGood, (RawGood.filter (fun p => π_prod p = q)).card ≤ 4 :=
      fun ⟨o_θ, o_α⟩ _ => by
        obtain ⟨θ₀, rfl⟩ := Quotient.exists_rep o_θ; obtain ⟨α₀, rfl⟩ := Quotient.exists_rep o_α
        have hsub : RawGood.filter (fun p => π_prod p = (⟦θ₀⟧, ⟦α₀⟧)) ⊆
            ({θ₀, σ θ₀} : Finset Reg) ×ˢ ({α₀, τ α₀} : Finset Ell) := by
          rintro ⟨θ, α⟩ hp
          rcases Prod.mk.inj (Finset.mem_filter.mp hp).2 with ⟨hθ, hα⟩
          have hθ_mem : θ ∈ ({θ₀, σ θ₀} : Finset Reg) := by
            rcases TauCeti.gl2CuspidalSetoid_apply.mp (Quotient.exact hθ.symm) with h | h
            · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))
          have hα_mem : α ∈ ({α₀, τ α₀} : Finset Ell) := by
            rcases gl2EllipticSetoid_apply.mp (Quotient.exact hα.symm) with h | h
            · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))
          exact Finset.mem_product.mpr ⟨hθ_mem, hα_mem⟩
        exact (Finset.card_le_card hsub).trans ((Finset.card_product _ _).trans_le
          (Nat.mul_le_mul Finset.card_le_two Finset.card_le_two))
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact (Finset.sum_le_sum hfib).trans_eq (by simp [mul_comm])
  have hquot_le : QuotGood.card ≤ nonzeroEntryCount (GL2 F) := by
    rw [nonzeroEntryCount_GL2_eq_gl2BlockTable F E, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun q => ⟨(.cuspidal q.1.1, .elliptic q.1.2), q.2⟩) ?_
    rintro ⟨⟨o₁, c₁⟩, _⟩ ⟨⟨o₂, c₂⟩, _⟩ h
    rcases Prod.mk.inj (congrArg Subtype.val h) with ⟨ho, hc⟩
    injection ho with ho'; injection hc with hc'
    exact Subtype.ext (Prod.ext ho' hc')
  omega

/-- Explicit quartic lower bound `q^4 ≤ 27 * mZeroPrime q` valid for every odd prime power `q`. -/
theorem pow_four_le_twenty_seven_mul_mZeroPrime (q : OddPrimePow) :
    q.1 ^ 4 ≤ 27 * mZeroPrime q := by
  have hbase : q.1 * (q.1 - 1) ^ 3 ≤ 8 * mZeroPrime q := by
    rw [mZeroPrime_def]
    simpa only [card_Fq] using mul_sub_one_cube_le_eight_mul_nonzeroEntryCount_GL2 (Fq q)
  have hlin : 2 * q.1 ≤ 3 * (q.1 - 1) := by have := q.three_le_val; omega
  have hcube : 8 * q.1 ^ 3 ≤ 27 * (q.1 - 1) ^ 3 :=
    (by ring : 8 * q.1 ^ 3 = (2 * q.1) ^ 3).trans_le
      ((Nat.pow_le_pow_left hlin 3).trans_eq (by ring))
  have hfour : 8 * q.1 ^ 4 ≤ 27 * (q.1 * (q.1 - 1) ^ 3) :=
    (by ring : 8 * q.1 ^ 4 = q.1 * (8 * q.1 ^ 3)).trans_le
      ((Nat.mul_le_mul_left q.1 hcube).trans_eq (by ring))
  have h8 : 8 * q.1 ^ 4 ≤ 8 * (27 * mZeroPrime q) :=
    hfour.trans ((Nat.mul_le_mul_left 27 hbase).trans_eq (by ring))
  omega

/-- Multiset $A(G)$ of arguments $\arg(\chi_\pi(C)) \in [0, 2\pi)$ of nonzero character values. -/
noncomputable def nonzeroCharArgMultiset (G : Type*) [Group G] [Finite G] : Multiset ℝ :=
  let _ : Fintype {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
      simpleClassChar p.1 p.2 ≠ 0} := Fintype.ofFinite _
  (Finset.univ : Finset {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
      simpleClassChar p.1 p.2 ≠ 0}).val.map (fun p => argTwoPi (simpleClassChar p.1.1 p.1.2))

/-- Unfolding characterization of `nonzeroCharArgMultiset`. -/
theorem nonzeroCharArgMultiset_def (G : Type*) [Group G] [Finite G] :
    nonzeroCharArgMultiset G =
      (let _ : Fintype {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
          simpleClassChar p.1 p.2 ≠ 0} := Fintype.ofFinite _
       (Finset.univ : Finset {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
          simpleClassChar p.1 p.2 ≠ 0}).val.map
         (fun p => argTwoPi (simpleClassChar p.1.1 p.1.2))) := (rfl)

/-- Rewrite helper identifying `nonzeroCharArgMultiset G` against any `Fintype` on nonzero pairs. -/
private theorem nonzeroCharArgMultiset_eq_map (G : Type*) [Group G] [Finite G]
    [inst : Fintype {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
      simpleClassChar p.1 p.2 ≠ 0}] :
    nonzeroCharArgMultiset G =
      (@Finset.univ _ inst).val.map (fun p => argTwoPi (simpleClassChar p.1.1 p.1.2)) := by
  rw [nonzeroCharArgMultiset_def]; dsimp only; rw [Subsingleton.elim (Fintype.ofFinite _) inst]

/-- The cardinality of `nonzeroCharArgMultiset G` equals `nonzeroEntryCount G`. -/
@[simp] theorem card_nonzeroCharArgMultiset (G : Type*) [Group G] [Finite G] :
    (nonzeroCharArgMultiset G).card = nonzeroEntryCount G := by
  let _ : Fintype {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
      simpleClassChar p.1 p.2 ≠ 0} := Fintype.ofFinite _
  rw [nonzeroCharArgMultiset_eq_map, Multiset.card_map, Finset.card_val, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nonzeroEntryCount_eq_simpleClassChar]

/-- For every finite group `G`, `nonzeroCharArgMultiset G` is nonempty. -/
theorem nonzeroCharArgMultiset_ne_zero (G : Type*) [Group G] [Finite G] :
    nonzeroCharArgMultiset G ≠ 0 :=
  Multiset.card_pos.mp (card_nonzeroCharArgMultiset G ▸ nonzeroEntryCount_pos G)

/-- Every element of `nonzeroCharArgMultiset G` lies in $[0, 2\pi)$. -/
theorem mem_Ico_of_mem_nonzeroCharArgMultiset {G : Type*} [Group G] [Finite G] {θ : ℝ}
    (hθ : θ ∈ nonzeroCharArgMultiset G) : θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  let _ : Fintype {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
      simpleClassChar p.1 p.2 ≠ 0} := Fintype.ofFinite _
  rw [nonzeroCharArgMultiset_eq_map, Multiset.mem_map] at hθ
  obtain ⟨_, _, rfl⟩ := hθ; exact argTwoPi_mem_Ico _

/-- Every element of `nonzeroCharArgMultiset G` lies in $[0, 2\pi]$. -/
theorem mem_Icc_of_mem_nonzeroCharArgMultiset {G : Type*} [Group G] [Finite G] {θ : ℝ}
    (hθ : θ ∈ nonzeroCharArgMultiset G) : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
  Set.Ico_subset_Icc_self (mem_Ico_of_mem_nonzeroCharArgMultiset hθ)

/-- Empirical proportion of `I` in `nonzeroCharArgMultiset G` equals `argIntervalProportion G I`. -/
@[simp] theorem multisetProportion_nonzeroCharArgMultiset (G : Type*) [Group G] [Finite G]
    (I : Set ℝ) : multisetProportion (nonzeroCharArgMultiset G) I = argIntervalProportion G I := by
  let _ : Fintype {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
      simpleClassChar p.1 p.2 ≠ 0} := Fintype.ofFinite _
  rw [nonzeroCharArgMultiset_eq_map, multisetProportion_map_univ, argIntervalProportion_def]
  congr 2; exact Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }

/-- For $n \neq 0$, `multisetExpAvg` equals `weylCharSum G n / nonzeroEntryCount G`. -/
theorem multisetExpAvg_nonzeroCharArgMultiset (G : Type*) [Group G] [Finite G] {n : ℤ}
    (hn : n ≠ 0) :
    multisetExpAvg (nonzeroCharArgMultiset G) n = weylCharSum G n / (nonzeroEntryCount G : ℝ) := by
  classical
  let _ : Fintype (TauCeti.SimpleFDRepClasses ℂ G) := Fintype.ofFinite _
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  rw [nonzeroCharArgMultiset_eq_map, multisetExpAvg_map_univ]
  have hden : Fintype.card {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
      simpleClassChar p.1 p.2 ≠ 0} = nonzeroEntryCount G := by
    rw [← Nat.card_eq_fintype_card, nonzeroEntryCount_eq_simpleClassChar]
  rw [hden]; congr 1; rw [weylCharSum_def, finsum_eq_sum_of_fintype]
  have hsplit := (Equiv.sumCompl (fun p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G =>
    simpleClassChar p.1 p.2 ≠ 0)).sum_comp (fun p => unitPhase (simpleClassChar p.1 p.2) ^ n)
  rw [Fintype.sum_sum_type] at hsplit
  have hzero : (∑ p : {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
      ¬ simpleClassChar p.1 p.2 ≠ 0}, unitPhase (simpleClassChar p.1.1 p.1.2) ^ n) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [not_not.mp p.2, unitPhase_zero_zpow hn]
  have hsub_eq : (∑ p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G,
      unitPhase (simpleClassChar p.1 p.2) ^ n) =
      ∑ p : {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
        simpleClassChar p.1 p.2 ≠ 0}, unitPhase (simpleClassChar p.1.1 p.1.2) ^ n := by
    simpa only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, hzero, add_zero] using
      hsplit.symm
  rw [hsub_eq]; refine Finset.sum_congr rfl fun p _ => ?_
  rw [unitPhase_of_ne_zero p.2, ← Complex.exp_int_mul]; congr 1; ring

/-- Normalized exponential sums `weylCharSum (GL (Fin 2) (Fq q)) n / mZeroPrime q` tend to `0`. -/
theorem tendsto_weylCharSum_div_mZeroPrime {n : ℤ} (hn : n ≠ 0) :
    Filter.Tendsto (fun q : OddPrimePow ↦ weylCharSum (GL2 (Fq q)) n / (mZeroPrime q : ℝ))
      Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun q : OddPrimePow => (54 * |(n : ℝ)|) / (q.1 : ℝ))
    (fun _ => norm_nonneg _) (fun q => ?_)
    ((tendsto_const_nhds (x := 54 * |(n : ℝ)|)).div_atTop OddPrimePow.tendsto_coe_real_atTop)
  have hm_pos : (0 : ℝ) < (mZeroPrime q : ℝ) := Nat.cast_pos.mpr (mZeroPrime_pos q)
  have hq_pos : (0 : ℝ) < (q.1 : ℝ) := Nat.cast_pos.mpr q.pos_val
  have hm_ge : (q.1 : ℝ) ^ 4 / 27 ≤ (mZeroPrime q : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 27)]
    have hcast : ((q.1 ^ 4 : ℕ) : ℝ) ≤ ((27 * mZeroPrime q : ℕ) : ℝ) := by
      exact_mod_cast pow_four_le_twenty_seven_mul_mZeroPrime q
    push_cast at hcast; linarith
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hm_pos.le, ← sQ_def]
  exact (div_le_div₀ (by positivity) (sQ_le_two_mul_abs_mul_cube q hn) (by positivity)
    hm_ge).trans_eq (by have := hq_pos.ne'; field_simp; ring)

/-- Helper connecting `multisetExpAvg` of `nonzeroCharArgMultiset (GL 2 (Fq q))` to `0` at `∞`. -/
private theorem tendsto_multisetExpAvg_nonzeroCharArgMultiset_GL2 {n : ℤ} (hn : n ≠ 0) :
    Filter.Tendsto
      (fun q : OddPrimePow ↦ multisetExpAvg (nonzeroCharArgMultiset (GL2 (Fq q))) n)
      Filter.atTop (nhds 0) := by
  have heq : (fun q : OddPrimePow => multisetExpAvg (nonzeroCharArgMultiset (GL2 (Fq q))) n) =
      fun q => weylCharSum (GL2 (Fq q)) n / (mZeroPrime q : ℝ) := by
    ext q; rw [multisetExpAvg_nonzeroCharArgMultiset _ hn, mZeroPrime_def]
  rw [heq]; exact tendsto_weylCharSum_div_mZeroPrime hn

/-- **Equidistribution of arguments of nonzero character values of $\mathrm{GL}_2(\mathbb{F}_q)$
(closed intervals)**: $\lim_{q \to \infty} P_q([a, b]) = (b - a) / (2\pi)$. -/
theorem tendsto_pArg_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Real.pi) :
    Filter.Tendsto (fun q : OddPrimePow ↦ pArg q (Set.Icc a b))
      Filter.atTop (nhds ((b - a) / (2 * Real.pi))) := by
  have hlim := weyl_criterion_oddPrimePow (A := fun q => nonzeroCharArgMultiset (GL2 (Fq q)))
    (fun _ => nonzeroCharArgMultiset_ne_zero _)
    (fun _ _ hθ => mem_Icc_of_mem_nonzeroCharArgMultiset hθ)
    (fun _ hn => tendsto_multisetExpAvg_nonzeroCharArgMultiset_GL2 hn) ha hab hb
  simpa only [multisetProportion_nonzeroCharArgMultiset, pArg_def] using hlim

/-- **Equidistribution of arguments of nonzero character values of $\mathrm{GL}_2(\mathbb{F}_q)$
(half-open intervals)**: $\lim_{q \to \infty} P_q([a, b)) = (b - a) / (2\pi)$. -/
theorem tendsto_pArg_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Real.pi) :
    Filter.Tendsto (fun q : OddPrimePow ↦ pArg q (Set.Ico a b))
      Filter.atTop (nhds ((b - a) / (2 * Real.pi))) := by
  have hlim := weyl_criterion_oddPrimePow_Ico (A := fun q => nonzeroCharArgMultiset (GL2 (Fq q)))
    (fun _ => nonzeroCharArgMultiset_ne_zero _)
    (fun _ _ hθ => mem_Icc_of_mem_nonzeroCharArgMultiset hθ)
    (fun _ hn => tendsto_multisetExpAvg_nonzeroCharArgMultiset_GL2 hn) ha hab hb
  simpa only [multisetProportion_nonzeroCharArgMultiset, pArg_def] using hlim

/-! ### Intended-domain specializations and benchmark evaluations -/

/-- For every odd prime power $q$, the full-circle proportion $P_q([0, 2\pi])$ equals $1$. -/
@[simp] theorem pArg_Icc_zero_two_pi (q : OddPrimePow) : pArg q (Set.Icc 0 (2 * Real.pi)) = 1 := by
  rw [pArg_def, ← multisetProportion_nonzeroCharArgMultiset]
  exact multisetProportion_eq_one_of_forall_mem
    (nonzeroCharArgMultiset_ne_zero _) (fun _ hθ => mem_Icc_of_mem_nonzeroCharArgMultiset hθ)

/-- Upper half-plane equidistribution corollary: $\lim_{q \to \infty} P_q([0, \pi]) = 1 / 2$. -/
theorem tendsto_pArg_upperHalfPlane :
    Filter.Tendsto (fun q : OddPrimePow ↦ pArg q (Set.Icc 0 Real.pi))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have h := tendsto_pArg_Icc le_rfl Real.pi_pos.le (by linarith [Real.pi_pos])
  have hval : (Real.pi - 0) / (2 * Real.pi) = (1 / 2 : ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
  rwa [hval] at h

/-- Benchmark check on $q = 3$: $|\mathcal{B}_3| \le 8$, $S_3(1) \le 54$, and
$P_3([0, 2\pi]) = 1$. -/
theorem oddPrimePow_three_equidistribution_benchmarks :
    Nat.card (badIrrepSet (Fq OddPrimePow.three)) ≤ 8 ∧
      sQ OddPrimePow.three 1 ≤ 54 ∧
      pArg OddPrimePow.three (Set.Icc 0 (2 * Real.pi)) = 1 := by
  refine ⟨?_, ?_, pArg_Icc_zero_two_pi OddPrimePow.three⟩
  · simpa using natCard_badIrrepSet_le (Fq OddPrimePow.three)
  · have h := sQ_le_two_mul_abs_mul_cube OddPrimePow.three one_ne_zero
    norm_num at h ⊢; exact h

end Papers.arxiv_2606_28085
